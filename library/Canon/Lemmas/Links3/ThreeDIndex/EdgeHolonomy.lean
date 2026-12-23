/-
The holonomy around the edges of a triangulation by ideal tetrahedra.
-/
import Canon.Lemmas.KnotResurgence.IdealDeveloping.CompleteShape
import Canon.Lemmas.Links3.ThreeDIndex.IdealShapes
import Canon.Lemmas.SpineCalculus.EdgeWedges
import Canon.Published3.ThreeDIndex.DevelopingData

/-!
# Ideal tetrahedra around an edge

Ideal tetrahedra that are glued face by face close up around an edge exactly when the product of
their shape parameters at the edge is one.

## Main results

* `Published3.IdealShapes.sideHolonomy_smul`: the vertices that are glued agree.
* `Published3.IdealShapes.deckHolonomy_eq_one_iff`: the lifts close up around the edges if and only
  if the shape parameters solve the edge equations.
-/

namespace Published3.IdealShapes

open Function TuraevViro TuraevViro.GluedTetrahedra Hyperbolic SpineCalculus
open UpperHalfSpace (edgeParameters)
open scoped MatrixGroups OnePoint

attribute [local instance] sphereMoebiusAction

variable {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The group element of a side carries the vertices of the neighbour to those of the side. -/
theorem sideHolonomy_smul {G X : Type*} [Group G] [MulAction G X] {v : T.Tet → Fin 4 → X}
    {deck : T.Face → G} (hdeck : ∀ f b, b ≠ (T.side (f, false)).2 →
      deck f • v (T.side (f, true)).1 (T.perm f b) = v (T.side (f, false)).1 b)
    (t : T.Tet) {a b : Fin 4} (hab : a ≠ b) :
    sideHolonomy deck t b • v (T.neighbourSide t b).1 (T.gluingPerm t b a) = v t a := by
  have h : T.side (T.side.symm (t, b)) = (t, b) := T.side.apply_symm_apply _
  rw [sideHolonomy, neighbourSide, gluingPerm]
  generalize T.side.symm (t, b) = y at h
  obtain ⟨f, _ | _⟩ := y
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    exact hdeck f a hab
  · obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 h
    have hne : (T.perm f).symm a ≠ (T.side (f, false)).2 := fun e => hab (by
      rw [← T.perm_apex f, ← e, Equiv.apply_symm_apply])
    have h' := hdeck f _ hne
    rw [Equiv.apply_symm_apply] at h'
    exact inv_smul_eq_iff.2 h'.symm

/-- Möbius transformations do not change the shape parameter. -/
theorem shapeParameter_smul_projective (g : PSL(2, ℂ)) (p : Fin 4 → OnePoint ℂ) :
    shapeParameter (fun i => g • p i) = shapeParameter p := by
  obtain ⟨A, rfl⟩ := QuotientGroup.mk_surjective g
  exact shapeParameter_smul A p

/-- The shape parameters of four different points, in an even order. -/
theorem shapeParameter_comp {p : Fin 4 → OnePoint ℂ} (hp : Injective p) {π : Equiv.Perm (Fin 4)}
    (hπ : Equiv.Perm.sign π = 1) :
    shapeParameter (p ∘ π) =
      edgeParameters (shapeParameter p) (leadingEdge π).parameterIndex := by
  obtain ⟨g, hg⟩ := exists_moebius_eq_infty_zero_one p (hp.ne (by decide)) (hp.ne (by decide))
    (hp.ne (by decide)) (hp.ne (by decide))
  have hi : Injective (idealVertices (shapeParameter p)) := by
    rw [idealVertices, ← hg]
    exact (MulAction.injective _).comp hp
  have h0 : shapeParameter p ≠ 0 := fun h =>
    absurd (hi (a₁ := 3) (a₂ := 1) (congrArg ((↑) : ℂ → OnePoint ℂ) h)) (by decide)
  have h1 : shapeParameter p ≠ 1 := fun h =>
    absurd (hi (a₁ := 3) (a₂ := 2) (congrArg ((↑) : ℂ → OnePoint ℂ) h)) (by decide)
  rw [← shapeParameter_smul g (p ∘ π)]
  refine (congrArg (fun q => shapeParameter (q ∘ π)) hg).trans
    ((IdealDeveloping.shapeParameter_idealVertices h0 h1 π).trans ?_)
  rw [hπ, Units.val_one, zpow_one]

/-- The product of the shape parameters of points that follow each other around an axis. -/
theorem prod_shapeParameter {a b : OnePoint ℂ} (hab : a ≠ b) {x : ℕ → OnePoint ℂ}
    (ha : ∀ n, a ≠ x n) (hb : ∀ n, b ≠ x n) (N : ℕ) :
    ∏ n ∈ Finset.range N, shapeParameter ![a, b, x n, x (n + 1)] = 1 ↔ x N = x 0 := by
  have hne : ∀ {p q : OnePoint ℂ}, p ≠ q → idealBracket p q ≠ 0 := fun hpq =>
    mt idealBracket_eq_zero_iff.1 hpq
  have key : ∀ n, ∏ k ∈ Finset.range n, shapeParameter ![a, b, x k, x (k + 1)] =
      idealBracket a (x 0) * idealBracket b (x n) / (idealBracket a (x n) * idealBracket b (x 0)) :=
      fun n => by
    induction n with
    | zero =>
      rw [Finset.prod_range_zero, div_self (mul_ne_zero (hne (ha 0)) (hne (hb 0)))]
    | succ n ih =>
      rw [Finset.prod_range_succ, ih]
      have h1 := hne (ha n)
      have h2 := hne (hb n)
      have h3 := hne (ha 0)
      have h4 := hne (hb 0)
      have h5 := hne (ha (n + 1))
      simp only [shapeParameter, Matrix.cons_val]
      field_simp
  rw [key, div_eq_one_iff_eq (mul_ne_zero (hne (ha N)) (hne (hb 0)))]
  constructor
  · intro h
    have hp := idealBracket_plucker a b (x 0) (x N)
    have h0 : idealBracket a b * idealBracket (x 0) (x N) = 0 := by
      linear_combination hp + h
    exact (idealBracket_eq_zero_iff.1 ((mul_eq_zero.1 h0).resolve_left (hne hab))).symm
  · rintro h
    rw [h]

/-- A product along the wedges around an edge, as a product over the tetrahedra. -/
theorem prod_wedge_eq (h : T.IsOrientedIdeal) (f : T.Tet → Fin 3 → ℂ) (w : T.Wedge) :
    ∏ k ∈ Finset.range (wedgePeriod h w),
      f ((nextWedgePerm h ^ k) w).1 (wedgeType ((nextWedgePerm h ^ k) w)) =
        ∏ t, ∏ j, f t j ^ T.edgeCount (edgeAtWedge w) t j := by
  classical
  rw [IdealDeveloping.prod_edgeCount, ← Finset.prod_subtype
    (s := Finset.univ.filter fun p : T.Tet × TetEdge => T.edge p.1 p.2 = edgeAtWedge w)
    (h := fun p => by simp) (fun p => f p.1 p.2.parameterIndex),
    ← image_incidence_wedgeCycle h w, Finset.prod_image (incidence_injOn_wedgeCycle h w),
    wedgeCycle_eq_image, Finset.prod_image]
  · rfl
  · intro i hi j hj hij
    exact injOn_pow_wedgePeriod h w (Finset.mem_range.1 hi) (Finset.mem_range.1 hj) hij

variable {v : T.Tet → Fin 4 → OnePoint ℂ} {deck : T.Face → PSL(2, ℂ)}

/-- The lifts close up around one edge if and only if the shape parameters have the product one. -/
theorem deckHolonomy_eq_one_iff_prod (hv : ∀ t, Injective (v t))
    (hdeck : ∀ f b, b ≠ (T.side (f, false)).2 →
      deck f • v (T.side (f, true)).1 (T.perm f b) = v (T.side (f, false)).1 b)
    {x : T.Tet × Equiv.Perm (Fin 4)} :
    deckHolonomy deck x = 1 ↔ ∏ n ∈ Finset.range (minimalPeriod (turnAtEdge T) x),
      shapeParameter (v ((turnAtEdge T)^[n] x).1 ∘ ((turnAtEdge T)^[n] x).2) = 1 := by
  set y : ℕ → T.Tet × Equiv.Perm (Fin 4) := fun n => (turnAtEdge T)^[n] x with hy
  let g : ℕ → PSL(2, ℂ) := fun n =>
    ((List.range n).map fun i => sideHolonomy deck (y i).1 ((y i).2 2)).prod
  let p : ℕ → Fin 4 → OnePoint ℂ := fun n i => g n • v (y n).1 ((y n).2 i)
  have hp : ∀ n, Injective (p n) := fun n =>
    (MulAction.injective (g n)).comp ((hv _).comp (y n).2.injective)
  have hstep : ∀ n i, i ≠ 3 → p (n + 1) i = p n (Equiv.swap 2 3 i) := by
    intro n i hi
    have e : y (n + 1) = turnAtEdge T (y n) := iterate_succ_apply' _ _ _
    have hne : (y n).2 (Equiv.swap 2 3 i) ≠ (y n).2 2 := (y n).2.injective.ne (by
      rw [Ne, Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
      exact hi)
    change g (n + 1) • _ = _
    rw [show g (n + 1) = g n * sideHolonomy deck (y n).1 ((y n).2 2) from List.prod_range_succ _ _,
      mul_smul, e]
    exact congrArg (g n • ·) (sideHolonomy_smul hdeck (y n).1 hne)
  have hends : ∀ n, p n 0 = p 0 0 ∧ p n 1 = p 0 1 := fun n => by
    induction n with
    | zero => exact ⟨rfl, rfl⟩
    | succ n ih =>
      exact ⟨(hstep n 0 (by decide)).trans ih.1, (hstep n 1 (by decide)).trans ih.2⟩
  have hshape : ∀ n, shapeParameter (v (y n).1 ∘ (y n).2) =
      shapeParameter ![p 0 0, p 0 1, p n 2, p (n + 1) 2] := fun n => by
    rw [← shapeParameter_smul_projective (g n)]
    congr 1
    funext i
    fin_cases i
    exacts [(hends n).1, (hends n).2, rfl, (hstep n 2 (by decide)).symm]
  have hN : ∀ i, p (minimalPeriod (turnAtEdge T) x) i = deckHolonomy deck x • p 0 i := fun i => by
    have e : y (minimalPeriod (turnAtEdge T) x) = x := iterate_minimalPeriod
    change deckHolonomy deck x • v (y _).1 ((y _).2 i) = deckHolonomy deck x • (1 : PSL(2, ℂ)) • _
    rw [e, one_smul]
    rfl
  rw [Finset.prod_congr rfl fun n _ => hshape n, prod_shapeParameter ((hp 0).ne (by decide))
    (fun n => by rw [← (hends n).1]; exact (hp n).ne (by decide))
    (fun n => by rw [← (hends n).2]; exact (hp n).ne (by decide)), hN]
  refine ⟨fun h => by rw [h, one_smul], fun h => ?_⟩
  refine eq_of_smul_eq (a := fun i : Fin 3 => p 0 i.castSucc)
    ((hp 0).comp (Fin.castSucc_injective 3)) fun i => ?_
  rw [one_smul, ← hN]
  fin_cases i
  exacts [(hends _).1, (hends _).2, (hN 2).trans h]

/-- The passage around an edge does not see the order of its ends. -/
theorem deckHolonomy_swap {G : Type*} [Group G] (deck : T.Face → G)
    (x : T.Tet × Equiv.Perm (Fin 4)) :
    deckHolonomy deck (x.1, x.2 * Equiv.swap 0 1) = deckHolonomy deck x := by
  have e : ∀ n, (turnAtEdge T)^[n] (x.1, x.2 * Equiv.swap 0 1) =
      (((turnAtEdge T)^[n] x).1, ((turnAtEdge T)^[n] x).2 * Equiv.swap 0 1) := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      have h : Equiv.swap (0 : Fin 4) 1 2 = 2 := by decide
      have h' : Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 = Equiv.swap 2 3 * Equiv.swap 0 1 := by
        decide
      rw [iterate_succ_apply', iterate_succ_apply', ih]
      simp only [turnAtEdge, Equiv.Perm.mul_apply, h, mul_assoc, h']
  have hN : minimalPeriod (turnAtEdge T) (x.1, x.2 * Equiv.swap 0 1) =
      minimalPeriod (turnAtEdge T) x := minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
    rw [IsPeriodicPt, IsFixedPt, e, IsPeriodicPt, IsFixedPt, Prod.ext_iff, Prod.ext_iff]
    exact and_congr_right fun _ => mul_left_inj _
  rw [deckHolonomy, deckHolonomy, hN]
  refine congrArg List.prod (List.map_congr_left fun n _ => ?_)
  rw [e]
  rfl

/-- The tetrahedra at an edge, in the order of the wedges. -/
theorem turnAtEdge_iterate (h : T.IsOrientedIdeal) (w : T.Wedge) (n : ℕ) :
    (turnAtEdge T)^[n] (w.1, w.2.1) =
      (((nextWedgePerm h ^ n) w).1, ((nextWedgePerm h ^ n) w).2.1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [iterate_succ_apply', ih, pow_succ']
    rfl

/-- The number of the tetrahedra at an edge is that of the wedges. -/
theorem minimalPeriod_turnAtEdge (h : T.IsOrientedIdeal) (w : T.Wedge) :
    minimalPeriod (turnAtEdge T) (w.1, w.2.1) = wedgePeriod h w :=
  minimalPeriod_eq_minimalPeriod_iff.2 fun n => by
    rw [IsPeriodicPt, IsFixedPt, turnAtEdge_iterate h, IsPeriodicPt, IsFixedPt,
      ← Equiv.Perm.coe_pow, Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff]

/-- **The lifts close up** around all edges if and only if the shape parameters solve the edge
equations. -/
theorem deckHolonomy_eq_one_iff (h : T.IsOrientedIdeal) (hv : ∀ t, Injective (v t))
    (hdeck : ∀ f b, b ≠ (T.side (f, false)).2 →
      deck f • v (T.side (f, true)).1 (T.perm f b) = v (T.side (f, false)).1 b) :
    (∀ x, deckHolonomy deck x = 1) ↔
      ∀ e, ∏ t, ∏ j, edgeParameters (shapeParameter (v t)) j ^ T.edgeCount e t j = 1 := by
  have key : ∀ w : T.Wedge, deckHolonomy deck (w.1, w.2.1) = 1 ↔ ∏ t, ∏ j,
      edgeParameters (shapeParameter (v t)) j ^ T.edgeCount (edgeAtWedge w) t j = 1 := by
    intro w
    rw [deckHolonomy_eq_one_iff_prod hv hdeck, minimalPeriod_turnAtEdge h,
      ← prod_wedge_eq h (fun t => edgeParameters (shapeParameter (v t))) w]
    refine Eq.congr_left (Finset.prod_congr rfl fun n _ => ?_)
    rw [turnAtEdge_iterate h]
    exact shapeParameter_comp (hv _) ((nextWedgePerm h ^ n) w).2.2
  constructor
  · intro hc e
    obtain ⟨⟨t, s⟩, rfl⟩ := Quot.exists_rep e
    obtain ⟨π, hπ, rfl⟩ : ∃ π : Equiv.Perm (Fin 4), Equiv.Perm.sign π = 1 ∧ leadingEdge π = s :=
      (by decide +kernel : ∀ s : TetEdge, ∃ π : Equiv.Perm (Fin 4),
        Equiv.Perm.sign π = 1 ∧ leadingEdge π = s) s
    exact (key (t, ⟨π, hπ⟩)).1 (hc _)
  · rintro hc ⟨t, π⟩
    rcases Int.units_eq_one_or (Equiv.Perm.sign π) with hπ | hπ
    · exact (key (t, ⟨π, hπ⟩)).2 (hc _)
    · rw [← deckHolonomy_swap]
      exact (key (t, ⟨π * Equiv.swap 0 1, by simp [hπ]⟩)).2 (hc _)

end Published3.IdealShapes
