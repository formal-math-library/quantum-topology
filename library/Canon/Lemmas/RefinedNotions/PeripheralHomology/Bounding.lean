/-
Fluxes whose chain bounds on the truncation surface are boundaries.
-/
import Canon.Lemmas.RefinedNotions.PeripheralHomology.Places
import Canon.Lemmas.SpineCalculus.Peripheral.CycleLaws

/-!
# Bounding fluxes

The difference of the places on small paths extends to a cocycle of the truncation surface.  Its
value on the chain of a cycle of fluxes is the combination of the rays to midpoints with the fluxes
as multiplicities.  If the chain bounds, this is zero modulo the gluing of half sides, and so the
fluxes are a boundary.

## Main definitions

* `RefinedNotions.PeripheralHomology.fluxChain`: the chain of fluxes on the truncation surface.

## Main results

* `RefinedNotions.PeripheralHomology.mem_peripheralBoundaries_of_eq_boundary`.
-/

noncomputable section

open TuraevViro TuraevViro.GluedTetrahedra SpineCalculus AlgebraicTopology
open CategoryTheory Opposite Finset Equiv Topology

universe u

namespace RefinedNotions.PeripheralHomology

/-- The coordinates of a segment. -/
theorem affineIn_apply {a : Fin 4} (x y : trianglePoints a) (s : stdSimplex ℝ (Fin 2)) (d : Fin 4) :
    (affineIn ![x, y] s).1 d = s 0 * x.1 d + s 1 * y.1 d := by
  show SingularSimplex.affine (fun i => (![x, y] i).1) s d = _
  simp [SingularSimplex.affine_apply, Fin.sum_univ_two]

/-- The points near a dot are convex. -/
theorem IsNearDot.affineIn {k : Fin 3} {a b : Fin 4} {x y : trianglePoints a}
    (hx : IsNearDot k a b x) (hy : IsNearDot k a b y) (s : stdSimplex ℝ (Fin 2)) :
    IsNearDot k a b (affineIn ![x, y] s) := by
  have h0 := stdSimplex.zero_le s 0
  have h1 := stdSimplex.zero_le s 1
  have h : s 0 + s 1 = 1 := stdSimplex.add_eq_one s
  have key : ∀ u v u' v' : ℝ, u < u' → v < v' → s 0 * u + s 1 * v < s 0 * u' + s 1 * v' := by
    intro u v u' v' hu hv
    rcases h0.eq_or_lt with e | e
    · rw [← e, zero_add] at h
      rw [← e, h]
      linarith
    · nlinarith [mul_lt_mul_of_pos_left hu e, mul_le_mul_of_nonneg_left hv.le h1]
  fin_cases k
  · refine ⟨hx.1, fun d => ?_⟩
    have := key 0 0 _ _ (hx.2 d) (hy.2 d)
    rw [affineIn_apply]
    simpa using this
  · exact ⟨hx.1, fun d hd => by
      rw [affineIn_apply, affineIn_apply]; exact key _ _ _ _ (hx.2 d hd) (hy.2 d hd)⟩
  · exact ⟨hx.1, fun d hd hd' => by
      rw [affineIn_apply, affineIn_apply]; exact key _ _ _ _ (hx.2 d hd hd') (hy.2 d hd hd')⟩

/-- The point half way from the centre of the triangle at `a` to the midpoint of its side opposite
to `b`. -/
def halfDot (a b : Fin 4) : trianglePoints a :=
  ⟨fun d => if d = a then 2 / 3 else if b = a then 1 / 9 else if d = b then 1 / 18 else 5 / 36,
    ⟨⟨fun d => by dsimp only; split_ifs <;> norm_num, by
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_four] <;> norm_num⟩, by simp⟩⟩

theorem isNearDot_centreDot (a : Fin 4) : IsNearDot 0 a a (centreDot a) :=
  ⟨rfl, fun d => by simp only [centreDot]; split_ifs <;> norm_num⟩

theorem isNearDot_midDot {a b : Fin 4} (h : a ≠ b) : IsNearDot 1 a b (midDot a b) :=
  ⟨h.symm, fun d hd => by
    simp only [midDot, if_neg h.symm, if_neg hd, if_true]
    split_ifs <;> norm_num⟩

theorem isNearDot_halfDot {a b : Fin 4} (h : a ≠ b) :
    IsNearDot 0 a a (halfDot a b) ∧ IsNearDot 1 a b (halfDot a b) :=
  ⟨⟨rfl, fun d => by simp only [halfDot]; split_ifs <;> norm_num⟩, h.symm, fun d hd => by
    simp only [halfDot, if_neg h.symm, if_neg hd, if_true]
    split_ifs <;> norm_num⟩

variable {M : Type u} [TopologicalSpace M] {T : GluedTetrahedra M}

/-- The sum over the midpoints of the sides with the fluxes of a cycle vanishes. -/
theorem sum_smul_midDot_eq_zero {V : Type*} [AddCommGroup V] {φ : T.Tet → Fin 4 → Fin 4 → ℤ}
    (hφ : φ ∈ T.peripheralCycles) (μ : M → V) :
    ∑ t, ∑ a, ∑ b, φ t a b • μ (surfaceMap T ⟨(t, a), midDot a b⟩) = 0 := by
  have hdiag := peripheralCycle_self hφ
  rw [sum_congr rfl fun t _ => sum_comm, ← Fintype.sum_prod_type' (f := fun t b => ∑ a, φ t a b •
    μ (surfaceMap T ⟨(t, a), midDot a b⟩)), ← T.side.sum_comp, Fintype.sum_prod_type]
  refine sum_eq_zero fun f _ => ?_
  rw [Fintype.sum_bool, ← Equiv.sum_comp (T.perm f), ← sum_add_distrib]
  refine sum_eq_zero fun a _ => ?_
  by_cases ha : a = (T.side (f, false)).2
  · rw [ha, T.perm_apex, hdiag, hdiag, zero_smul, zero_smul, add_zero]
  · have hy : (midDot (T.perm f a) (T.side (f, true)).2).1 =
        (midDot a (T.side (f, false)).2).1 ∘ (T.perm f).symm := by
      rw [← T.perm_apex f, midDot_map]
    rw [peripheralCycle_glue hφ f ha, ← surfaceMap_glue f a (midDot a (T.side (f, false)).2) _
      (midDot_apply_apex (Ne.symm ha)) hy, neg_smul, neg_add_cancel]

/-- The map of the triangles onto the truncation surface. -/
def onSurface (hI : ∀ t a, T.ideal t a) : C(SurfacePoint T, T.truncationSurface) :=
  ⟨fun p => ⟨surfaceMap T p, surfaceMap_mem p (hI _ _)⟩, (surfaceMap T).continuous.subtype_mk _⟩

/-- An affine singular simplex of a truncation triangle, on the truncation surface. -/
def surfaceSimplex (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4) {n : ℕ}
    (p : Fin (n + 1) → trianglePoints a) :
    (TopCat.toSSet.obj (TopCat.of T.truncationSurface)).obj (op (SimplexCategory.mk n)) :=
  SingularSimplex.ofMap ((onSurface hI).comp
    ((⟨fun x => ⟨(t, a), x⟩, continuous_sigmaMk (σ := fun z : T.Tet × Fin 4 => trianglePoints z.2)
      (i := (t, a))⟩ : C(trianglePoints a, SurfacePoint T)).comp (affineIn p)))

theorem toMap_surfaceSimplex (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4) {n : ℕ}
    (p : Fin (n + 1) → trianglePoints a) (s : stdSimplex ℝ (Fin (n + 1))) :
    (SingularSimplex.toMap (surfaceSimplex hI t a p) s).1 =
      surfaceMap T ⟨(t, a), affineIn p s⟩ := by
  rw [surfaceSimplex, SingularSimplex.toMap_ofMap]
  rfl

/-- The ends of a segment. -/
theorem toMap_surfaceSimplex_vertex (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4)
    (x y : trianglePoints a) :
    (SingularSimplex.toMap (surfaceSimplex hI t a ![x, y]) (stdSimplex.vertex 0)).1 =
        surfaceMap T ⟨(t, a), x⟩ ∧
      (SingularSimplex.toMap (surfaceSimplex hI t a ![x, y]) (stdSimplex.vertex 1)).1 =
        surfaceMap T ⟨(t, a), y⟩ := by
  constructor <;>
  · rw [toMap_surfaceSimplex]
    refine congrArg (fun z => surfaceMap T ⟨(t, a), z⟩) (Subtype.ext (funext fun d => ?_))
    rw [affineIn_apply]
    simp [stdSimplex.vertex]

theorem δ_surfaceSimplex (hI : ∀ t a, T.ideal t a) (t : T.Tet) (a : Fin 4) {n : ℕ}
    (p : Fin (n + 2) → trianglePoints a) (i : Fin (n + 2)) :
    (TopCat.toSSet.obj (TopCat.of T.truncationSurface)).δ i (surfaceSimplex hI t a p) =
      surfaceSimplex hI t a (p ∘ i.succAbove) := by
  rw [surfaceSimplex, SingularSimplex.δ_ofMap, surfaceSimplex]
  refine congrArg SingularSimplex.ofMap (ContinuousMap.ext fun z => ?_)
  exact congrArg (fun x => onSurface hI ⟨(t, a), x⟩)
    (Subtype.ext (SingularSimplex.affine_map (fun k => (p k).1) i.succAbove z))

/-- The chain of fluxes on the truncation surface: for each side, the flux times the segment from
the centre of its triangle to its midpoint. -/
def fluxChain (hI : ∀ t a, T.ideal t a) (φ : T.Tet → Fin 4 → Fin 4 → ℤ) :
    singularChain T.truncationSurface 1 :=
  ∑ t, ∑ a, ∑ b, φ t a b •
    Finsupp.single (surfaceSimplex hI t a ![centreDot a, midDot a b]) 1

/-- **Fluxes whose chain bounds are boundaries.** -/
theorem mem_peripheralBoundaries_of_eq_boundary [T2Space M] (hT : T.IsOrientedIdeal)
    {φ : T.Tet → Fin 4 → Fin 4 → ℤ} (hφ : φ ∈ T.peripheralCycles)
    {z : singularChain T.truncationSurface 2}
    (h : singularChainBoundary T.truncationSurface 2 z = fluxChain hT.1 φ) :
    φ ∈ T.peripheralBoundaries := by
  obtain ⟨ψ, hψ, hsmall, -⟩ := exists_cocycle_eq_on_small (R := ℤ)
    (iUnion_interior_nearCover hT.1) (isVanishingOnSmall_placeCochain (T := T))
  have hzero : Finsupp.linearCombination ℤ ψ (fluxChain hT.1 φ) = 0 := by
    rw [← h, ← linearCombination_singularCoboundary_eq (R := ℤ), hψ,
      Finsupp.linearCombination_zero, LinearMap.zero_apply]
  have hplace : ∀ p : SurfacePoint T, place 0 p = 0 := fun p => by
    rw [place]
    split_ifs <;> rfl
  have hplaceAt : ∀ y, placeAt T 0 y = 0 := fun y => by
    rw [placeAt]
    split_ifs
    exacts [hplace _, rfl]
  have hseg : ∀ t a {k b} {x y : trianglePoints a}, IsNearDot k a b x → IsNearDot k a b y →
      ψ (surfaceSimplex hT.1 t a ![x, y]) = placeAt T k (surfaceMap T ⟨(t, a), x⟩) -
        placeAt T k (surfaceMap T ⟨(t, a), y⟩) := fun t a k b x y hx hy => by
    have hs : ∀ s, (SingularSimplex.toMap (surfaceSimplex hT.1 t a ![x, y]) s).1 ∈
        surfaceMap T '' nearSet T k := fun s =>
      ⟨⟨(t, a), affineIn ![x, y] s⟩, mem_nearSet_iff.2 ⟨b, hx.affineIn hy s⟩,
        (toMap_surfaceSimplex hT.1 t a _ s).symm⟩
    rw [hsmall _ ⟨_, ⟨k, rfl⟩, hs⟩, placeCochain_apply hs,
      (toMap_surfaceSimplex_vertex hT.1 t a x y).1, (toMap_surfaceSimplex_vertex hT.1 t a x y).2]
  have hvalue : ∀ t a b, a ≠ b → ψ (surfaceSimplex hT.1 t a ![centreDot a, midDot a b]) =
      rayClass T (.inl (t, a, b)) - placeAt T 1 (surfaceMap T ⟨(t, a), midDot a b⟩) := by
    intro t a b hab
    have hn := isNearDot_halfDot hab
    have hd := (Fin.sum_univ_three _).symm.trans
      (congrFun hψ (surfaceSimplex hT.1 t a ![centreDot a, halfDot a b, midDot a b]))
    simp only [δ_surfaceSimplex] at hd
    rw [show ![centreDot a, halfDot a b, midDot a b] ∘ (0 : Fin 3).succAbove =
        ![halfDot a b, midDot a b] by funext i; fin_cases i <;> rfl,
      show ![centreDot a, halfDot a b, midDot a b] ∘ (1 : Fin 3).succAbove =
        ![centreDot a, midDot a b] by funext i; fin_cases i <;> rfl,
      show ![centreDot a, halfDot a b, midDot a b] ∘ (2 : Fin 3).succAbove =
        ![centreDot a, halfDot a b] by funext i; fin_cases i <;> rfl,
      hseg t a (isNearDot_centreDot a) hn.1, hseg t a hn.2 (isNearDot_midDot hab), hplaceAt,
      hplaceAt] at hd
    have hhalf : placeAt T 1 (surfaceMap T ⟨(t, a), halfDot a b⟩) =
        rayClass T (.inl (t, a, b)) := by
      have hr : ∃ p, surfaceMap T p = surfaceMap T ⟨(t, a), halfDot a b⟩ := ⟨_, rfl⟩
      have := place_sub_place_eq (j := 1) (k := 0) hr.choose_spec.symm
        (mem_nearSet_iff.2 ⟨b, hn.2⟩) (mem_nearSet_iff.2 ⟨a, hn.1⟩)
      rw [hplace, hplace, sub_zero, sub_zero, place_eq (p := ⟨(t, a), halfDot a b⟩) hn.2] at this
      rw [placeAt, dif_pos hr, ← this]
      rfl
    rw [hhalf] at hd
    simp only [Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, pow_one, even_two.neg_one_pow,
      one_smul, neg_smul, sub_zero, add_zero, Pi.zero_apply] at hd
    rw [← sub_eq_add_neg, sub_eq_zero] at hd
    exact hd.symm
  refine mem_peripheralBoundaries hT (peripheralCycle_self hφ) ?_
  rw [← Submodule.Quotient.mk_eq_zero, ← Submodule.mkQ_apply]
  simp only [map_sum, map_smul]
  rw [fluxChain] at hzero
  simp only [map_sum, map_smul, Finsupp.linearCombination_single, one_smul] at hzero
  refine (sub_zero _).symm.trans (Eq.trans ?_ hzero)
  rw [← sum_smul_midDot_eq_zero hφ (placeAt T 1)]
  simp only [← sum_sub_distrib, ← smul_sub]
  refine sum_congr rfl fun t _ => sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  by_cases hab : a = b
  · subst hab
    rw [peripheralCycle_self hφ, zero_smul, zero_smul]
  · rw [hvalue t a b hab]
    rfl

end RefinedNotions.PeripheralHomology

end
