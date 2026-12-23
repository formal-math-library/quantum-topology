import Canon.Lemmas.SSet.CoconeSpaceNerve
import Mathlib.AlgebraicTopology.SimplicialSet.Op

/-!
# A simplicial set with a suspension that is not a zero object

In the nerve of a category the suspension of an object, the pushout of `0 ⟵ x ⟶ 0`, is always a
zero object. This file builds a small simplicial set in which a suspension is not a zero
object, to test notions that are stated for all simplicial sets.

* `SSet.ThinSuspension.sset`: the simplicial set whose `n`-simplices are the sequences of
  `n + 1` points among `0, 1, 2` that contain no forbidden triple (`SSet.ThinSuspension.Bad`). It
  contains the tetrahedron with points `1, 0, 2, 0` and the edge from `0` to `1`; it has no edge
  from `2` to `1` and no triangle with points `1, 0, 1`. It is not an ∞-category.
* `SSet.ThinSuspension.isHomInitial_and_forall_trivialFibrations_iff`: the vertex at the point
  `0` is the only vertex that is both initial and terminal.
* `SSet.ThinSuspension.eq_span`: a span whose two feet lie at the point `0` is one of the spans
  `0 ⟵ a ⟶ 0`, restrictions of the triangles with points `a, 0, 0`.
* `SSet.ThinSuspension.isColimitCocone_span_iff`,
  `SSet.ThinSuspension.exists_isColimitCocone_span_iff`: the colimit cocones under the span
  `0 ⟵ a ⟶ 0` are the cocone with apex at the point `0` and, for `a = 1`, the cocone with apex
  at the point `2`.
* `SSet.ThinSuspension.not_exists_cocone_op`: in the opposite simplicial set no diagram through
  the point `1` has a cocone with apex at the point `2`.
* `SSet.nonempty_edge_coconeApex`: a cocone has a leg at every vertex of its diagram.

A map into `sset` is determined by its values at the vertices, so the mapping spaces of `sset`
and of its spaces of cocones are empty or a point.
-/

namespace SSet

open CategoryTheory SimplicialCategory MonoidalCategory CartesianMonoidalCategory MonoidalClosed
  Limits Simplicial Opposite

namespace ThinSuspension

/-- The three points `0, 1, 2`, each of them below every other: a simplex of the nerve is any
finite sequence of points. -/
def Tri : Type := Fin 3

instance : Preorder Tri where
  le _ _ := True
  le_refl _ := trivial
  le_trans _ _ _ _ _ := trivial

/-- The forbidden triples of points: a `2` before a `1`, and the triples `1, 0, 1`, `2, 0, 2`,
`0, 1, 0` and `0, 1, 2`. -/
def Bad (a b c : Fin 3) : Prop :=
  (a = 2 ∧ b = 1) ∨ (a = 2 ∧ c = 1) ∨ (b = 2 ∧ c = 1) ∨ (a = 1 ∧ b = 0 ∧ c = 1) ∨
    (a = 2 ∧ b = 0 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 0) ∨ (a = 0 ∧ b = 1 ∧ c = 2)

instance (a b c : Fin 3) : Decidable (Bad a b c) := by
  unfold Bad
  infer_instance

/-- The simplex of the nerve of `Tri` with the given points. -/
def chain {n : ℕ} (f : Fin (n + 1) → Fin 3) : (nerve Tri) _⦋n⦌ :=
  Monotone.functor (f := (f : Fin (n + 1) → Tri)) fun _ _ _ => trivial

/-- The points of a simplex of the nerve of `Tri`. -/
def pts {n : ℕ} (s : (nerve Tri) _⦋n⦌) : Fin (n + 1) → Fin 3 := fun i => s.obj i

/-- The sequences of points among `0, 1, 2` without a forbidden triple, as a subcomplex of the
nerve of `Tri`: a simplex belongs to it when no three of its points, taken in order and possibly
repeated, form a forbidden triple. -/
def subcomplex : (nerve Tri).Subcomplex where
  obj n := {s | ∀ i j k : Fin (n.unop.len + 1), i ≤ j → j ≤ k →
    ¬ Bad (pts (n := n.unop.len) s i) (pts (n := n.unop.len) s j) (pts (n := n.unop.len) s k)}
  map φ _ hs _ _ _ hij hjk :=
    hs _ _ _ (φ.unop.toOrderHom.monotone hij) (φ.unop.toOrderHom.monotone hjk)

/-- The simplicial set of the sequences of points among `0, 1, 2` without a forbidden triple. -/
abbrev sset : SSet.{0} := subcomplex

/-- The simplex of `sset` with the given points. -/
def mk {n : ℕ} (f : Fin (n + 1) → Fin 3)
    (hf : ∀ i j k : Fin (n + 1), i ≤ j → j ≤ k → ¬ Bad (f i) (f j) (f k)) :
    sset _⦋n⦌ :=
  ⟨chain f, hf⟩

/-- A constant triple is not forbidden. -/
theorem not_bad_self : ∀ a : Fin 3, ¬ Bad a a a := by decide

/-- The vertex of `sset` at a point. -/
def vtx (a : Fin 3) : sset _⦋0⦌ :=
  mk (fun _ => a) fun _ _ _ _ _ => not_bad_self a

/-- The point of a vertex of `sset`. -/
def val (v : sset _⦋0⦌) : Fin 3 := pts v.1 0

/-- Maps into `sset` that agree on vertices are equal. -/
theorem hom_ext_of_vertices {A : SSet.{0}} (F G : A ⟶ sset)
    (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G := by
  rw [← cancel_mono subcomplex.ι]
  exact nerve_hom_ext_of_vertices fun a => congrArg (subcomplex.ι.app _) (h a)

/-- The points of the image of a simplex are the images of its vertices. -/
theorem pts_app {A : SSet.{0}} (F : A ⟶ sset) {n : ℕ} (σ : A _⦋n⦌)
    (j : Fin (n + 1)) :
    pts (F.app _ σ).1 j = val (F.app _ (A.map (SimplexCategory.const ⦋0⦌ ⦋n⦌ j).op σ)) :=
  nerve_app_obj (F ≫ subcomplex.ι) σ j

/-- A map to the space of cocones under a diagram in `sset` is determined by its apex
map. -/
theorem coconeSpace_hom_ext {K Z : SSet.{0}} (p : K ⟶ sset)
    {f f' : Z ⟶ coconeSpace p}
    (h : f ≫ pullback.snd _ _ = f' ≫ pullback.snd _ _) : f = f' := by
  refine pullback.hom_ext ?_ h
  apply uncurry_injective
  apply uncurry_injective
  apply hom_ext_of_vertices
  rintro ⟨t, k, z⟩
  obtain ⟨i, rfl⟩ := stdSimplex.obj₀Equiv.symm.surjective t
  have e := uncurry_uncurry_fst_app p f k z
  have e' := uncurry_uncurry_fst_app p f' k z
  fin_cases i
  · exact e.1.trans e'.1.symm
  · exact e.2.trans
      ((congrArg (fun F : Z ⟶ sset => F.app _ z) h).trans e'.2.symm)

/-- Maps to the space of cocones under a diagram in `sset` that agree on vertices are
equal. -/
theorem coconeSpace_hom_ext_of_vertices {K A : SSet.{0}} (p : K ⟶ sset)
    (F G : A ⟶ coconeSpace p) (h : ∀ a : A _⦋0⦌, F.app _ a = G.app _ a) : F = G :=
  coconeSpace_hom_ext p (hom_ext_of_vertices _ _ fun a =>
    congrArg ((pullback.snd _ _ : coconeSpace p ⟶ sset).app _) (h a))

/-- A cocone under a diagram in `sset` is determined by its apex. -/
theorem coconeApex_injective {K : SSet.{0}} (p : K ⟶ sset) :
    Function.Injective (coconeApex : (coconeSpace p) _⦋0⦌ → sset _⦋0⦌) := by
  intro c c' h
  apply yonedaEquiv.symm.injective
  apply coconeSpace_hom_ext
  rw [yonedaEquiv_symm_zero, yonedaEquiv_symm_zero, const_comp, const_comp]
  exact congrArg const h

/-- A map `b : Z ⟶ sset` is the apex map of a map to the space of cocones under
`p : K ⟶ sset` as soon as no simplex of `p` followed by a vertex of `b`, and no vertex of
`p` followed by a simplex of `b`, contains a forbidden triple. -/
theorem exists_hom_coconeSpace {K Z : SSet.{0}} (p : K ⟶ sset)
    (b : Z ⟶ sset)
    (h₁ : ∀ {n : ℕ} (σ : K _⦋n⦌) (i j : Fin (n + 1)) (w : Z _⦋0⦌), i ≤ j →
      ¬ Bad (pts (p.app _ σ).1 i) (pts (p.app _ σ).1 j) (val (b.app _ w)))
    (h₂ : ∀ {n : ℕ} (k : K _⦋0⦌) (τ : Z _⦋n⦌) (i j : Fin (n + 1)), i ≤ j →
      ¬ Bad (val (p.app _ k)) (pts (b.app _ τ).1 i) (pts (b.app _ τ).1 j)) :
    ∃ f : Z ⟶ coconeSpace p, f ≫ pullback.snd _ _ = b := by
  have hle : ∀ (k : K _⦋0⦌) (z : Z _⦋0⦌),
      nerveEquiv ((p ≫ subcomplex.ι).app _ k) ≤ nerveEquiv ((b ≫ subcomplex.ι).app _ z) :=
    fun _ _ => trivial
  have hmem :
      Subcomplex.range (nerveHomotopy (p ≫ subcomplex.ι) (b ≫ subcomplex.ι) hle) ≤ subcomplex := by
    rintro ⟨⟨n⟩⟩ _ ⟨⟨t, κ, ζ⟩, rfl⟩ i j l hij hjl
    have key : ∀ m : Fin (n + 1),
        pts ((nerveHomotopy (p ≫ subcomplex.ι) (b ≫ subcomplex.ι) hle).app _ (t, κ, ζ)) m =
          if stdSimplex.asOrderHom t m = 0 then pts (p.app _ κ).1 m else pts (b.app _ ζ).1 m :=
      fun _ => rfl
    have mono := (stdSimplex.asOrderHom t).monotone
    change ¬ Bad (pts ((nerveHomotopy (p ≫ subcomplex.ι) (b ≫ subcomplex.ι) hle).app _ (t, κ, ζ)) i)
      (pts ((nerveHomotopy (p ≫ subcomplex.ι) (b ≫ subcomplex.ι) hle).app _ (t, κ, ζ)) j)
      (pts ((nerveHomotopy (p ≫ subcomplex.ι) (b ≫ subcomplex.ι) hle).app _ (t, κ, ζ)) l)
    rw [key i, key j, key l]
    by_cases hl : stdSimplex.asOrderHom t l = 0
    · have hj : stdSimplex.asOrderHom t j = 0 := le_antisymm (hl ▸ mono hjl) (Fin.zero_le _)
      have hi : stdSimplex.asOrderHom t i = 0 := le_antisymm (hj ▸ mono hij) (Fin.zero_le _)
      rw [if_pos hi, if_pos hj, if_pos hl]
      exact (p.app _ κ).2 i j l hij hjl
    · by_cases hi : stdSimplex.asOrderHom t i = 0
      · by_cases hj : stdSimplex.asOrderHom t j = 0
        · rw [if_pos hi, if_pos hj, if_neg hl, pts_app b ζ l]
          exact h₁ κ i j _ hij
        · rw [if_pos hi, if_neg hj, if_neg hl, pts_app p κ i]
          exact h₂ _ ζ j l hjl
      · have hj : stdSimplex.asOrderHom t j ≠ 0 := fun hj =>
          hi (le_antisymm (hj ▸ mono hij) (Fin.zero_le _))
        rw [if_neg hi, if_neg hj, if_neg hl]
        exact (b.app _ ζ).2 i j l hij hjl
  refine ⟨pullback.lift (curry (curry (Subcomplex.lift _ hmem))) b
    ((coconeSpace_condition_iff p _ b).2 ⟨?_, ?_⟩), pullback.lift_snd _ _ _⟩
  · rw [← cancel_mono subcomplex.ι, Category.assoc, Subcomplex.lift_ι, nerveHomotopy_zero]
    simp only [Category.assoc]
  · rw [← cancel_mono subcomplex.ι, Category.assoc, Subcomplex.lift_ι, nerveHomotopy_one]
    simp only [Category.assoc]

/-- A vertex of `sset` is determined by its point. -/
theorem val_injective : Function.Injective val := fun _ _ h =>
  Subtype.ext (nerveEquiv.injective h)

/-- A vertex of `sset` is the vertex at its point. -/
theorem vtx_val (v : sset _⦋0⦌) : vtx (val v) = v := val_injective rfl

/-- The map `Δ[n] ⟶ subcomplex` of the simplex of `sset` with the given points. -/
def simplexMap {n : ℕ} (f : Fin (n + 1) → Fin 3)
    (hf : ∀ i j k : Fin (n + 1), i ≤ j → j ≤ k → ¬ Bad (f i) (f j) (f k)) :
    Δ[n] ⟶ sset :=
  yonedaEquiv.symm (mk f hf)

/-- The case of `exists_hom_coconeSpace` for a diagram that factors through a simplex of
`sset` and a simplex of `sset` as the apex map. -/
theorem exists_hom_coconeSpace_simplexMap {K : SSet.{0}} {n m : ℕ} (q : K ⟶ Δ[n])
    (f : Fin (n + 1) → Fin 3)
    (hf : ∀ i j k : Fin (n + 1), i ≤ j → j ≤ k → ¬ Bad (f i) (f j) (f k))
    (g : Fin (m + 1) → Fin 3)
    (hg : ∀ i j k : Fin (m + 1), i ≤ j → j ≤ k → ¬ Bad (g i) (g j) (g k))
    (h₁ : ∀ (u v : Fin (n + 1)) (w : Fin (m + 1)), u ≤ v → ¬ Bad (f u) (f v) (g w))
    (h₂ : ∀ (u : Fin (n + 1)) (v w : Fin (m + 1)), v ≤ w → ¬ Bad (f u) (g v) (g w)) :
    ∃ e : Δ[m] ⟶ coconeSpace (q ≫ simplexMap f hf),
      e ≫ pullback.snd _ _ = simplexMap g hg :=
  exists_hom_coconeSpace _ _
    (fun σ _ _ _ hij => h₁ _ _ _ ((stdSimplex.asOrderHom (q.app _ σ)).monotone hij))
    (fun _ τ _ _ hij => h₂ _ _ _ ((stdSimplex.asOrderHom τ).monotone hij))

/-- An edge of `sset` does not run from the point `2` to the point `1`, nor along any other
forbidden pair. -/
theorem not_bad_of_edge {v w : sset _⦋0⦌} (e : Edge v w) :
    ¬ Bad (val v) (val v) (val w) := by
  have h := e.edge.2 0 0 1 (by decide) (by decide)
  have h0 : pts e.edge.1 0 = val v := congrArg val e.src_eq
  have h1 : pts e.edge.1 1 = val w := congrArg val e.tgt_eq
  rwa [h0, h1] at h

/-- For a map `f : Z ⟶ coconeSpace p` to the cocones under `p : K ⟶ sset`, the two ends of an
edge of `K` followed by a vertex of the apex map do not form a forbidden triple. -/
theorem not_bad_of_hom_coconeSpace {K Z : SSet.{0}} (p : K ⟶ sset)
    (f : Z ⟶ coconeSpace p) (g : Δ[1] ⟶ K) (ζ : Z _⦋0⦌) :
    ¬ Bad (val (p.app _ (g.app _ (stdSimplex.obj₀Equiv.symm 0))))
      (val (p.app _ (g.app _ (stdSimplex.obj₀Equiv.symm 1))))
      (val ((f ≫ pullback.snd _ _).app _ ζ)) := by
  let G : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ sset :=
    Δ[1] ◁ lift g (const ζ) ≫ uncurry (uncurry (f ≫ pullback.fst _ _))
  let σ : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋2⦌ :=
    (stdSimplex.objMk ⟨![0, 0, 1], by decide⟩, stdSimplex.objMk ⟨![0, 1, 1], by decide⟩)
  have hσ := (G.app _ σ).2 0 1 2 (by decide) (by decide)
  rw [pts_app, pts_app, pts_app] at hσ
  have e (a b : Fin 2) : G.app _ (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) =
      (uncurry (uncurry (f ≫ pullback.fst _ _))).app _
        (stdSimplex.obj₀Equiv.symm a, (g.app _ (stdSimplex.obj₀Equiv.symm b), ζ)) := by
    change (uncurry (uncurry (f ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm a,
      (g.app _ (stdSimplex.obj₀Equiv.symm b),
        (const ζ : (Δ[1] : SSet.{0}) ⟶ Z).app _ (stdSimplex.obj₀Equiv.symm b))) = _
    rw [const_app_vertex]
  have v0 : (Δ[1] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := rfl
  have v1 : (Δ[1] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op σ =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 1) := rfl
  have v2 : (Δ[1] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op σ =
      (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := rfl
  rw [v0, v1, v2, e, e, e, (uncurry_uncurry_fst_app p f _ ζ).1,
    (uncurry_uncurry_fst_app p f _ ζ).1, (uncurry_uncurry_fst_app p f _ ζ).2] at hσ
  exact hσ

end ThinSuspension

/-- A cocone has a leg at every vertex of its diagram: an edge from the value of the diagram to
the apex. -/
theorem nonempty_edge_coconeApex.{u} {K X : SSet.{u}} (p : K ⟶ X) (c : (coconeSpace p) _⦋0⦌)
    (k : K _⦋0⦌) : Nonempty (Edge (p.app _ k) (coconeApex c)) := by
  obtain ⟨h0, h1⟩ := uncurry_uncurry_fst_app p (yonedaEquiv.symm c) k
    (stdSimplex.obj₀Equiv.symm 0)
  rw [← coconeApex_eq_app] at h1
  obtain ⟨w, hw⟩ : ∃ w : (K ⊗ Δ[0]) _⦋0⦌, w = (k, stdSimplex.obj₀Equiv.symm 0) := ⟨_, rfl⟩
  rw [← hw] at h0 h1
  obtain ⟨E, hE⟩ : ∃ E : (Δ[1] : SSet.{u}) ⟶ X, E = lift (𝟙 _) (const w) ≫
    uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _)) := ⟨_, rfl⟩
  have e (i : Fin 2) : E.app _ (stdSimplex.obj₀Equiv.symm i) =
      (uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _))).app _
        (stdSimplex.obj₀Equiv.symm i, w) := by
    rw [hE]
    change (uncurry (uncurry (yonedaEquiv.symm c ≫ pullback.fst _ _))).app _
      (stdSimplex.obj₀Equiv.symm i,
        (const w : (Δ[1] : SSet.{u}) ⟶ K ⊗ Δ[0]).app _ (stdSimplex.obj₀Equiv.symm i)) = _
    rw [const_app_vertex]
  refine ⟨Edge.mk (yonedaEquiv E) ?_ ?_⟩
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_one_eq_const, const_comp, yonedaEquiv_symm_zero, e 0, h0]
  · apply yonedaEquiv.symm.injective
    rw [← stdSimplex.δ_comp_yonedaEquiv_symm (n := 0), Equiv.symm_apply_apply,
      stdSimplex.δ_zero_eq_const, const_comp, yonedaEquiv_symm_zero, e 1, h1]

namespace ThinSuspension

/-- The mapping space of `sset` from `v` to `w` is contractible unless `v` lies at the point
`2` and `w` at the point `1`, and then it is empty. -/
theorem trivialFibrations_toUnit_homSpace_iff (v w : sset _⦋0⦌) :
    trivialFibrations (toUnit (homSpace sset v w)) ↔ ¬ (val v = 2 ∧ val w = 1) := by
  have aux : ∀ a b : Fin 3, (¬ (a = 2 ∧ b = 1) → ∀ i j k : Fin 2, i ≤ j → j ≤ k →
      ¬ Bad (![a, b] i) (![a, b] j) (![a, b] k)) ∧ (¬ Bad a a b → ¬ (a = 2 ∧ b = 1)) := by
    decide
  constructor
  · intro h
    obtain ⟨f⟩ := nonempty_hom_of_trivialFibrations_toUnit h
    obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ f
    exact (aux _ _).2 (not_bad_of_edge e)
  · intro h
    exact trivialFibrations_toUnit_of_isTerminal_obj
      (isTerminalHomSpaceOfVertexSeparated hom_ext_of_vertices
        (simplexMap ![val v, val w] ((aux _ _).1 h)) (val_injective rfl) (val_injective rfl))

/-- The vertex of `sset` at the point `0` is the only one that is both initial and terminal.
-/
theorem isHomInitial_and_forall_trivialFibrations_iff (v : sset _⦋0⦌) :
    (IsHomInitial sset v ∧
      ∀ w : sset _⦋0⦌, trivialFibrations (toUnit (homSpace sset w v))) ↔
      val v = 0 := by
  have aux : ∀ a : Fin 3, a ≠ 0 → (a = 2 ∧ (1 : Fin 3) = 1) ∨ ((2 : Fin 3) = 2 ∧ a = 1) := by
    decide
  constructor
  · rintro ⟨h₁, h₂⟩
    by_contra h
    rcases aux _ h with h' | h'
    · exact (trivialFibrations_toUnit_homSpace_iff v (vtx 1)).1 (h₁ _) h'
    · exact (trivialFibrations_toUnit_homSpace_iff (vtx 2) v).1 (h₂ _) h'
  · intro h
    exact ⟨fun w => (trivialFibrations_toUnit_homSpace_iff v w).2
        fun h' => absurd (h.symm.trans h'.1) (by decide),
      fun w => (trivialFibrations_toUnit_homSpace_iff w v).2
        fun h' => absurd (h.symm.trans h'.2) (by decide)⟩

/-- For an edge `E : Δ[1] ⟶ coconeSpace p` of the space of cocones under `p : K ⟶ sset`, a vertex
of `p` followed by the apexes of the two ends of `E` is not a forbidden triple. -/
theorem not_bad_of_edge_coconeSpace {K : SSet.{0}} (p : K ⟶ sset)
    (E : Δ[1] ⟶ coconeSpace p) (k : K _⦋0⦌) :
    ¬ Bad (val (p.app _ k)) (val (coconeApex (E.app _ (stdSimplex.obj₀Equiv.symm 0))))
      (val (coconeApex (E.app _ (stdSimplex.obj₀Equiv.symm 1)))) := by
  let G : (Δ[1] ⊗ Δ[1] : SSet.{0}) ⟶ sset :=
    Δ[1] ◁ lift (const k) (𝟙 _) ≫ uncurry (uncurry (E ≫ pullback.fst _ _))
  let σ : (Δ[1] ⊗ Δ[1] : SSet.{0}) _⦋2⦌ :=
    (stdSimplex.objMk ⟨![0, 1, 1], by decide⟩, stdSimplex.objMk ⟨![0, 0, 1], by decide⟩)
  have hσ := (G.app _ σ).2 0 1 2 (by decide) (by decide)
  rw [pts_app, pts_app, pts_app] at hσ
  have e (a b : Fin 2) : G.app _ (stdSimplex.obj₀Equiv.symm a, stdSimplex.obj₀Equiv.symm b) =
      (uncurry (uncurry (E ≫ pullback.fst _ _))).app _
        (stdSimplex.obj₀Equiv.symm a, (k, stdSimplex.obj₀Equiv.symm b)) := by
    change (uncurry (uncurry (E ≫ pullback.fst _ _))).app _ (stdSimplex.obj₀Equiv.symm a,
      ((const k : (Δ[1] : SSet.{0}) ⟶ K).app _ (stdSimplex.obj₀Equiv.symm b),
        stdSimplex.obj₀Equiv.symm b)) = _
    rw [const_app_vertex]
  have v0 : (Δ[1] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 0).op σ =
      (stdSimplex.obj₀Equiv.symm 0, stdSimplex.obj₀Equiv.symm 0) := rfl
  have v1 : (Δ[1] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 1).op σ =
      (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 0) := rfl
  have v2 : (Δ[1] ⊗ Δ[1] : SSet.{0}).map (SimplexCategory.const ⦋0⦌ ⦋2⦌ 2).op σ =
      (stdSimplex.obj₀Equiv.symm 1, stdSimplex.obj₀Equiv.symm 1) := rfl
  rw [v0, v1, v2, e, e, e, (uncurry_uncurry_fst_app p E k _).1,
    (uncurry_uncurry_fst_app p E k _).2, (uncurry_uncurry_fst_app p E k _).2] at hσ
  exact hσ

/-- The triangle with points `a, 0, 0` contains no forbidden triple. -/
theorem not_bad_span : ∀ (a : Fin 3) (i j k : Fin 3), i ≤ j → j ≤ k →
    ¬ Bad (![a, 0, 0] i) (![a, 0, 0] j) (![a, 0, 0] k) := by
  decide

/-- The span `0 ⟵ a ⟶ 0` of `sset`: the restriction to the horn of the triangle with points
`a, 0, 0`. -/
def span (a : Fin 3) : (Λ[2, 0] : SSet.{0}) ⟶ sset :=
  Λ[2, 0].ι ≫ simplexMap ![a, 0, 0] (not_bad_span a)

/-- The vertices of the horn `Λ[2, 0]` are the three vertices of the triangle. -/
theorem exists_eq_horn_const (t : (Λ[2, 0] : SSet.{0}) _⦋0⦌) :
    ∃ k : Fin 3, t = horn.const 0 0 k (op ⦋0⦌) := by
  refine ⟨stdSimplex.obj₀Equiv t.1, Subtype.ext ?_⟩
  apply stdSimplex.obj₀Equiv.injective
  rfl

/-- A span of `sset` whose two feet lie at the point `0` is one of the spans `0 ⟵ a ⟶ 0`. -/
theorem eq_span (p : (Λ[2, 0] : SSet.{0}) ⟶ sset)
    (h₁ : val (p.app _ (horn.const 0 0 1 (op ⦋0⦌))) = 0)
    (h₂ : val (p.app _ (horn.const 0 0 2 (op ⦋0⦌))) = 0) :
    p = span (val (p.app _ (horn.const 0 0 0 (op ⦋0⦌)))) := by
  apply hom_ext_of_vertices
  intro t
  obtain ⟨k, rfl⟩ := exists_eq_horn_const t
  apply val_injective
  fin_cases k
  · rfl
  · exact h₁
  · exact h₂

/-- The span `0 ⟵ a ⟶ 0` of `sset` has a cocone with apex at the point `b` exactly when
`a, 0, b` is not a forbidden triple. -/
theorem exists_coconeApex_span_iff (a b : Fin 3) :
    (∃ d : (coconeSpace (span a)) _⦋0⦌, val (coconeApex d) = b) ↔ ¬ Bad a 0 b := by
  constructor
  · rintro ⟨d, rfl⟩
    have key := not_bad_of_hom_coconeSpace (span a) (yonedaEquiv.symm d)
      (yonedaEquiv.symm (horn.edge 2 0 0 1 (by decide) (by decide)))
      (stdSimplex.obj₀Equiv.symm 0)
    rw [← coconeApex_eq_app] at key
    exact key
  · intro h
    have aux : ∀ a b : Fin 3, ¬ Bad a 0 b →
        (∀ i j k : Fin 1, i ≤ j → j ≤ k → ¬ Bad (![b] i) (![b] j) (![b] k)) ∧
        (∀ (u v : Fin 3) (w : Fin 1), u ≤ v → ¬ Bad (![a, 0, 0] u) (![a, 0, 0] v) (![b] w)) ∧
        (∀ (u : Fin 3) (v w : Fin 1), v ≤ w → ¬ Bad (![a, 0, 0] u) (![b] v) (![b] w)) := by
      decide
    obtain ⟨f, hf⟩ : ∃ f : Δ[0] ⟶ coconeSpace (span a),
        f ≫ pullback.snd _ _ = simplexMap ![b] (aux a b h).1 :=
      exists_hom_coconeSpace_simplexMap (m := 0) Λ[2, 0].ι ![a, 0, 0]
        (not_bad_span a) ![b] (aux a b h).1 (aux a b h).2.1 (aux a b h).2.2
    refine ⟨yonedaEquiv f, ?_⟩
    rw [coconeApex_eq_app, Equiv.symm_apply_apply, hf]
    rfl

/-- The space of cocones under the span `0 ⟵ a ⟶ 0` of `sset` has an edge from `c` to `d`
exactly when neither `a` nor `0`, followed by the apexes of `c` and `d`, is a forbidden
triple. -/
theorem exists_edge_coconeSpace_span_iff (a : Fin 3) (c d : (coconeSpace (span a)) _⦋0⦌) :
    (∃ E : Δ[1] ⟶ coconeSpace (span a), E.app _ (stdSimplex.obj₀Equiv.symm 0) = c ∧
      E.app _ (stdSimplex.obj₀Equiv.symm 1) = d) ↔
      ¬ Bad a (val (coconeApex c)) (val (coconeApex d)) ∧
        ¬ Bad 0 (val (coconeApex c)) (val (coconeApex d)) := by
  constructor
  · rintro ⟨E, rfl, rfl⟩
    exact ⟨not_bad_of_edge_coconeSpace (span a) E (horn.const 0 0 0 (op ⦋0⦌)),
      not_bad_of_edge_coconeSpace (span a) E (horn.const 0 0 1 (op ⦋0⦌))⟩
  · rintro ⟨h₁, h₂⟩
    have aux₀ : ∀ a b b' : Fin 3, ¬ Bad a b b' →
        ∀ i j k : Fin 2, i ≤ j → j ≤ k → ¬ Bad (![b, b'] i) (![b, b'] j) (![b, b'] k) := by
      decide
    have aux₁ : ∀ a b b' : Fin 3, ¬ Bad a 0 b → ¬ Bad a 0 b' →
        ∀ (u v : Fin 3) (w : Fin 2), u ≤ v →
          ¬ Bad (![a, 0, 0] u) (![a, 0, 0] v) (![b, b'] w) := by
      decide
    have aux₂ : ∀ a b b' : Fin 3, ¬ Bad a 0 b' → ¬ Bad a b b' → ¬ Bad 0 b b' →
        ∀ (u : Fin 3) (v w : Fin 2), v ≤ w →
          ¬ Bad (![a, 0, 0] u) (![b, b'] v) (![b, b'] w) := by
      decide
    have hc := (exists_coconeApex_span_iff a _).1 ⟨c, rfl⟩
    have hd := (exists_coconeApex_span_iff a _).1 ⟨d, rfl⟩
    obtain ⟨E, hE⟩ : ∃ E : Δ[1] ⟶ coconeSpace (span a), E ≫ pullback.snd _ _ =
        simplexMap ![val (coconeApex c), val (coconeApex d)] (aux₀ a _ _ h₁) :=
      exists_hom_coconeSpace_simplexMap (m := 1) Λ[2, 0].ι ![a, 0, 0]
        (not_bad_span a) ![val (coconeApex c), val (coconeApex d)] (aux₀ a _ _ h₁)
        (aux₁ a _ _ hc hd) (aux₂ a _ _ hd h₁ h₂)
    refine ⟨E, ?_, ?_⟩
    · apply coconeApex_injective
      apply val_injective
      exact congrArg (fun F : Δ[1] ⟶ sset => val (F.app _ (stdSimplex.obj₀Equiv.symm 0))) hE
    · apply coconeApex_injective
      apply val_injective
      exact congrArg (fun F : Δ[1] ⟶ sset => val (F.app _ (stdSimplex.obj₀Equiv.symm 1))) hE

/-- The colimit cocones under the span `0 ⟵ a ⟶ 0` of `sset` are the cocone with apex at the
point `0` and, for `a = 1`, the cocone with apex at the point `2`. -/
theorem isColimitCocone_span_iff (a : Fin 3) (c : (coconeSpace (span a)) _⦋0⦌) :
    IsColimitCocone c ↔ val (coconeApex c) = 0 ∨ (a = 1 ∧ val (coconeApex c) = 2) := by
  have aux : ∀ a b : Fin 3, ¬ Bad a 0 b →
      ((∀ b' : Fin 3, ¬ Bad a 0 b' → ¬ Bad a b b' ∧ ¬ Bad 0 b b') ↔ b = 0 ∨ (a = 1 ∧ b = 2)) := by
    decide
  rw [← aux a _ ((exists_coconeApex_span_iff a _).1 ⟨c, rfl⟩)]
  constructor
  · intro h b' hb'
    obtain ⟨d, rfl⟩ := (exists_coconeApex_span_iff a b').2 hb'
    obtain ⟨f⟩ := nonempty_hom_of_trivialFibrations_toUnit (h d)
    obtain ⟨e⟩ := nonempty_edge_of_homSpace _ _ _ f
    exact (exists_edge_coconeSpace_span_iff a c d).1 ⟨yonedaEquiv.symm e.edge,
      Edge.yonedaEquiv_symm_app_zero e, Edge.yonedaEquiv_symm_app_one e⟩
  · intro h d
    obtain ⟨E, h0, h1⟩ := (exists_edge_coconeSpace_span_iff a c d).2
      (h _ ((exists_coconeApex_span_iff a _).1 ⟨d, rfl⟩))
    exact trivialFibrations_toUnit_of_isTerminal_obj
      (isTerminalHomSpaceOfVertexSeparated (coconeSpace_hom_ext_of_vertices (span a)) E h0 h1)

/-- The span `0 ⟵ a ⟶ 0` of `sset` has a colimit cocone with apex at the point `b` exactly
when `b = 0`, or `a = 1` and `b = 2`. -/
theorem exists_isColimitCocone_span_iff (a b : Fin 3) :
    (∃ c : (coconeSpace (span a)) _⦋0⦌, IsColimitCocone c ∧ coconeApex c = vtx b) ↔
      b = 0 ∨ (a = 1 ∧ b = 2) := by
  have aux : ∀ a b : Fin 3, b = 0 ∨ (a = 1 ∧ b = 2) → ¬ Bad a 0 b := by decide
  constructor
  · rintro ⟨c, hc, ha⟩
    have h := (isColimitCocone_span_iff a c).1 hc
    rwa [ha] at h
  · intro h
    obtain ⟨c, rfl⟩ := (exists_coconeApex_span_iff a b).2 (aux a b h)
    exact ⟨c, (isColimitCocone_span_iff a c).2 h, val_injective rfl⟩

/-- No diagram in the opposite of `sset` that takes the value `1` has a cocone with apex at
the point `2`: its leg would be an edge of `sset` from the point `2` to the point `1`. -/
theorem not_exists_cocone_op {K : SSet.{0}} (p : K ⟶ sset.op)
    (c : (coconeSpace p) _⦋0⦌) (k : K _⦋0⦌) (hk : val (opObjEquiv (p.app _ k)) = 1) :
    val (opObjEquiv (coconeApex c)) ≠ 2 := by
  intro hc
  obtain ⟨e⟩ := nonempty_edge_coconeApex p c k
  have e' : Edge (opObjEquiv (coconeApex c)) (opObjEquiv (p.app _ k)) :=
    Edge.mk (opObjEquiv e.edge)
      (by rw [δ_opObjEquiv]; exact congrArg opObjEquiv e.tgt_eq)
      (by rw [δ_opObjEquiv]; exact congrArg opObjEquiv e.src_eq)
  have h := not_bad_of_edge e'
  rw [hc, hk] at h
  exact h (by decide)

end ThinSuspension

end SSet
