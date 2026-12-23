/-
Positive orderings along a map that preserves orientation at interior points.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.PositivePermutation
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.PositiveOrdering
import Canon.TuraevViro.Extended.TriangulatedBordism

/-!
# Positive orderings along a map of part of a triangulated space

Let a triangulated space over a manifold be embedded as a subcomplex in another one, by a map
which lifts to the manifolds and preserves orientation at the interior points.  A positive
ordering goes to a positive one, as a parametrised open simplex lies in the interior; when the
projection is injective on the interior no ordering is positive for both orientations, so the
positive orderings of the part are exactly those that go to positive ones.

## Main results

* `isPositiveOrderingOver_of_lift`: positive orderings go to positive ones.
* `not_isPositiveOrderingOver_neg`: no ordering is positive for both orientations.
* `isPositiveOrderingOver_lift_iff`: the positive orderings of the part.
-/

open Set Function Module
open scoped Manifold Topology

noncomputable section

namespace ShortProofs.TuraevViroExtended

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M] {X : Type*} [TopologicalSpace X] {d : ℕ} [NeZero d]

/-- A point of a parametrised open simplex is an interior point. -/
theorem isInteriorPoint_of_preserves {o : Manifold.Orientation I M}
    {F : TriangulationB.openSimplex d → M}
    (hF : ((Manifold.Orientation.euclidean d).restrictOpens
      (TriangulationB.openSimplex d)).Preserves o F) (t : TriangulationB.openSimplex d) : I.IsInteriorPoint (F t) := by
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [NeZero.pos d])
  obtain ⟨A, hA, -⟩ := hF t
  exact MDifferentiableAt.isInteriorPoint_of_surjective_mfderiv
    (mdifferentiableAt_of_preservesAt (hF t))
    (fun w => ⟨A.symm w, (hA _).symm.trans (A.apply_symm_apply w)⟩)
    BoundarylessManifold.isInteriorPoint

/-- No ordering is positive for both orientations when the projection is injective on the
interior. -/
theorem not_isPositiveOrderingOver_neg {o : Manifold.Orientation I M} {π : M → X}
    (hπ : InjOn π (I.interior M)) {T : TriangulationB X}
    {s : Fin (d + 1) → Fin T.numVertices} (h : T.IsPositiveOrderingOver o π s) :
    ¬T.IsPositiveOrderingOver (-o) π s := by
  rintro ⟨-, _, G, hG, hGp⟩
  obtain ⟨-, _, F, hF, hFp⟩ := h
  have hFG : F = G := funext fun t =>
    hπ (isInteriorPoint_of_preserves hFp t) (isInteriorPoint_of_preserves hGp t)
      ((hF t).trans (hG t).symm)
  have hd : (0 : ℝ) < d + 1 := by positivity
  let t : TriangulationB.openSimplex d := ⟨WithLp.toLp 2 fun _ => 1 / (d + 1 : ℝ),
    ⟨fun i => div_pos one_pos hd, by
      show ∑ _i : Fin d, 1 / (d + 1 : ℝ) < 1
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one_div,
        div_lt_one hd]
      linarith⟩⟩
  exact (hFp t).not_neg (hFG ▸ hGp t)

variable {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
  [ChartedSpace H₁ M₁] [IsManifold I₁ 1 M₁] {X₁ : Type*} [TopologicalSpace X₁]
  {o : Manifold.Orientation I M} {o₁ : Manifold.Orientation I₁ M₁} {π : M → X} {π₁ : M₁ → X₁}
  {T : TriangulationB X} {T₁ : TriangulationB X₁}
  {f : Fin T₁.numVertices → Fin T.numVertices} (hf : Injective f)
  (hfaces : ∀ s ∈ T₁.faces, s.image f ∈ T.faces) {Φ : X₁ → X}
  (hpoint : ∀ (x : stdSimplex ℝ (Fin T₁.numVertices))
    (hx : (x : Fin T₁.numVertices → ℝ) ∈ T₁.complex.stdRealization)
    (hy : (stdSimplex.map f x : Fin T.numVertices → ℝ) ∈ T.complex.stdRealization),
    T.toHomeomorph ⟨_, hy⟩ = Φ (T₁.toHomeomorph ⟨_, hx⟩))
  {φ : M₁ → M} (hπφ : ∀ p, π (φ p) = Φ (π₁ p))
  (hφ : ∀ p, I₁.IsInteriorPoint p → MDifferentiableAt I₁ I φ p ∧ o₁.PreservesAt o φ p)
include hf hfaces hpoint hπφ hφ

/-- A positive ordering of the part goes to a positive ordering. -/
theorem isPositiveOrderingOver_of_lift {s : Fin (d + 1) → Fin T₁.numVertices}
    (h : T₁.IsPositiveOrderingOver o₁ π₁ s) : T.IsPositiveOrderingOver o π (f ∘ s) := by
  obtain ⟨hi, hs, F, hF, hFp⟩ := h
  have : Nontrivial (EuclideanSpace ℝ (Fin d)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by simp [NeZero.pos d])
  have hs' : Finset.univ.image (f ∘ s) ∈ T.faces := by
    rw [← Finset.image_image]
    exact hfaces _ hs
  refine ⟨hf.comp hi, hs', φ ∘ F, fun t => ?_, fun t => ?_⟩
  · have hy : (stdSimplex.map f (stdSimplex.map s (TriangulationB.barycentric t)) :
        Fin T.numVertices → ℝ) ∈ T.complex.stdRealization := by
      rw [stdSimplex.map_comp_apply]
      exact T.complex.map_mem_realization _ hs'
        (fun j => Finset.mem_image_of_mem _ (Finset.mem_univ j)) _
    refine ((hπφ (F t)).trans ((congrArg Φ (hF t)).trans (hpoint _ _ hy).symm)).trans ?_
    exact congrArg T.toHomeomorph (Subtype.ext (congrArg
      (fun z : stdSimplex ℝ (Fin T.numVertices) => (z : Fin T.numVertices → ℝ))
      (stdSimplex.map_comp_apply _ _ _)))
  · obtain ⟨hφd, hφo⟩ := hφ (F t) (isInteriorPoint_of_preserves hFp t)
    exact hφo.comp (hFp t) hφd (mdifferentiableAt_of_preservesAt (hFp t))

/-- An ordering of a simplex of a smoothly orientable part is positive exactly when its image
is. -/
theorem isPositiveOrderingOver_lift_iff (hinj : InjOn π (I.interior M))
    (h₁ : T₁.IsSmoothlyOrientable o₁ π₁ d) {s : Fin (d + 1) → Fin T₁.numVertices}
    (hs : Injective s) (hmem : Finset.univ.image s ∈ T₁.faces) :
    T.IsPositiveOrderingOver o π (f ∘ s) ↔ T₁.IsPositiveOrderingOver o₁ π₁ s := by
  refine ⟨fun hpos => ?_, isPositiveOrderingOver_of_lift hf hfaces hpoint hπφ hφ⟩
  obtain ⟨v, hv, hvp⟩ := (h₁ _ hmem).2
    ((Finset.card_image_of_injective _ hs).trans (Fintype.card_fin _))
  have hτ : ∀ i, ∃ j, v j = s i := fun i => by
    obtain ⟨j, -, hj⟩ :=
      Finset.mem_image.1 (hv.ge (Finset.mem_image_of_mem s (Finset.mem_univ i)))
    exact ⟨j, hj⟩
  choose τ hτ using hτ
  let σ : Equiv.Perm (Fin (d + 1)) := Equiv.ofBijective τ (Finite.injective_iff_bijective.1
    fun i i' hii => hs (by rw [← hτ i, ← hτ i', hii]))
  have hvs : v ∘ σ = s := funext hτ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign
  · exact hvs ▸ (hvp.comp_perm σ).1 hsign
  · refine absurd (isPositiveOrderingOver_of_lift (o := -o) hf hfaces hpoint hπφ
      (fun p hp => ⟨(hφ p hp).1, (hφ p hp).2.neg_neg⟩) (hvs ▸ (hvp.comp_perm σ).2 hsign))
      (not_isPositiveOrderingOver_neg hinj hpos)

omit hf hfaces hpoint hπφ hφ in
omit [NeZero d] in
/-- A map that preserves two orientations preserves them both reversed. -/
theorem preservesAt_orientBy_both {φ : M₁ → M} {p : M₁} (b : Bool) (h : o₁.PreservesAt o φ p) :
    (TuraevViro.orientBy b o₁).PreservesAt (TuraevViro.orientBy b o) φ p := by
  cases b
  · exact h
  · exact h.neg_neg

end ShortProofs.TuraevViroExtended
