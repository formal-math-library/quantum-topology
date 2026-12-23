/-
Balls of 3-manifolds that meet a ribbon graph in a straight arc.
-/
import Canon.Lemmas.Manifold.Orientation.EuclideanBasis
import Canon.Lemmas.Manifold.Orientation.Inversion
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.RibbonGraph.InManifoldFigure
import Canon.Published5.SphereSum
import Mathlib.Analysis.Normed.Module.Ball.Pointwise

/-!
# Balls, arcs and gluings

Lemmas on the balls, arcs and gluings of `Published5.IsSphereSum` and `Published5.IsSelfSum`: what
becomes of them when the balls are reflected or the manifold is embedded in a larger one, and where
the ribbons of an arc cross the sphere.

* `Published5.IsSphereSum.points`: the points of a figure.
* `Published5.IsSphereSum.isArc_none_iff`: a ball without an arc does not meet the figure.
* `Published5.IsSphereSum.IsArc.comp_isometry`, `Published5.IsSphereSum.IsArc.embedding`: arcs are
  preserved by linear isometries of the ball and by embeddings of the manifold.
-/

universe v u

open CategoryTheory MonoidalCategory Set Metric Module
open scoped Manifold ContDiff

namespace Published5.IsSphereSum

open RibbonGraphB AlgebraicTopology

/-! ### Balls after an isometry -/

section Isometry

/-- The inversion in the unit sphere commutes with linear isometries. -/
theorem inversion_map (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanGeometry.inversion 0 1 (L x) = L (EuclideanGeometry.inversion 0 1 x) := by
  simp [EuclideanGeometry.inversion]

/-- The image of a ball after a linear isometry. -/
theorem comp_image_ball {X : Type*} (i : EuclideanSpace ℝ (Fin 3) → X)
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (r : ℝ) :
    (i ∘ L) '' ball 0 r = i '' ball 0 r := by
  rw [image_comp, LinearIsometryEquiv.image_ball, map_zero]

/-- Some reflection of space reverses the orientation. -/
theorem exists_reverses : ∃ L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3),
    (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) L :=
  ⟨_, Manifold.Orientation.euclidean_reverses_reflection (EuclideanSpace.single 0 1) (by simp)⟩

variable {C : Type*} [Category C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- After a linear isometry that reverses the orientation, a ball that preserves the orientation
reverses it. -/
theorem isBall_neg_comp [IsManifold I ∞ M] {o : Manifold.Orientation I M}
    {i : EuclideanSpace ℝ (Fin 3) → M} (h : IsBall o i)
    {L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) L) :
    IsBall (-o) (i ∘ L) := by
  have hs : IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ L :=
    L.toContinuousLinearEquiv.toDiffeomorph.isLocalDiffeomorph
  refine ⟨fun x => (hs x).comp _ _ (h.1 _), h.2.1.comp L.injective, fun x => ?_⟩
  exact (h.2.2 (L x)).neg.comp (hL x) ((h.1 _).mdifferentiableAt (by simp))
    ((hs x).mdifferentiableAt (by simp))

end Isometry

/-! ### Ribbons and figures that are moved -/

section Move

variable {C : Type*}
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- Ribbons moved by one map and then by another. -/
theorem move_move {i : M₁ → M₂} {j : M₂ → M}
    {S : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C)}
    (hi : ∀ z ∈ S, MDifferentiableAt I₁ I₂ i z.1)
    (hj : ∀ z ∈ S, MDifferentiableAt I₂ I j (i z.1)) :
    move I I₂ j (move I₂ I₁ i S) = move I I₁ (j ∘ i) S := by
  rw [move, move, move, image_image]
  refine image_congr fun z hz => ?_
  rw [mfderiv_comp z.1 (hj z hz) (hi z hz)]
  rfl

/-- A linear isometry moves the line in the direction `p` to the line in the direction `L p`. -/
theorem move_line (X : Option C) (p v : EuclideanSpace ℝ (Fin 3))
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) :
    move (𝓡 3) (𝓡 3) L (line X p v) = line X (L p) (L v) := by
  have hL : ∀ x y : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡 3) (𝓡 3) L x y = L y := fun x y => by
    have h : HasFDerivAt L (L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 3) →L[ℝ]
      EuclideanSpace ℝ (Fin 3)) x := L.toContinuousLinearEquiv.hasFDerivAt
    rw [mfderiv_eq_fderiv, h.fderiv]
    rfl
  have key : ∀ (t a b c : ℝ) (Y : C),
      (⟨L (t • p), mfderiv (𝓡 3) (𝓡 3) L (t • p) (a • p),
        mfderiv (𝓡 3) (𝓡 3) L (t • p) (b • v + c • p), Y⟩ :
        Σ x : EuclideanSpace ℝ (Fin 3), TangentSpace (𝓡 3) x × TangentSpace (𝓡 3) x × C) =
      ⟨t • L p, a • L p, b • L v + c • L p, Y⟩ := fun t a b c Y => by
    have h : L (b • v + c • p) = b • L v + c • L p := by rw [map_add, map_smul, map_smul]
    exact sigma_tangent_ext (map_smul L t p) (Prod.ext ((hL _ _).trans (map_smul L a p))
      (Prod.ext ((hL _ _).trans h) rfl))
  ext z
  constructor
  · rintro ⟨_, ⟨Y, hY, t, a, ha, b, hb, c, rfl⟩, rfl⟩
    exact ⟨Y, hY, t, a, ha, b, hb, c, key t a b c Y⟩
  · rintro ⟨Y, hY, t, a, ha, b, hb, c, rfl⟩
    exact ⟨_, ⟨Y, hY, t, a, ha, b, hb, c, rfl⟩, key t a b c Y⟩

/-- The direction of a line matters up to positive multiples. -/
theorem line_smul (X : Option C) {s : ℝ} (hs : 0 < s) (p v : EuclideanSpace ℝ (Fin 3)) :
    line X (s • p) v = line X p v := by
  have key : ∀ {s : ℝ}, 0 < s → ∀ p, line X (s • p) v ⊆ line X p v := by
    rintro s hs p _ ⟨Y, hY, t, a, ha, b, hb, c, rfl⟩
    exact ⟨Y, hY, t * s, a * s, mul_pos ha hs, b, hb, c * s, sigma_tangent_ext (smul_smul t s p)
      (Prod.ext (smul_smul a s p) (Prod.ext (congrArg (b • v + ·) (smul_smul c s p)) rfl))⟩
  refine Subset.antisymm (key hs p) ?_
  have h := key (inv_pos.2 hs) (s • p)
  rwa [inv_smul_smul₀ hs.ne'] at h

variable [Category C]

/-- An arc is still an arc after a linear isometry of the ball. -/
theorem IsArc.comp_isometry {i : EuclideanSpace ℝ (Fin 3) → M} (hi : IsLocalDiffeomorph (𝓡 3) I ∞ i)
    {F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C)}
    {X : Option C} {p v : EuclideanSpace ℝ (Fin 3)}
    (L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)) (h : IsArc i F X (L p) (L v)) :
    IsArc (i ∘ L) F X p v := by
  have hL : MDifferentiable (𝓡 3) (𝓡 3) L :=
    L.toContinuousLinearEquiv.differentiable.mdifferentiable
  rw [IsArc, L.surjective.range_comp, ← move_move (I₂ := 𝓡 3) (fun z _ => hL z.1)
    fun z _ => (hi _).mdifferentiableAt (by simp), move_line]
  exact h

/-- The set of points of a figure, that is of a set of coloured framed ribbons and a set of
coupons. -/
def points (F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) ×
    Set ((unitSquare → M) × Arrow C)) : Set M :=
  Sigma.fst '' F.1 ∪ ⋃ w ∈ F.2, range w.1

/-- A ball holds no arc when it does not meet the figure. -/
theorem isArc_none_iff {i : EuclideanSpace ℝ (Fin 3) → M}
    {F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C)}
    {p v : EuclideanSpace ℝ (Fin 3)} : IsArc i F none p v ↔ Disjoint (range i) (points F) := by
  have h0 : line (none : Option C) p v = ∅ := by simp [line]
  rw [IsArc, h0, move, image_empty, points, disjoint_union_right, disjoint_iUnion₂_right]
  refine and_congr ?_ (forall₂_congr fun w _ => disjoint_comm)
  rw [eq_empty_iff_forall_notMem, disjoint_right]
  exact ⟨fun h x ⟨z, hz, hzx⟩ hx => h z ⟨hz, hzx ▸ hx⟩, fun h z hz => h ⟨z, hz.1, rfl⟩ hz.2⟩

/-- The points of a figure that is moved by an embedding, together with a figure elsewhere. -/
theorem mem_points_outside_sup {e : M₁ → M} (he : Function.Injective e)
    (F : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((unitSquare → M₁) × Arrow C))
    {F' : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C)}
    (hF' : Disjoint (points F') (range e)) (x : M₁) :
    e x ∈ points (outside I F ∅ e ⊔ F') ↔ x ∈ points F := by
  constructor
  · rintro (⟨z, ⟨z, ⟨hz, -⟩, rfl⟩ | hz, hzx⟩ | h)
    · exact Or.inl ⟨z, hz, he hzx⟩
    · exact absurd ⟨x, hzx.symm⟩ (disjoint_left.1 hF' (Or.inl ⟨z, hz, rfl⟩))
    · obtain ⟨w, ⟨w, ⟨hw, -⟩, rfl⟩ | hw, q, hq⟩ := mem_iUnion₂.1 h
      · exact Or.inr (mem_iUnion₂.2 ⟨w, hw, q, he hq⟩)
      · exact absurd ⟨x, hq.symm⟩ (disjoint_left.1 hF' (Or.inr (mem_iUnion₂.2 ⟨w, hw, q, rfl⟩)))
  · rintro (⟨z, hz, rfl⟩ | h)
    · exact Or.inl ⟨_, Or.inl ⟨z, ⟨hz, notMem_empty _⟩, rfl⟩, rfl⟩
    · obtain ⟨w, hw, q, rfl⟩ := mem_iUnion₂.1 h
      exact Or.inr (mem_iUnion₂.2 ⟨_, Or.inl ⟨w, ⟨hw, disjoint_empty _⟩, rfl⟩, q, rfl⟩)

/-- An arc is still an arc after an embedding of the manifold, whatever lies elsewhere. -/
theorem IsArc.embedding {i : EuclideanSpace ℝ (Fin 3) → M₁}
    (hi : IsLocalDiffeomorph (𝓡 3) I₁ ∞ i) {e : M₁ → M} (he : IsLocalDiffeomorph I₁ I ∞ e)
    (he' : Function.Injective e)
    {F : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((unitSquare → M₁) × Arrow C)}
    {F' : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C)}
    (hF' : Disjoint (points F') (range e)) {X : Option C} {p v : EuclideanSpace ℝ (Fin 3)}
    (h : IsArc i F X p v) : IsArc (e ∘ i) (outside I F ∅ e ⊔ F') X p v := by
  refine ⟨?_, ?_⟩
  · rw [← move_move (I₂ := I₁) (fun z _ => (hi z.1).mdifferentiableAt (by simp))
      fun z _ => (he _).mdifferentiableAt (by simp), ← h.1]
    ext z
    constructor
    · rintro ⟨⟨z, ⟨hz, -⟩, rfl⟩ | hz, x, hx⟩
      · exact ⟨z, ⟨hz, x, he' hx⟩, rfl⟩
      · exact absurd ⟨i x, hx⟩ (disjoint_left.1 hF' (Or.inl ⟨z, hz, rfl⟩))
    · rintro ⟨z, ⟨hz, x, hx⟩, rfl⟩
      exact ⟨Or.inl ⟨z, ⟨hz, notMem_empty _⟩, rfl⟩, x, congrArg e hx⟩
  · rintro w (⟨w, ⟨hw, -⟩, rfl⟩ | hw)
    · show Disjoint (range (e ∘ w.1)) _
      rw [range_comp, range_comp]
      exact (disjoint_image_iff he').2 (h.2 w hw)
    · exact hF'.mono (fun x hx => Or.inr (mem_biUnion hw hx)) (range_comp_subset_range i e)

end Move

/-! ### Gluings -/

section Gluing

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The gluing of two manifolds is symmetric, after a reflection of the two balls. -/
theorem isGluing_symm {i₁ : EuclideanSpace ℝ (Fin 3) → M₁} {i₂ : EuclideanSpace ℝ (Fin 3) → M₂}
    {j₁ : M₁ → M} {j₂ : M₂ → M} (h : IsGluing o₁ o₂ o i₁ i₂ j₁ j₂)
    {L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) L) :
    IsGluing o₂ o₁ o (i₂ ∘ L) (i₁ ∘ L) j₂ j₁ := by
  obtain ⟨b₁, b₂, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have e1 : (i₁ ∘ L) 0 = i₁ 0 := by simp
  have e2 : (i₂ ∘ L) 0 = i₂ 0 := by simp
  have h9' : ∀ x, x ≠ 0 → j₂ (i₂ x) = j₁ (i₁ (EuclideanGeometry.inversion 0 1 x)) := by
    intro x hx
    rw [h9 _ (by simpa [EuclideanGeometry.inversion_eq_center'] using hx),
      EuclideanGeometry.inversion_inversion _ one_ne_zero]
  refine ⟨isBall_neg_comp b₂ hL, ?_, ?_⟩
  · have := isBall_neg_comp b₁ hL
    rwa [Manifold.Orientation.neg_neg] at this
  rw [e1, e2]
  refine ⟨h3, h4, h1, h2, h6, h5, (union_comm _ _).trans h7, ?_, fun x hx => ?_⟩
  · rw [inter_comm, h8, image_comp, image_compl_eq L.bijective, image_singleton, map_zero]
    ext p
    constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨EuclideanGeometry.inversion 0 1 x,
        by simpa [EuclideanGeometry.inversion_eq_center'] using hx, rfl⟩, (h9 x hx).symm⟩
    · rintro ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact ⟨_, ⟨EuclideanGeometry.inversion 0 1 x,
        by simpa [EuclideanGeometry.inversion_eq_center'] using hx, rfl⟩, (h9' x hx).symm⟩
  · show j₂ (i₂ (L x)) = j₁ (i₁ (L _))
    rw [h9' _ (by simpa using hx), inversion_map]

end Gluing

section SelfGluing

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The gluing of the spheres of two balls is symmetric, after a reflection of the two balls. -/
theorem isSelfGluing_symm {i₁ i₂ : EuclideanSpace ℝ (Fin 3) → M₁} {j : M₁ → M}
    (h : IsSelfSum.IsGluing o₁ o i₁ i₂ j)
    {L : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3)}
    (hL : (Manifold.Orientation.euclidean 3).Reverses (Manifold.Orientation.euclidean 3) L) :
    IsSelfSum.IsGluing o₁ o (i₂ ∘ L) (i₁ ∘ L) j := by
  obtain ⟨b₁, b₂, h1, h2, h3, h4, h5⟩ := h
  have e1 : (i₁ ∘ L) 0 = i₁ 0 := by simp
  have e2 : (i₂ ∘ L) 0 = i₂ 0 := by simp
  refine ⟨isBall_neg_comp b₂ hL, ?_, ?_, ?_⟩
  · have := isBall_neg_comp b₁ hL
    rwa [Manifold.Orientation.neg_neg] at this
  · rw [L.surjective.range_comp, L.surjective.range_comp]
    exact h1.symm
  rw [e1, e2, pair_comm]
  refine ⟨h2, h3, h4, fun x hx y hy => (h5 x hx y hy).trans (or_congr_right ?_)⟩
  have hne : ∀ {a : EuclideanSpace ℝ (Fin 3)}, a ≠ 0 →
      L.symm (EuclideanGeometry.inversion 0 1 a) ≠ 0 := fun ha => by
    simpa [EuclideanGeometry.inversion_eq_center'] using ha
  have hinv : ∀ a : EuclideanSpace ℝ (Fin 3), L (EuclideanGeometry.inversion 0 1
      (L.symm (EuclideanGeometry.inversion 0 1 a))) = a := fun a => by
    rw [← inversion_map, L.apply_symm_apply, EuclideanGeometry.inversion_inversion _ one_ne_zero]
  constructor
  · rintro ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact ⟨_, hne ha, Or.inr ⟨by simp, by rw [Function.comp_apply, hinv]⟩⟩
    · exact ⟨_, hne ha, Or.inl ⟨by simp, by rw [Function.comp_apply, hinv]⟩⟩
  · rintro ⟨a, ha, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · refine ⟨EuclideanGeometry.inversion 0 1 (L a), by
        simpa [EuclideanGeometry.inversion_eq_center'] using ha, Or.inr ⟨?_, ?_⟩⟩
      · rw [Function.comp_apply, inversion_map]
      · rw [Function.comp_apply, EuclideanGeometry.inversion_inversion _ one_ne_zero]
    · refine ⟨EuclideanGeometry.inversion 0 1 (L a), by
        simpa [EuclideanGeometry.inversion_eq_center'] using ha, Or.inl ⟨?_, ?_⟩⟩
      · rw [Function.comp_apply, inversion_map]
      · rw [Function.comp_apply, EuclideanGeometry.inversion_inversion _ one_ne_zero]

end SelfGluing

/-! ### Figures of graphs -/

section Nil

variable {C : Type*} [Category C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]
  {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*} [TopologicalSpace H₁]
  {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type u} [TopologicalSpace M₁] [ChartedSpace H₁ M₁]
  [IsManifold I₁ ∞ M₁] {o₁ : Manifold.Orientation I₁ M₁}
  {E₂ : Type*} [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {H₂ : Type*} [TopologicalSpace H₂]
  {I₂ : ModelWithCorners ℝ E₂ H₂} {M₂ : Type u} [TopologicalSpace M₂] [ChartedSpace H₂ M₂]
  [IsManifold I₂ ∞ M₂] {o₂ : Manifold.Orientation I₂ M₂}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type u} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {o : Manifold.Orientation I M}

/-- The points of the figure of a ribbon graph are the points of the graph. -/
theorem points_figure (T : InManifold C o) : points T.figure = T.support :=
  T.support_eq_figure.symm

omit [IsManifold I ∞ M] in
/-- The part of a figure outside a set that does not meet it is the whole figure. -/
theorem outside_of_disjoint {T : InManifold C o₁} {K : Set M₁} (h : Disjoint K T.support)
    (j : M₁ → M) : outside I T.figure K j = outside I T.figure ∅ j := by
  rw [T.support_eq_figure] at h
  refine Prod.ext ?_ ?_
  · refine congrArg (move I I₁ j) (ext fun z => and_congr_right fun hz => ?_)
    exact iff_of_true (fun hK => disjoint_left.1 h hK (Or.inl ⟨z, hz, rfl⟩)) (notMem_empty _)
  · refine congrArg (image _) (ext fun w => and_congr_right fun hw => ?_)
    refine iff_of_true (h.symm.mono_left fun x hx => Or.inr (mem_biUnion hw hx)) (disjoint_empty _)

end Nil

section Outside

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {G : Type*} [AddCommGroup G]

omit [MonoidalCategory C] [RightRigidCategory C] in
/-- The part of a figure outside a set, left in its place. -/
theorem outside_id {E₁ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁] {H₁ : Type*}
    [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ E₁ H₁} {M₁ : Type*} [TopologicalSpace M₁]
    [ChartedSpace H₁ M₁] (F : Set (Σ x : M₁, TangentSpace I₁ x × TangentSpace I₁ x × C) ×
      Set ((unitSquare → M₁) × Arrow C)) (K : Set M₁) :
    outside I₁ F K id = ({z ∈ F.1 | z.1 ∉ K}, {w ∈ F.2 | Disjoint (range w.1) K}) := by
  refine Prod.ext ?_ ?_
  · simp only [outside, move, mfderiv_id]
    exact image_id _
  · exact image_id _

end Outside

/-! ### Arcs and ribbons -/

section Ends

variable {C : Type*} [Category C]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {i : EuclideanSpace ℝ (Fin 3) → M}
  {F : Set (Σ x : M, TangentSpace I x × TangentSpace I x × C) × Set ((unitSquare → M) × Arrow C)}

/-- An arc of the colour `Y` has a ribbon of this colour over every point of the line. -/
theorem IsArc.exists_mem {Y : C} {p v : EuclideanSpace ℝ (Fin 3)} (h : IsArc i F (some Y) p v)
    (t : ℝ) : ∃ z ∈ F.1, z.1 = i (t • p) ∧ z.2.2.2 = Y :=
  ⟨_, (h.1.superset ⟨_, ⟨Y, rfl, t, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩).1, rfl, rfl⟩

/-- The direction and the framing of an arc of a ribbon graph are linearly independent. -/
theorem IsArc.linearIndependent [MonoidalCategory C] [RightRigidCategory C] [IsManifold I ∞ M]
    {o : Manifold.Orientation I M} {T : InManifold C o} {Y : C} {p v : EuclideanSpace ℝ (Fin 3)}
    (h : IsArc i T.figure (some Y) p v) : LinearIndependent ℝ ![p, v] := by
  have h1 := T.linearIndependent_of_mem_strands
    (h.1.superset ⟨_, ⟨Y, rfl, 0, 1, one_pos, 1, one_pos, 0, rfl⟩, rfl⟩).1
  refine LinearIndependent.of_comp (mfderiv (𝓡 3) I i ((0 : ℝ) • p)).toLinearMap ?_
  convert h1 using 1
  ext k : 1
  fin_cases k
  · exact congrArg (mfderiv (𝓡 3) I i ((0 : ℝ) • p)) (one_smul ℝ p).symm
  · exact congrArg (mfderiv (𝓡 3) I i ((0 : ℝ) • p))
      (show v = (1 : ℝ) • v + (0 : ℝ) • p by rw [one_smul, zero_smul, add_zero])

/-- The points of the unit sphere on the line through the origin in the direction `p`. -/
def ends (p : EuclideanSpace ℝ (Fin 3)) : Set (EuclideanSpace ℝ (Fin 3)) :=
  {x | ‖x‖ = 1 ∧ ∃ t : ℝ, x = t • p}

/-- A line has finitely many points on the unit sphere. -/
theorem finite_ends (p : EuclideanSpace ℝ (Fin 3)) : (ends p).Finite := by
  refine ((finite_singleton (-(‖p‖⁻¹ • p))).insert (‖p‖⁻¹ • p)).subset ?_
  rintro _ ⟨h, t, rfl⟩
  rw [norm_smul, Real.norm_eq_abs] at h
  have hp : |t| = ‖p‖⁻¹ := eq_inv_of_mul_eq_one_left h
  rcases abs_choice t with ht | ht
  · exact Or.inl (by rw [← hp, ht])
  · exact Or.inr (by rw [← hp, ht, neg_smul, neg_neg]; rfl)

/-- A point of a ribbon outside the open ball is outside the closed ball, unless it is an end of the
arc on the sphere. -/
theorem IsArc.notMem_closedBall {X : Option C} {p v : EuclideanSpace ℝ (Fin 3)}
    (h : IsArc i F X p v) (hi : Function.Injective i)
    {z : Σ x : M, TangentSpace I x × TangentSpace I x × C} (hz : z ∈ F.1)
    (hzi : z.1 ∉ i '' ball 0 1) (hzp : z.1 ∉ i '' ends p) : z.1 ∉ i '' closedBall 0 1 := by
  rintro ⟨a, ha, hza⟩
  obtain ⟨_, ⟨Y, -, t, b, -, c, -, d, rfl⟩, rfl⟩ := h.1.subset ⟨hz, a, hza⟩
  refine hzp ⟨a, ⟨?_, t, hi hza⟩, hza⟩
  exact le_antisymm (mem_closedBall_zero_iff.1 ha)
    (not_lt.1 fun h' => hzi ⟨a, mem_ball_zero_iff.2 h', hza⟩)

end Ends

end Published5.IsSphereSum
