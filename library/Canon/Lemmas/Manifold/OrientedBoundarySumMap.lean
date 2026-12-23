/-
Oriented boundaries of disjoint unions of manifolds with boundary, and oriented boundaries of
dimension zero read through a homeomorphism.
-/
import Canon.Lemmas.Manifold.OrientedBoundarySum
import Canon.Lemmas.Manifold.OutwardHalfSpace

/-!
# Oriented boundaries of disjoint unions

* `Manifold.Orientation.IsBoundary.sumMap`: if `M₁` is the oriented boundary of `W₁` and `M₂`
  is the oriented boundary of `W₂`, then `M₁ ⊕ M₂` is the oriented boundary of `W₁ ⊕ W₂`; the
  manifolds `W₁` and `W₂` are modelled on a closed half-space.
* `Manifold.Orientation.IsBoundary.neg`: reversing both orientations keeps an oriented boundary.
* `Manifold.Orientation.contMDiff_of_finrank_eq_zero`: a continuous map from a manifold of
  dimension zero is smooth.
* `Manifold.Orientation.IsBoundary.comp_homeomorph_of_finrank_eq_zero`: an oriented boundary of
  dimension zero can be read through any homeomorphism that respects the signs of the points.
-/

open scoped Manifold ContDiff
open Module Set

namespace Manifold

namespace Orientation

section SumMap

variable {m : ℕ} [NeZero m]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M₁ : Type*} [TopologicalSpace M₁] [ChartedSpace H M₁] [IsManifold I 1 M₁]
  {M₂ : Type*} [TopologicalSpace M₂] [ChartedSpace H M₂] [IsManifold I 1 M₂]
  {W₁ : Type*} [TopologicalSpace W₁] [ChartedSpace (EuclideanHalfSpace m) W₁]
  [IsManifold (𝓡∂ m) 1 W₁]
  {W₂ : Type*} [TopologicalSpace W₂] [ChartedSpace (EuclideanHalfSpace m) W₂]
  [IsManifold (𝓡∂ m) 1 W₂]

omit [IsManifold (𝓡∂ m) 1 W₁] [IsManifold (𝓡∂ m) 1 W₂] in
/-- A point of the left summand of a disjoint union is a boundary point exactly when it is one
of the summand. -/
theorem isBoundaryPoint_inl_iff (p : W₁) :
    (𝓡∂ m).IsBoundaryPoint (Sum.inl p : W₁ ⊕ W₂) ↔ (𝓡∂ m).IsBoundaryPoint p := by
  have h : (Sum.inl p : W₁ ⊕ W₂) ∈ (𝓡∂ m).boundary (W₁ ⊕ W₂) ↔ p ∈ (𝓡∂ m).boundary W₁ := by
    rw [ModelWithCorners.boundary_disjointUnion]
    constructor
    · rintro (⟨q, hq, hqp⟩ | ⟨q, -, hqp⟩)
      · rwa [← Sum.inl_injective hqp]
      · exact absurd hqp Sum.inr_ne_inl
    · exact fun hp => Or.inl ⟨p, hp, rfl⟩
  exact h

omit [IsManifold (𝓡∂ m) 1 W₁] [IsManifold (𝓡∂ m) 1 W₂] in
/-- A point of the right summand of a disjoint union is a boundary point exactly when it is one
of the summand. -/
theorem isBoundaryPoint_inr_iff (p : W₂) :
    (𝓡∂ m).IsBoundaryPoint (Sum.inr p : W₁ ⊕ W₂) ↔ (𝓡∂ m).IsBoundaryPoint p := by
  have h : (Sum.inr p : W₁ ⊕ W₂) ∈ (𝓡∂ m).boundary (W₁ ⊕ W₂) ↔ p ∈ (𝓡∂ m).boundary W₂ := by
    rw [ModelWithCorners.boundary_disjointUnion]
    constructor
    · rintro (⟨q, -, hqp⟩ | ⟨q, hq, hqp⟩)
      · exact absurd hqp Sum.inl_ne_inr
      · rwa [← Sum.inr_injective hqp]
    · exact fun hp => Or.inr ⟨p, hp, rfl⟩
  exact h

/-- The disjoint union of two oriented boundaries is the oriented boundary of the disjoint
union. -/
theorem IsBoundary.sumMap {o₁ : Orientation I M₁} {o₂ : Orientation I M₂}
    {w₁ : Orientation (𝓡∂ m) W₁} {w₂ : Orientation (𝓡∂ m) W₂} {j₁ : M₁ → W₁} {j₂ : M₂ → W₂}
    (h₁ : o₁.IsBoundary j₁ w₁) (h₂ : o₂.IsBoundary j₂ w₂) :
    (o₁.sum o₂).IsBoundary (Sum.map j₁ j₂) (w₁.sum w₂) := by
  obtain ⟨hj₁, hemb₁, hr₁, hinj₁, hd, hor₁⟩ := h₁
  obtain ⟨hj₂, hemb₂, hr₂, hinj₂, _, hor₂⟩ := h₂
  have hl : ∀ x : M₁, mfderiv I (𝓡∂ m) (Sum.map j₁ j₂) (Sum.inl x) = mfderiv I (𝓡∂ m) j₁ x :=
    fun x => by
      rw [← mfderiv_comp_inl]
      exact mfderiv_inl_comp j₁ x
  have hr : ∀ x : M₂, mfderiv I (𝓡∂ m) (Sum.map j₁ j₂) (Sum.inr x) = mfderiv I (𝓡∂ m) j₂ x :=
    fun x => by
      rw [← mfderiv_comp_inr]
      exact mfderiv_inr_comp j₂ x
  refine ⟨hj₁.sumMap hj₂, ?_, ?_, ?_, hd, ?_⟩
  · have hinl : Topology.IsEmbedding (Sum.inl ∘ j₁ : M₁ → W₁ ⊕ W₂) :=
      Topology.IsEmbedding.inl.comp hemb₁
    have hinr : Topology.IsEmbedding (Sum.inr ∘ j₂ : M₂ → W₁ ⊕ W₂) :=
      Topology.IsEmbedding.inr.comp hemb₂
    have he : Sum.map j₁ j₂ = Sum.elim (Sum.inl ∘ j₁) (Sum.inr ∘ j₂) := by
      funext p
      rcases p with x | x <;> rfl
    rw [he]
    refine Topology.IsEmbedding.sumElim_of_separatedNhds hinl hinr ?_
    refine ⟨range Sum.inl, range Sum.inr, isOpen_range_inl, isOpen_range_inr, ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨j₁ x, rfl⟩
    · rintro _ ⟨x, rfl⟩
      exact ⟨j₂ x, rfl⟩
    · exact Set.disjoint_left.2 fun p ⟨a, ha⟩ ⟨b, hb⟩ => Sum.inl_ne_inr (ha.trans hb.symm)
  · rw [Sum.range_eq, ModelWithCorners.boundary_disjointUnion, ← hr₁, ← hr₂]
    congr 1
    · ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨j₁ x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
    · ext p
      constructor
      · rintro ⟨x, rfl⟩
        exact ⟨j₂ x, ⟨x, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨x, rfl⟩, rfl⟩
        exact ⟨x, rfl⟩
  · rintro (x | x)
    · rw [hl]
      exact hinj₁ x
    · rw [hr]
      exact hinj₂ x
  · rintro (x | x) b c hc0 hci
    · have hc0' : IsOutwardPointing (𝓡∂ m) (j₁ x) (c (Fin.cast hd 0)) := by
        have h0 := (isOutwardPointing_iff_apply_zero_neg (W := W₁ ⊕ W₂) _ _).1 hc0
        exact (isOutwardPointing_iff_apply_zero_neg (j₁ x) _).2
          ⟨(isBoundaryPoint_inl_iff (j₁ x)).1 h0.1, h0.2⟩
      exact hor₁ x b c hc0' fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin m) => L (b i)) (hl x))
    · have hc0' : IsOutwardPointing (𝓡∂ m) (j₂ x) (c (Fin.cast hd 0)) := by
        have h0 := (isOutwardPointing_iff_apply_zero_neg (W := W₁ ⊕ W₂) _ _).1 hc0
        exact (isOutwardPointing_iff_apply_zero_neg (j₂ x) _).2
          ⟨(isBoundaryPoint_inr_iff (j₂ x)).1 h0.1, h0.2⟩
      exact hor₂ x b c hc0' fun i =>
        (hci i).trans (congrArg (fun L : E →L[ℝ] EuclideanSpace ℝ (Fin m) => L (b i)) (hr x))

end SumMap

section Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I 1 M']
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]

/-- Reversing the orientations of a manifold and of its oriented boundary keeps the oriented
boundary. -/
theorem IsBoundary.neg {oM : Orientation I M} {j : M → W} {oW : Orientation J W}
    (h : oM.IsBoundary j oW) : (-oM).IsBoundary j (-oW) := by
  obtain ⟨hj, hemb, hr, hinj, hd, hor⟩ := h
  refine ⟨hj, hemb, hr, hinj, hd, fun x b c hc0 hci => ?_⟩
  have h1 := hor x b c hc0 hci
  have hb := b.orientation_eq_or_eq_neg (oM.toFun x)
  have hc := c.orientation_eq_or_eq_neg (oW.toFun (j x))
  constructor
  · intro hbn
    have hbn' : b.orientation = -oM.toFun x := hbn
    rcases hc with hc | hc
    · exact absurd ((h1.2 hc.symm).symm.trans hbn') (Module.Ray.ne_neg_self _)
    · exact (neg_neg c.orientation).symm.trans (congrArg Neg.neg hc.symm)
  · intro hcn
    have hcn' : c.orientation = -oW.toFun (j x) := hcn
    rcases hb with hb | hb
    · exact absurd ((h1.1 hb.symm).symm.trans hcn') (Module.Ray.ne_neg_self _)
    · exact (neg_neg b.orientation).symm.trans (congrArg Neg.neg hb.symm)

omit [IsManifold I 1 M'] [IsManifold J 1 W] in
/-- A continuous map from a manifold of dimension zero to a manifold is smooth. -/
theorem contMDiff_of_finrank_eq_zero [FiniteDimensional ℝ E] (hE : finrank ℝ E = 0)
    {n : WithTop ℕ∞} {f : M' → W} (hf : Continuous f) : ContMDiff I J n f := by
  have hsub : Subsingleton E := finrank_zero_iff.1 hE
  intro x
  refine contMDiffAt_iff.2 ⟨hf.continuousAt, ?_⟩
  have h0 : (extChartAt J (f x) ∘ f ∘ (extChartAt I x).symm) =
      fun _ => extChartAt J (f x) (f ((extChartAt I x).symm 0)) :=
    funext fun u => by rw [Subsingleton.elim u 0]; rfl
  rw [h0]
  exact contDiffWithinAt_const

/-- An oriented boundary of dimension zero, read through a homeomorphism that respects the
signs of the points, is an oriented boundary. -/
theorem IsBoundary.comp_homeomorph_of_finrank_eq_zero [FiniteDimensional ℝ E]
    (hE : finrank ℝ E = 0) {oM : Orientation I M} {oM' : Orientation I M'} {j : M → W}
    {oW : Orientation J W} (h : oM.IsBoundary j oW) (φ : M' ≃ₜ M)
    (hφ : ∀ x, oM'.toFun x = oM.toFun (φ x)) : oM'.IsBoundary (j ∘ φ) oW := by
  have hsub : Subsingleton E := finrank_zero_iff.1 hE
  obtain ⟨hj, hemb, hr, -, hd, hor⟩ := h
  refine ⟨hj.comp (contMDiff_of_finrank_eq_zero hE φ.continuous), hemb.comp φ.isEmbedding, ?_,
    fun x => Function.injective_of_subsingleton (α := E) _, hd, fun x b c hc0 _ => ?_⟩
  · rw [φ.surjective.range_comp]
    exact hr
  · have h1 := hor (φ x) b c hc0 fun i => by
      have hi : IsEmpty (Fin (finrank ℝ E)) := by
        rw [hE]
        infer_instance
      exact isEmptyElim i
    rw [hφ x]
    exact h1

end Homeomorph

end Orientation

end Manifold
