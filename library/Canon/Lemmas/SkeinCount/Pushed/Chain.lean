/-
The chain of a brane at one time, for a compatible almost complex structure.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.Orientation.Transport
import Canon.Lemmas.Manifold.OutwardHalfSpace
import Canon.Lemmas.Manifold.OutwardTransfer
import Canon.Lemmas.FurtherProofs.SkeinCount.PushedCurve
import Canon.Lemmas.SkeinCount.BraneFamily

/-!
# The four-chain of a brane at one time

Let an almost complex structure `J` be compatible with a radial family of branes at the time `s`.
Some outward vectors of the chain are then mapped to `±Jξ_s`, so that the chain is a four-chain in
the sense of `SkeinCount.IsFourChain`, and the curves transverse to the brane are transverse to it.

## Main results

* `Manifold.Orientation.IsBoundary.mfderiv_apply_zero`: the tangent vectors of the boundary of a
  manifold have first coordinate zero.
* `SkeinsOnBranes.RadialBraneFamily.isFourChain_iff`: the chain at one time is a four-chain exactly
  for the compatible `J`.
* `SkeinsOnBranes.NodalMap.IsTransverse.fourChain`: transverse curves.
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold.Orientation

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {HM : Type*} [TopologicalSpace HM]
  {IM : ModelWithCorners ℝ F HM} {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
  [IsManifold IM 1 M] {n : ℕ} [NeZero n] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace n) W] [IsManifold (𝓡∂ n) ∞ W]

/-- The tangent vectors of the boundary of a manifold have first coordinate zero. -/
theorem IsBoundary.mfderiv_apply_zero {o : Manifold.Orientation IM M}
    {w : Manifold.Orientation (𝓡∂ n) W} {e : M → W} (h : o.IsBoundary e w) (x : M)
    (v : TangentSpace IM x) : @id (EuclideanSpace ℝ (Fin n)) (mfderiv IM (𝓡∂ n) e x v) 0 = 0 := by
  have he := (h.1 x).mdifferentiableAt one_ne_zero
  have hb (y : M) : e y ∈ (𝓡∂ n).boundary W := h.2.2.1 ▸ mem_range_self y
  let ℓ : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin n)
  have hu := IM.uniqueDiffOn.uniqueDiffWithinAt (mem_range_self (chartAt HM x x))
  have h0 : (ℓ ∘ writtenInExtChartAt IM (𝓡∂ n) x e) =ᶠ[𝓝[range IM] (extChartAt IM x x)]
      fun _ => (0 : ℝ) := by
    have h1 : Tendsto (e ∘ (extChartAt IM x).symm) (𝓝 (extChartAt IM x x)) (𝓝 (e x)) := by
      have h2 := he.continuousAt.comp_of_eq
        (continuousAt_extChartAt_symm (I := IM) x) (extChartAt_to_inv x)
      simpa [ContinuousAt] using h2
    filter_upwards [(h1.mono_left nhdsWithin_le_nhds).eventually
      ((chartAt (EuclideanHalfSpace n) (e x)).open_source.mem_nhds
        (mem_chart_source _ (e x)))] with y hy
    exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero hy).1 (hb _)
  have h2 := (he.differentiableWithinAt_writtenInExtChartAt.hasFDerivWithinAt)
  have h3 := (ℓ.hasFDerivAt.comp_hasFDerivWithinAt _ h2).congr_of_eventuallyEq h0.symm
    (h0.self_of_nhdsWithin (mem_range_self _)).symm
  have h4 := hu.eq h3 (hasFDerivWithinAt_const 0 _ _)
  rw [he.mfderiv]
  exact DFunLike.congr_fun h4 v

end Manifold.Orientation

namespace SkeinsOnBranes

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} (B : RadialBraneFamily σ IM M) {s : ℝ}
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}

/-- On the tangent vectors of its boundary the derivative of the chain is that of the Lagrangian. -/
theorem BraneFamily.mfderiv_chainMap {B : BraneFamily σ IM M} {s : ℝ} (m : M ⊕ M)
    (a : TangentSpace IM m) : mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam m)
      (mfderiv IM (𝓡∂ 4) B.boundaryParam m a) =
    (show E from mfderiv IM 𝓘(ℝ, E) (B.map s) (Sum.elim id id m) a) := by
  have h1 : MDifferentiableAt (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam m) :=
    (B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)).mdifferentiable (by simp) _
  have h2 := DFunLike.congr_fun
    (mfderiv_comp m h1 (B.contMDiff_boundaryParam.mdifferentiable (by simp) _)) a
  refine h2.symm.trans ?_
  rcases m with m | m
  · have h3 : (B.chainMap s ∘ B.boundaryParam) ∘ Sum.inl = B.map s :=
      funext fun m => B.chainMap_boundaryParam s (.inl m)
    rw [← Manifold.mfderiv_comp_inl, h3]
    rfl
  · have h3 : (B.chainMap s ∘ B.boundaryParam) ∘ Sum.inr = B.map s :=
      funext fun m => B.chainMap_boundaryParam s (.inr m)
    rw [← Manifold.mfderiv_comp_inr, h3]
    rfl

/-- If `J` is tame and compatible with the brane, whose field has no zeros, the chain at one time
has outward vectors that are mapped to `±Jξ`. -/
theorem RadialBraneFamily.isFourChain (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J)
    (hB : B.IsCompatible s J) :
    SkeinCount.IsFourChain J (B.map s) B.orientation (B.vectorField s) B.chainOrientation
      (B.chainMap s) B.boundaryParam where
  isAlmostComplexStructure := hJ.toIsAlmostComplexStructure
  exists_isLagrangianEmbedding := ⟨σ s, hJ, B.isLagrangian s⟩
  contMDiff_field := B.contMDiff_vectorField.comp (contMDiff_const.prodMk contMDiff_id)
  field_ne_zero := hξ
  contMDiff := B.contMDiff_chainMap.comp (contMDiff_const.prodMk contMDiff_id)
  isProperMap := isProperMap_slice B.isProperMap_chainMap s
  isBoundary := by
    have h : B.boundaryOrientation = B.orientation.sum B.orientation :=
      ((Manifold.Orientation.preserves_sum_iff _ _ _ id).2 ⟨B.preserves_inl,
        B.preserves_inr⟩).eq_of_surjective ((Manifold.Orientation.preserves_sum_iff _ _ _ id).2
          ⟨Manifold.Orientation.preserves_inl _ _, Manifold.Orientation.preserves_inr _ _⟩)
        surjective_id
    exact h ▸ B.isBoundary
  apply_edge := B.chainMap_boundaryParam s
  mem_range w hw := by
    by_contra h
    exact B.chainMap_notMem s w h hw
  exists_ray m := by
    have hb : (𝓡∂ 4).IsBoundaryPoint (B.boundaryParam m) :=
      (B.isBoundary.2.2.1 ▸ mem_range_self m : B.boundaryParam m ∈ (𝓡∂ 4).boundary B.Chain)
    obtain ⟨(ν : EuclideanSpace ℝ (Fin 4)), hν⟩ := Manifold.exists_isOutwardPointing hb
    obtain ⟨r, (w : F), hr, h⟩ := hB.startsAlongRays m ν hν
    let DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
      mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam m)
    let De : F →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IM (𝓡∂ 4) B.boundaryParam m
    let DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) (Sum.elim id id m)
    have hD (a : F) : DC (De a) = DL a := B.mfderiv_chainMap m a
    refine ⟨r⁻¹ • (ν + De w), ?_, ?_⟩
    · refine (Manifold.isOutwardPointing_iff_apply_zero_neg _ _).2 ⟨hb, ?_⟩
      have h1 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
      have h2 : De w 0 = 0 := B.isBoundary.mfderiv_apply_zero m w
      rw [PiLp.smul_apply, PiLp.add_apply, h2, add_zero, smul_eq_mul]
      exact mul_neg_of_pos_of_neg (inv_pos.2 hr) h1
    · change DC (r⁻¹ • (ν + De w)) = _
      have h1 : DC ν = -((sheetSign m * r) • SkeinCount.turnedField J (B.map s) (B.vectorField s)
        (Sum.elim id id m) + DL w) := neg_eq_iff_eq_neg.1 h
      rw [map_smul, map_add, hD, h1, neg_add, neg_add_cancel_right, smul_neg, smul_smul,
        mul_comm (sheetSign m), ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      rcases m with m | m
      · exact congrArg Neg.neg (one_smul ℝ _)
      · exact (congrArg Neg.neg (neg_one_smul ℝ _)).trans (neg_neg _)

/-- The chain of a radial brane is a four-chain in the sense of `SkeinCount.IsFourChain` if the
field has no zeros, for the compatible tame almost complex structures only. -/
theorem RadialBraneFamily.isFourChain_iff (hJ : (σ s).IsTamed J) :
    SkeinCount.IsFourChain J (B.map s) B.orientation (B.vectorField s) B.chainOrientation
      (B.chainMap s) B.boundaryParam ↔
        (∀ m, B.vectorField s m ≠ 0) ∧ B.IsCompatible s J := by
  refine ⟨fun h => ⟨h.field_ne_zero, hJ, fun m ν hν => ?_⟩, fun h => B.isFourChain h.1 hJ h.2⟩
  obtain ⟨ν₀, hν₀, h₀⟩ := h.exists_ray m
  let DC : EuclideanSpace ℝ (Fin 4) →L[ℝ] E :=
    mfderiv (𝓡∂ 4) 𝓘(ℝ, E) (B.chainMap s) (B.boundaryParam m)
  let De : F →L[ℝ] EuclideanSpace ℝ (Fin 4) := mfderiv IM (𝓡∂ 4) B.boundaryParam m
  let DL : F →L[ℝ] E := mfderiv IM 𝓘(ℝ, E) (B.map s) (Sum.elim id id m)
  let v : EuclideanSpace ℝ (Fin 4) := ν
  let v₀ : EuclideanSpace ℝ (Fin 4) := ν₀
  have hv : v 0 < 0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν).2
  have hv₀ : v₀ 0 < 0 := ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hν₀).2
  obtain ⟨w, hw⟩ : v - (v 0 / v₀ 0) • v₀ ∈ LinearMap.range De.toLinearMap := by
    let ℓ : EuclideanSpace ℝ (Fin 4) →ₗ[ℝ] ℝ := (EuclideanSpace.proj (𝕜 := ℝ) 0).toLinearMap
    have h1 : LinearMap.range De.toLinearMap = LinearMap.ker ℓ := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨a, rfl⟩
        exact B.isBoundary.mfderiv_apply_zero m a
      · have h2 : Function.Surjective ℓ := fun r => ⟨EuclideanSpace.single 0 r, by simp [ℓ]⟩
        have h3 := ℓ.finrank_range_add_finrank_ker
        rw [LinearMap.range_eq_top.2 h2, finrank_top, Module.finrank_self,
          finrank_euclideanSpace_fin] at h3
        have h4 := B.isBoundary.2.2.2.2.1
        rw [finrank_euclideanSpace_fin] at h4
        have h5 : Function.Injective De.toLinearMap := B.isBoundary.2.2.2.1 m
        rw [LinearMap.finrank_range_of_inj h5]
        omega
    rw [h1, LinearMap.mem_ker]
    simp [ℓ, div_mul_cancel₀ _ hv₀.ne]
  refine ⟨v 0 / v₀ 0, -w, div_pos_of_neg_of_neg hv hv₀, ?_⟩
  let T : M → E := SkeinCount.turnedField J (B.map s) (B.vectorField s)
  have hT : Sum.elim (-T) T m = -(sheetSign m • T (Sum.elim id id m)) := by
    rcases m with m | m <;> simp [sheetSign]
  have hD : DC (De w) = DL w := B.mfderiv_chainMap m w
  have h1 : DC v₀ = -(sheetSign m • T (Sum.elim id id m)) := (show DC v₀ = _ from h₀).trans hT
  have h2 : v = (v 0 / v₀ 0) • v₀ + De w := sub_eq_iff_eq_add'.1 hw.symm
  change -DC v = (sheetSign m * (v 0 / v₀ 0)) • T (Sum.elim id id m) + DL (-w)
  rw [congrArg DC h2, map_add, map_smul, hD, h1, neg_add, smul_neg, neg_neg, smul_smul, map_neg,
    mul_comm]

/-- The chain of the brane at one time, for a tame and compatible `J`. -/
def RadialBraneFamily.fourChain (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J)
    (hB : B.IsCompatible s J) :
    SkeinCount.FourChain J (B.map s) B.orientation (B.vectorField s) where
  carrier := B.Chain
  orientation := B.chainOrientation
  toFun := B.chainMap s
  edge := B.boundaryParam
  __ := B.isFourChain hξ hJ hB

variable {B} {u : NodalMap E X}

/-- Curves that are transverse to the brane are transverse to its chain. -/
theorem NodalMap.IsTransverse.fourChain (h : u.IsTransverse B.toBraneFamily s)
    (hξ : ∀ m, B.vectorField s m ≠ 0) (hJ : (σ s).IsTamed J) (hB : B.IsCompatible s J) :
    (B.fourChain hξ hJ hB).IsTransverse u.toFun where
  contMDiff := u.contMDiff_toFun
  exists_linearIndependent p hp := by
    obtain ⟨m, hm⟩ := h.1 hp
    exact ⟨m, hm, (h.2.1 p ⟨hp, notMem_empty p⟩).2 m hm⟩
  notMem_range p hp := (h.2.2 p ⟨hp, notMem_empty p⟩).1
  surjective_sumDeriv p hp := (h.2.2 p ⟨hp, notMem_empty p⟩).2

end SkeinsOnBranes
