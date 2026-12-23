/-
Framed curves of the thickened half-plane in coordinates, and their images under charts.
-/
import Canon.Lemmas.Skein.SLnCut.Diffeotopy
import Canon.Lemmas.Manifold.ModelSpace
import Canon.Skein.SLn.Relations
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

/-!
# Framed curves of the thickened half-plane

A framed curve of the thickened half-plane is given by two functions into
`EuclideanSpace ℝ (Fin 2) × ℝ`, its position and its framing; a framed curve of a thickened
surface is obtained from it by the tangent map of a chart.

## Main results

* `Skein.WebPicture.curveVelocity_modelCurve`: the velocity is the derivative of the position.
* `Skein.IsFramedCurve.mapCurve`: images under smooth maps.
* `Skein.framedPoints_mapCurve`: the framed points of an image.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

namespace WebPicture

/-- The model space of the thickened half-plane. -/
abbrev ModelVec : Type :=
  EuclideanSpace ℝ (Fin 2) × ℝ

/-- The point of the thickened half-plane with the coordinates `x`, for `0 ≤ x.1 0`. -/
def modelPoint (x : ModelVec) : EuclideanHalfSpace 2 × ℝ :=
  ((𝓡∂ 2).symm x.1, x.2)

/-- The framed curve with the position `g` and the framing `φ`. -/
def modelCurve {X : Type*} (g φ : X → ModelVec) :
    X → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (EuclideanHalfSpace 2 × ℝ) :=
  fun t => ⟨modelPoint (g t), φ t⟩

/-- The model point of a vector with non-negative first coordinate has that vector as coordinates.
-/
theorem coe_modelPoint {x : ModelVec} (hx : 0 ≤ x.1 0) :
    ((modelPoint x).1.1, (modelPoint x).2) = x := by
  refine Prod.ext ?_ rfl
  exact (𝓡∂ 2).right_inv (by rw [range_modelWithCornersEuclideanHalfSpace]; exact hx)

/-- Model points separate the vectors with non-negative first coordinate. -/
theorem modelPoint_injOn : InjOn modelPoint {x : ModelVec | 0 ≤ x.1 0} := fun x hx y hy h => by
  rw [← coe_modelPoint hx, ← coe_modelPoint hy, h]

/-- Every point of the thickened half-plane is the model point of its coordinates. -/
theorem modelPoint_coe (p : EuclideanHalfSpace 2 × ℝ) :
    modelPoint (p.1.1, p.2) = p :=
  Prod.ext ((𝓡∂ 2).left_inv p.1) rfl

/-- A smooth path of non-negative first coordinate gives a smooth path of model points. -/
theorem contMDiffOn_modelPoint_comp {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
    {g : G → ModelVec} {s : Set G} (hg : ContDiffOn ℝ ∞ g s) (hx : ∀ t ∈ s, 0 ≤ (g t).1 0) :
    ContMDiffOn 𝓘(ℝ, G) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => modelPoint (g t)) s := by
  refine ContMDiffOn.prodMk ?_ (contDiff_snd.comp_contDiffOn hg).contMDiffOn
  refine ((𝓡∂ 2).contMDiffOn_symm).comp (contDiff_fst.comp_contDiffOn hg).contMDiffOn
    fun t ht => ?_
  show (g t).1 ∈ Set.range (𝓡∂ 2)
  rw [range_modelWithCornersEuclideanHalfSpace]
  exact hx t ht

/-- The velocity of a framed curve given in coordinates is the derivative of its position. -/
theorem curveVelocity_modelCurve {g φ : ℝ → ModelVec} {s : Set ℝ} {t : ℝ}
    (hg : DifferentiableWithinAt ℝ g s t) (hx : ∀ t' ∈ s, 0 ≤ (g t').1 0) (ht : t ∈ s) :
    curveVelocity (modelCurve g φ) s t = derivWithin g s t := by
  have hco : ∀ t' ∈ s, ((modelPoint (g t')).1.1,
      (modelPoint (g t')).2) = g t' := fun t' h => coe_modelPoint (hx t' h)
  have hd : MDifferentiableWithinAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
      (fun t => modelPoint (g t)) s t := by
    rw [mdifferentiableWithinAt_iff']
    refine ⟨?_, ?_⟩
    · exact ((𝓡∂ 2).continuous_symm.continuousAt.comp_continuousWithinAt
        (continuous_fst.continuousAt.comp_continuousWithinAt hg.continuousWithinAt)).prodMk
        (continuous_snd.continuousAt.comp_continuousWithinAt hg.continuousWithinAt)
    · simp only [extChartAt_model_space_eq_id, PartialEquiv.refl_symm, PartialEquiv.refl_coe,
        preimage_id, modelWithCornersSelf_coe, range_id, inter_univ, id]
      refine hg.congr (fun t' h => ?_) ?_
      · simpa [extChartAt, chartAt, ChartedSpace.chartAt] using hco t' h
      · simpa [extChartAt, chartAt, ChartedSpace.chartAt] using hco t ht
  unfold curveVelocity
  show mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (fun t => modelPoint (g t)) s t (1 : ℝ) = _
  rw [hd.mfderivWithin]
  show fderivWithin ℝ _ _ _ (1 : ℝ) = fderivWithin ℝ g s t (1 : ℝ)
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, preimage_id, modelWithCornersSelf_coe, range_id, inter_univ,
    Function.comp_def, id]
  rw [fderivWithin_congr (f := g)]
  · intro t' h
    simpa [extChartAt, chartAt, ChartedSpace.chartAt] using hco t' h
  · simpa [extChartAt, chartAt, ChartedSpace.chartAt] using hco t ht

/-- A model curve with continuous position and framing is continuous. -/
theorem continuousOn_modelCurve {X : Type*} [TopologicalSpace X] {g φ : X → ModelVec} {s : Set X}
    (hg : ContinuousOn g s)
    (hφ : ContinuousOn φ s) : ContinuousOn (modelCurve g φ) s := by
  have h : ContinuousOn (fun t => ((modelPoint (g t) : ModelProd (EuclideanHalfSpace 2) ℝ), φ t))
      s :=
    (((𝓡∂ 2).continuous_symm.comp_continuousOn (continuous_fst.comp_continuousOn hg)).prodMk
      (continuous_snd.comp_continuousOn hg)).prodMk hφ
  intro t ht
  rw [FiberBundle.continuousWithinAt_totalSpace]
  refine ⟨(continuous_fst.comp_continuousOn h) t ht, ?_⟩
  refine ((continuous_snd.comp_continuousOn h) t ht).congr (fun u _ => ?_) ?_
  · show _ = φ u
    exact Manifold.tangentCoordChange_modelSpace (H := ModelProd (EuclideanHalfSpace 2) ℝ)
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint (g u)) (modelPoint (g t)) (φ u)
  · show _ = φ t
    exact Manifold.tangentCoordChange_modelSpace (H := ModelProd (EuclideanHalfSpace 2) ℝ)
      ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (modelPoint (g t)) (modelPoint (g t)) (φ t)

end WebPicture

section Map

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*}
  [TopologicalSpace H'] {J' : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N]
  [ChartedSpace H' N]

/-- The oriented framed points of the image of a framed curve under a smooth map are the images of
those of the curve. -/
theorem framedPoints_mapCurve {Φ : M → N} {F : ℝ → TangentBundle J M} {s : Set ℝ}
    (hΦ : ∀ t ∈ s, MDifferentiableAt J J' Φ (F t).proj)
    (hF : ∀ t ∈ s, MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s t)
    (hs : UniqueMDiffOn 𝓘(ℝ, ℝ) s) :
    framedPoints (fun t => tangentMap J J' Φ (F t)) s = tangentPairMap Φ '' framedPoints F s := by
  ext x
  constructor
  · rintro ⟨t, ht, a, b, c, ha, hb, rfl⟩
    refine ⟨_, ⟨t, ht, a, b, c, ha, hb, rfl⟩, ?_⟩
    rw [curveVelocity_tangentMap (hΦ t ht) (hF t ht) (hs t ht)]
    simp [tangentPairMap, tangentMap]
    exact ⟨rfl, rfl⟩
  · rintro ⟨y, ⟨t, ht, a, b, c, ha, hb, rfl⟩, rfl⟩
    refine ⟨t, ht, a, b, c, ha, hb, ?_⟩
    rw [curveVelocity_tangentMap (hΦ t ht) (hF t ht) (hs t ht)]
    simp [tangentPairMap, tangentMap]
    exact ⟨rfl, rfl⟩

/-- The velocity of a curve after a change of the parameter. -/
theorem curveVelocity_reparam {F : ℝ → TangentBundle J M} {s s' : Set ℝ} {τ : ℝ → ℝ} {t τ' : ℝ}
    (hF : MDifferentiableWithinAt 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s (τ t))
    (hτ : HasDerivWithinAt τ τ' s' t) (hm : MapsTo τ s' s)
    (hs : UniqueMDiffWithinAt 𝓘(ℝ, ℝ) s' t) :
    curveVelocity (fun t => F (τ t)) s' t = τ' • curveVelocity F s (τ t) := by
  show mfderivWithin 𝓘(ℝ, ℝ) J ((fun t => (F t).proj) ∘ τ) s' t (1 : ℝ) = _
  rw [mfderivWithin_comp t hF hτ.differentiableWithinAt.mdifferentiableWithinAt hm hs,
    mfderivWithin_eq_fderivWithin]
  show mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s (τ t)
    (fderivWithin ℝ τ s' t (1 : ℝ)) = _
  rw [hτ.hasFDerivWithinAt.fderivWithin hs.uniqueDiffWithinAt]
  show mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s (τ t) ((1 : ℝ) • τ') = _
  rw [one_smul]
  conv_lhs => rw [← mul_one τ']
  exact (mfderivWithin 𝓘(ℝ, ℝ) J (fun t => (F t).proj) s (τ t)).map_smul τ' (1 : ℝ)

end Map

section Surface

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {S' : Type*} [TopologicalSpace S'] [ChartedSpace H' S']
  [IsManifold I' ∞ S']

/-- The image of a framed curve under a smooth map with injective differential is a framed
curve. -/
theorem IsFramedCurve.mapCurve {Φ : S × ℝ → S' × ℝ}
    {F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)} {s : Set ℝ}
    (hΦ : ContMDiff (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) ∞ Φ)
    (hinj : ∀ t ∈ s,
      Function.Injective (mfderiv (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Φ (F t).proj))
    (hs : UniqueMDiffOn 𝓘(ℝ, ℝ) s) (hF : IsFramedCurve F s) :
    IsFramedCurve (fun t => tangentMap (I.prod 𝓘(ℝ, ℝ)) (I'.prod 𝓘(ℝ, ℝ)) Φ (F t)) s := by
  refine ⟨hΦ.comp_contMDiffOn hF.1, (hΦ.continuous_tangentMap (by simp)).comp_continuousOn hF.2.1,
    fun t ht => ?_⟩
  rw [curveVelocity_tangentMap (hΦ.mdifferentiableAt (by simp))
    ((hF.1 t ht).mdifferentiableWithinAt (by simp)) (hs t ht)]
  have h := LinearIndependent.pair_iff.1 (hF.2.2 t ht)
  refine LinearIndependent.pair_iff.2 fun a b hab => h a b (hinj t ht ?_)
  rw [map_add, map_smul, map_smul, map_zero]
  exact hab

end Surface

end Skein
