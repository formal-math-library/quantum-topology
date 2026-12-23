/-
The sign of straight coordinates against the orientation of the seam.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.ClusterLimit.SeamChart
import Canon.Lemmas.QuantisationTheory.BVBFV.CrossPropagator.ChartPairs
import Canon.Lemmas.QuantisationTheory.BVBFV.ImageCharge.FluxSign

/-!
# The sign of straight coordinates against the orientation of the seam

On the seam, oriented as the boundary of the piece at positive height, outward normal first, the
chart of the seam has the sign opposite to that of straight coordinates of the glued manifold.

## Main results

* `QuantisationTheory.BVBFV.CrossPropagator.seamParameterSign_eq_neg_straightSign`
-/

open Metric Set Filter Function Module AngularForm
open scoped Manifold ContDiff Topology
open Manifold
open _root_.BVBFV (PolarisedManifold)
open QuantisationTheory.BVBFV.ClusterLimit
open QuantisationTheory.BVBFV.SeamRegularisation (IsSeamCollar)

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV.CrossPropagator

variable {n N : ℕ} {Q P : PolarisedManifold (n + 1)}
  (A : AngularForm.Data (𝓡∂ (n + 2)) P.M N)
  {S : Type} [TopologicalSpace S] [ChartedSpace (SeamVector (n + 1)) S]
  [IsManifold (𝓡 (n + 1)) ∞ S] {seam : S → P.M} {V : Set P.M} {B : S × ℝ → P.M} {p : P.M → S}
  {t : P.M → ℝ} {δ : ℝ}

/-- **The two signs are opposite.** -/
theorem seamParameterSign_eq_neg_straightSign (hC : IsSeamCollar (k := n + 1) seam V B p t δ)
    (hAo : A.orientation = P.orientation) {f : Q.M → P.M}
    (hf : ContMDiff (𝓡∂ (n + 2)) (𝓡∂ (n + 2)) ∞ f)
    (hfo : Q.orientation.Preserves P.orientation f) {k : S → Q.N}
    (hk : ContMDiff (𝓡 (n + 1)) (𝓡 (n + 1)) ∞ k) {oS : Manifold.Orientation (𝓡 (n + 1)) S}
    (hko : oS.Preserves Q.boundaryOrientation k) (hseam : ∀ s, f (Q.incl (k s)) = seam s)
    {s₀ : S} {a : SeamVector (n + 1)} (ha : a ∈ (extChartAt (𝓡 (n + 1)) s₀).target)
    (hpos : 0 < mvfderiv (𝓡∂ (n + 2)) (t ∘ f)
      (Q.incl (k ((extChartAt (𝓡 (n + 1)) s₀).symm a))) (EuclideanSpace.single 0 1))
    (hnear : ∀ᶠ y in 𝓝 (Q.incl (k ((extChartAt (𝓡 (n + 1)) s₀).symm a))),
      (𝓡∂ (n + 2)).IsBoundaryPoint y → t (f y) = 0)
    {y₀ : P.M} {ψ : Coord (n + 2) → Coord (n + 2)} {U : Set (Coord (n + 2))} (hU : IsOpen U)
    (hUa : seamInclusion a ∈ U) (hψ : ∀ u ∈ U, DifferentiableAt ℝ ψ u)
    (hinj : Injective (fderiv ℝ ψ (seamInclusion a)))
    (hψt : MapsTo ψ U (extChartAt (𝓡∂ (n + 2)) y₀).target)
    (hψB : ∀ u ∈ U, (extChartAt (𝓡∂ (n + 2)) y₀).symm (ψ u) =
      B ((extChartAt (𝓡 (n + 1)) s₀).symm (horizontal u), u 0)) :
    seamParameterSign oS s₀ id a = -straightSign A y₀ ψ (seamInclusion a) := by
  set I := 𝓡∂ (n + 2)
  set e := extChartAt I y₀
  set e₀ := extChartAt (𝓡 (n + 1)) s₀
  set s := e₀.symm a
  set x := seam s
  have hδ : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_neg_of_pos hC.pos, hC.pos⟩
  have hxa : e.symm (ψ (seamInclusion a)) = x := by
    rw [hψB _ hUa, horizontal_seamInclusion, seamInclusion_zero, hC.param_zero]
  have hd := hψ _ hUa
  set D := collarTangent y₀ ψ (seamInclusion a)
  have hγ : HasMFDerivAt 𝓘(ℝ, Coord (n + 2)) I (e.symm ∘ ψ) (seamInclusion a) D :=
    (hasMFDerivWithinAt_collarPoint (S := U) (hψt hUa) hd fun z hz =>
      extChartAt_target_subset_range y₀ (hψt hz)).hasMFDerivAt (hU.mem_nhds hUa)
  set T := tangentCoordChange I y₀ (e.symm (ψ (seamInclusion a))) (e.symm (ψ (seamInclusion a)))
  have hT : LinearMap.det T.toLinearMap ≠ 0 :=
    Manifold.det_tangentCoordChange_ne_zero' I (e.map_target (hψt hUa))
      (mem_extChartAt_source _)
  set F := fderiv ℝ ψ (seamInclusion a)
  have hF : LinearMap.det F.toLinearMap ≠ 0 :=
    (LinearEquiv.isUnit_det' (LinearEquiv.ofInjectiveEndo F.toLinearMap hinj)).ne_zero
  have hDdet : D.toLinearMap.det = LinearMap.det T.toLinearMap * LinearMap.det F.toLinearMap :=
    LinearMap.det_comp T.toLinearMap F.toLinearMap
  have hD : Injective D :=
    (LinearMap.equivOfDetNeZero D.toLinearMap (hDdet ▸ mul_ne_zero hT hF)).injective
  have hDt : ∀ v, mvfderiv I t (f (Q.incl (k s))) (D v) = 1 * v 0 := fun v => by
    rw [hseam, one_mul]
    have h1 := (hC.contMDiff_height.mdifferentiableAt (by simp)
      (x := e.symm (ψ (seamInclusion a)))).hasMFDerivAt.comp (seamInclusion a) hγ
    have h2 : t ∘ (e.symm ∘ ψ) =ᶠ[𝓝 (seamInclusion a)] fun u => u 0 := by
      have h0 : ∀ᶠ u in 𝓝 (seamInclusion a : Coord (n + 2)), u 0 ∈ Ioo (-δ) δ :=
        (EuclideanSpace.proj (0 : Fin (n + 2))).continuous.continuousAt.preimage_mem_nhds
          (isOpen_Ioo.mem_nhds (by simpa using hδ))
      filter_upwards [h0, hU.mem_nhds hUa] with u hu hu'
      show t (e.symm (ψ u)) = u 0
      rw [hψB u hu']
      exact (hC.param_mem _ ⟨mem_univ _, hu⟩).2.2
    have h5 : HasMFDerivAt 𝓘(ℝ, Coord (n + 2)) 𝓘(ℝ) (fun u : Coord (n + 2) => u 0)
        (seamInclusion a) (EuclideanSpace.proj (0 : Fin (n + 2))) :=
      (EuclideanSpace.proj (0 : Fin (n + 2)) : Coord (n + 2) →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt
    have h3 := (h1.congr_of_eventuallyEq h2.symm).mfderiv.symm.trans h5.mfderiv
    have h4 := DFunLike.congr_fun h3 v
    rw [hxa] at h4
    exact h4
  -- the frame of the boundary
  set σ : SeamVector (n + 1) → S := seamParameterPoint s₀ id
  have hσ : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) σ a :=
    ((contMDiffOn_extChartAt_symm s₀).contMDiffAt
      ((isOpen_extChartAt_target (I := 𝓡 (n + 1)) s₀).mem_nhds ha)).mdifferentiableAt
        (show (∞ : WithTop ℕ∞) ≠ 0 by simp)
  have hkd : MDifferentiableAt (𝓡 (n + 1)) (𝓡 (n + 1)) (k ∘ σ) a :=
    (hk.mdifferentiableAt (by simp)).comp a hσ
  have hincl : MDifferentiableAt (𝓡 (n + 1)) I Q.incl (k (σ a)) :=
    Q.smooth_incl.mdifferentiableAt (by simp)
  have hchain : ∀ v, mfderiv I I f (Q.incl (k s)) (mfderiv (𝓡 (n + 1)) I Q.incl (k s)
      (mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (k ∘ σ) a v)) = D (seamInclusion v) := fun v => by
    have h1 : HasMFDerivAt (𝓡 (n + 1)) I ((e.symm ∘ ψ) ∘ seamInclusion) a
        (D.comp seamInclusion) := hγ.comp a seamInclusion.hasFDerivAt.hasMFDerivAt
    have h2 : (f ∘ Q.incl) ∘ (k ∘ σ) =ᶠ[𝓝 a] (e.symm ∘ ψ) ∘ seamInclusion := by
      filter_upwards [(hU.preimage seamInclusion.continuous).mem_nhds hUa] with b hb
      show f (Q.incl (k (e₀.symm b))) = e.symm (ψ (seamInclusion b))
      rw [hψB _ hb, horizontal_seamInclusion, seamInclusion_zero, hC.param_zero, hseam]
    have h3 := (((hf.mdifferentiableAt (by simp)).hasMFDerivAt.comp _ hincl.hasMFDerivAt).comp a
      hkd.hasMFDerivAt).congr_of_eventuallyEq h2.symm
    exact DFunLike.congr_fun (h3.mfderiv.symm.trans h1.mfderiv) v
  set K : SeamVector (n + 1) →L[ℝ] SeamVector (n + 1) :=
    mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (k ∘ σ) a
  have hKi : Injective K := fun v w hvw => by
    have hv := hchain v
    rw [show mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (k ∘ σ) a v =
      mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (k ∘ σ) a w from hvw, hchain w] at hv
    simpa [horizontal_seamInclusion] using congrArg horizontal (hD hv).symm
  set b : Basis (Fin (finrank ℝ (SeamVector (n + 1)))) ℝ (TangentSpace (𝓡 (n + 1)) (k s)) :=
    (((stdBasis (n + 1)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))).symm).map
      (LinearEquiv.ofInjectiveEndo K.toLinearMap hKi) : Basis _ ℝ (SeamVector (n + 1)))
  have hb : ∀ i, b i = mfderiv (𝓡 (n + 1)) (𝓡 (n + 1)) (k ∘ σ) a
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) 1) := fun i => by
    show K (((stdBasis (n + 1)).reindex
      (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := n + 1))).symm) i) = K _
    congr 1
    simp [stdBasis]
  have hsign : seamParameterSign oS s₀ id a = frameSign (Q.boundaryOrientation.toFun (k s)) ⇑b := by
    rw [seamParameterSign, ← (frameSign_mfderiv_of_preservesAt (hko _)).2]
    refine congrArg _ (funext fun i => ?_)
    rw [hb, mfderiv_comp a (hk.mdifferentiableAt (by simp)) hσ]
    rfl
  rw [hsign, frameSign_boundary_coordinates hf (hfo _) hC.contMDiff_height (c := 1)
    (by simpa using hpos) hnear hD hDt b fun i => by rw [hb]; exact hchain _]
  have hcs : frameSign (P.orientation.toFun (f (Q.incl (k s)))) (fun i =>
      (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin i) (1 : ℝ) :
        EuclideanSpace ℝ (Fin (n + 2)))) = A.chartSign (e.symm (ψ (seamInclusion a))) := by
    rw [hxa, hseam, AngularForm.Data.chartSign, hAo]
  rw [hcs, straightSign, Data.signIn, toCentre, neg_mul, hDdet]
  show -(_ * A.chartSign _) = -(A.chartSign _ *
    (|LinearMap.det T.toLinearMap| / LinearMap.det T.toLinearMap) *
      (|LinearMap.det F.toLinearMap| / LinearMap.det F.toLinearMap))
  have habs : ∀ d : ℝ, d ≠ 0 → d / |d| = |d| / d := fun d hd => by
    rcases hd.lt_or_gt with h | h
    · rw [abs_of_neg h, div_neg, neg_div]
    · rw [abs_of_pos h]
  rw [abs_mul, ← div_mul_div_comm, habs _ hT, habs _ hF]
  ring

end QuantisationTheory.BVBFV.CrossPropagator

end
