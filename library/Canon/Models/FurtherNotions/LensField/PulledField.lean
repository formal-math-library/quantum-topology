/-
The Clifford gradient-like field pulled back along a local diffeomorphism.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphMapNhds
import Canon.Lemmas.Manifold.LocalFramePull
import Canon.Models.FloerAnalysis.CliffordGradientCurves
import Mathlib.Analysis.ODE.ExistUnique

/-!
# The Clifford field on other three-manifolds

On an open set where a map to the three-sphere is a local diffeomorphism, the Clifford
gradient-like field is pulled back.  The pulled back field is smooth, its zeros lie over those of
the Clifford field and are standard with them, and its trajectories lie over those of the Clifford
field.

## Main results

* `FurtherNotions.LensField.hasStandardZero`: the zeros.
* `FurtherNotions.LensField.curve_eq`: the trajectories.
* `FurtherNotions.LensField.tendsto_iff`: their limits.
-/

open scoped Manifold ContDiff Topology
open Set Metric Filter Manifold FloerAnalysis FloerAnalysis.CliffordGradient
open FloerAnalysis.SphereVectorField (field)
open HeegaardFloer.IsGeneratorSpinClass (HasStandardZero)

noncomputable section

namespace FurtherNotions.LensField

/-- Euclidean four-space. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The field `w` is the Clifford field seen through `k`, a local diffeomorphism at the points of
the open set `U`. -/
structure IsPulled (k : M → S3) (U : Set M) (w : ∀ q : M, TangentSpace (𝓡 3) q) : Prop where
  /-- The set is open. -/
  isOpen : IsOpen U
  /-- The map is a local diffeomorphism. -/
  isLocalDiffeomorphAt : ∀ q ∈ U, IsLocalDiffeomorphAt (𝓡 3) (𝓡 3) ∞ k q
  /-- The derivative of the map takes the field to that of the sphere. -/
  mfderiv_eq : ∀ q ∈ U, mfderiv (𝓡 3) (𝓡 3) k q (w q) = field V (k q)

namespace IsPulled

variable {k : M → S3} {U : Set M} {w : ∀ q : M, TangentSpace (𝓡 3) q} (h : IsPulled k U w)

include h

/-- The zeros of the field lie over those of the Clifford field. -/
theorem eq_zero_iff {q : M} (hq : q ∈ U) : w q = 0 ↔ field V (k q) = 0 := by
  rw [← h.mfderiv_eq q hq]
  exact ((h.isLocalDiffeomorphAt q hq).mfderivToContinuousLinearEquiv
    (by simp)).map_eq_zero_iff.symm

/-- The velocity in `ℝ⁴` of the image of a trajectory. -/
theorem hasDerivAt {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) {t : ℝ} (ht : γ t ∈ U) :
    HasDerivAt (fun t => (k (γ t) : E4)) (V (k (γ t))) t := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hk := ((h.isLocalDiffeomorphAt _ ht).mdifferentiableAt (by simp)).hasMFDerivAt.comp t (hγ t)
  have h1 := ((contMDiff_coe_sphere (n := 3) (m := ∞) (k (γ t))).mdifferentiableAt
    (by simp)).hasMFDerivAt.comp t hk
  let L : ℝ →L[ℝ] E4 := (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (k (γ t))).comp
    ((mfderiv (𝓡 3) (𝓡 3) k (γ t)).comp ((1 : ℝ →L[ℝ] ℝ).smulRight (w (γ t))))
  have h2 : HasFDerivAt (fun t => (k (γ t) : E4)) L t := hasMFDerivAt_iff_hasFDerivAt.1 h1
  refine h2.hasDerivAt.congr_deriv ?_
  rw [← SphereVectorField.mvfderiv_coe_field inner_V (k (γ t)), ← h.mfderiv_eq _ ht]
  show mvfderiv (𝓡 3) (Subtype.val : S3 → E4) (k (γ t))
    (mfderiv (𝓡 3) (𝓡 3) k (γ t) ((1 : ℝ) • w (γ t))) = _
  rw [one_smul]

/-- **The trajectories** of the field lie over those of the Clifford field. -/
theorem curve_eq {γ : ℝ → M} (hγ : IsMIntegralCurve γ w) {δ : ℝ → S3}
    (hδ : IsMIntegralCurve δ (field V)) {a b : ℝ} (hU : ∀ t ∈ Ioo a b, γ t ∈ U)
    (h0 : (0 : ℝ) ∈ Ioo a b) (he : k (γ 0) = δ 0) {t : ℝ} (ht : t ∈ Ioo a b) : k (γ t) = δ t := by
  have hl : LocallyLipschitzOn (sphere (0 : E4) 1) V :=
    ((contDiff_V.of_le (by simp)).locallyLipschitz).locallyLipschitzOn
  obtain ⟨K, hK⟩ := hl.exists_lipschitzOnWith_of_compact (isCompact_sphere 0 1)
  exact Subtype.ext (ODE_solution_unique_of_mem_Ioo (v := fun _ => V) (K := K)
    (s := fun _ => sphere (0 : E4) 1) (fun _ _ => hK) h0
    (fun t ht => ⟨h.hasDerivAt hγ (hU t ht), (k (γ t)).2⟩)
    (fun t _ => ⟨SphereVectorField.hasDerivAt_coe inner_V hδ t, (δ t).2⟩) (congrArg _ he) ht)

/-- **The limits** of curves that stay in the set, where the map is injective. -/
theorem tendsto_iff (hi : InjOn k U) {γ : ℝ → M} {l : Filter ℝ} (hγ : ∀ᶠ t in l, γ t ∈ U) {a : M}
    (ha : a ∈ U) : Tendsto γ l (𝓝 a) ↔ Tendsto (fun t => k (γ t)) l (𝓝 (k a)) := by
  have hk := h.isLocalDiffeomorphAt a ha
  refine ⟨fun hlim => (hk.contMDiffAt.continuousAt.tendsto).comp hlim,
    fun hlim => tendsto_def.2 fun W hW => ?_⟩
  have h1 : k '' (W ∩ U) ∈ 𝓝 (k a) := by
    rw [← hk.map_nhds_eq']
    exact image_mem_map (inter_mem hW (h.isOpen.mem_nhds ha))
  filter_upwards [hγ, hlim.eventually_mem h1] with t ht ⟨x, hx, hxt⟩
  exact mem_preimage.2 (hi hx.2 ht hxt ▸ hx.1)

/-- A function that is the height of the Clifford field in the set is smooth there and increases
along the field off its zeros. -/
theorem height_increases {f : M → ℝ} (hf : ∀ q ∈ U, f q = height (k q)) {q : M} (hq : q ∈ U) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ f q ∧
      (w q ≠ 0 → 0 < (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) f q (w q))) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hk := h.isLocalDiffeomorphAt q hq
  have he : f =ᶠ[𝓝 q] (height ∘ Subtype.val) ∘ k :=
    eventually_of_mem (h.isOpen.mem_nhds hq) hf
  have hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (height ∘ (Subtype.val : S3 → E4)) :=
    contDiff_height.contMDiff.comp contMDiff_coe_sphere
  refine ⟨((hh _).comp q hk.contMDiffAt).congr_of_eventuallyEq he, fun h0 => ?_⟩
  have h1 := CliffordGradient.height_increases (q := k q) fun h1 => h0 ((h.eq_zero_iff hq).2
    ((SphereVectorField.field_eq_zero_iff (inner_V _)).2 h1))
  rw [← SphereVectorField.mfderiv_comp_field inner_V (k q)
    (contDiff_height.differentiable (by simp) _), ← h.mfderiv_eq q hq] at h1
  rw [he.mfderiv_eq, mfderiv_comp q ((hh _).mdifferentiableAt (by simp))
    (hk.mdifferentiableAt (by simp))]
  exact h1

variable [IsManifold (𝓡 3) ∞ M]

/-- **The trajectories with a given limit** lie over those of the Clifford field with the limit
below. -/
theorem exists_curve_iff [T2Space M] [CompactSpace M] (hi : InjOn k U)
    (hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)))
    {l : Filter ℝ} {q a : M} (ha : a ∈ U) (hl : ∀ γ : ℝ → M, IsMIntegralCurve γ w → γ 0 = q →
      ∀ᶠ t in l, ∃ x y, (0 : ℝ) ∈ Ioo x y ∧ t ∈ Ioo x y ∧ ∀ s ∈ Ioo x y, γ s ∈ U) :
    (∃ γ : ℝ → M, IsMIntegralCurve γ w ∧ γ 0 = q ∧ Tendsto γ l (𝓝 a)) ↔
      ∃ δ : ℝ → S3, IsMIntegralCurve δ (field V) ∧ δ 0 = k q ∧ Tendsto δ l (𝓝 (k a)) := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have : CompactSpace S3 := isCompact_iff_compactSpace.1 (isCompact_sphere 0 1)
  have key : ∀ (γ : ℝ → M) (δ : ℝ → S3), IsMIntegralCurve γ w → γ 0 = q →
      IsMIntegralCurve δ (field V) → δ 0 = k q →
        (Tendsto γ l (𝓝 a) ↔ Tendsto δ l (𝓝 (k a))) := fun γ δ hγ hγ0 hδ hδ0 => by
    have hl := hl γ hγ hγ0
    rw [h.tendsto_iff hi (hl.mono fun t ⟨x, y, _, ht, hs⟩ => hs t ht) ha]
    exact tendsto_congr' (hl.mono fun t ⟨x, y, h0, ht, hs⟩ =>
      h.curve_eq hγ hδ hs h0 ((congrArg k hγ0).trans hδ0.symm) ht)
  constructor
  · rintro ⟨γ, hγ, hγ0, hlim⟩
    obtain ⟨δ, hδ0, hδ⟩ := exists_isMIntegralCurve_of_compactSpace
      ((SphereVectorField.contMDiff_field inner_V contDiff_V).of_le (by simp)) (k q)
    exact ⟨δ, hδ, hδ0, (key γ δ hγ hγ0 hδ hδ0).1 hlim⟩
  · rintro ⟨δ, hδ, hδ0, hlim⟩
    obtain ⟨γ, hγ0, hγ⟩ := exists_isMIntegralCurve_of_compactSpace (hw.of_le (by simp)) q
    exact ⟨γ, hγ, hγ0, (key γ δ hγ hγ0 hδ hδ0).2 hlim⟩

/-- The field is smooth. -/
theorem contMDiffAt {q : M} (hq : q ∈ U) : ContMDiffAt (𝓡 3) (𝓡 3).tangent ∞
    (fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M)) q := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  have hk := h.isLocalDiffeomorphAt q hq
  refine (ContMDiffAt.mpullback_vectorField_preimage
    (SphereVectorField.contMDiff_field inner_V contDiff_V (k q)) hk.contMDiffAt
    ⟨hk.mfderivToContinuousLinearEquiv (by simp), rfl⟩ (by simp)).congr_of_eventuallyEq ?_
  filter_upwards [h.isOpen.mem_nhds hq] with x hx
  have hx' := h.isLocalDiffeomorphAt x hx
  refine congrArg (Bundle.TotalSpace.mk x) ((hx'.mfderivToContinuousLinearEquiv
    (by simp)).injective ?_)
  exact (h.mfderiv_eq x hx).trans (hx'.mfderiv_mpullback _).symm

/-- **A standard zero** of the Clifford field is one of the field over it. -/
theorem hasStandardZero {q : M} (hq : q ∈ U) {n : ℕ} (hn : HasStandardZero (field V) (k q) n) :
    HasStandardZero w q n := by
  have := Fact.mk (@finrank_euclideanSpace_fin ℝ _ (3 + 1))
  obtain ⟨e, he, hqe, he0, hlin⟩ := hn
  obtain ⟨Φ, hx, hΦ⟩ := h.isLocalDiffeomorphAt q hq
  let χ := (Φ.toOpenPartialHomeomorph.restrOpen U h.isOpen).trans e
  have hχ : ∀ x ∈ χ.source, x ∈ U ∧ k x ∈ e.source ∧ χ x = e (k x) := fun x hx => by
    have h1 : k x = Φ x := hΦ hx.1.1
    exact ⟨hx.1.2, h1 ▸ hx.2, congrArg e h1.symm⟩
  have hqχ : q ∈ χ.source := ⟨⟨hx, hq⟩, (congrArg (· ∈ e.source) (hΦ hx)).mp hqe⟩
  refine ⟨χ, χ.mem_maximalAtlas_of_contMDiffOn ?_ ?_, hqχ, (hχ q hqχ).2.2.trans he0,
    fun x hx => ?_⟩
  · exact (contMDiffOn_of_mem_maximalAtlas he).comp
      (Φ.contMDiffOn_toFun.mono fun x hx => hx.1.1) fun x hx => hx.2
  · exact Φ.contMDiffOn_invFun.comp ((contMDiffOn_symm_of_mem_maximalAtlas he).mono
      fun x hx => hx.1) fun x hx => hx.2.1
  · obtain ⟨hU, hke, hχx⟩ := hχ x hx
    have hk := h.isLocalDiffeomorphAt x hU
    have hd : mfderiv (𝓡 3) (𝓡 3) χ x = mfderiv (𝓡 3) (𝓡 3) (e ∘ k) x :=
      Filter.EventuallyEq.mfderiv_eq (by
        filter_upwards [χ.open_source.mem_nhds hx] with y hy
        exact (hχ y hy).2.2)
    rw [hχx, ← hlin _ hke, hd, mfderiv_comp x
      ((contMDiffOn_of_mem_maximalAtlas he).contMDiffAt (e.open_source.mem_nhds hke)
        |>.mdifferentiableAt (by simp)) (hk.mdifferentiableAt (by simp)),
      ← h.mfderiv_eq x hU]
    rfl

end IsPulled

end FurtherNotions.LensField

end
