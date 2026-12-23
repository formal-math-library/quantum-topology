/-
Spectral flow of continuous families of self-adjoint operators with compact resolvent.
-/
import Canon.Lemmas.Analysis.SelfAdjointWindow
import Canon.Lemmas.SpectralFlow.CompactResolvent.Basic
import Canon.Lemmas.SpectralFlow.DirectSum
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Topology.UnitInterval

/-!
# Spectral flow of families of operators with compact resolvent

For a family `T t` of self-adjoint operators with compact resolvent and one domain `X`, which is
continuous for the norm of operators from `X` to `𝓗`, the compact self-adjoint operators
`j (T t - c j)⁻¹` are continuous for the operator norm wherever `c` is no eigenvalue, and they
have the eigenvectors of `T t`, for the eigenvalues `(μ - c)⁻¹`.  A window `[x, y]` of `T t`
above `c` is the window `[(y - c)⁻¹, (x - c)⁻¹]` of the compact operator, which stays away from
zero; so the stability of windows of bounded self-adjoint operators gives gap levels, and every
compact interval has a spectral flow.

## Main results

* `SpectralFlow.eigenspace_range_prod`: eigenspaces of an operator given by its graph.
* `SpectralFlow.CompactResolvent.isGapLevel`: a level off the eigenvalues is a gap level.
* `SpectralFlow.CompactResolvent.exists_isSpectralFlow`: the spectral flow exists.
-/

open Module Filter Topology Set
open scoped RealInnerProductSpace

noncomputable section

namespace SpectralFlow

/-- The eigenspaces of the partially defined operator whose graph is the range of `(f, g)`, for
injective `f`, are the images under `f` of the kernels of `g - μ f`. -/
theorem eigenspace_range_prod {W V : Type*} [AddCommGroup W] [Module ℝ W] [AddCommGroup V]
    [Module ℝ V] (f g : W →ₗ[ℝ] V) (hf : Function.Injective f) (μ : ℝ) :
    eigenspace (LinearMap.range (f.prod g)).toLinearPMap μ =
      (LinearMap.ker (g - μ • f)).map f := by
  have hg : ∀ p ∈ LinearMap.range (f.prod g), p.1 = 0 → p.2 = 0 := by
    rintro _ ⟨w, rfl⟩ hw
    simp only [LinearMap.prod_apply, Function.prod_apply] at hw ⊢
    rw [hf (hw.trans (map_zero f).symm), map_zero]
  ext x
  rw [mem_eigenspace]
  constructor
  · rintro ⟨hx, he⟩
    obtain ⟨w, hw⟩ := Submodule.mem_graph_toLinearPMap hg ⟨x, hx⟩
    simp only [LinearMap.prod_apply, Function.prod_apply, Prod.mk.injEq] at hw
    refine ⟨w, ?_, hw.1⟩
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply]
    exact sub_eq_zero.mpr ((hw.2.trans he).trans (by rw [hw.1]))
  · rintro ⟨w, hw, rfl⟩
    have hx : f w ∈ (LinearMap.range (f.prod g)).toLinearPMap.domain :=
      ⟨_, ⟨w, rfl⟩, rfl⟩
    refine ⟨hx, ?_⟩
    obtain ⟨w', hw'⟩ := Submodule.mem_graph_toLinearPMap hg ⟨f w, hx⟩
    simp only [LinearMap.prod_apply, Function.prod_apply, Prod.mk.injEq] at hw'
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
      sub_eq_zero] at hw
    exact (hw'.2.symm.trans (congrArg g (hf hw'.1))).trans hw

namespace CompactResolvent

variable {X 𝓗 : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗]

/-- The operator as a partially defined operator in `𝓗`, with domain the range of `j`. -/
def toPMap (j T : X →L[ℝ] 𝓗) : 𝓗 →ₗ.[ℝ] 𝓗 :=
  (LinearMap.range ((j : X →ₗ[ℝ] 𝓗).prod (T : X →ₗ[ℝ] 𝓗))).toLinearPMap

/-- The operator `j ∘ (T - c j)⁻¹`, junk unless the shift is bijective. -/
def resolventMap (j T : X →L[ℝ] 𝓗) (c : ℝ) : 𝓗 →L[ℝ] 𝓗 :=
  j ∘L ContinuousLinearMap.inverse (T - c • j)

variable {j T : X →L[ℝ] 𝓗}

/-- Eigenspaces of the partially defined operator. -/
theorem eigenspace_toPMap (hj : Function.Injective j) (μ : ℝ) :
    eigenspace (toPMap j T) μ =
      (LinearMap.ker ((T : X →ₗ[ℝ] 𝓗) - μ • (j : X →ₗ[ℝ] 𝓗))).map (j : X →ₗ[ℝ] 𝓗) :=
  eigenspace_range_prod _ _ hj μ

/-- A number is an eigenvalue exactly if the shift is not injective. -/
theorem eigenspace_toPMap_eq_bot_iff (hj : Function.Injective j) {μ : ℝ} :
    eigenspace (toPMap j T) μ = ⊥ ↔ Function.Injective (T - μ • j) := by
  rw [eigenspace_toPMap hj, ← Submodule.map_bot (j : X →ₗ[ℝ] 𝓗),
    (Submodule.map_injective_of_injective (f := (j : X →ₗ[ℝ] 𝓗)) hj).eq_iff, LinearMap.ker_eq_bot]
  rfl

variable [CompleteSpace X] [CompleteSpace 𝓗]

/-- The value of the resolvent map on an image of the shifted operator. -/
theorem resolventMap_apply_sub {c : ℝ} (hc : Function.Bijective (T - c • j)) (a : X) :
    resolventMap j T c ((T - c • j) a) = j a := by
  have he : T - c • j = (equivOfBijective hc : X →L[ℝ] 𝓗) := by ext x; rfl
  rw [resolventMap, ContinuousLinearMap.comp_apply, he, ContinuousLinearMap.inverse_equiv]
  exact congrArg j ((equivOfBijective hc).symm_apply_apply a)

omit [CompleteSpace X] [CompleteSpace 𝓗] in
/-- The resolvent map is compact. -/
theorem isCompactOperator_resolventMap (h : CompactResolvent j T) (c : ℝ) :
    IsCompactOperator (resolventMap j T c) :=
  h.isCompactOperator.comp_clm _

/-- The resolvent map is self-adjoint. -/
theorem isSelfAdjoint_resolventMap (h : CompactResolvent j T) {c : ℝ}
    (hc : Function.Bijective (T - c • j)) : IsSelfAdjoint (resolventMap j T c) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric]
  intro v w
  obtain ⟨a, rfl⟩ := hc.2 v
  obtain ⟨b, rfl⟩ := hc.2 w
  simp only [ContinuousLinearMap.coe_coe, resolventMap_apply_sub hc]
  exact (h.symm_sub_smul c a b).symm

/-- The eigenvectors of the resolvent map for `(μ - c)⁻¹` are those of the operator for `μ`. -/
theorem eigenspace_resolventMap (h : CompactResolvent j T) {c μ : ℝ}
    (hc : Function.Bijective (T - c • j)) (hμ : μ ≠ c) :
    End.eigenspace (resolventMap j T c : End ℝ 𝓗) (μ - c)⁻¹ = eigenspace (toPMap j T) μ := by
  have hne : μ - c ≠ 0 := sub_ne_zero.mpr hμ
  rw [eigenspace_toPMap h.injective]
  ext v
  rw [End.mem_eigenspace_iff, Submodule.mem_map]
  simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, sub_eq_zero]
  constructor
  · intro hv
    obtain ⟨a, ha⟩ := hc.2 v
    rw [← ha, resolventMap_apply_sub hc, ha] at hv
    refine ⟨(μ - c) • a, ?_, by rw [map_smul, hv, smul_inv_smul₀ hne]⟩
    rw [map_smul, map_smul, hv, smul_inv_smul₀ hne]
    simp only [_root_.sub_apply, _root_.smul_apply] at ha
    rw [sub_eq_iff_eq_add] at ha
    rw [ha, smul_add, smul_smul, hv, smul_smul, ← add_smul]
    congr 1
    field_simp
    ring
  · rintro ⟨a, ha, rfl⟩
    have h1 : (T - c • j) ((μ - c)⁻¹ • a) = j a := by
      rw [map_smul, _root_.sub_apply, _root_.smul_apply, ha, ← sub_smul, inv_smul_smul₀ hne]
    conv_lhs => rw [← h1]
    rw [resolventMap_apply_sub hc, map_smul]

/-- Away from zero the spectrum of the resolvent map consists of the `(μ - c)⁻¹` for the
eigenvalues `μ`. -/
theorem not_injective_of_mem_spectrum (h : CompactResolvent j T) {c μ : ℝ}
    (hc : Function.Bijective (T - c • j)) (hμ : μ ≠ c)
    (hσ : (μ - c)⁻¹ ∈ spectrum ℝ (resolventMap j T c)) : ¬ Function.Injective (T - μ • j) := by
  intro hinj
  rw [← eigenspace_toPMap_eq_bot_iff h.injective, ← eigenspace_resolventMap h hc hμ] at hinj
  exact ((isCompactOperator_resolventMap h c).hasEigenvalue_iff_mem_spectrum
    (inv_ne_zero (sub_ne_zero.mpr hμ))).mpr hσ hinj

/-- A number of the spectrum of the resolvent map is not reached by a shift without kernel. -/
theorem notMem_spectrum_resolventMap (h : CompactResolvent j T) {c μ : ℝ}
    (hc : Function.Bijective (T - c • j)) (hμ : μ ≠ c)
    (hinj : Function.Injective (T - μ • j)) :
    (μ - c)⁻¹ ∉ spectrum ℝ (resolventMap j T c) :=
  fun hσ => h.not_injective_of_mem_spectrum hc hμ hσ hinj

omit [InnerProductSpace ℝ 𝓗] [NormedAddCommGroup 𝓗] [NormedAddCommGroup X] in
/-- The image of a window above `c` under `μ ↦ (μ - c)⁻¹`. -/
theorem image_inv_sub_Icc {c x y : ℝ} (hcx : c < x) (hcy : c < y) :
    (fun μ => (μ - c)⁻¹) '' Icc x y = Icc (y - c)⁻¹ (x - c)⁻¹ := by
  ext ν
  constructor
  · rintro ⟨μ, hμ, rfl⟩
    exact ⟨inv_anti₀ (by linarith [hμ.1]) (by linarith [hμ.2]),
      inv_anti₀ (by linarith) (by linarith [hμ.1])⟩
  · intro hν
    have hνpos : 0 < ν := lt_of_lt_of_le (inv_pos.mpr (by linarith)) hν.1
    refine ⟨c + ν⁻¹, ⟨?_, ?_⟩, by simp⟩
    · have := inv_anti₀ hνpos hν.2
      rw [inv_inv] at this
      linarith
    · have := inv_anti₀ (inv_pos.mpr (by linarith : (0 : ℝ) < y - c)) hν.1
      rw [inv_inv] at this
      linarith

/-- The spectral subspace of a window above `c`, read from the resolvent map. -/
theorem spectralSubspace_eq_iSup (h : CompactResolvent j T) {c x y : ℝ}
    (hc : Function.Bijective (T - c • j)) (hcx : c < x) (hcy : c < y) :
    spectralSubspace (toPMap j T) (Icc x y) =
      ⨆ ν ∈ Icc (y - c)⁻¹ (x - c)⁻¹, End.eigenspace (resolventMap j T c : End ℝ 𝓗) ν := by
  rw [← image_inv_sub_Icc hcx hcy, iSup_image]
  refine iSup_congr fun μ => iSup_congr fun hμ => ?_
  exact (eigenspace_resolventMap h hc (ne_of_gt (hcx.trans_le hμ.1))).symm

/-- Only finitely many spectral values of the resolvent map lie in the window of `[x, y]`. -/
theorem finite_spectrum_window (h : CompactResolvent j T) {c x y : ℝ}
    (hc : Function.Bijective (T - c • j)) (hcx : c < x) (hcy : c < y) :
    {ν : ℝ | ν ∈ Icc (y - c)⁻¹ (x - c)⁻¹ ∧ ν ∈ spectrum ℝ (resolventMap j T c)}.Finite := by
  refine ((h.finite_eigenvalues x y).image fun μ => (μ - c)⁻¹).subset ?_
  rintro ν ⟨hν, hσ⟩
  rw [← image_inv_sub_Icc hcx hcy] at hν
  obtain ⟨μ, hμ, rfl⟩ := hν
  exact ⟨μ, ⟨hμ, h.not_injective_of_mem_spectrum hc (ne_of_gt (hcx.trans_le hμ.1)) hσ⟩, rfl⟩

omit [CompleteSpace X] in
/-- The eigenspaces of the resolvent map in the window of `[x, y]` are finite-dimensional. -/
theorem finiteDimensional_eigenspace_window (h : CompactResolvent j T) {c x y : ℝ}
    (hcx : c < x) (hcy : c < y) {ν : ℝ} (hν : ν ∈ Icc (y - c)⁻¹ (x - c)⁻¹) :
    FiniteDimensional ℝ (End.eigenspace (resolventMap j T c : End ℝ 𝓗) ν) := by
  rw [← image_inv_sub_Icc hcx hcy] at hν
  obtain ⟨μ, hμ, rfl⟩ := hν
  exact ContinuousLinearMap.finite_dimensional_eigenspace (isCompactOperator_resolventMap h c) _
    (inv_ne_zero (sub_ne_zero.mpr (ne_of_gt (hcx.trans_le hμ.1))))

/-- A shift without kernel exists below every bound. -/
theorem exists_lt_injective (h : CompactResolvent j T) (b : ℝ) :
    ∃ c < b, Function.Injective (T - c • j) := by
  obtain ⟨c, hc, hcn⟩ := (Icc_infinite (by linarith : b - 2 < b - 1)).exists_notMem_finite
    (h.finite_eigenvalues (b - 2) (b - 1))
  exact ⟨c, by linarith [hc.2], not_not.mp fun hn => hcn ⟨hc, hn⟩⟩

/-- Every window has a finite-dimensional spectral subspace. -/
theorem finiteDimensional_spectralSubspace (h : CompactResolvent j T) (x y : ℝ) :
    FiniteDimensional ℝ (spectralSubspace (toPMap j T) (Icc x y)) := by
  obtain ⟨c, hcm, hc⟩ := h.exists_lt_injective (min x y)
  have hcx : c < x := hcm.trans_le (min_le_left _ _)
  have hcy : c < y := hcm.trans_le (min_le_right _ _)
  have hcb := h.bijective_of_injective hc
  rw [h.spectralSubspace_eq_iSup hcb hcx hcy]
  exact ContinuousLinearMap.finiteDimensional_iSup_eigenspace (h.finite_spectrum_window hcb hcx hcy)
    fun ν hν => h.finiteDimensional_eigenspace_window hcx hcy hν

/-- Near an operator with a bijective shift, that shift stays bijective and the resolvent map
moves continuously. -/
theorem eventually_bijective_and_tendsto {ι : Type*} {l : Filter ι} {F : ι → X →L[ℝ] 𝓗}
    (hF : Tendsto F l (𝓝 T)) {c : ℝ} (hc : Function.Bijective (T - c • j)) :
    (∀ᶠ i in l, Function.Bijective (F i - c • j)) ∧
      Tendsto (fun i => resolventMap j (F i) c) l (𝓝 (resolventMap j T c)) := by
  have hsub : Tendsto (fun i => F i - c • j) l (𝓝 (T - c • j)) := hF.sub_const _
  have he : T - c • j = (equivOfBijective hc : X →L[ℝ] 𝓗) := by ext x; rfl
  rw [he] at hsub
  constructor
  · filter_upwards [hsub.eventually (equivOfBijective hc).nhds] with i ⟨f, hf⟩
    rw [← hf]
    exact f.bijective
  · have hinv : Tendsto (fun i => ContinuousLinearMap.inverse (F i - c • j)) l
        (𝓝 (ContinuousLinearMap.inverse (T - c • j))) := by
      rw [he]
      exact ((contDiffAt_map_inverse (n := 0) (equivOfBijective hc)).continuousAt.tendsto).comp
        hsub
    exact ((ContinuousLinearMap.compL ℝ 𝓗 X 𝓗 j).continuous.tendsto _).comp hinv

/-- Shifts without kernel stay so for nearby operators. -/
theorem eventually_injective (h : CompactResolvent j T) {ι : Type*} {l : Filter ι}
    {F : ι → X →L[ℝ] 𝓗} (hF : Tendsto F l (𝓝 T)) {c : ℝ}
    (hc : Function.Injective (T - c • j)) : ∀ᶠ i in l, Function.Injective (F i - c • j) :=
  (eventually_bijective_and_tendsto hF (h.bijective_of_injective hc)).1.mono fun _ hi => hi.1

/-- **Stability of windows**: the number of eigenvalues in `[x, y]` is locally constant when
`x` and `y` are no eigenvalues. -/
theorem eventually_eigenCount_eq (h : CompactResolvent j T) {ι : Type*} {l : Filter ι}
    {F : ι → X →L[ℝ] 𝓗} (hF : Tendsto F l (𝓝 T)) (hFc : ∀ᶠ i in l, CompactResolvent j (F i))
    {x y : ℝ} (hx : Function.Injective (T - x • j)) (hy : Function.Injective (T - y • j)) :
    ∀ᶠ i in l, eigenCount (toPMap j (F i)) (Icc x y) = eigenCount (toPMap j T) (Icc x y) := by
  rcases lt_trichotomy y x with hyx | rfl | hxy
  · exact .of_forall fun i => by
      have he : ∀ S : 𝓗 →ₗ.[ℝ] 𝓗, spectralSubspace S (Icc x y) = ⊥ := fun S =>
        eq_bot_iff.mpr (iSup₂_le fun μ hμ => absurd (hμ.1.trans hμ.2) (not_le.mpr hyx))
      rw [eigenCount, eigenCount, he, he]
  · filter_upwards [h.eventually_injective hF hx] with i hi
    unfold eigenCount
    rw [spectralSubspace_Icc_self, spectralSubspace_Icc_self,
      (eigenspace_toPMap_eq_bot_iff h.injective).mpr hx,
      (eigenspace_toPMap_eq_bot_iff h.injective).mpr hi]
  obtain ⟨c, hcx, hc⟩ := h.exists_lt_injective x
  have hcb := h.bijective_of_injective hc
  have hcy : c < y := hcx.trans hxy
  obtain ⟨hev, hlim⟩ := eventually_bijective_and_tendsto hF hcb
  obtain ⟨η, hη, hstab⟩ := ContinuousLinearMap.exists_pos_forall_finrank_iSup_eigenspace_eq
    (h.isSelfAdjoint_resolventMap hcb)
    (inv_strictAnti₀ (sub_pos.mpr hcx) (by linarith) : (y - c)⁻¹ < (x - c)⁻¹)
    (h.notMem_spectrum_resolventMap hcb (ne_of_gt hcy) hy)
    (h.notMem_spectrum_resolventMap hcb (ne_of_gt hcx) hx)
    (h.finite_spectrum_window hcb hcx hcy)
    (fun ν hν => h.finiteDimensional_eigenspace_window hcx hcy hν)
  filter_upwards [hev, hlim.eventually (Metric.ball_mem_nhds _ hη), hFc,
    h.eventually_injective hF hx, h.eventually_injective hF hy] with i hib hid hic hix hiy
  unfold eigenCount
  rw [h.spectralSubspace_eq_iSup hcb hcx hcy, hic.spectralSubspace_eq_iSup hib hcx hcy]
  exact hstab _ (hic.isSelfAdjoint_resolventMap hib) (by rwa [← dist_eq_norm])
    (hic.notMem_spectrum_resolventMap hib (ne_of_gt hcy) hiy)
    (hic.notMem_spectrum_resolventMap hib (ne_of_gt hcx) hix)
    (hic.finite_spectrum_window hib hcx hcy)
    (fun ν hν => hic.finiteDimensional_eigenspace_window hcx hcy hν)

variable {F : ℝ → X →L[ℝ] 𝓗}

/-- A level that is, with either sign, never an eigenvalue over an interval is a gap level. -/
theorem isGapLevel {σ τ a : ℝ} (ha : 0 < a) (hcont : ContinuousOn F (Icc σ τ))
    (hreg : ∀ t ∈ Icc σ τ, CompactResolvent j (F t))
    (hgap : ∀ t ∈ Icc σ τ, Function.Injective (F t - a • j) ∧
      Function.Injective (F t - (-a) • j)) :
    IsGapLevel (fun t => toPMap j (F t)) σ τ a := by
  refine ⟨ha, fun t ht => ⟨(eigenspace_toPMap_eq_bot_iff (hreg t ht).injective).mpr (hgap t ht).1,
    (eigenspace_toPMap_eq_bot_iff (hreg t ht).injective).mpr (hgap t ht).2,
    (hreg t ht).finiteDimensional_spectralSubspace _ _, fun x _ y _ hx hy => ?_⟩⟩
  exact (hreg t ht).eventually_eigenCount_eq (hcont t ht)
    (eventually_nhdsWithin_of_forall hreg)
    ((eigenspace_toPMap_eq_bot_iff (hreg t ht).injective).mp hx)
    ((eigenspace_toPMap_eq_bot_iff (hreg t ht).injective).mp hy)

/-- Below every positive bound some level is, with either sign, no eigenvalue. -/
theorem exists_pos_level (h : CompactResolvent j T) {b : ℝ} (hb : 0 < b) :
    ∃ a, 0 < a ∧ a < b ∧ Function.Injective (T - a • j) ∧ Function.Injective (T - (-a) • j) := by
  obtain ⟨a, ha, han⟩ := (Icc_infinite (by linarith : b / 4 < b / 2)).exists_notMem_finite
    ((h.finite_eigenvalues (b / 4) (b / 2)).union
      ((h.finite_eigenvalues (-(b / 2)) (-(b / 4))).image fun μ => -μ))
  simp only [mem_union, mem_image, not_or, not_exists, not_and] at han
  refine ⟨a, by linarith [ha.1], by linarith [ha.2], not_not.mp fun hn => han.1 ⟨ha, hn⟩,
    not_not.mp fun hn => han.2 (-a) ⟨⟨by linarith [ha.2], by linarith [ha.1]⟩, hn⟩ (neg_neg a)⟩

/-- A continuous family has a partition with gap levels. -/
theorem exists_partition {α β : ℝ} (hαβ : α ≤ β) (hcont : ContinuousOn F (Icc α β))
    (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t)) :
    ∃ (k : ℕ) (t a : ℕ → ℝ), t 0 = α ∧ t k = β ∧ (∀ i, t i ∈ Icc α β) ∧
      ∀ i, t i ≤ t (i + 1) ∧ 0 < a i ∧ ∀ s ∈ Icc (t i) (t (i + 1)),
        Function.Injective (F s - a i • j) ∧ Function.Injective (F s - (-a i) • j) := by
  have key : ∀ t : Icc α β, ∃ U : Set ℝ, ∃ a : ℝ, IsOpen U ∧ (t : ℝ) ∈ U ∧ 0 < a ∧
      ∀ s ∈ U ∩ Icc α β, Function.Injective (F s - a • j) ∧
        Function.Injective (F s - (-a) • j) := by
    rintro ⟨t, ht⟩
    obtain ⟨a, ha, -, h1, h2⟩ := (hreg t ht).exists_pos_level one_pos
    obtain ⟨U, hU, htU, hsub⟩ := mem_nhdsWithin.mp
      (((hreg t ht).eventually_injective (hcont t ht) h1).and
        ((hreg t ht).eventually_injective (hcont t ht) h2))
    exact ⟨U, a, hU, htU, ha, fun s hs => hsub hs⟩
  choose U a hU hmem ha hgap using key
  obtain ⟨u, hu0, hmono, ⟨k, hk⟩, hsub⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ
    (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hU i).preimage continuous_subtype_val)
    (fun x _ => mem_iUnion.mpr ⟨x, hmem x⟩)
  choose i hi using hsub
  refine ⟨k, fun n => (u n : ℝ), fun n => a (i n), hu0, by simp [hk k le_rfl], fun n => (u n).2,
    fun n => ⟨hmono n.le_succ, ha _, fun s hs => ?_⟩⟩
  have hsI : s ∈ Icc α β := Icc_subset_Icc (u n).2.1 (u (n + 1)).2.2 hs
  exact hgap _ s ⟨hi n (show (⟨s, hsI⟩ : Icc α β) ∈ Icc (u n) (u (n + 1)) from hs), hsI⟩

/-- **Existence of the spectral flow** of a family of partially defined operators whose
eigenspaces are the images under an injective map of those of a continuous family of self-adjoint
operators with compact resolvent. -/
theorem exists_isSpectralFlow {V : Type*} [AddCommGroup V] [Module ℝ V] {α β : ℝ} (hαβ : α ≤ β)
    (hcont : ContinuousOn F (Icc α β)) (hreg : ∀ t ∈ Icc α β, CompactResolvent j (F t))
    (e : 𝓗 →ₗ[ℝ] V) (he : Function.Injective e) {D : ℝ → (V →ₗ.[ℝ] V)}
    (hD : ∀ t ∈ Icc α β, ∀ μ, eigenspace (D t) μ = (eigenspace (toPMap j (F t)) μ).map e) :
    ∃ n, IsSpectralFlow D α β n := by
  obtain ⟨k, t, a, h0, hk, htI, hstep⟩ := exists_partition hαβ hcont hreg
  refine ⟨_, k, t, a, h0, hk, fun i _ => ⟨(hstep i).1, ?_⟩, rfl⟩
  have hsub : Icc (t i) (t (i + 1)) ⊆ Icc α β := Icc_subset_Icc (htI i).1 (htI (i + 1)).2
  exact IsGapLevel.of_eigenspace_eq_map e he (fun s hs μ _ => hD s (hsub hs) μ)
    (isGapLevel (hstep i).2.1 (hcont.mono hsub) (fun s hs => hreg s (hsub hs)) (hstep i).2.2)

end CompactResolvent

end SpectralFlow
