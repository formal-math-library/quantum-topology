/-
Extension of the one-forms of a framed three-manifold to a Euclidean space.
-/
import Canon.Lemmas.Analysis.OneFormSmoothing
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.FrameForm
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.SeibergWitten.ClosedFormsFrameChange

/-!
# Extension of one-forms to a Euclidean space

Let `Y` be a compact three-manifold with a frame, embedded in a normed space `V` with a smooth
retraction of a neighbourhood.  The one-forms of `Y` extend to `V` by the pull-back along the
retraction, cut off away from `Y`.  Near `Y` the extension is bounded by the form, its exterior
derivative by the exterior derivative of the form, and the Lipschitz constant of the latter by the
exterior derivative of the form and its first derivatives.

## Main results

* `Manifold.FrameHodge.exists_coframe`: the components of the differential of a map from a normed
  space to a framed manifold, and the exterior derivatives of their combinations.
* `Manifold.FrameHodge.exists_oneForm_extension`: the extension of one-forms.
-/

open Filter Metric Set
open scoped ContDiff Manifold Topology

noncomputable section

namespace Manifold.FrameHodge

section Coframe

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [BoundarylessManifold I M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The components in the frame of the differential of a map `r` from a normed space are smooth
one-forms; the exterior derivative of a combination of them with coefficients on the manifold has
the components of the exterior derivative of the form with these coefficients. -/
theorem exists_coframe (he : IsLocalFrameOn I E ∞ e univ) {U : Set V} (hU : IsOpen U) {r : V → M}
    (hr : ContMDiffOn 𝓘(ℝ, V) I ∞ r U) :
    ∃ Θ : Fin 3 → V → V →L[ℝ] ℝ, (∀ k, ContDiffOn ℝ ∞ (Θ k) U) ∧
      (∀ k z v, Θ k z v = he.coeff k (r z) (mfderiv 𝓘(ℝ, V) I r z v)) ∧
      ∀ a : Fin 3 → M → ℝ, (∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (a k)) → ∀ z ∈ U, ∀ v w,
        OneFormSmoothing.curl (fun z => ∑ k, a k (r z) • Θ k z) z v w =
          ∑ k, frameCurl he a k (r z) *
            (Θ (k + 1) z v * Θ (k + 2) z w - Θ (k + 2) z v * Θ (k + 1) z w) := by
  let η (a : Fin 3 → M → ℝ) : V → V [⋀^Fin 1]→L[ℝ] ℝ := pullback 𝓘(ℝ, V) I r (ofFrame he a)
  have hrU : ∀ z ∈ U, ∀ᶠ z in 𝓝 z, ContMDiffAt 𝓘(ℝ, V) I ∞ r z := fun z hz =>
    eventually_of_mem (hU.mem_nhds hz) fun z hz => hr.contMDiffAt (hU.mem_nhds hz)
  have hη (a : Fin 3 → M → ℝ) (ha : ∀ k, ContMDiff I 𝓘(ℝ, ℝ) ∞ (a k)) :
      ContDiffOn ℝ ∞ (η a) U := by
    intro z hz
    have h1 := contDiffWithinAt_formInChart_pullback (I := 𝓘(ℝ, V)) (hrU z hz)
      ((isSmoothForm_ofFrame he ha).contDiffWithinAt _)
    rw [formInChart_modelSpace] at h1
    simp only [modelWithCornersSelf_coe, range_id, extChartAt_model_space_eq_id,
      PartialEquiv.refl_coe, id_eq, modelWithCornersSelf_coe_symm] at h1
    exact h1.mono (subset_univ _)
  have hηv (a : Fin 3 → M → ℝ) (z v : V) :
      η a z ![v] = ∑ k, he.coeff k (r z) (mfderiv 𝓘(ℝ, V) I r z v) * a k (r z) := by
    have h1 : (fun i => mfderiv 𝓘(ℝ, V) I r z (![v] i)) = ![mfderiv 𝓘(ℝ, V) I r z v] := by
      funext i
      fin_cases i
      rfl
    change ofFrame he a (r z) (fun i => mfderiv 𝓘(ℝ, V) I r z (![v] i)) = _
    rw [h1, ofFrame_apply]
    rfl
  let L := (ContinuousAlternatingMap.ofSubsingletonLIE (𝕜 := ℝ) (E := V) (F := ℝ) (0 : Fin 1)).symm
  let δ (k j : Fin 3) (_ : M) : ℝ := if j = k then 1 else 0
  have hL (f : V [⋀^Fin 1]→L[ℝ] ℝ) (v : V) : L f v = f ![v] :=
    congrArg f (funext fun i => by fin_cases i; rfl)
  have hΘ (k : Fin 3) (z v : V) :
      L (η (δ k) z) v = he.coeff k (r z) (mfderiv 𝓘(ℝ, V) I r z v) := by
    have h1 : L (η (δ k) z) v = η (δ k) z ![v] := hL _ _
    rw [h1, hηv]
    simp [δ]
  refine ⟨fun k z => L (η (δ k) z), fun k => L.contDiff.comp_contDiffOn
    (hη (δ k) fun j => contMDiff_const), hΘ, fun a ha z hz v w => ?_⟩
  have h1 : (fun z => ∑ k, a k (r z) • L (η (δ k) z)) = fun z => L (η a z) := by
    funext z
    ext v
    rw [hL, hηv, sum_apply]
    exact Finset.sum_congr rfl fun k _ => by rw [smul_apply, hΘ, smul_eq_mul, mul_comm]
  have hd : DifferentiableAt ℝ (η a) z := ((hη a ha).contDiffAt (hU.mem_nhds hz)).differentiableAt
    (by simp)
  have h2 (v w : V) : fderiv ℝ (fun z => L (η a z)) z v w = fderiv ℝ (fun z => η a z ![w]) z v := by
    have h := fderiv_clm_apply (c := fun z => L (η a z)) (L.differentiableAt.comp z hd)
      (differentiableAt_const w)
    simpa [hL] using (congrArg (· v) h).symm
  have h3 := extDeriv_pullback_apply (I := 𝓘(ℝ, V)) (hrU z hz)
    ((isSmoothForm_ofFrame he ha).differentiableWithinAt _)
  have h4 (v : V) : mfderiv 𝓘(ℝ, V) I r z v = ∑ k, L (η (δ k) z) v • e k (r z) := by
    simp only [hΘ]
    exact he.coeff_sum_eq (fun _ => mfderiv 𝓘(ℝ, V) I r z v) (mem_univ (r z))
  have h5 : (fun i => mfderiv 𝓘(ℝ, V) I r z (![v, w] i)) =
      ![∑ k, L (η (δ k) z) v • e k (r z), ∑ k, L (η (δ k) z) w • e k (r z)] := by
    funext i
    fin_cases i
    exacts [h4 v, h4 w]
  rw [h1, OneFormSmoothing.curl_apply, h2, h2, ← extDeriv_oneForm_apply hd]
  refine (congrArg (· ![v, w]) h3).trans ?_
  change extDeriv I (ofFrame he a) (r z) (fun i => mfderiv 𝓘(ℝ, V) I r z (![v, w] i)) = _
  rw [h5, SeibergWitten.apply_sum_smul_sum_smul]
  have h6 (i j : Fin 3) : extDeriv I (ofFrame he a) (r z) ![e j (r z), e i (r z)] =
      -extDeriv I (ofFrame he a) (r z) ![e i (r z), e j (r z)] := by
    simp only [extDeriv_ofFrame_apply he ha, structureFunction_swap he j i, neg_smul,
      Finset.sum_neg_distrib]
    ring
  have h7 (k : Fin 3) : extDeriv I (ofFrame he a) (r z) ![e (k + 1) (r z), e (k + 2) (r z)] =
      frameCurl he a k (r z) := extDeriv_ofFrame_apply he ha _ _ _
  simp only [← h7, Fin.sum_univ_three]
  have h8 (i : Fin 3) : extDeriv I (ofFrame he a) (r z) ![e i (r z), e i (r z)] = 0 := by
    linarith [h6 i i]
  rw [h6 0 1, h6 0 2, h6 1 2, h8, h8, h8, show (1 : Fin 3) + 1 = 2 from rfl,
    show (1 : Fin 3) + 2 = 0 from rfl, show (2 : Fin 3) + 1 = 0 from rfl,
    show (2 : Fin 3) + 2 = 1 from rfl, zero_add, zero_add, h6 0 2]
  ring

end Coframe

section Extension

/-- Combinations of given smooth maps: bounds on a compact set and on its convex parts. -/
theorem exists_norm_sum_smul_sub_le {V F : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {n : ℕ} {U K : Set V} (hU : IsOpen U)
    (hK : IsCompact K) (hKU : K ⊆ U) {f : Fin n → V → F} (hf : ∀ k, ContDiffOn ℝ ∞ (f k) U) :
    ∃ m : ℝ, 0 ≤ m ∧
      (∀ z ∈ K, ∀ (x : Fin n → ℝ) (B : ℝ), 0 ≤ B → (∀ k, |x k| ≤ B) →
        ‖∑ k, x k • f k z‖ ≤ m * B) ∧
      ∀ (c : Fin n → V → ℝ) (B D : ℝ), (∀ k, ContDiffOn ℝ ∞ (c k) U) → 0 ≤ B → 0 ≤ D →
        (∀ z ∈ K, ∀ k, |c k z| ≤ B) → (∀ z ∈ K, ∀ k, ‖fderiv ℝ (c k) z‖ ≤ D) →
        ∀ s ⊆ K, Convex ℝ s → ∀ z ∈ s, ∀ z' ∈ s,
          ‖∑ k, c k z • f k z - ∑ k, c k z' • f k z'‖ ≤ m * (B + D) * ‖z - z'‖ := by
  obtain ⟨m, hm⟩ := hK.exists_bound_of_continuousOn (f := fun z k => (f k z, fderiv ℝ (f k) z))
    (continuousOn_pi.2 fun k => ((hf k).continuousOn.mono hKU).prodMk
      (((hf k).continuousOn_fderiv_of_isOpen hU (by simp)).mono hKU))
  have hm' {z : V} (hz : z ∈ K) (k : Fin n) : ‖f k z‖ ≤ |m| ∧ ‖fderiv ℝ (f k) z‖ ≤ |m| :=
    norm_prod_le_iff.1 ((norm_le_pi_norm (fun k => (f k z, fderiv ℝ (f k) z)) k).trans
      ((hm z hz).trans (le_abs_self m)))
  refine ⟨n * |m|, by positivity, fun z hz x B hB0 hB => ?_,
    fun c B D hc hB0 hD0 hB hD s hs hconv z hz z' hz' => ?_⟩
  · refine (norm_sum_le_of_le Finset.univ fun k _ => (norm_smul_le _ _).trans
      (mul_le_mul (hB k) (hm' hz k).1 (norm_nonneg _) hB0)).trans_eq ?_
    simp
    ring
  · have hd {z : V} (hz : z ∈ s) : HasFDerivAt (fun z => ∑ k, c k z • f k z)
        (∑ k, (c k z • fderiv ℝ (f k) z + (fderiv ℝ (c k) z).smulRight (f k z))) z := by
      have hz := hU.mem_nhds (hKU (hs hz))
      exact HasFDerivAt.fun_sum fun k _ =>
        (((hc k).contDiffAt hz).differentiableAt (by simp)).hasFDerivAt.smul
        (((hf k).contDiffAt hz).differentiableAt (by simp)).hasFDerivAt
    refine hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
      (fun z hz => (hd hz).hasFDerivWithinAt) (fun z hz => ?_) hz' hz
    refine (norm_sum_le_of_le Finset.univ fun k _ => (norm_add_le _ _).trans (add_le_add
      ((norm_smul_le _ _).trans (mul_le_mul (hB z (hs hz) k) (hm' (hs hz) k).2 (norm_nonneg _) hB0))
      ((ContinuousLinearMap.norm_smulRight_apply _ _).trans_le
        (mul_le_mul (hD z (hs hz) k) (hm' (hs hz) k).1 (norm_nonneg _) hD0)))).trans_eq ?_
    simp
    ring

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **The extension of one-forms.**  For an embedding `ι` of `Y` in `V` with a retraction `r` of a
neighbourhood, every one-form `a` on `Y` is the restriction of a one-form on `V` whose bounds near
`Y`, with those of its exterior derivative and of the Lipschitz constant of the latter, come from
the bounds of `a`, of its exterior derivative and of the first derivatives of the latter. -/
theorem exists_oneForm_extension
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {ι : Y → V} {U : Set V}
    {r : V → Y} (hι : ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ ι) (hU : IsOpen U)
    (hr : ContMDiffOn 𝓘(ℝ, V) (𝓡 3) ∞ r U) (hιU : ∀ y, ι y ∈ U) (hrι : ∀ y, r (ι y) = y) :
    ∃ δ m : ℝ, 0 < δ ∧ 0 < m ∧ ∀ a : Y → Fin 3 → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a →
      ∃ β : V → V →L[ℝ] ℝ, ContDiff ℝ ∞ β ∧ (∀ y k, β (ι y) (frameDeriv e k ι y) = a y k) ∧
        ∀ A B D : ℝ, (∀ y k, |a y k| ≤ A) → (∀ y k, |frameCurl he (fun l x => a x l) k y| ≤ B) →
          (∀ y i k, |frameDeriv e i (frameCurl he (fun l x => a x l) k) y| ≤ D) →
          ∀ y, ∀ z ∈ closedBall (ι y) δ, ‖β z‖ ≤ m * A ∧ ‖OneFormSmoothing.curl β z‖ ≤ m * B ∧
            ∀ z' ∈ closedBall (ι y) δ, ‖OneFormSmoothing.curl β z - OneFormSmoothing.curl β z'‖ ≤
              m * (B + D) * ‖z - z'‖ := by
  have hproper : ProperSpace V := FiniteDimensional.proper_real V
  obtain ⟨Θ, hΘ, hΘr, hcurl⟩ := exists_coframe he hU hr
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_range hι.continuous).exists_cthickening_subset_open hU
    (range_subset_iff.2 hιU)
  set K := cthickening δ (range ι)
  have hK : IsCompact K := (isCompact_range hι.continuous).cthickening
  -- the two-forms of the coframe
  let W (k : Fin 3) (z : V) : V →L[ℝ] V →L[ℝ] ℝ :=
    (Θ (k + 1) z).smulRight (Θ (k + 2) z) - (Θ (k + 2) z).smulRight (Θ (k + 1) z)
  have hW (k : Fin 3) : ContDiffOn ℝ ∞ (W k) U :=
    ((hΘ _).smulRight (hΘ _)).sub ((hΘ _).smulRight (hΘ _))
  obtain ⟨m, hm0, hm, -⟩ := exists_norm_sum_smul_sub_le hU hK hδU hΘ
  obtain ⟨m', hm0', hm', hmL⟩ := exists_norm_sum_smul_sub_le hU hK hδU hW
  obtain ⟨χ, hχ0, hχ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (n := (⊤ : ℕ∞))
    𝓘(ℝ, V) hU.isClosed_compl hK.isClosed (disjoint_compl_left_iff_subset.2 hδU)
  have hχ : ContDiff ℝ ∞ χ := χ.contMDiff.contDiff
  have hball {y : Y} {z : V} (hz : z ∈ closedBall (ι y) δ) : z ∈ K :=
    closedBall_subset_cthickening (mem_range_self y) δ hz
  refine ⟨δ, m + m' + m' * m + 1, hδ, ?_, fun a ha => ?_⟩
  · positivity
  have hak (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => a y k := contMDiff_pi_space.1 ha k
  have hcomp {g : Y → ℝ} (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g) : ContDiffOn ℝ ∞ (fun z => g (r z)) U :=
    contMDiffOn_iff_contDiffOn.1 (hg.comp_contMDiffOn hr)
  let β₀ (z : V) : V →L[ℝ] ℝ := ∑ k, a (r z) k • Θ k z
  have hβ₀ : ContDiffOn ℝ ∞ β₀ U := ContDiffOn.sum fun k _ => (hcomp (hak k)).smul (hΘ k)
  let β (z : V) : V →L[ℝ] ℝ := χ z • β₀ z
  have hβ : ContDiff ℝ ∞ β := contDiff_iff_contDiffAt.2 fun x => by
    by_cases hx : x ∈ U
    · exact hχ.contDiffAt.smul (hβ₀.contDiffAt (hU.mem_nhds hx))
    · refine (contDiffAt_const (c := (0 : V →L[ℝ] ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [nhds_le_nhdsSet (show x ∈ Uᶜ from hx) hχ0] with y hy
      simp [β, show χ y = 0 from hy]
  have hββ₀ {z : V} (hz : z ∈ K) : β =ᶠ[𝓝 z] β₀ := by
    filter_upwards [nhds_le_nhdsSet hz hχ1] with y hy
    simp [β, show χ y = 1 from hy]
  refine ⟨β, hβ, fun y k => ?_, fun A B D hA hB hD y z hz => ?_⟩
  · have h1 : ∀ g : Y → Y, g = id →
        ∑ j, a (g y) j * he.coeff j (g y) (mfderiv (𝓡 3) (𝓡 3) g y (e k y)) = a y k := by
      rintro g rfl
      rw [mfderiv_id, ← ofFrame_apply_frame he (fun k x => a x k) k y, ofFrame_apply]
      exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    have h2 := mfderiv_comp (I := 𝓡 3) (I' := 𝓘(ℝ, V)) (I'' := 𝓡 3) y
      ((hr.contMDiffAt (hU.mem_nhds (hιU y))).mdifferentiableAt (by simp))
      (hι.mdifferentiable (by simp) y)
    rw [(hββ₀ (hball (mem_closedBall_self hδ.le))).eq_of_nhds, ← h1 (r ∘ ι) (funext hrι), h2,
      sum_apply]
    exact Finset.sum_congr rfl fun j _ => by
      rw [smul_apply, hΘr]
      rfl
  let c (k : Fin 3) : Y → ℝ := frameCurl he (fun l x => a x l) k
  have hc (k : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (c k) :=
    contMDiff_pi_space.1 (contMDiff_frameCurl_pi he ha) k
  let G (z : V) : V →L[ℝ] V →L[ℝ] ℝ := ∑ k, c k (r z) • W k z
  have hG {z : V} (hz : z ∈ K) : OneFormSmoothing.curl β z = G z := by
    ext v w
    have h1 : OneFormSmoothing.curl β z = OneFormSmoothing.curl β₀ z := by
      rw [OneFormSmoothing.curl, OneFormSmoothing.curl, (hββ₀ hz).fderiv_eq]
    rw [h1, hcurl _ hak z (hδU hz), sum_apply, sum_apply]
    rfl
  have hA0 : 0 ≤ A := (abs_nonneg _).trans (hA y 0)
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB y 0)
  have hD0 : 0 ≤ D := (abs_nonneg _).trans (hD y 0 0)
  have hcd {z : V} (hz : z ∈ K) (k : Fin 3) : ‖fderiv ℝ (fun z => c k (r z)) z‖ ≤ m * D := by
    have h1 : fderiv ℝ (fun z => c k (r z)) z = ∑ j, frameDeriv e j (c k) (r z) • Θ j z := by
      ext v
      have h2 := mfderiv_comp (I := 𝓘(ℝ, V)) (I' := 𝓡 3) (I'' := 𝓘(ℝ, ℝ)) z
        ((hc k).mdifferentiable (by simp) (r z))
        ((hr.contMDiffAt (hU.mem_nhds (hδU hz))).mdifferentiableAt (by simp))
      rw [mfderiv_eq_fderiv] at h2
      have h3 := congrArg (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (c k) (r z))
        (he.coeff_sum_eq (fun _ => mfderiv 𝓘(ℝ, V) (𝓡 3) r z v) (mem_univ (r z)))
      refine (congrArg (· v) h2).trans (h3.trans ?_)
      rw [map_sum, sum_apply]
      exact Finset.sum_congr rfl fun j _ => by
        rw [map_smul, smul_apply, hΘr, smul_eq_mul, mul_comm]
        rfl
    rw [h1]
    exact hm z hz _ D hD0 fun j => hD (r z) j k
  refine ⟨?_, ?_, fun z' hz' => ?_⟩
  · rw [(hββ₀ (hball hz)).eq_of_nhds]
    exact (hm z (hball hz) _ A hA0 fun k => hA (r z) k).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hA0)
  · rw [hG (hball hz)]
    exact (hm' z (hball hz) _ B hB0 fun k => hB (r z) k).trans
      (mul_le_mul_of_nonneg_right (by nlinarith) hB0)
  · rw [hG (hball hz), hG (hball hz')]
    refine (hmL (fun k z => c k (r z)) B (m * D) (fun k => hcomp (hc k)) hB0 (by positivity)
      (fun z _ k => hB (r z) k) (fun z hz k => hcd hz k) _ (fun z hz => hball hz)
      (convex_closedBall _ _) z hz z' hz').trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    nlinarith [mul_nonneg hm0 hB0, mul_nonneg hm0' hD0, mul_nonneg hm0 hD0,
      mul_nonneg (mul_nonneg hm0' hm0) hB0]

end Extension

end Manifold.FrameHodge

end
