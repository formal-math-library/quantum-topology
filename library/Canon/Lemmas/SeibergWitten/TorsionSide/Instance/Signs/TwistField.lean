/-
A field of a framed manifold which the twist at a box moves along lines of fields without zeros.
-/
import Canon.Lemmas.Kirby.CrossingCircle.Box
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Signs.TwistModel
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# A field adapted to the twist at a box

In a box a field of a framed manifold without zeros is the image of a field of the window, which
can be deformed within the window, without zeros, to `(1, i z)` on the core.  With the field of the
window adapted to the twist this gives a field of the manifold, equal near the crossing circle to
minus the radial field of its tube with a longitudinal part, which is joined to its image by the
twist by lines without zeros.

## Main results

* `Kirby.CrossingCircle.IsBox.exists_twistField`: the field.
-/

open Set Function Filter Manifold Bundle
open scoped Manifold ContDiff Topology

noncomputable section

namespace Kirby.CrossingCircle

/-- The cut-off of the deformation: `1` on the core, `0` near the edge of the window. -/
private def boxCutoff (p : ℝ × ℂ) : ℝ :=
  Real.smoothTransition ((9 / 4 - p.1 ^ 2) / (5 / 4)) *
    Real.smoothTransition ((81 / 4 - ‖p.2‖ ^ 2) / (17 / 4))

private theorem contDiff_boxCutoff : ContDiff ℝ ∞ boxCutoff :=
  (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_fst.pow 2)).div_const _)).mul
    (Real.smoothTransition.contDiff.comp
      ((contDiff_const.sub (contDiff_snd.norm_sq ℝ)).div_const _))

private theorem boxCutoff_of_mem_core {p : ℝ × ℂ} (hp : p ∈ core) : boxCutoff p = 1 := by
  have h1 : |p.1| ≤ 1 := abs_le.2 hp.1
  have h2 := mem_closedBall_zero_iff.1 hp.2
  rw [boxCutoff, Real.smoothTransition.one_of_one_le, Real.smoothTransition.one_of_one_le, one_mul]
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith [norm_nonneg p.2]
  · rw [le_div_iff₀ (by norm_num)]
    nlinarith [sq_abs p.1, abs_nonneg p.1]

/-- The part of the window in which the deformation takes place. -/
private def boxSupport : Set (ℝ × ℂ) :=
  Icc (-3 / 2) (3 / 2) ×ˢ Metric.closedBall (0 : ℂ) (9 / 2)

private theorem boxCutoff_of_notMem {p : ℝ × ℂ} (hp : p ∉ boxSupport) : boxCutoff p = 0 := by
  rw [boxCutoff, mul_eq_zero]
  by_cases h1 : p.1 ∈ Icc (-3 / 2 : ℝ) (3 / 2)
  · have h2 : ¬‖p.2‖ ≤ 9 / 2 := fun h => hp ⟨h1, mem_closedBall_zero_iff.2 h⟩
    refine .inr (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)))
    nlinarith [norm_nonneg p.2]
  · refine .inl (Real.smoothTransition.zero_of_nonpos
      (div_nonpos_of_nonpos_of_nonneg ?_ (by norm_num)))
    rw [mem_Icc, not_and_or, not_le, not_le] at h1
    rcases h1 with h1 | h1 <;> nlinarith

private theorem boxSupport_subset_window : boxSupport ⊆ window := fun p ⟨⟨h1, h1'⟩, h2⟩ =>
  ⟨abs_lt.2 ⟨by linarith, by linarith⟩, by rw [mem_closedBall_zero_iff] at h2; linarith⟩

private theorem core_subset_boxSupport : core ⊆ boxSupport := fun p ⟨⟨h1, h1'⟩, h2⟩ =>
  ⟨⟨by linarith, by linarith⟩, mem_closedBall_zero_iff.2
    ((mem_closedBall_zero_iff.1 h2).trans (by norm_num))⟩

private theorem smul_mem_window {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1) {p : ℝ × ℂ} (hp : p ∈ window) :
    r • p ∈ window := by
  refine ⟨?_, ?_⟩
  · rw [Prod.smul_fst, smul_eq_mul, abs_mul, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (abs_nonneg _) h1).trans_lt hp.1
  · rw [Prod.smul_snd, norm_smul, Real.norm_eq_abs, abs_of_nonneg h0]
    exact (mul_le_of_le_one_left (norm_nonneg _) h1).trans_lt hp.2

namespace IsBox

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] {n : ℕ}
  {L : Knot.Link (𝓡 3) M n} {a b : Fin n} {Φ : ℝ × ℂ → M} (h : IsBox L a b Φ)
include h

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The box is open. -/
theorem isOpen_image_window : IsOpen (Φ '' window) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨p, hp, rfl⟩
  exact (h.exists_contMDiffAt_invFunOn hp).2

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The inverse of the box is smooth. -/
theorem contMDiffOn_invFunOn :
    ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (invFunOn Φ window) (Φ '' window) := by
  rintro _ ⟨p, hp, rfl⟩
  exact (h.exists_contMDiffAt_invFunOn hp).1.contMDiffWithinAt

omit [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- The differential of the box undoes that of its inverse. -/
theorem mfderiv_apply_invFunOn {p : ℝ × ℂ} (hp : p ∈ window) (v : TangentSpace (𝓡 3) (Φ p)) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p
      (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (invFunOn Φ window) (Φ p) v) = v := by
  obtain ⟨hc, hev⟩ := h.exists_contMDiffAt_invFunOn hp
  have hid : (Φ ∘ invFunOn Φ window) =ᶠ[𝓝 (Φ p)] id := by
    filter_upwards [hev] with y hy
    obtain ⟨q, hq, rfl⟩ := hy
    show Φ (invFunOn Φ window (Φ q)) = Φ q
    rw [h.invFunOn_apply hq]
  have hΦ : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ (invFunOn Φ window (Φ p))
      (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p) := by
    rw [h.invFunOn_apply hp]
    exact ((h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hp)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  exact DFunLike.congr_fun (hasMFDerivAt_unique
    (hΦ.comp (Φ p) (hc.mdifferentiableAt (by simp)).hasMFDerivAt)
    ((hasMFDerivAt_id (Φ p)).congr_of_eventuallyEq hid)) v

omit [T2Space M] in
/-- A field of the manifold without zeros is in the window a field which can be deformed within it
to `(1, i z)` on the core. -/
private theorem exists_field_window {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ (Y₀ : (x : M) → TangentSpace (𝓡 3) x) (H : ℝ × ℂ → ℝ × ℂ),
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y₀ x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, Y₀ x ≠ 0) ∧ ContDiffOn ℝ ∞ H window ∧ (∀ p ∈ window, H p ≠ 0) ∧
      (∀ p ∈ core, H p = (1, Complex.I * p.2)) ∧
      ∀ p ∈ window, p ∉ boxSupport → mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p (H p) = Y₀ (Φ p) := by
  have h0 : (0 : ℝ × ℂ) ∈ window := ⟨by simp, by simp⟩
  set D : TangentSpace (𝓡 3) (Φ 0) →L[ℝ] ℝ × ℂ :=
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (invFunOn Φ window) (Φ 0)
  -- a field of the frame pointing up at the centre
  obtain ⟨Y₀, hY₀, hY₀0, hup⟩ : ∃ Y₀ : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y₀ x⟩ : TangentBundle (𝓡 3) M)) ∧
        (∀ x, Y₀ x ≠ 0) ∧ 0 < (D (Y₀ (Φ 0))).1 := by
    obtain ⟨j, hj⟩ : ∃ j, (D (e j (Φ 0))).1 ≠ 0 := by
      by_contra hne
      push Not at hne
      let ℓ : TangentSpace (𝓡 3) (Φ 0) →ₗ[ℝ] ℝ :=
        ((ContinuousLinearMap.fst ℝ ℝ ℂ).comp D).toLinearMap
      have hℓ : ℓ = 0 := LinearMap.ext_on
        (top_le_iff.1 (he.generating (mem_univ (Φ 0)))) (by rintro _ ⟨j, rfl⟩; exact hne j)
      obtain ⟨v, hv⟩ : ∃ v, D v = ((1 : ℝ), (0 : ℂ)) := by
        refine ⟨mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ 0 ((1 : ℝ), (0 : ℂ)), ?_⟩
        refine (h.bijective 0 h0).1 ?_
        exact h.mfderiv_apply_invFunOn h0 _
      have h1 : (D v).1 = 0 := LinearMap.congr_fun hℓ v
      rw [hv] at h1
      exact one_ne_zero h1
    set σ : ℝ := if 0 < (D (e j (Φ 0))).1 then 1 else -1 with hσ
    refine ⟨fun x => σ • e j x, (contMDiffOn_univ.1 (he.contMDiffOn j)).const_smul_section,
      fun x => smul_ne_zero (by simp only [hσ]; split_ifs <;> norm_num)
        ((he.linearIndependent (mem_univ x)).ne_zero j), ?_⟩
    rw [map_smul, Prod.smul_fst, smul_eq_mul, hσ]
    split_ifs with hpos
    · simpa using hpos
    · have := lt_of_le_of_ne (not_lt.1 hpos) hj
      linarith
  -- the field in the window
  let g : ℝ × ℂ → ℝ × ℂ := fun p =>
    mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (invFunOn Φ window) (Φ p) (Y₀ (Φ p))
  have hgd : ∀ p ∈ window, mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p (g p) = Y₀ (Φ p) := fun p hp =>
    h.mfderiv_apply_invFunOn hp _
  have hg0 : ∀ p ∈ window, g p ≠ 0 := fun p hp hz => hY₀0 (Φ p) <| by
    rw [← hgd p hp, hz]
    exact map_zero _
  have hgs : ContDiffOn ℝ ∞ g window := by
    refine fun p hp => ContDiffAt.contDiffWithinAt ?_
    have hT : ContMDiffAt (𝓡 3).tangent 𝓘(ℝ, ℝ × ℂ).tangent ∞
        (tangentMap (𝓡 3) 𝓘(ℝ, ℝ × ℂ) (invFunOn Φ window))
        (⟨Φ p, Y₀ (Φ p)⟩ : TangentBundle (𝓡 3) M) := by
      have hopen : IsOpen ((TotalSpace.proj : TangentBundle (𝓡 3) M → M) ⁻¹' (Φ '' window)) :=
        h.isOpen_image_window.preimage (FiberBundle.continuous_proj _ _)
      refine (((h.contMDiffOn_invFunOn.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
        h.isOpen_image_window.uniqueMDiffOn).contMDiffAt
          (hopen.mem_nhds ⟨p, hp, rfl⟩))).congr_of_eventuallyEq ?_
      filter_upwards [hopen.mem_nhds (show (⟨Φ p, Y₀ (Φ p)⟩ : TangentBundle (𝓡 3) M) ∈ _ from
        ⟨p, hp, rfl⟩)] with y hy
      exact (tangentMapWithin_eq_tangentMap (h.isOpen_image_window.uniqueMDiffWithinAt hy)
        ((h.contMDiffOn_invFunOn.contMDiffAt
          (h.isOpen_image_window.mem_nhds hy)).mdifferentiableAt (by simp))).symm
    exact (contMDiff_snd_tangentBundle_modelSpace (ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ)).contMDiffAt.comp p
      ((hT.comp (Φ p) hY₀.contMDiffAt).comp p
        (h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hp))) |>.contDiffAt
  let μ : ℝ × ℂ → ℝ := fun p => 1 - Real.smoothTransition (2 * boxCutoff p)
  let τ : ℝ × ℂ → ℝ := fun p => Real.smoothTransition (2 * boxCutoff p - 1)
  have hμ : ∀ p ∈ window, μ p • p ∈ window := fun p hp => smul_mem_window
    (sub_nonneg.2 (Real.smoothTransition.le_one _))
    (sub_le_self _ (Real.smoothTransition.nonneg _)) hp
  have hμs : ContDiff ℝ ∞ μ := contDiff_const.sub
    (Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_boxCutoff))
  have hτs : ContDiff ℝ ∞ τ :=
    Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_boxCutoff).sub contDiff_const)
  have hμτ : ∀ p, τ p ≠ 0 → μ p = 0 := fun p hp => by
    have h1 : 1 / 2 < boxCutoff p := by
      by_contra h1
      exact hp (Real.smoothTransition.zero_of_nonpos (by linarith))
    simp only [μ, Real.smoothTransition.one_of_one_le (by linarith : (1 : ℝ) ≤ 2 * boxCutoff p),
      sub_self]
  refine ⟨Y₀, fun p => (1 - τ p) • g (μ p • p) + τ p • ((1 : ℝ), Complex.I * p.2), hY₀, hY₀0,
    ?_, fun p hp hz => ?_, fun p hp => ?_, fun p hp hpn => ?_⟩
  · exact ((contDiff_const.sub hτs).contDiffOn.smul
      (hgs.comp (hμs.smul contDiff_id).contDiffOn hμ)).add (hτs.smul
        (contDiff_const.prodMk (contDiff_const.mul contDiff_snd))).contDiffOn
  · rcases eq_or_ne (τ p) 0 with ht | ht
    · refine hg0 _ (hμ p hp) ?_
      simpa [ht] using hz
    · have h1 := congrArg Prod.fst hz
      simp only [hμτ p ht, zero_smul, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one,
        Prod.fst_zero] at h1
      have h2 : 0 < (g 0).1 := hup
      have h3 : 0 < τ p := lt_of_le_of_ne (Real.smoothTransition.nonneg _) (Ne.symm ht)
      have h4 : τ p ≤ 1 := Real.smoothTransition.le_one _
      nlinarith
  · have ht : τ p = 1 := Real.smoothTransition.one_of_one_le (by
      rw [boxCutoff_of_mem_core hp]
      norm_num)
    simp [ht]
  · have hb := boxCutoff_of_notMem hpn
    simp only [τ, μ, hb, mul_zero, zero_sub,
      Real.smoothTransition.zero_of_nonpos (by norm_num : (-1 : ℝ) ≤ 0),
      Real.smoothTransition.zero, sub_zero, one_smul, zero_smul, add_zero]
    exact hgd p hp

open Classical in
/-- **A field adapted to the twist.**  It is minus the radial field, with a longitudinal part, near
the crossing circle in the tube with disc coordinate changed by `φ`; the lines between it and its
image by the twist have no zeros off the circle. -/
theorem exists_twistField {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {φ : ℂ → ℂ}
    (hφ : ContDiff ℝ ∞ φ) (hinj : Injective φ) (hd : ∀ w, Injective (fderiv ℝ φ w))
    (hφ0 : φ 0 = 0) {c : ℂ → ℝ} (hc : ContDiff ℝ ∞ c) (hc0 : c 0 = 1) (hc1 : ∀ w, 0 ≤ c w) :
    ∃ Y : (x : M) → TangentSpace (𝓡 3) x,
      ContMDiff (𝓡 3) (𝓡 3).tangent ∞ (fun x => (⟨x, Y x⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x, Y x ≠ 0) ∧
      (∃ δ > 0, ∀ x : ℝ × ℂ, ‖x.2‖ < δ → Y (Φ (tubeCoord (x.1, φ x.2))) =
        mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (fun y : ℝ × ℂ => Φ (tubeCoord (y.1, φ y.2))) x
          (c x.2, -x.2)) ∧
      ∀ x ∉ Φ '' crossingCircle, ∀ s : ℝ,
        (1 - s) • (mfderiv (𝓡 3) (𝓡 3) (twistMap Φ) x (Y x) : EuclideanSpace ℝ (Fin 3)) +
          s • (Y (twistMap Φ x) : EuclideanSpace ℝ (Fin 3)) ≠ 0 := by
  obtain ⟨Y₀, H, hY₀, hY₀0, hH, hH0, hH1, hH2⟩ := h.exists_field_window he
  obtain ⟨Y', hY's, hY'0, hY'H, ⟨δ, hδ, hY'c⟩, hline⟩ :=
    exists_twistModelField hφ hinj hd hφ0 hc hc0 hc1 hH hH0 hH1
  have hΦd : ∀ p ∈ window, MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p := fun p hp =>
    (h.contMDiffOn.contMDiffAt (isOpen_window.mem_nhds hp)).mdifferentiableAt (by simp)
  let Y : (x : M) → TangentSpace (𝓡 3) x := fun x =>
    if x ∈ Φ '' window then
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ (invFunOn Φ window x) (Y' (invFunOn Φ window x))
    else Y₀ x
  have hYwin : ∀ p ∈ window, Y (Φ p) = mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p (Y' p) := fun p hp => by
    have key : ∀ q, q = p →
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ q (Y' q) : EuclideanSpace ℝ (Fin 3)) =
          mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ p (Y' p) := by rintro q rfl; rfl
    exact (if_pos (mem_image_of_mem Φ hp)).trans (key _ (h.invFunOn_apply hp))
  have hYout : ∀ x ∉ Φ '' boxSupport, Y x = Y₀ x := fun x hx => by
    by_cases hw : x ∈ Φ '' window
    · obtain ⟨p, hp, rfl⟩ := hw
      have hp' : p ∉ boxSupport := fun h' => hx ⟨p, h', rfl⟩
      rw [hYwin p hp, hY'H p fun h' => hp' (core_subset_boxSupport h')]
      exact hH2 p hp hp'
    · exact if_neg hw
  refine ⟨Y, fun x => ?_, fun x => ?_, ⟨δ, hδ, fun x hx => ?_⟩, fun x hx s => ?_⟩
  · by_cases hw : x ∈ Φ '' window
    · obtain ⟨p, hp, rfl⟩ := hw
      obtain ⟨hi, hev⟩ := h.exists_contMDiffAt_invFunOn hp
      have hs : ContMDiffWithinAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ).tangent ∞
          (fun q => (⟨q, Y' q⟩ : TangentBundle 𝓘(ℝ, ℝ × ℂ) (ℝ × ℂ))) window p :=
        contMDiffWithinAt_vectorSpace_iff_contDiffWithinAt.2 (hY's p hp)
      have hT := (h.contMDiffOn.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
        isOpen_window.uniqueMDiffOn) ⟨p, Y' p⟩ hp
      have hcomp := (hT.comp p hs fun q hq => hq).contMDiffAt (isOpen_window.mem_nhds hp)
      have hi' : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ × ℂ) ∞ (invFunOn Φ window) (Φ p) := hi
      refine (hcomp.comp_of_eq hi' (h.invFunOn_apply hp)).congr_of_eventuallyEq ?_
      filter_upwards [hev] with y hy
      obtain ⟨q, hq, rfl⟩ := hy
      simp only [comp_apply, h.invFunOn_apply hq]
      rw [tangentMapWithin_eq_tangentMap (isOpen_window.uniqueMDiffWithinAt hq) (hΦd q hq)]
      simp only [tangentMap]
      rw [hYwin q hq]
    · refine (hY₀ x).congr_of_eventuallyEq ?_
      have hcl : IsClosed (Φ '' boxSupport) :=
        ((isCompact_Icc.prod (isCompact_closedBall _ _)).image_of_continuousOn
          (h.contMDiffOn.continuousOn.mono boxSupport_subset_window)).isClosed
      filter_upwards [hcl.isOpen_compl.mem_nhds
        (fun h' => hw (image_mono boxSupport_subset_window h'))] with y hy
      rw [hYout y hy]
  · by_cases hw : x ∈ Φ '' window
    · obtain ⟨p, hp, rfl⟩ := hw
      rw [hYwin p hp]
      exact fun hz => hY'0 p hp ((h.bijective p hp).1 (hz.trans (map_zero _).symm))
    · exact fun hz => hY₀0 x ((if_neg hw).symm.trans hz)
  · have hw : tubeCoord (x.1, φ x.2) ∈ window :=
      ⟨(tubeCoord_bounds _).1.trans_lt (by norm_num),
        (tubeCoord_bounds _).2.2.trans (by norm_num)⟩
    have hK : DifferentiableAt ℝ (fun y : ℝ × ℂ => tubeCoord (y.1, φ y.2)) x :=
      (contDiff_tubeCoord.comp
        (contDiff_fst.prodMk (hφ.comp contDiff_snd))).differentiable (by simp) x
    refine (hYwin _ hw).trans ?_
    rw [hY'c x hx]
    exact (DFunLike.congr_fun (((hΦd _ hw).hasMFDerivAt.comp x
      (hasMFDerivAt_iff_hasFDerivAt.2 hK.hasFDerivAt)).mfderiv) _).symm
  · by_cases hc' : x ∈ Φ '' core
    · obtain ⟨p, hp, rfl⟩ := hc'
      have hpw := core_subset_window hp
      have hpc : p ∉ crossingCircle := fun h' => hx ⟨p, h', rfl⟩
      have htw : twist p ∈ window := twist_mem_window_iff.2 hpw
      have hev : twistMap Φ ∘ Φ =ᶠ[𝓝 p] Φ ∘ twist := by
        filter_upwards [isOpen_window.mem_nhds hpw] with q hq
        exact h.twistMap_apply hq
      have hl : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (Φ ∘ twist) p
          ((mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ (twist p)).comp (fderiv ℝ twist p)) :=
        (hΦd _ htw).hasMFDerivAt.comp p (hasMFDerivAt_iff_hasFDerivAt.2
          ((contDiffAt_twist hpc).differentiableAt (by simp)).hasFDerivAt)
      have hr := ((h.contMDiffAt_twistMap hx).mdifferentiableAt (by simp)).hasMFDerivAt.comp p
        (hΦd p hpw).hasMFDerivAt
      have he' := DFunLike.congr_fun
        (hasMFDerivAt_unique hr (hl.congr_of_eventuallyEq hev)) (Y' p)
      rw [h.twistMap_apply hpw, hYwin p hpw, hYwin _ htw]
      refine fun hz => hline p hp hpc s ((h.bijective _ htw).1 ?_)
      refine Eq.trans ?_ (map_zero _).symm
      refine Eq.trans ?_ hz
      have hlin : ∀ (A : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (u v : ℝ × ℂ),
          A ((1 - s) • u + s • v) = (1 - s) • A u + s • A v := fun A u v => by simp
      refine (hlin (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) Φ (twist p)) _ _).trans ?_
      exact congrArg₂ (fun u v : EuclideanSpace ℝ (Fin 3) => u + v)
        (congrArg (fun u : EuclideanSpace ℝ (Fin 3) => (1 - s) • u) he'.symm) rfl
    · have hid := h.twistMap_eventuallyEq_id hc'
      rw [hid.self_of_nhds, id, hid.mfderiv_eq, mfderiv_id]
      rw [show (1 - s) • (ContinuousLinearMap.id ℝ (TangentSpace (𝓡 3) x) (Y x) :
        EuclideanSpace ℝ (Fin 3)) + s • (Y x : EuclideanSpace ℝ (Fin 3)) =
          (Y x : EuclideanSpace ℝ (Fin 3)) from by
        show (1 - s) • (Y x : EuclideanSpace ℝ (Fin 3)) + s • (Y x : EuclideanSpace ℝ (Fin 3)) = _
        rw [← add_smul, sub_add_cancel, one_smul]]
      by_cases hw : x ∈ Φ '' window
      · obtain ⟨p, hp, rfl⟩ := hw
        rw [hYwin p hp]
        exact fun hz => hY'0 p hp ((h.bijective p hp).1 (hz.trans (map_zero _).symm))
      · exact fun hz => hY₀0 x ((if_neg hw).symm.trans hz)

end IsBox

end Kirby.CrossingCircle

end
