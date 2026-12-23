import Canon.Other.Proofs.Lemmas.Analysis.InvertedCurve
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut.DiscSheetChart
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.DiscFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.Flatten
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.HandleShrink
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Filling.SheetTwist
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.SameSigns

/-!
# The core of a handle pushed across the disc of a cancellation

The core of a cancelled handle is slid out of it, the handles are thinned, the slid curve is
twisted into the disc of the cancellation and pushed across it to the point of the suture that is
not filled. There it is so small that a competitor crosses it once.

## Main results

* `Canon.Sutured.IsFilling.exists_competitor_crossing_once`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff ComplexConjugate

namespace Canon.Sutured

/-- The offset from the cylinder of the curve onto which the core is slid. -/
private def slideOffset (T t : ℝ) : ℝ := (1 + T ^ 2 / 8) / (1 + t ^ 2 / 8) - 1

private theorem contDiff_slideOffset (T : ℝ) : ContDiff ℝ ∞ (slideOffset T) :=
  (contDiff_const.div (contDiff_const.add ((contDiff_id.pow 2).div_const 8))
    fun t => (add_pos_of_pos_of_nonneg one_pos (div_nonneg (sq_nonneg t) (by norm_num))).ne').sub
      contDiff_const

private theorem slideOffset_spec {T t : ℝ} (hT0 : 0 < T) (hT : T < 2) (ht : t ∈ Icc (-T) T) :
    0 ≤ slideOffset T t ∧ slideOffset T t ≤ 1 / 2 ∧ (slideOffset T t = 0 → t = -T ∨ t = T) ∧
      0 < slideOffset T t - t * deriv (slideOffset T) t := by
  have hsq : t ^ 2 ≤ T ^ 2 := sq_le_sq' ht.1 ht.2
  have hden : 0 < 1 + t ^ 2 / 8 := by positivity
  have h0 : 0 ≤ slideOffset T t := by
    rw [slideOffset, sub_nonneg, one_le_div hden]
    linarith
  refine ⟨h0, ?_, fun h => ?_, ?_⟩
  · rw [slideOffset, sub_le_iff_le_add, div_le_iff₀ hden]
    nlinarith [sq_nonneg t, sq_nonneg (T + t), ht.1, ht.2]
  · rw [slideOffset, sub_eq_zero, div_eq_one_iff_eq hden.ne'] at h
    exact (sq_eq_sq_iff_eq_or_eq_neg.1 (by linarith : t ^ 2 = T ^ 2)).symm
  · have hd : HasDerivAt (slideOffset T)
        (-((1 + T ^ 2 / 8) * (t / 4)) / (1 + t ^ 2 / 8) ^ 2) t := by
      refine ((((((hasDerivAt_id t).fun_pow 2).div_const 8).const_add 1).inv hden.ne').const_mul
        (1 + T ^ 2 / 8) |>.sub_const 1).congr_deriv ?_ |>.congr_of_eventuallyEq ?_
      · simp; ring
      · exact Eventually.of_forall fun s => by simp [slideOffset, div_eq_mul_inv]
    rw [hd.deriv, show slideOffset T t - t * (-((1 + T ^ 2 / 8) * (t / 4)) / (1 + t ^ 2 / 8) ^ 2) =
      slideOffset T t + (1 + T ^ 2 / 8) * t ^ 2 / (4 * (1 + t ^ 2 / 8) ^ 2) by field_simp; ring]
    rcases eq_or_ne t 0 with rfl | ht0
    · simp [slideOffset]; positivity
    · positivity

/-- At small scales a compact family of points is in a neighbourhood of the origin. -/
private theorem eventually_forall_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {v : ℝ → E} (hv : Continuous v) {p : E → Prop} (hp : ∀ᶠ x in 𝓝 0, p x) {K : Set ℝ}
    (hK : IsCompact K) : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t ∈ K, p (r • v t) := by
  refine nhdsWithin_le_nhds (hK.eventually_forall_of_forall_eventually fun t _ => ?_)
  exact ((continuous_fst.smul (hv.comp continuous_snd)).tendsto' (0, t) 0 (zero_smul ℝ (v t))
    ).eventually hp

/-- Two points of the circle are the start and the end of some push. -/
private theorem exists_angles {A B : ℂ} (hA : ‖A‖ = 1) (hB : ‖B‖ = 1) (hne : A ≠ B) :
    ∃ σ δ : ℝ, 0 < Real.sin δ ∧ DiscPush.point σ δ 0 = A ∧ DiscPush.endPoint σ δ 0 = B := by
  obtain ⟨α, rfl⟩ : ∃ α : ℝ, Complex.exp (α * Complex.I) = A :=
    ⟨A.arg, by simpa [hA] using Complex.norm_mul_exp_arg_mul_I A⟩
  obtain ⟨β, rfl⟩ : ∃ β : ℝ, Complex.exp (β * Complex.I) = B :=
    ⟨B.arg, by simpa [hB] using Complex.norm_mul_exp_arg_mul_I B⟩
  have hs : Real.sin ((α - β) / 2) ≠ 0 := fun h => hne <| by
    obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 h
    refine Complex.exp_eq_exp_iff_exists_int.2 ⟨n, ?_⟩
    rw [show α = β + 2 * ((α - β) / 2) by ring, ← hn]
    push_cast
    ring
  rcases lt_or_gt_of_ne hs with h | h
  · refine ⟨(α + β) / 2 + Real.pi, (α - β) / 2 + Real.pi, by
      rw [Real.sin_add_pi]; linarith, ?_, ?_⟩
    · rw [DiscPush.point_zero]
      refine Complex.exp_eq_exp_iff_exists_int.2 ⟨1, ?_⟩
      push_cast
      ring
    · rw [DiscPush.endPoint_zero]
      congr 2
      push_cast
      ring
  · refine ⟨(α + β) / 2, (α - β) / 2, h, ?_, ?_⟩
    · rw [DiscPush.point_zero]
      congr 2
      push_cast
      ring
    · rw [DiscPush.endPoint_zero]
      congr 2
      push_cast
      ring

/-- The slid curve, inverted and scaled down, crosses the end function once. -/
private theorem exists_scale {q : ℂ → ℝ} (hq : ContDiffAt ℝ 1 q 0) (hq0 : q 0 = 0)
    (hq1 : fderiv ℝ q 0 1 ≠ 0) {T r c : ℝ} (hT : 0 < T) (hr0 : 0 < r) {C : ℝ × ℝ → ℂ}
    {v v' : ℝ → ℝ × ℝ} (hvd : ∀ t, HasDerivAt v (v' t) t) (hv' : Continuous v')
    (hC : ∀ t ∈ Icc (-T) T, ContDiffAt ℝ 1 C (r • v t))
    (hre : ∀ t ∈ Icc (-T) T,
      0 ≤ (C (r • v t)).re ∧ ((C (r • v t)).re = 0 → t = -T ∨ t = T))
    (hre_ends : (C (r • v (-T))).re = 0 ∧ (C (r • v T)).re = 0)
    (hsides : c * (C (r • v (-T))).im < 0 ∧ 0 < c * (C (r • v T)).im)
    (hturn : ∀ t ∈ Icc (-T) T,
      (conj (r⁻¹ • C (r • v t)) * fderiv ℝ C (r • v t) (v' t)).im ≠ 0) :
    ∃ μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∃ t' ∈ Icc (-T) T, q (μ • -(Complex.I * C (r • v t'))⁻¹) = 0 ∧
      (∀ t ∈ Icc (-T) T, q (μ • -(Complex.I * C (r • v t))⁻¹) = 0 → t = t') ∧
      ∃ z ≠ 0, HasDerivAt (fun t => q (μ • -(Complex.I * C (r • v t))⁻¹)) z t' := by
  have hv : Continuous v := continuous_iff_continuousAt.2 fun t => (hvd t).continuousAt
  have hu0 : ∀ t ∈ Icc (-T) T, C (r • v t) ≠ 0 := fun t ht h => hturn t ht (by simp [h])
  set w : ℝ → ℂ := fun t => Complex.I * C (r • v t)
  set w' : ℝ → ℂ := fun t => Complex.I * (r • fderiv ℝ C (r • v t) (v' t))
  have hw : ∀ t ∈ Icc (-T) T, HasDerivAt w (w' t) t := fun t ht => by
    refine HasDerivAt.const_mul _ ?_
    have := ((hC t ht).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      ((hvd t).const_smul r)
    rwa [map_smul] at this
  have hw' : ContinuousOn w' (Icc (-T) T) := fun t ht => by
    have h1 : ContinuousAt (fderiv ℝ C) ((fun t => r • v t) t) :=
      (hC t ht).continuousAt_fderiv (by simp)
    exact (continuousAt_const.mul (((h1.comp (f := fun t => r • v t)
      (hv.const_smul r).continuousAt).clm_apply
      hv'.continuousAt).const_smul r)).continuousWithinAt
  have hTm : (-T : ℝ) ∈ Icc (-T) T ∧ T ∈ Icc (-T) T :=
    ⟨left_mem_Icc.2 (by linarith), right_mem_Icc.2 (by linarith)⟩
  have hwim : ∀ t ∈ Ioo (-T) T, 0 < (w t).im := fun t ht => by
    obtain ⟨h0, hT'⟩ := hre t (Ioo_subset_Icc_self ht)
    simp only [w, Complex.I_mul_im]
    refine h0.lt_of_ne fun h => ?_
    rcases hT' h.symm with rfl | rfl
    exacts [lt_irrefl _ ht.1, lt_irrefl _ ht.2]
  have hwends : (w (-T)).re * (w T).re < 0 := by
    obtain ⟨h3, h4⟩ := hsides
    simp only [w, Complex.I_mul_re, neg_mul_neg]
    have h5 : c * (C (r • v (-T))).im * (c * (C (r • v T)).im) < 0 := mul_neg_of_neg_of_pos h3 h4
    nlinarith [mul_self_nonneg c]
  have hwturn : ∀ t ∈ Icc (-T) T, (conj (w t) * w' t).im ≠ 0 := fun t ht => by
    have h := hturn t ht
    simp only [Complex.real_smul, map_mul, Complex.conj_ofReal] at h
    have heq : conj (w t) * w' t = ((r * r : ℝ) : ℂ) *
        (((r⁻¹ : ℝ) : ℂ) * conj (C (r • v t)) * fderiv ℝ C (r • v t) (v' t)) := by
      have hr' : (r : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hr0.ne'
      simp [w, w', Complex.real_smul]
      field_simp
      linear_combination (-(conj (C (r • v t)) * fderiv ℝ C (r • v t) (v' t))) * Complex.I_mul_I
    rw [heq, Complex.im_ofReal_mul]
    exact mul_ne_zero (mul_ne_zero hr0.ne' hr0.ne') h
  have hμev := eventually_existsUnique_zero_inverted hq hq0 hq1 (w := w)
    (w' := w') (show -T < T by linarith) hw hw' hwim (by simp [w, hre_ends.1])
    (by simp [w, hre_ends.2]) hwends hwturn
  obtain ⟨μ, ⟨⟨t', ⟨ht', ht'0⟩, ht'u⟩, hμd⟩, hμ1, hμ0⟩ := (hμev.and
    ((eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds one_pos)).and
      self_mem_nhdsWithin)).exists
  replace hμ0 : (0 : ℝ) < μ := hμ0
  refine ⟨μ, hμ0, hμ1, t', ht', ht'0, fun t ht h => ht'u t ⟨ht, h⟩, ?_⟩
  have hne0 := hμd t' ht' ht'0
  have hqd : DifferentiableAt ℝ q (μ • -(w t')⁻¹) := by
    by_contra hnd
    exact hne0 (by rw [fderiv_zero_of_not_differentiableAt hnd]; rfl)
  have hwne : w t' ≠ 0 := mul_ne_zero Complex.I_ne_zero (hu0 _ ht')
  have hi : HasDerivAt (fun y => μ • -(w y)⁻¹) (μ • (w' t' / w t' ^ 2)) t' :=
    ((((hasDerivAt_inv hwne).comp t' (hw t' ht')).neg).const_smul μ).congr_deriv (by
      congr 1; field_simp)
  exact ⟨_, hne0, hqd.hasFDerivAt.comp_hasDerivAt t' hi⟩

/-- The coordinate along the twisted band about the suture is between those of the ends of the
slid curve. -/
private theorem im_lt_of_strictMonoOn {C : ℝ × ℝ → ℂ} {c η r T₀ T : ℝ} (hC0 : C 0 = 0)
    (hmono : StrictMonoOn (fun t => c * (C (0, t)).im) (Icc (-η) η)) (hr0 : 0 < r) (hT0 : 0 < T)
    (hTT : T₀ < T) (hrη : r * T < η) :
    ∀ t, |t| ≤ r * T₀ →
      c * (C (0, t)).im < c * (C (0, r * T)).im ∧ c * (C (0, -(r * T))).im < c * (C (0, t)).im ∧
      c * (C (0, -(r * T))).im < 0 ∧ 0 < c * (C (0, r * T)).im := fun t ht => by
  have hlt : r * T₀ < r * T := mul_lt_mul_of_pos_left hTT hr0
  have hrT : 0 < r * T := mul_pos hr0 hT0
  obtain ⟨h3, h4⟩ := abs_le.1 ht
  have hm : ∀ {x y : ℝ}, x < y → -(r * T) ≤ x → y ≤ r * T →
      c * (C (0, x)).im < c * (C (0, y)).im := fun {x y} hxy hx hy =>
    hmono ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ hxy
  have h00 : c * (C ((0 : ℝ), (0 : ℝ))).im = 0 := by
    rw [show ((0 : ℝ), (0 : ℝ)) = 0 from rfl, hC0]; simp
  exact ⟨hm (by linarith) (by linarith) le_rfl, hm (by linarith) le_rfl (by linarith),
    (hm (by linarith) le_rfl hrT.le).trans_eq h00,
    h00.symm.trans_lt (hm hrT (by linarith) le_rfl)⟩

/-- Beyond the ends of the slid curve the twisted band is not met. -/
private theorem mul_ne_of_sides {C : ℝ × ℝ → ℂ} {v : ℝ → ℝ × ℝ} {c r T k t : ℝ} {z : ℂ}
    (hk : 1 ≤ k) (hend : (C (r • v t)).re = 0 → t = -T ∨ t = T)
    (hsides : c * z.im < c * (C (r • v T)).im ∧ c * (C (r • v (-T))).im < c * z.im ∧
      c * (C (r • v (-T))).im < 0 ∧ 0 < c * (C (r • v T)).im)
    (hz : z.re = 0) (heq : (k : ℂ) * C (r • v t) = z) : False := by
  have hre : k * (C (r • v t)).re = 0 := by rw [← Complex.re_ofReal_mul, heq, hz]
  have him : k * (c * (C (r • v t)).im) = c * z.im := by
    rw [← heq, Complex.im_ofReal_mul]; ring
  obtain ⟨h1, h2, h3, h4⟩ := hsides
  rcases hend ((mul_eq_zero.1 hre).resolve_left (by linarith)) with rfl | rfl <;> nlinarith

/-- A trajectory of the push stays in the disc and off its ends. -/
private theorem trajectory_spec {σ δ : ℝ} {A B x : ℂ} (hδ : 0 < Real.sin δ)
    (hσA : DiscPush.point σ δ 0 = A) (hσB : DiscPush.endPoint σ δ 0 = B) (hx : 0 ≤ x.re)
    (hx0 : x ≠ 0) :
    ‖DiscPush.point σ δ x‖ ≤ 1 ∧ DiscPush.point σ δ x ≠ A ∧ DiscPush.point σ δ x ≠ B := by
  have hden := DiscPush.den_ne_zero hδ hx
  obtain ⟨hn, hn1⟩ := DiscPush.norm_point_lt_one_iff (σ := σ) hδ hden
  refine ⟨hx.eq_or_lt.elim (fun h => (hn1.2 h.symm).le) fun h => (hn.2 h).le, fun h => hx0 ?_,
    fun h => (DiscPush.coord_point hδ.ne' hden).2
      (h.trans (hσB.symm.trans DiscPush.endPoint_zero))⟩
  have h' := congrArg (DiscPush.coord σ δ) (h.trans hσA.symm)
  rwa [(DiscPush.coord_point hδ.ne' hden).1, (DiscPush.coord_point hδ.ne'
    (DiscPush.den_ne_zero hδ (le_of_eq Complex.zero_re.symm))).1] at h'

variable {N M : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N] [TopologicalSpace M]
  [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
variable {ι : N → M} {γ : ℝ → M} {P P' : Piece N} {Q : Piece M} {a b : N} {φ : N → ℂ}
  {e : N → ℂ × ℝ → M} {τ : N → ℝ → ℝ} {g : M → ℝ}

omit [T2Space N] [SigmaCompactSpace N] [T2Space M] in
/-- A competitor read along the end of the push is a function with a simple zero there. -/
private theorem exists_endFunction (hQ : IsFilling ι γ P Q) (hg : Q.IsCompetitor g)
    (hheight : P'.height = P.height) (hsign : P'.sign = P.sign) (hφ : P'.IsSheet φ)
    {E : OpenPartialHomeomorph N M} (hPE : P.side ⊆ E.source) (hEι : ⇑E = ι)
    (hE : ContMDiffOn (𝓡 3) (𝓡 3) ∞ E E.source) {eD : OpenPartialHomeomorph (ℂ × ℝ) N}
    (heD : Chartwise.IsMeridianChart P.height eD)
    (hplane : ∀ p ∈ eD.source, (φ (eD p)).im = 0 ↔ p.2 = 0) {σ δ : ℝ} (hδ : 0 < Real.sin δ)
    {B : ℂ} (hσB : DiscPush.endPoint σ δ 0 = B) (hB : ‖B‖ = 1)
    (hBs : (B, (0 : ℝ)) ∈ eD.source) (hBb : eD (B, 0) = b) (hbP : P.height b = 0)
    (hbs : P.sign b = 0) (hb1 : φ b = 1) {d : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M} (hdk : KeepsPiece ι P d)
    (hbgood : d (ι b) ∉ closure (Q.side \ ι '' P.side)) :
    ∃ q : ℂ → ℝ, ContDiffAt ℝ ∞ q 0 ∧ q 0 = 0 ∧ fderiv ℝ q 0 1 ≠ 0 ∧
      ∀ z, q z = g (d (ι (eD (DiscPush.endPoint σ δ z, 0)))) := by
  have hbE : b ∈ E.source := hPE (show 0 ≤ P.height b from hbP.ge)
  have hopen : ∀ᶠ y in 𝓝 b, y ∈ E.source ∧ d (ι y) ∉ closure (Q.side \ ι '' P.side) := by
    refine (E.open_source.eventually_mem hbE).and ?_
    rw [← hEι]
    exact (d.continuous.continuousAt.comp (E.continuousAt hbE)).eventually
      (isClosed_closure.isOpen_compl.mem_nhds (hEι.symm ▸ hbgood))
  have hkey : ∀ y ∈ E.source, d (ι y) ∉ closure (Q.side \ ι '' P.side) → _ := fun y hy hy' =>
    hQ.sign_of_keepsPiece hdk hPE hEι hy hy'
  have hιb : MDifferentiableAt (𝓡 3) (𝓡 3) ι b :=
    hEι ▸ (hE.contMDiffAt (E.open_source.mem_nhds hbE)).mdifferentiableAt (by simp)
  set G₁ : N → ℝ := fun y => g (d (ι y))
  set H₁ : N → ℝ := fun y => Q.height (d (ι y))
  have hG₁ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) G₁ b :=
    (((hg.contMDiff.comp d.contMDiff) _).mdifferentiableAt (by simp)).comp b hιb
  have hH₁ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) H₁ b :=
    (((Q.isCompactSide.contMDiff.comp d.contMDiff) _).mdifferentiableAt (by simp)).comp b hιb
  obtain ⟨⟨-, hbh⟩, hbsg⟩ := hkey b hbE hbgood
  have hH₁b : H₁ b = 0 := hbh.2 hbP
  have hG₁b : G₁ b = 0 := (hg.zero_iff _ hH₁b).2 ((hbsg hbP).2.2 hbs)
  have hpair : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (P.height y, G₁ y)) b) := by
    refine surjective_mfderiv_prodMk_congr hH₁
      ((P.isCompactSide.contMDiff _).mdifferentiableAt (by simp)) hG₁ hH₁b hbP
      (P.isCompactSide.regular b hbP)
      (hopen.mono fun y hy h => ((hkey y hy.1 hy.2).1.1.1 h).le) ?_
    have hsm := Q.isCompactSide.contMDiff.prodMk_space hg.contMDiff
    have h2 := surjective_mfderiv_comp_diffeo hsm d (hg.transverse _ hH₁b hG₁b)
    rw [show (fun y => (H₁ y, G₁ y)) = ((fun z => (Q.height z, g z)) ∘ d) ∘ ι from rfl,
      mfderiv_comp b (((hsm.comp d.contMDiff) _).mdifferentiableAt (by simp)) hιb]
    obtain ⟨U, -, hPU, -, -, hιd⟩ := hQ.exists_nhds
    exact h2.comp (hιd b (hPU (show 0 ≤ P.height b from hbP.ge))).2
  have htriple : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
      (fun y => (P.height y, G₁ y, (φ y).im)) b) := by
    refine surjective_mfderiv_congr_on_zeros P.isCompactSide.contMDiff P.contMDiff_sign hG₁
      (((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) _).mdifferentiableAt (by simp)) hbP hbs
      (hopen.mono fun y hy hyh hys => ?_) ?_ hpair
    · obtain ⟨⟨-, hh⟩, hs⟩ := hkey y hy.1 hy.2
      exact (hg.zero_iff _ (hh.2 hyh)).2 ((hs hyh).2.2 hys)
    · rw [← hheight, ← hsign]
      exact hφ.transverse_sutures b (hheight.symm ▸ hbP) (hsign.symm ▸ hbs) hb1
  set q : ℂ → ℝ := fun z => g (d (ι (eD (DiscPush.endPoint σ δ z, 0))))
  have hend' : ContDiffAt ℝ ∞ (fun z => (DiscPush.endPoint σ δ z, (0 : ℝ))) (0 : ℂ) := by
    simp only [DiscPush.endPoint, div_eq_mul_inv]
    exact (contDiffAt_const.mul ((contDiffAt_const.add contDiffAt_id).mul
      ((contDiffAt_const.add (contDiffAt_const.mul contDiffAt_id)).inv (by simp)))).prodMk
        contDiffAt_const
  have hιB : ContMDiffAt (𝓡 3) (𝓡 3) ∞ ι b := hEι ▸ hE.contMDiffAt (E.open_source.mem_nhds hbE)
  have hq : ContDiffAt ℝ ∞ q 0 := contMDiffAt_iff_contDiffAt.1
    (((hg.contMDiff.comp d.contMDiff) _).comp_of_eq (hιB.comp_of_eq
      ((heD.contMDiffOn.contMDiffAt (eD.open_source.mem_nhds hBs)).comp_of_eq
        (contMDiffAt_iff_contDiffAt.2 hend') (by rw [hσB])) (by simp [hσB, hBb])) rfl)
  have hq0 : q 0 = 0 := by simp only [q, hσB, hBb]; exact hG₁b
  have hq1 : fderiv ℝ q 0 1 ≠ 0 := fun h1 => by
    set cb : ℝ → N := fun x => eD (DiscPush.endPoint σ δ x, 0)
    have hcb0 : cb 0 = b := by simp [cb, hσB, hBb]
    have hd1 : HasDerivAt (fun x : ℝ => (DiscPush.endPoint σ δ x, (0 : ℝ)))
        (Complex.exp (σ * Complex.I) * (1 - Complex.exp (-(δ * Complex.I)) ^ 2), (0 : ℝ)) 0 :=
      DiscPush.hasDerivAt_endPoint_zero.prodMk (hasDerivAt_const 0 0)
    have hcbm : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) cb 0 :=
      MDifferentiableAt.comp_of_eq (I' := 𝓘(ℝ, ℂ × ℝ)) (g := eD)
        (f := fun x : ℝ => (DiscPush.endPoint σ δ x, (0 : ℝ))) 0
        ((heD.contMDiffOn.contMDiffAt (eD.open_source.mem_nhds hBs)).mdifferentiableAt (by simp))
        hd1.differentiableAt.mdifferentiableAt (by simp [hσB])
    have hev1 : ∀ᶠ x : ℝ in 𝓝 0, (DiscPush.endPoint σ δ x, (0 : ℝ)) ∈ eD.source :=
      hd1.continuousAt.eventually (eD.open_source.mem_nhds (by simpa [hσB] using hBs))
    obtain ⟨d₁, hd₁0, hd₁⟩ := exists_hasDerivAt_ne_zero (c := cb) (L := eD.symm)
      (F := fun y => (P.height y, G₁ y, (φ y).im))
      (hcb0.symm ▸ ((P.isCompactSide.contMDiff b).mdifferentiableAt (by simp)).prodMk_space
        (hG₁.prodMk_space (((Complex.imCLM.contDiff.contMDiff.comp hφ.contMDiff) b
          ).mdifferentiableAt (by simp))))
      (hcb0.symm ▸ htriple) hcbm
      (hcb0.symm ▸ (heD.contMDiffOn_symm.contMDiffAt (eD.open_target.mem_nhds
        (hBb ▸ eD.map_source hBs))).mdifferentiableAt (by simp))
      (hd1.congr_of_eventuallyEq (hev1.mono fun x hx => eD.left_inv hx)) fun h0 => by
        have := congrArg Prod.fst h0
        simp [DiscPush.one_sub_sq_ne_zero hδ.ne'] at this
    refine hd₁0 (hd₁.unique ?_)
    have hqd : HasDerivAt (fun x : ℝ => q x) 0 0 :=
      h1 ▸ (hq.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ)
        Complex.ofRealCLM.hasDerivAt (by simp)
    refine ((hasDerivAt_const (0 : ℝ) (0 : ℝ)).prodMk (hqd.prodMk
      (hasDerivAt_const (0 : ℝ) (0 : ℝ)))).congr_of_eventuallyEq ?_
    filter_upwards [hev1] with x hx
    have hn : ‖DiscPush.endPoint σ δ x‖ = 1 := by
      rcases eq_or_ne x 0 with rfl | hx0
      · rw [Complex.ofReal_zero, hσB, hB]
      · have h0 : (x : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hx0
        have hre0 : (Complex.I / (x : ℂ)).re = 0 := by simp
        rw [← DiscPush.point_eq_endPoint h0]
        exact (DiscPush.norm_point_lt_one_iff hδ (DiscPush.den_ne_zero hδ hre0.ge)).2.2 hre0
    simp [cb, q, G₁, (heD.eq_zero_iff _ hx).2 hn, (hplane _ hx).2 rfl]
  exact ⟨q, hq, hq0, hq1, fun _ => rfl⟩

omit [T2Space N] [SigmaCompactSpace N] in
/-- The push along the trajectories in the disc, read through a move that keeps the piece, keeps
the filling. -/
private theorem exists_discMove (hQ : IsFilling ι γ P Q) {E : OpenPartialHomeomorph N M}
    (hPE : P.side ⊆ E.source) (hEι : ⇑E = ι) (hE : ContMDiffOn (𝓡 3) (𝓡 3) ∞ E E.source)
    (hE' : ContMDiffOn (𝓡 3) (𝓡 3) ∞ E.symm E.target) {eD : OpenPartialHomeomorph (ℂ × ℝ) N}
    (heD : Chartwise.IsMeridianChart P.height eD) {σ δ : ℝ} (hδ : 0 < Real.sin δ) {S : Set ℂ}
    (hS : IsCompact S) (hSre : ∀ x ∈ S, 0 ≤ x.re) {k : ℝ} (hk : 1 ≤ k)
    {d : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M} (hdk : KeepsPiece ι P d)
    (htraj : ∀ x ∈ S, ∀ c ∈ Icc 1 k,
      let p : ℂ × ℝ := (DiscPush.point σ δ ((c : ℂ) * x), 0)
      p ∈ eD.source ∧ eD p ∈ E.source ∧ d (ι (eD p)) ∉ closure (Q.side \ ι '' P.side) ∧
        (‖p.1‖ ≠ 1 ∨ P.sign (eD p) ≠ 0)) :
    ∃ G : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M,
      (∀ y, (0 < Q.height (d (G y)) ↔ 0 < Q.height (d y)) ∧
        (Q.height (d (G y)) = 0 ↔ Q.height (d y) = 0)) ∧
      (∀ y, Q.height (d y) = 0 → (0 < Q.sign (d (G y)) ↔ 0 < Q.sign (d y)) ∧
        (Q.sign (d (G y)) = 0 ↔ Q.sign (d y) = 0)) ∧
      ∀ x ∈ S, G (ι (eD (DiscPush.point σ δ x, 0))) =
        ι (eD (DiscPush.point σ δ ((k : ℂ) * x), 0)) := by
  set bad := closure (Q.side \ ι '' P.side)
  set He := eD.trans E
  have hHe : ∀ p, He p = ι (eD p) := fun p => by simp [He, hEι]
  have hHs : He.source = eD.source ∩ eD ⁻¹' E.source := eD.trans_source E
  set O : Set (ℂ × ℝ) := He.source ∩ (fun p => d (He p)) ⁻¹' badᶜ ∩
    ({p | ‖p.1‖ ≠ 1} ∪ eD.source ∩ (fun p => P.sign (eD p)) ⁻¹' {0}ᶜ)
  have hO : IsOpen O := ((d.continuous.comp_continuousOn He.continuousOn).isOpen_inter_preimage
    He.open_source isClosed_closure.isOpen_compl).inter ((isOpen_ne_fun continuous_fst.norm
      continuous_const).union ((P.contMDiff_sign.continuous.comp_continuousOn
        eD.continuousOn).isOpen_inter_preimage eD.open_source isOpen_compl_singleton))
  set He' := He.restrOpen O hO
  have hHe's : He'.source ⊆ O := fun p hp => hp.2
  have hHesm : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ He He.source := by
    rw [hHs]
    exact hE.comp (heD.contMDiffOn.mono inter_subset_left) fun p hp => hp.2
  have hHesm' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ He.symm He.target :=
    (heD.contMDiffOn_symm.comp (hE'.mono inter_subset_left) fun p hp => hp.2).mono
      (by rw [OpenPartialHomeomorph.trans_target])
  have hkey : ∀ y ∈ E.source, d (ι y) ∉ bad → _ := fun y hy hy' =>
    hQ.sign_of_keepsPiece hdk hPE hEι hy hy'
  obtain ⟨G, hGh, hGs, hGe⟩ := DiscPush.exists_push He' (hHesm.mono fun p hp => hp.1)
    (hHesm'.mono fun p hp => hp.1) hδ hS hSre hk
    (fun x hx c hc => by
      obtain ⟨h1, h2, h3, h4⟩ := htraj x hx c hc
      have hsrc : _ ∈ He.source := hHs.ge ⟨h1, h2⟩
      exact ⟨hsrc, ⟨hsrc, by rw [mem_preimage, hHe]; exact h3⟩,
        h4.imp id fun h => ⟨h1, h⟩⟩) (h := fun y => Q.height (d y)) (s := fun y => Q.sign (d y))
    (Q.continuous_sign.comp d.continuous)
    (fun p hp => by
      obtain ⟨⟨hpH, hpg⟩, -⟩ := hHe's hp
      rw [hHs] at hpH
      rw [mem_preimage, hHe] at hpg
      obtain ⟨⟨h1, h2⟩, -⟩ := hkey _ hpH.2 hpg
      show (0 < Q.height (d (He p)) ↔ _) ∧ (Q.height (d (He p)) = 0 ↔ _)
      rw [hHe, h1, h2]
      exact ⟨heD.pos_iff p hpH.1, heD.eq_zero_iff p hpH.1⟩)
    fun p hp hn => by
      obtain ⟨⟨hpH, hpg⟩, hps⟩ := hHe's hp
      rw [hHs] at hpH
      rw [mem_preimage, hHe] at hpg
      obtain ⟨-, hs⟩ := hkey _ hpH.2 hpg
      have hp0 := (heD.eq_zero_iff p hpH.1).2 hn
      show Q.sign (d (He p)) ≠ 0
      rw [hHe, Ne, (hs hp0).2]
      rcases hps with h | h
      · exact absurd hn h
      · exact h.2
  refine ⟨G, hGh, hGs, fun x hx => ?_⟩
  have h := hGe x hx
  rwa [show (⇑He' : ℂ × ℝ → M) = He from rfl, hHe, hHe] at h

/-- The core of the handle of a cancellation is pushed across the disc, so that a competitor moved
along crosses it once. -/
theorem IsFilling.exists_competitor_crossing_once (hQ : IsFilling ι γ P Q)
    (hch : ∀ x ∈ P.filled, IsHandleChart ι γ P Q x (e x) (τ x))
    (hconst : ∀ x ∈ P.filled, ∀ y ∈ connectedComponentIn P.filled x, e y = e x ∧ τ y = τ x)
    (hdisj : ∀ x ∈ P.filled, ∀ y ∈ P.filled, y ∉ connectedComponentIn P.filled x →
      Disjoint (e x '' handleBox) (e y '' handleBox))
    (hcov : ∀ y ∈ Q.side \ ι '' P.side, ∃ x ∈ P.filled, y ∈ e x '' handleBox)
    (hdem : IsDemotion P P') (hfill : P.filled = P'.filled ∪ connectedComponentIn P.sutures a)
    (hb : b ∈ P.sutures \ P.filled) (hφ : P'.IsSheet φ)
    (hD : Nonempty (P'.sheet φ ≃ₜ closedBall (0 : ℂ) 1)) (hab : P'.rim φ ∩ P'.sutures = {a, b})
    (hg : Q.IsCompetitor g) :
    ∃ (g' : M → ℝ) (l u t₀ : ℝ), Q.IsCompetitor g' ∧
      eulerCharacteristic ↥(Q.side ∩ g ⁻¹' {0}) = eulerCharacteristic ↥(Q.side ∩ g' ⁻¹' {0}) ∧
      (∀ t ∈ Ioo (-2 : ℝ) 2, 0 ≤ handleHeight (τ a) (0, t) ↔ t ∈ Icc l u) ∧
      t₀ ∈ Icc l u ∧ g' (e a (0, t₀)) = 0 ∧ (∀ t ∈ Icc l u, g' (e a (0, t)) = 0 → t = t₀) ∧
      ∀ d, HasDerivAt (fun t => g' (e a (0, t))) d t₀ → d ≠ 0 := by
  obtain ⟨hheight, hsign, -⟩ := hdem
  obtain ⟨⟨haP, ha1⟩, -, has⟩ := hab.ge (mem_insert a {b})
  obtain ⟨⟨hbP, hb1⟩, -, hbs⟩ := hab.ge (mem_insert_of_mem a (mem_singleton b))
  rw [hheight] at haP hbP
  rw [hsign] at has hbs
  have ha : a ∈ P.filled := hfill.ge (.inr (mem_connectedComponentIn (show a ∈ P.sutures from
    ⟨haP, has⟩)))
  have honly : ∀ y ∈ P.filled, φ y = 1 → y = a := fun y hy hy1 => by
    have hys := P.filled_subset hy
    rcases hab.le (show y ∈ P'.rim φ ∩ P'.sutures from
      ⟨⟨hheight ▸ hys.1, hy1⟩, hheight ▸ hys.1, hsign ▸ hys.2⟩) with h | h
    · exact h
    · exact absurd ((show y = b from h) ▸ hy) hb.2
  -- the disc
  obtain ⟨E, hPE, hEι, hE, hE'⟩ := hQ.exists_partialHomeomorph
  obtain ⟨eD, heD, hplane, hdisc⟩ := hφ.exists_discChart hD
  rw [hheight] at heD
  have hSP : P'.sheet φ ⊆ P.side := fun y hy => show 0 ≤ P.height y from hheight ▸ hy.1
  have hdsrc : ∀ w : ℂ, ‖w‖ ≤ 1 → (w, (0 : ℝ)) ∈ eD.source ∧ eD (w, 0) ∈ P'.sheet φ ∧
      eD (w, 0) ∈ E.source := fun w hw => by
    have h := hdisc.le (mem_image_of_mem _ (mem_closedBall_zero_iff.2 hw))
    exact ⟨heD.disc_subset ⟨mem_closedBall_zero_iff.2 hw, rfl⟩, h, hPE (hSP h)⟩
  have hend : ∀ y ∈ P.sutures, φ y = 1 → ∃ w : ℂ, ‖w‖ = 1 ∧ eD (w, 0) = y := fun y hy hy1 => by
    obtain ⟨w, hw, hwy⟩ := hdisc.ge (show y ∈ P'.sheet φ from ⟨by rw [hheight]; exact hy.1.ge, hy1⟩)
    refine ⟨w, (heD.eq_zero_iff _ (hdsrc w (mem_closedBall_zero_iff.1 hw)).1).1 ?_, hwy⟩
    rw [show eD (w, 0) = y from hwy]
    exact hy.1
  obtain ⟨A, hA, hAa⟩ := hend a ⟨haP, has⟩ ha1
  obtain ⟨B, hB, hBb⟩ := hend b hb.1 hb1
  have hne : A ≠ B := fun h => hb.2 (by rw [← hBb, ← h, hAa]; exact ha)
  obtain ⟨σ, δ, hδ, hσA, hσB⟩ := exists_angles hA hB hne
  -- the twist and the coordinate
  obtain ⟨Θ, R, hΘ, hΘs, hRe, hRfix, hRk, hbase, hzero, huniq⟩ :=
    (hch a ha).exists_twist_onto_sheet hQ hφ hheight hsign ha ha1 hPE hEι hE hE'
  obtain ⟨C, hC0, hC, hdet, ⟨c, η, hη, hmono⟩, hev⟩ :=
    (hch a ha).exists_discCoord hQ hPE hEι hE hE' heD (fun p hp => (hplane p hp).2) hδ
      (hdsrc _ (hσA.symm ▸ hA.le)).1 (hσA.symm ▸ hAa) (show 0 ≤ P.height a from haP.ge) hΘ hΘs
      hbase hzero
  have hband := hQ.eventually_band hch hconst hdisj ha hφ.isCompact_sheet hheight honly hRe hRfix
    R.continuous hbase huniq
  have haxis : Tendsto (fun t : ℝ => ((0 : ℝ), t)) (𝓝 0) (𝓝 0) :=
    (continuous_const.prodMk continuous_id).tendsto (0 : ℝ)
  obtain ⟨ρ, hρ, hball⟩ := Metric.eventually_nhds_iff.1 (hband.and (haxis.eventually hev))
  -- the slid curve
  obtain ⟨T₀, T, hT₀1, hTT, hT2, hflat, hshrink⟩ := hQ.exists_shrink hch hconst hdisj hcov
  obtain ⟨Φ₁, l, u, σs, σs', hΦh, hΦs, hl, hu, hlu, hσd, hσc, hσpos, hσl, hσu, hΦe⟩ :=
    (hch a ha).exists_slide hQ ⟨hT₀1.trans hTT, hT2⟩
      fun t ht h => hflat a ha t ht (hTT.le.trans h)
  have hT0 : 0 < T := by linarith
  set v : ℝ → ℝ × ℝ := fun t => (slideOffset T t, t)
  set v' : ℝ → ℝ × ℝ := fun t => (deriv (slideOffset T) t, 1)
  have hv : Continuous v := (contDiff_slideOffset T).continuous.prodMk continuous_id
  have hv' : Continuous v' :=
    ((contDiff_slideOffset T).continuous_deriv (by simp)).prodMk continuous_const
  have hvd : ∀ t, HasDerivAt v (v' t) t := fun t =>
    (((contDiff_slideOffset T).differentiable (by simp)) t).hasDerivAt.prodMk (hasDerivAt_id t)
  have hξ : ∀ t ∈ Icc (-T) T, _ := fun t ht => slideOffset_spec hT0 hT2 ht
  have hξT : slideOffset T T = 0 ∧ slideOffset T (-T) = 0 := by
    constructor <;> simp [slideOffset, (show (1 : ℝ) + T ^ 2 / 8 ≠ 0 by positivity)]
  -- a small scale
  have hturn := eventually_scaled_mem hC hC0
    ((isCompact_Icc (a := -T) (b := T)).image (hv.prodMk hv'))
    (W := {p : ℂ × ℂ | (conj p.1 * p.2).im ≠ 0})
    (isOpen_ne_fun (Complex.continuous_im.comp ((Complex.continuous_conj.comp continuous_fst).mul
      continuous_snd)) continuous_const)
    (by
      rintro _ ⟨t, ht, rfl⟩
      refine hdet _ _ (ne_of_gt ?_)
      have := (hξ t ht).2.2.2
      simp only [v, v']
      linarith)
  have hnear := eventually_forall_smul hv (hev.and ((hC.eventually (by simp)).mono fun x hx =>
    hx.differentiableAt (by simp))) (isCompact_Icc (a := -T) (b := T))
  have hnear' := eventually_forall_smul hv (hC.eventually (by simp))
    (isCompact_Icc (a := -T) (b := T))
  have hsmall : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < 1 ∧ r * T < η ∧ r * T < ρ := by
    refine eventually_nhdsWithin_of_eventually_nhds ?_
    have h : Tendsto (fun r : ℝ => r * T) (𝓝 0) (𝓝 0) := by
      simpa using (continuous_mul_const T).tendsto (0 : ℝ)
    exact (eventually_lt_nhds one_pos).and ((h.eventually (eventually_lt_nhds hη)).and
      (h.eventually (eventually_lt_nhds hρ)))
  obtain ⟨r, hr1, hr2, hr3, hr4, hr5⟩ := ((hturn.filter_mono (nhdsGT_le_nhdsNE 0)).and
    (hnear.and (hnear'.and (hsmall.and self_mem_nhdsWithin)))).exists
  obtain ⟨hrlt, hrη, hrρ⟩ := hr4
  have hr0 : (0 : ℝ) < r := hr5
  obtain ⟨D, hDk, hDe, -, hDband⟩ := hshrink r ⟨hr0, hrlt.le⟩
  set d : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := (D.trans R).symm
  have hdk : KeepsPiece ι P d := hDk.comp hRk
  set bad := closure (Q.side \ ι '' P.side)
  -- the sheet meets the moved handles only in the twisted half plane
  have hbad : ∀ w : ℂ, ‖w‖ ≤ 1 → d (ι (eD (w, 0))) ∈ bad → ∃ t, |t| ≤ r * T₀ ∧
      w = DiscPush.point σ δ (C (0, t)) ∧
      C (0, t) + Complex.I * Complex.exp (-(δ * Complex.I)) ≠ 0 ∧ (C (0, t)).re = 0 := by
    intro w hw hwb
    obtain ⟨hws, hwS, hwE⟩ := hdsrc w hw
    obtain ⟨x, hx, p, hp, hp2, hpe⟩ := hDband _
      ((hRk.1 (ι (eD (w, 0)))).2 (mem_image_of_mem ι (hSP hwS))) hwb
    have hdist : dist p.2 0 < ρ := by
      rw [dist_zero_right, Real.norm_eq_abs]
      exact hp2.trans_lt ((mul_le_mul_of_nonneg_left hTT.le hr0.le).trans_lt hrρ)
    obtain ⟨hb', hden, hsrc, hsE, hXe, -, hre⟩ := hball hdist
    refine ⟨p.2, hp2, ?_, hden, hre.2 rfl⟩
    have h := hb' _ hwS x hx p.1 hp (by
      show R (e x p) = _
      rw [← hpe, R.apply_symm_apply])
    simp only [add_zero, Complex.ofReal_one] at hXe
    have hy := E.injOn hwE hsE (by rw [hEι, h, hXe])
    exact congrArg Prod.fst (eD.injOn hws hsrc hy)
  set S : Set ℂ := (fun t => C (r • v t)) '' Icc (-T) T
  have hS : IsCompact S := isCompact_Icc.image_of_continuousOn fun t ht =>
    ((hr2 t ht).2.continuousAt.comp (f := fun t => r • v t)
      (hv.const_smul r).continuousAt).continuousWithinAt
  have hre : ∀ t ∈ Icc (-T) T,
      0 ≤ (C (r • v t)).re ∧ ((C (r • v t)).re = 0 → t = -T ∨ t = T) := by
    intro t ht
    obtain ⟨-, -, -, -, hpos, hz⟩ := (hr2 t ht).1
    obtain ⟨h0, -, hT', -⟩ := hξ t ht
    have hv1 : (r • v t).1 = r * slideOffset T t := rfl
    rw [hv1] at hpos hz
    refine ⟨?_, fun h => hT' ((mul_eq_zero.1 (hz.1 h)).resolve_left hr0.ne')⟩
    rcases h0.eq_or_lt with h | h
    · exact (hz.2 (by rw [← h, mul_zero])).ge
    · exact (hpos.2 (mul_pos hr0 h)).le
  have hu0 : ∀ t ∈ Icc (-T) T, C (r • v t) ≠ 0 := fun t ht h => by
    refine hr1 _ (mem_image_of_mem _ ht) ?_
    simp [h]
  have hends := im_lt_of_strictMonoOn hC0 hmono hr0 hT0 hTT hrη
  rw [show ((0 : ℝ), r * T) = r • v T by simp [v, hξT.1],
    show ((0 : ℝ), -(r * T)) = r • v (-T) by simp [v, hξT.2]] at hends
  have htraj : ∀ x ∈ S, ∀ k : ℝ, 1 ≤ k →
      let p : ℂ × ℝ := (DiscPush.point σ δ ((k : ℂ) * x), 0)
      p ∈ eD.source ∧ eD p ∈ E.source ∧ d (ι (eD p)) ∉ bad ∧
        (‖p.1‖ ≠ 1 ∨ P.sign (eD p) ≠ 0) := by
    rintro _ ⟨t, ht, rfl⟩ k hk
    have hkre : 0 ≤ ((k : ℂ) * C (r • v t)).re := by
      rw [Complex.re_ofReal_mul]; exact mul_nonneg (zero_le_one.trans hk) (hre t ht).1
    obtain ⟨hle, hne0, hneB⟩ := trajectory_spec (σ := σ) hδ hσA hσB hkre
      (mul_ne_zero (Complex.ofReal_ne_zero.2 (zero_lt_one.trans_le hk).ne') (hu0 t ht))
    obtain ⟨hws, hwS, hwE⟩ := hdsrc _ hle
    refine ⟨hws, hwE, fun hbd => ?_, or_iff_not_imp_left.2 fun hn h0 => ?_⟩
    · obtain ⟨s, hs, hps, hden', hres⟩ := hbad _ hle hbd
      have heq := congrArg (DiscPush.coord σ δ) hps
      rw [(DiscPush.coord_point hδ.ne' (DiscPush.den_ne_zero hδ hkre)).1,
        (DiscPush.coord_point hδ.ne' hden').1] at heq
      exact mul_ne_of_sides hk ((hre t ht).2) (hends s hs) hres heq
    · have hh := (heD.eq_zero_iff _ hws).2 (not_not.1 hn)
      rcases hab.le (show eD _ ∈ P'.rim φ ∩ P'.sutures from
        ⟨⟨hheight ▸ hh, hwS.2⟩, hheight ▸ hh, hsign ▸ h0⟩) with h | h
      · exact hne0 (congrArg Prod.fst (eD.injOn hws (hdsrc A hA.le).1 (h.trans hAa.symm)))
      · exact hneB (congrArg Prod.fst (eD.injOn hws (hdsrc B hB.le).1
          ((show eD _ = b from h).trans hBb.symm)))
  have hbgood : d (ι b) ∉ bad := fun h => by
    obtain ⟨t, -, ht, hden, -⟩ := hbad B hB.le (hBb.symm ▸ h)
    exact (DiscPush.coord_point hδ.ne' hden).2
      (ht.symm.trans (hσB.symm.trans DiscPush.endPoint_zero))
  obtain ⟨q, hq, hq0, hq1, hqe⟩ := exists_endFunction hQ hg hheight hsign hφ hPE hEι hE heD
    (fun p hp => (hplane p hp).2) hδ hσB hB (hdsrc B hB.le).1 hBb hbP hbs hb1 hdk hbgood
  obtain ⟨-, -, h3, h4⟩ := hends 0 (by simp; positivity)
  have hq' : ContDiffAt ℝ 1 q 0 := hq.of_le (by simp)
  have hre_ends : (C (r • v (-T))).re = 0 ∧ (C (r • v T)).re = 0 :=
    ⟨(hr2 (-T) (left_mem_Icc.2 (by linarith))).1.2.2.2.2.2.2 (by simp [v, hξT.2]),
      (hr2 T (right_mem_Icc.2 (by linarith))).1.2.2.2.2.2.2 (by simp [v, hξT.1])⟩
  have hturn' : ∀ t ∈ Icc (-T) T,
      (conj (r⁻¹ • C (r • v t)) * fderiv ℝ C (r • v t) (v' t)).im ≠ 0 :=
    fun t ht => hr1 (v t, v' t) ⟨t, ht, rfl⟩
  obtain ⟨μ, hμ0, hμ1, t', ht', ht'0, ht'u, z', hz'0, hz'⟩ := exists_scale (v := v) (v' := v')
    (C := C) (c := c) hq' hq0 hq1 hT0 hr0 hvd hv' hr3 hre hre_ends ⟨h3, h4⟩ hturn'
  -- the push
  have hk : 1 ≤ μ⁻¹ := (one_le_inv₀ hμ0).2 hμ1.le
  obtain ⟨G, hGh, hGs, hGe⟩ := exists_discMove hQ hPE hEι hE hE' heD hδ hS
    (by rintro _ ⟨t, ht, rfl⟩; exact (hre t ht).1) hk hdk fun x hx k hk => htraj x hx k hk.1
  set Φ : M ≃ₘ^∞⟮𝓡 3, 𝓡 3⟯ M := Φ₁.trans (((D.trans R).trans G).trans d)
  have hback : ∀ y, d ((D.trans R) y) = y := fun y => (D.trans R).symm_apply_apply y
  have hΦ : ∀ y, Φ y = d (G ((D.trans R) (Φ₁ y))) := fun y => rfl
  have hh : ∀ y, (0 < Q.height (Φ y) ↔ 0 < Q.height y) ∧
      (Q.height (Φ y) = 0 ↔ Q.height y = 0) := fun y => by
    obtain ⟨h1, h2⟩ := hGh ((D.trans R) (Φ₁ y))
    simp only [hback] at h1 h2
    rw [hΦ]
    exact ⟨h1.trans (hΦh y).1, h2.trans (hΦh y).2⟩
  have hs : ∀ y ∈ Q.edge, (0 < Q.sign (Φ y) ↔ 0 < Q.sign y) ∧
      (Q.sign (Φ y) = 0 ↔ Q.sign y = 0) := fun y hy => by
    have h0 : Q.height (Φ₁ y) = 0 := (hΦh y).2.2 hy
    obtain ⟨h1, h2⟩ := hGs ((D.trans R) (Φ₁ y)) (show Q.height (d _) = 0 by rw [hback]; exact h0)
    simp only [hback] at h1 h2
    rw [hΦ]
    exact ⟨h1.trans (hΦs y hy).1, h2.trans (hΦs y hy).2⟩
  obtain ⟨hg', hχ⟩ := hQ.isCompetitor_comp hg Φ hh hs
  have hval : ∀ t ∈ Icc l u,
      g (Φ (e a (0, t))) = q (μ • -(Complex.I * C (r • v (σs t)))⁻¹) := fun t ht => by
    obtain ⟨hσI, hΦt⟩ := hΦe t ht
    obtain ⟨hξ0, hξ1, -, -⟩ := hξ _ hσI
    have hnorm : ‖(slideCurve T (σs t)).1‖ = 1 + slideOffset T (σs t) := by
      simp only [slideCurve, Complex.norm_real, Real.norm_eq_abs, slideOffset]
      rw [abs_of_pos (by positivity)]
      ring
    have hsb : slideCurve T (σs t) ∈ shrinkBox T :=
      ⟨by rw [hnorm]; constructor <;> linarith, hσI⟩
    have hsh : shrinkPoint r (slideCurve T (σs t)) =
        (((1 + (r • v (σs t)).1 : ℝ) : ℂ), (r • v (σs t)).2) := by
      refine Prod.ext ?_ rfl
      show ((1 + r * (‖(slideCurve T (σs t)).1‖ - 1)) / ‖(slideCurve T (σs t)).1‖) •
        (slideCurve T (σs t)).1 = _
      rw [hnorm, Complex.real_smul, show (slideCurve T (σs t)).1 =
        ((1 + slideOffset T (σs t) : ℝ) : ℂ) by simp [slideCurve, slideOffset],
        ← Complex.ofReal_mul, div_mul_cancel₀ _ (by linarith)]
      simp [v]
    obtain ⟨-, hsrc, -, hXe, -, -⟩ := (hr2 _ hσI).1
    have hz : ((μ⁻¹ : ℝ) : ℂ) * C (r • v (σs t)) =
        Complex.I / (μ • -(Complex.I * C (r • v (σs t)))⁻¹) := by
      have hμ' : (μ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hμ0.ne'
      have hne := hu0 _ hσI
      simp only [Complex.real_smul, Complex.ofReal_inv]
      field_simp
      simp [Complex.I_sq]
    have hne : μ • -(Complex.I * C (r • v (σs t)))⁻¹ ≠ 0 :=
      smul_ne_zero hμ0.ne' (neg_ne_zero.2 (inv_ne_zero (mul_ne_zero Complex.I_ne_zero (hu0 _ hσI))))
    rw [hΦ, hΦt, show (D.trans R) (e a (slideCurve T (σs t))) =
      ι (eD (DiscPush.point σ δ (C (r • v (σs t))), 0)) from ?_,
      hGe _ (mem_image_of_mem _ hσI), hz, DiscPush.point_eq_endPoint hne]
    · rw [hqe]
    · show R (D _) = _
      rw [hDe a ha _ hsb, hRe _ (shrinkBox_subset hT2 (shrinkPoint_mem ⟨hr0.le, hrlt.le⟩ hsb)),
        hsh, hXe]
  -- the zero
  have hlu' : l < u := by linarith [hl.2, hu.1]
  have hσmono : StrictMonoOn σs (Icc l u) :=
    strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc l u)
      (fun s _ => (hσd s).continuousAt.continuousWithinAt) (fun s _ => (hσd s).hasDerivWithinAt)
      fun s hs => hσpos s (interior_subset hs)
  obtain ⟨t₀, ht₀, hσt₀⟩ := intermediate_value_Icc hlu'.le
    (fun s _ => (hσd s).continuousAt.continuousWithinAt) (show t' ∈ Icc (σs l) (σs u) by
      rw [hσl, hσu]; exact ht')
  refine ⟨g ∘ Φ, l, u, t₀, hg', hχ, hlu, ht₀, ?_, fun t ht h0 => ?_, fun dd hdd => ?_⟩
  · rw [comp_apply, hval t₀ ht₀, hσt₀, ht'0]
  · rw [comp_apply, hval t ht] at h0
    exact hσmono.injOn ht ht₀ ((ht'u _ (hΦe t ht).1 h0).trans hσt₀.symm)
  · intro hdd0
    subst hσt₀
    have h1 := (hz'.comp t₀ (hσd t₀)).hasDerivWithinAt (s := Icc l u)
    have h2 := (uniqueDiffOn_Icc hlu' t₀ ht₀).eq_deriv _
      ((hdd.hasDerivWithinAt (s := Icc l u)).congr_of_mem (fun y hy => (hval y hy).symm) ht₀) h1
    rw [hdd0] at h2
    exact mul_ne_zero hz'0 (hσpos t₀ ht₀).ne' h2.symm

end Canon.Sutured

end
