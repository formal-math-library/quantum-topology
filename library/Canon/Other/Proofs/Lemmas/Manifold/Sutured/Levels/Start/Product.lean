import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Levels.Start.Slabs
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.SameSets
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Piece.Scaled
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Start.FirstPiece

/-!
# The first piece in its window

For small width the first piece, moved into the window, has the sets of a piece that lies in the
window: its one suture is the line at a tip next to the real direction, about which height and
sign are functions of the point of the normal disc, and on middle levels the sutures cross the
levels.

## Main results

* `Canon.Sutured.IsSurfaceExterior.eventually_startPiece`
-/

noncomputable section

open Set Metric Function Topology Filter
open scoped Manifold ContDiff RealInnerProductSpace

attribute [local instance] finrank_real_complex_fact'

namespace Canon.Sutured

open ThinPosition

/-- A point of the plane in the basis of a non-zero `w` and `i w`. -/
private theorem eq_smul_add_smul_I_mul {w : ℂ} (hw : w ≠ 0) (v : ℂ) :
    v = (v / w).re • w + (v / w).im • (Complex.I * w) := by
  conv_lhs => rw [← div_mul_cancel₀ v hw, ← Complex.re_add_im (v / w)]
  simp only [Complex.real_smul]
  ring

/-- Two functionals on the plane that are jointly onto have a non-zero minor in a basis. -/
private theorem minor_ne_zero {A B : ℂ →L[ℝ] ℝ} {w : ℂ} (hw : w ≠ 0)
    (h : ∀ a b : ℝ, ∃ v, A v = a ∧ B v = b) :
    A w * B (Complex.I * w) - A (Complex.I * w) * B w ≠ 0 := fun h0 => by
  obtain ⟨p, hp, hp'⟩ := h 1 0
  obtain ⟨q, hq, hq'⟩ := h 0 1
  rw [eq_smul_add_smul_I_mul hw p, map_add, map_smul, map_smul] at hp hp'
  rw [eq_smul_add_smul_I_mul hw q, map_add, map_smul, map_smul] at hq hq'
  simp only [smul_eq_mul] at hp hp' hq hq'
  have e : ((p / w).re * (q / w).im - (q / w).re * (p / w).im) *
      (A w * B (Complex.I * w) - A (Complex.I * w) * B w) = 1 := by
    linear_combination ((q / w).re * B w + (q / w).im * B (Complex.I * w)) * hp + hq' -
      ((q / w).re * A w + (q / w).im * A (Complex.I * w)) * hp'
  rw [h0, mul_zero] at e
  exact zero_ne_one e

/-- The radial height of the exterior increases with the radius. -/
private theorem exteriorHeight_strictMono {a b : ℝ} (ha : 0 ≤ a) (h : a < b) :
    (3 * a - 1) / (1 + a) < (3 * b - 1) / (1 + b) := by
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  nlinarith

/-- Where both equations of the rounded cut hold on the unit circle and the width is small, the
height is less than one and the value is near one. -/
private theorem cut_equations_small {u : ℂ} (hu : ‖u‖ = 1) {h ε δ : ℝ} (hε : 0 < ε)
    (hε₁ : ε < 1 / 10) (hδ : 0 < δ) (hε₂ : ε < δ ^ 3)
    (hH : Complex.normSq (u - 1) * h = ε) (hS : Complex.normSq (u - 1) * 2 = h * u.im) :
    0 < h ∧ h < 1 ∧ ‖u - 1‖ < δ := by
  set G := Complex.normSq (u - 1) with hG
  have hn : u.re * u.re + u.im * u.im = 1 := by
    rw [← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hu, one_pow]
  have hre : u.re = 1 - G / 2 := by
    rw [hG, Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im]
    linear_combination (1 / 2 : ℝ) * hn
  have him : u.im * u.im = G - G * G / 4 := by
    rw [hre] at hn
    linear_combination hn
  have hG0 : 0 < G := (Complex.normSq_nonneg _).lt_of_ne' fun h0 => by
    rw [← hG] at h0
    rw [h0, zero_mul] at hH
    exact hε.ne hH
  have hh : 0 < h := by nlinarith
  have hkey : 4 * G = h ^ 2 * (1 - G / 4) := by
    refine mul_left_cancel₀ hG0.ne' ?_
    linear_combination (G * 2 + h * u.im) * hS + h ^ 2 * him
  have hG3 : G ^ 3 ≤ ε ^ 2 / 4 := by
    rw [← hH]
    nlinarith [mul_le_mul_of_nonneg_left (show 4 * G ≤ h ^ 2 by nlinarith) (sq_nonneg G)]
  have hG1 : G < 1 := by
    by_contra! hc
    have : 1 ≤ G ^ 3 := one_le_pow₀ hc
    nlinarith
  refine ⟨hh, ?_, ?_⟩
  · by_contra! hc
    nlinarith [mul_le_mul hc hc zero_le_one (zero_le_one.trans hc)]
  · have hsq : ‖u - 1‖ ^ 2 = G := by rw [hG, Complex.normSq_eq_norm_sq]
    by_contra! hc
    have h1 : δ ^ 2 ≤ G := hsq ▸ pow_le_pow_left₀ hδ.le hc 2
    have h2 : (δ ^ 2) ^ 3 ≤ G ^ 3 := pow_le_pow_left₀ (sq_nonneg δ) h1 3
    nlinarith [mul_lt_mul'' hε₂ hε₂ hε.le hε.le, sq_nonneg ε]

variable {K : Knot} {F : SeifertSurface K.1} {τ : Circle × ℂ → EuclideanSpace ℝ (Fin 3)}
  {E : Piece SphereThree} {φ : SphereThree → ℂ} {S : SpanningMap K}
  {Ψ : SphereThree ≃ₘ⟮𝓡 3, 𝓡 3⟯ SphereThree} {W : Window K} {δ : ℝ}

/-- For small width the first piece moved into the window has the sets of a piece in the window
whose sutures cross the middle levels. -/
theorem IsSurfaceExterior.eventually_startPiece (hX : IsSurfaceExterior F τ E φ)
    (hS : ∀ z w, S.tube (z, w) = toSphereThree (τ (z, BorromeanTubes.squeeze 2 w)))
    (hA : ∀ x ∈ E.side, S.angle x = φ x) (htube : ∀ p, W.tube p = Ψ (S.tube p)) (hδ : 0 < δ)
    (htips : ∀ w : ℂ, 1 / 5 < ‖w‖ → ‖w‖ < 1 → ‖w - (‖w‖ : ℂ)‖ < δ * ‖w‖ → w ∈ W.tips) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ P₀ : Piece SphereThree, E.IsAdmissibleWidth φ ε →
      P₀.height = E.cutHeight φ ε →
      (∀ x ∈ P₀.edge, (0 < P₀.sign x ↔ 0 < E.cutSign φ x) ∧
        (P₀.sign x = 0 ↔ E.cutSign φ x = 0)) →
      P₀.filled = P₀.sutures →
      ∃ Q : Piece SphereThree, (P₀.comap Ψ.symm).HasSameSets Q ∧
        Q.height = (E.comap Ψ.symm).cutHeight (φ ∘ Ψ.symm) ε ∧ IsInWindow W Q ∧
        ∀ x, Q.height x = 0 → Q.sign x = 0 → levelHeight x ∈ Icc W.bottom W.top →
          Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ)
            (fun y => (Q.height y, Q.sign y, levelHeight y)) x) := by
  filter_upwards [hX.eventually_exists_firstPiece,
    Ioo_mem_nhdsGT (show (0 : ℝ) < min (1 / 10) (δ ^ 3) by positivity)] with ε hfirst hε P₀ hadm hh
      hiff hfill
  obtain ⟨P₁, -, hh₁, hiff₁, -, ⟨w₀, hw₀, hw₀', hsut₁⟩, -, -⟩ := hfirst
  -- a piece with the sets of the first piece and a multiple of the cut sign
  obtain ⟨R, C, hC, hRh, hRs, -⟩ := exists_piece_of_transverse
    (hadm.2 ε ⟨hadm.1, le_rfl⟩).1 (hh ▸ P₀.isConnected)
    (E.contMDiff_cutSign hX.isSheet.contMDiff)
    (hadm.2 ε ⟨hadm.1, le_rfl⟩).2
  set Q₁ : Piece SphereThree :=
    { R with
      filled := R.sutures
      filled_subset := subset_rfl
      filled_components := fun _ _ => connectedComponentIn_subset _ _ }
  have hQh : Q₁.height = E.cutHeight φ ε := hRh
  have hQs : Q₁.sign = fun x => C * E.cutSign φ x := hRs
  have hsame : P₀.HasSameSets Q₁ := by
    refine ⟨?_, Set.ext fun x => ?_, Set.ext fun x => ?_, ?_⟩
    · show {x | 0 ≤ Q₁.height x} = {x | 0 ≤ P₀.height x}
      rw [hQh, hh]
    · show (Q₁.height x = 0 ∧ 0 ≤ Q₁.sign x) ↔ (P₀.height x = 0 ∧ 0 ≤ P₀.sign x)
      rw [hQh, ← hh]
      refine and_congr_right fun hx => ?_
      rw [le_iff_lt_or_eq, le_iff_lt_or_eq, eq_comm, @eq_comm _ 0 (P₀.sign x),
        (hiff x hx).1, (hiff x hx).2, hQs]
      simp [hC, hC.ne', mul_pos_iff_of_pos_left]
    · show (Q₁.height x = 0 ∧ Q₁.sign x ≤ 0) ↔ (P₀.height x = 0 ∧ P₀.sign x ≤ 0)
      rw [hQh, ← hh]
      refine and_congr_right fun hx => ?_
      rw [← not_lt, ← not_lt, (hiff x hx).1, hQs, mul_pos_iff_of_pos_left hC]
    · rw [hfill]
      ext x
      show (Q₁.height x = 0 ∧ Q₁.sign x = 0) ↔ (P₀.height x = 0 ∧ P₀.sign x = 0)
      rw [hQh, ← hh]
      refine and_congr_right fun hx => ?_
      rw [(hiff x hx).2, hQs, mul_eq_zero, or_iff_right hC.ne']
  -- the suture in the tube of the spanning map
  obtain ⟨w₁, hsq⟩ := exists_squeeze_two hw₀'
  have hsut : ∀ x, Q₁.height x = 0 ∧ Q₁.sign x = 0 ↔ ∃ z, S.tube (z, w₁) = x := fun x => by
    rw [hQh, hQs]
    simp only [mul_eq_zero, hC.ne', false_or]
    have h1 : x ∈ P₁.sutures ↔ E.cutHeight φ ε x = 0 ∧ E.cutSign φ x = 0 := by
      show P₁.height x = 0 ∧ P₁.sign x = 0 ↔ _
      rw [← hh₁]
      exact and_congr_right fun hx => (hiff₁ x hx).2
    rw [← h1, hsut₁]
    simp [hS, hsq]
  -- height and sign in the tube outside the radius of the edge
  set G : ℂ → ℝ := fun w => Complex.normSq (w / (‖w‖ : ℂ) - 1) with hG
  set g : ℝ → ℝ := fun n => (3 * n - 1) / (1 + n) with hg
  have hval : ∀ z w, 1 ≤ 3 * ‖w‖ ^ 2 →
      E.cutHeight φ ε (S.tube (z, w)) = G w * g (‖w‖ ^ 2) - ε ∧
      E.cutSign φ (S.tube (z, w)) = G w * 2 - g (‖w‖ ^ 2) * (w / (‖w‖ : ℂ)).im := fun z w hw => by
    have hw0 : w ≠ 0 := fun h => by norm_num [h] at hw
    have hu : φ (S.tube (z, w)) = w / (‖w‖ : ℂ) := by
      rw [← hA _ ((hX.mem_side_spanningTube_iff hS z w).2 hw), S.angle_tube z w hw0]
    simp [Piece.cutHeight, Piece.cutSign, Piece.cutGauge, hu, hX.sign_eq,
      hX.height_spanningTube hS, hG, hg]
  have hw₁side : 1 ≤ 3 * ‖w₁‖ ^ 2 := by
    refine (hX.mem_side_spanningTube_iff hS 1 w₁).1 (?_ : 0 ≤ E.height _)
    have h : E.cutHeight φ ε (S.tube (1, w₁)) = 0 := hQh ▸ ((hsut _).2 ⟨1, rfl⟩).1
    exact (E.cutHeight_nonneg_subset hε.1 h.ge).1.le
  have hw0 : w₁ ≠ 0 := fun h => by norm_num [h] at hw₁side
  have hn : 0 < ‖w₁‖ := norm_pos_iff.2 hw0
  have heq : G w₁ * g (‖w₁‖ ^ 2) = ε ∧
      G w₁ * 2 = g (‖w₁‖ ^ 2) * (w₁ / (‖w₁‖ : ℂ)).im := by
    obtain ⟨e1, e2⟩ := (hsut _).2 ⟨1, rfl⟩
    rw [hQh, (hval 1 w₁ hw₁side).1] at e1
    rw [hQs] at e2
    have e2' := (mul_eq_zero.1 e2).resolve_left hC.ne'
    rw [(hval 1 w₁ hw₁side).2] at e2'
    exact ⟨sub_eq_zero.1 e1, sub_eq_zero.1 e2'⟩
  obtain ⟨hg0, hg1, hu1⟩ := cut_equations_small
    (show ‖w₁ / (‖w₁‖ : ℂ)‖ = 1 by simp [hw0]) hε.1 (hε.2.trans_le (min_le_left _ _)) hδ
    (hε.2.trans_le (min_le_right _ _)) heq.1 heq.2
  have hden : 0 < 1 + ‖w₁‖ ^ 2 := by positivity
  have hlo : 1 < 3 * ‖w₁‖ ^ 2 := by
    rw [hg, div_pos_iff_of_pos_right hden] at hg0
    linarith
  have hhi : ‖w₁‖ < 1 := by
    rw [hg, div_lt_one hden] at hg1
    nlinarith
  have htip : w₁ ∈ W.tips := by
    refine htips w₁ (by nlinarith) hhi ?_
    have e : w₁ - (‖w₁‖ : ℂ) = (‖w₁‖ : ℂ) * (w₁ / (‖w₁‖ : ℂ) - 1) := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (by exact_mod_cast hn.ne')]
    rw [e, norm_mul, Complex.norm_real, norm_norm, mul_comm δ]
    exact mul_lt_mul_of_pos_left hu1 hn
  have hG0 : 0 < G w₁ := pos_of_mul_pos_left (heq.1 ▸ hε.1) hg0.le
  set Q := Q₁.comap Ψ.symm
  refine ⟨Q, hsame.comap Ψ.symm, funext fun x => congrFun hQh (Ψ.symm x), ?_⟩
  set V : Set ℂ := {w | 1 < 3 * ‖w‖ ^ 2 ∧ ‖w‖ < 1}
  have hV : IsOpen V :=
    (isOpen_lt continuous_const (continuous_norm.pow 2 |>.const_smul (3 : ℝ) |>.congr
      fun w => by simp)).inter (isOpen_lt continuous_norm continuous_const)
  have hsymm : ∀ p, Ψ.symm (W.tube p) = S.tube p := fun p => by
    rw [htube, Ψ.symm_apply_apply]
  set H : ℂ → ℝ := fun w => Q.height (W.tube (1, w))
  set T : ℂ → ℝ := fun w => Q.sign (W.tube (1, w))
  have hprod : ∀ θ, ∀ w ∈ V, Q.height (W.tube (θ, w)) = H w ∧ Q.sign (W.tube (θ, w)) = T w :=
    fun θ w hw => by
      show Q₁.height (Ψ.symm _) = Q₁.height (Ψ.symm _) ∧ Q₁.sign (Ψ.symm _) = Q₁.sign (Ψ.symm _)
      rw [hsymm, hsymm, hQh, hQs]
      simp [hval _ w hw.1.le]
  have hHd : ∀ G' : SphereThree → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ G' →
      Differentiable ℝ fun w : ℂ => G' (W.tube (1, w)) := fun G' hG' =>
    (hG'.comp (W.contMDiff_tube.comp
      (contMDiff_const.prodMk contMDiff_id))).contDiff.differentiable (by simp)
  have hQc : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ Q.height := Q.isCompactSide.contMDiff
  -- the height rises along the ray
  have hray : 0 < fderiv ℝ H w₁ w₁ := by
    have hd : HasDerivAt (fun t : ℝ => w₁ + t • w₁) w₁ 0 := by
      simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const w₁).const_add w₁
    have h1 := ((hHd _ hQc) (w₁ + (0 : ℝ) • w₁)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd
    have h2 := ((hasFDerivAt_exteriorHeight (w₁ + (0 : ℝ) • w₁)).comp_hasDerivAt (0 : ℝ)
      hd).const_mul (G w₁) |>.sub_const ε
    have hev : (H ∘ fun t : ℝ => w₁ + t • w₁) =ᶠ[𝓝 0]
        fun t => G w₁ * g (‖w₁ + t • w₁‖ ^ 2) - ε := by
      have hc : Continuous fun t : ℝ => w₁ + t • w₁ := by fun_prop
      filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num),
        hc.continuousAt.preimage_mem_nhds (hV.mem_nhds
          (show w₁ + (0 : ℝ) • w₁ ∈ V by simpa [V] using ⟨hlo, hhi⟩))] with t ht htV
      have hdir : (w₁ + t • w₁) / (‖w₁ + t • w₁‖ : ℂ) = w₁ / (‖w₁‖ : ℂ) := by
        have ht' : (0 : ℝ) < 1 + t := by linarith [Set.mem_Ioi.1 ht]
        rw [show w₁ + t • w₁ = (1 + t) • w₁ by rw [add_smul, one_smul], norm_smul,
          Real.norm_of_nonneg ht'.le, Complex.real_smul, Complex.ofReal_mul,
          mul_div_mul_left _ _ (by exact_mod_cast ht'.ne')]
      show Q₁.height (Ψ.symm (W.tube (1, w₁ + t • w₁))) = _
      rw [hsymm, hQh, (hval 1 _ (le_of_lt htV.1)).1]
      simp only [hG, hdir]
    have h3 := h1.unique (h2.congr_of_eventuallyEq hev)
    simp only [zero_smul, add_zero] at h3
    rw [h3]
    simp only [FunLike.coe_smul, Pi.smul_apply, innerSL_apply_apply, smul_eq_mul,
      real_inner_self_eq_norm_sq]
    positivity
  -- coordinates at the suture
  have hcoord : ∀ s : ℝ, ∀ G' : SphereThree → ℝ, ∀ g' : ℂ → ℝ, Differentiable ℝ g' →
      (∀ θ, ∀ w ∈ V, G' (W.tube (θ, w)) = g' w) → ∀ v : ℝ × ℂ,
      fderiv ℝ (fun p : ℝ × ℂ => G' (W.tube (Circle.exp p.1, p.2))) (s, w₁) v =
        fderiv ℝ g' w₁ v.2 := fun s G' g' hd he v => by
    have hev : (fun p : ℝ × ℂ => G' (W.tube (Circle.exp p.1, p.2))) =ᶠ[𝓝 (s, w₁)]
        g' ∘ Prod.snd := by
      filter_upwards [continuous_snd.continuousAt.preimage_mem_nhds
        (hV.mem_nhds (show ((s, w₁) : ℝ × ℂ).2 ∈ V from ⟨hlo, hhi⟩))] with p hp
      exact he _ _ hp
    rw [hev.fderiv_eq, ((hd w₁).hasFDerivAt.comp (s, w₁) hasFDerivAt_snd).fderiv]
    rfl
  have hHd' := hHd _ hQc
  have hTd' := hHd _ Q.contMDiff_sign
  have hQH := fun θ w hw => (hprod θ w hw).1
  have hQT := fun θ w hw => (hprod θ w hw).2
  have hline : ∀ x, Q.height x = 0 → Q.sign x = 0 → ∃ s, x = W.tube (Circle.exp s, w₁) :=
    fun x hx hx' => by
      obtain ⟨z, hz⟩ := (hsut _).1 (⟨hx, hx'⟩ : Q₁.height (Ψ.symm x) = 0 ∧ Q₁.sign (Ψ.symm x) = 0)
      refine ⟨Complex.arg z, ?_⟩
      rw [Circle.exp_arg, htube, hz, Ψ.apply_symm_apply]
  have honto : ∀ a b : ℝ, ∃ v, fderiv ℝ H w₁ v = a ∧ fderiv ℝ T w₁ v = b := fun a b => by
    obtain ⟨e1, e2⟩ := (hsut _).2 ⟨Circle.exp 0, rfl⟩
    have hx : Q.height (W.tube (Circle.exp 0, w₁)) = 0 := by
      show Q₁.height (Ψ.symm _) = 0
      rw [hsymm, e1]
    have hx' : Q.sign (W.tube (Circle.exp 0, w₁)) = 0 := by
      show Q₁.sign (Ψ.symm _) = 0
      rw [hsymm, e2]
    obtain ⟨u, hu⟩ := Q.transverse _ hx (by rw [hx', abs_zero]; exact zero_le_one) (a, b)
    obtain ⟨v, hv⟩ := exists_coord_tube W.seifert.1.isLocalDiffeomorph (0, w₁) u
    have hm := (hQc (W.tube (Circle.exp (0 : ℝ), w₁))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hm' := (Q.contMDiff_sign (W.tube (Circle.exp (0 : ℝ), w₁))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have hp := (mfderiv_pair_apply hm hm' u).symm.trans hu
    refine ⟨v.2, ?_, ?_⟩
    · rw [← hcoord 0 _ H hHd' hQH v, ← hv _ hm]
      exact congrArg Prod.fst hp
    · rw [← hcoord 0 _ T hTd' hQT v, ← hv _ hm']
      exact congrArg Prod.snd hp
  refine ⟨⟨{w₁}, V, H, T, hV, by simpa [V] using ⟨⟨hlo, hhi⟩, htip⟩, ?_, hprod, by simpa using hray,
    fun θ w hw s hs => ?_, _, fun w hw => by
      rw [Finset.mem_singleton.1 hw]
      exact mul_self_pos.2 (minor_ne_zero hw0 honto)⟩, ?_⟩
  · ext x
    show Ψ.symm x ∈ Q₁.sutures ↔ _
    refine (hsut _).trans ?_
    simp only [Finset.coe_singleton, mem_image, mem_prod, mem_univ, true_and, Prod.exists,
      mem_singleton_iff]
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, w₁, rfl, by rw [htube, hz, Ψ.apply_symm_apply]⟩
    · rintro ⟨z, w, rfl, rfl⟩
      exact ⟨z, (hsymm _).symm⟩
  · rw [Finset.mem_singleton.1 hw]
    show ¬0 ≤ Q₁.height (Ψ.symm _)
    rw [hsymm, hQh, not_le]
    rcases le_or_gt (3 * ‖s • w₁‖ ^ 2) 1 with hle | hgt
    · show Piece.cutGauge φ _ * E.height _ - ε < 0
      rw [hX.height_spanningTube hS]
      have : (3 * ‖s • w₁‖ ^ 2 - 1) / (1 + ‖s • w₁‖ ^ 2) ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)
      have h0 := mul_nonpos_of_nonneg_of_nonpos
        (Complex.normSq_nonneg (φ (S.tube (θ, s • w₁)) - 1)) this
      simp only [Piece.cutGauge]
      linarith [hε.1]
    · rw [(hval θ _ hgt.le).1, sub_neg]
      have hs0 : 0 < s := hs.1.lt_of_ne' fun h => by norm_num [h] at hgt
      have hdir : G (s • w₁) = G w₁ := by
        simp only [hG]
        rw [norm_smul, Real.norm_of_nonneg hs0.le, Complex.real_smul, Complex.ofReal_mul,
          mul_div_mul_left _ _ (show (s : ℂ) ≠ 0 by exact_mod_cast hs0.ne')]
      rw [hdir]
      refine lt_of_lt_of_eq (mul_lt_mul_of_pos_left (exteriorHeight_strictMono (sq_nonneg _) ?_)
        hG0) heq.1
      rw [norm_smul, Real.norm_of_nonneg hs0.le]
      exact pow_lt_pow_left₀ (mul_lt_of_lt_one_left hn hs.2) (by positivity) two_ne_zero
  · intro x hx hx' hxI
    obtain ⟨s, rfl⟩ := hline x hx hx'
    rintro ⟨a, b, c⟩
    obtain ⟨v₀, hva, hvb⟩ := honto a b
    have hL := W.deriv_line_ne_zero (s := s) hhi.le hxI
    set L := fderiv ℝ (tubeHeight W.tube) (s, w₁)
    obtain ⟨v, hv⟩ := exists_tangent_tube W.contMDiff_tube (s, w₁)
      (((0 : ℝ), v₀) + ((c - L (0, v₀)) / L (1, 0)) • ((1 : ℝ), (0 : ℂ)))
    have h1 := (hQc (W.tube (Circle.exp s, w₁))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h2 := (Q.contMDiff_sign (W.tube (Circle.exp s, w₁))).mdifferentiableAt
      (by simp : (∞ : WithTop ℕ∞) ≠ 0)
    have h3 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) levelHeight (W.tube (Circle.exp s, w₁)) :=
      (PropertyR.SurgerySphere.contMDiff_sphereHeight _).mdifferentiableAt (by simp)
    refine ⟨v, (mfderiv_pair_apply h1 (h2.prodMk_space h3) v).trans (Prod.ext ?_
      ((mfderiv_pair_apply h2 h3 v).trans (Prod.ext ?_ ?_)))⟩
    · show mvfderiv (𝓡 3) Q.height _ v = a
      rw [hv _ h1, hcoord s _ H hHd' hQH]
      simpa using hva
    · show mvfderiv (𝓡 3) Q.sign _ v = b
      rw [hv _ h2, hcoord s _ T hTd' hQT]
      simpa using hvb
    · show mvfderiv (𝓡 3) levelHeight _ v = c
      rw [hv _ h3]
      show L _ = c
      rw [map_add, map_smul, smul_eq_mul, div_mul_cancel₀ _ hL]
      ring

end Canon.Sutured

end
