/-
Windings of a ball in three-space about an axis.
-/
import Canon.Lemmas.Analysis.SmoothFlow
import Canon.Lemmas.Manifold.HalfLineShrink
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedFields
import Canon.Manifold.CompactIsotopy

/-!
# Windings of a handle

The inner part of a handle is turned about the axis, the outer part does not move, and in between
the points turn by a given angle. Near the plane `p 2 = 0` the heights are multiplied by a given
function.

## Main results

* `SeibergWitten.HeegaardPlug.exists_neckTime`: the distance from the axis as a time.
* `SeibergWitten.HeegaardPlug.exists_winding`: **the isotopy**.
-/

open Complex Filter Function Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- A group of diffeomorphisms of the line that multiply the small numbers. -/
private theorem exists_scaling {l : ℝ} (hl : 0 < l) :
    ∃ φ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => φ p.1 p.2) ∧ (∀ y, φ 0 y = y) ∧
      (∀ c y, φ (-c) (φ c y) = y) ∧ (∀ c y, l ≤ |y| → φ c y = y) ∧
      ∀ c y, Real.exp (|c| + 1) * |y| ≤ l / 2 → φ c y = Real.exp c * y := by
  let k : ContDiffBump (0 : ℝ) := ⟨l / 2, l, half_pos hl, half_lt_self hl⟩
  have hV : ContDiff ℝ ∞ fun y => k y * y := k.contDiff.mul contDiff_id
  have hVc : HasCompactSupport fun y => k y * y := k.hasCompactSupport.mul_right
  obtain ⟨φ, hφ, h0, hd, ha, hz⟩ := SmoothFlow.exists_contDiff_flow hV hVc
  obtain ⟨C, hC⟩ := hV.lipschitzWith_of_hasCompactSupport hVc (by simp)
  refine ⟨φ, hφ, h0, fun c y => ?_, fun c y hy => hz c y ?_, fun c y hy => ?_⟩
  · rw [← ha, neg_add_cancel, h0]
  · rw [k.zero_of_le_dist (by simpa [Real.dist_eq] using hy), zero_mul]
  · refine ODE_solution_unique_of_mem_Ioo (v := fun _ y => k y * y) (s := fun _ => univ) (K := C)
      (f := fun t => φ t y) (g := fun t => Real.exp t * y) (a := -(|c| + 1)) (b := |c| + 1)
      (t₀ := 0) (fun _ _ => hC.lipschitzOnWith)
      ⟨by linarith [abs_nonneg c], by linarith [abs_nonneg c]⟩ (fun t _ => ⟨hd t y, mem_univ _⟩)
      (fun t ht => ⟨?_, mem_univ _⟩) (by simp [h0])
      ⟨by linarith [neg_abs_le c], by linarith [le_abs_self c]⟩
    have h1 : |Real.exp t * y| ≤ l / 2 := by
      rw [abs_mul, Real.abs_exp]
      exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 ht.2.le) (abs_nonneg y)).trans hy
    rw [k.one_of_mem_closedBall (by simpa [Real.dist_eq] using h1), one_mul]
    exact (Real.hasDerivAt_exp t).mul_const y

/-- **Functions on a neck are functions on the plane**, where `R t` is the distance from the origin
at the time `t`, if they are constant at early and at late times. -/
theorem exists_neckTime {w : ℝ} (hw : 0 < w) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hR1 : ∀ t, 0 < deriv R t) {a b : ℝ} (ha : 0 < R a) (hab : a < b) :
    ∃ T : ℝ → ℝ, (∀ r ≤ R a, T r = a) ∧ (∀ r, R b ≤ r → T r = b) ∧ ∀ {G : ℝ × ℝ × ℝ → ℝ},
      ContDiff ℝ ∞ G → (∀ s x t, G (s, x + w, t) = G (s, x, t)) →
      (∀ s x, ∀ t ≤ a, G (s, x, t) = G (s, 0, a)) → (∀ s x, ∀ t ≥ b, G (s, x, t) = G (s, 0, b)) →
      ContDiff ℝ ∞ (fun q : ℝ × ℂ => G (q.1, w * (arg q.2 / (2 * π)), T ‖q.2‖)) ∧
      ∀ s x t : ℝ, 0 < R t → ∀ z : ℂ, z = R t * exp (2 * π * x / w * I) →
        G (s, w * (arg z / (2 * π)), T ‖z‖) = G (s, x, t) := by
  have hm : StrictMono R := strictMono_of_deriv_pos hR1
  obtain ⟨hopen, S, hS, hSR⟩ := SmoothReparam.exists_contDiffOn_leftInverse hR hR1
  let T (r : ℝ) : ℝ := if r ≤ R a then a else if R b ≤ r then b else S r
  have hTa (r : ℝ) (hr : r ≤ R a) : T r = a := if_pos hr
  have hTb (r : ℝ) (hr : R b ≤ r) : T r = b :=
    (if_neg ((hm hab).trans_le hr).not_ge).trans (if_pos hr)
  refine ⟨T, hTa, hTb, fun {G} hG hp h0 h1 => ?_⟩
  have hG' (s x t : ℝ) (ht : 0 < R t) (z : ℂ) (hz : z = R t * exp (2 * π * x / w * I)) :
      G (s, w * (arg z / (2 * π)), T ‖z‖) = G (s, x, t) := by
    have h2 : exp (2 * π * x / w * I) = exp ((2 * π * x / w : ℝ) * I) := by push_cast; rfl
    have h3 : ‖z‖ = R t := by
      rw [hz, h2, norm_mul, norm_exp_ofReal_mul_I, mul_one, norm_real, Real.norm_of_nonneg ht.le]
    have h4 : (arg z : Real.Angle) = (2 * π * x / w : ℝ) := by
      rw [hz, h2, exp_mul_I, ← ofReal_cos, ← ofReal_sin]
      exact arg_mul_cos_add_sin_mul_I_coe_angle ht (2 * π * x / w : ℝ)
    obtain ⟨n, hn⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1 h4
    have h5 : w * (arg z / (2 * π)) = x + n * w := by
      rw [sub_eq_iff_eq_add.1 hn]
      field_simp
      ring
    have h6 : Periodic (fun x => G (s, x, T (R t))) w := fun x => hp s x _
    rw [h3, h5]
    refine (h6.int_mul n x).trans ?_
    by_cases h7 : t ≤ a
    · rw [hTa _ (hm.monotone h7), h0 _ _ _ h7, h0 _ _ _ le_rfl]
    by_cases h8 : b ≤ t
    · rw [hTb _ (hm.monotone h8), h1 _ _ _ h8, h1 _ _ _ le_rfl]
    · simp only [T, hm.le_iff_le, if_neg h7, if_neg h8, hSR]
  refine ⟨contDiff_iff_contDiffAt.2 fun q₀ => ?_, hG'⟩
  have hn : Continuous fun q : ℝ × ℂ => ‖q.2‖ := continuous_snd.norm
  by_cases h2 : ‖q₀.2‖ < R a
  · refine (hG.comp (contDiff_fst.prodMk
      (contDiff_const (c := ((0 : ℝ), a))))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [hn.continuousAt.eventually_lt continuousAt_const h2] with q hq
    rw [hTa _ hq.le, h0 _ _ _ le_rfl]
    rfl
  by_cases h3 : R b < ‖q₀.2‖
  · refine (hG.comp (contDiff_fst.prodMk
      (contDiff_const (c := ((0 : ℝ), b))))).contDiffAt.congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_const.eventually_lt hn.continuousAt h3] with q hq
    rw [hTb _ hq.le, h1 _ _ _ le_rfl]
    rfl
  rw [not_lt] at h2 h3
  have h4 : ‖q₀.2‖ ∈ range R := image_subset_range _ _
    (intermediate_value_Icc hab.le hR.continuous.continuousOn ⟨h2, h3⟩)
  have h5 : q₀.2 ≠ 0 := norm_pos_iff.1 (ha.trans_le h2)
  have h6 : ContDiffAt ℝ ∞ (fun q : ℝ × ℂ => (log (q.2 / q₀.2)).im + arg q₀.2) q₀ := by
    have h7 : ContDiffAt ℂ ∞ (fun z => log (z / q₀.2)) q₀.2 :=
      (contDiffAt_log (by simp [h5])).comp q₀.2 (contDiffAt_id.div_const _)
    exact ((imCLM.contDiff.contDiffAt.comp q₀.2 (h7.restrict_scalars ℝ)).comp q₀
      contDiffAt_snd).add contDiffAt_const
  refine (hG.contDiffAt.comp q₀ (contDiffAt_fst.prodMk (((contDiffAt_const (c := w)).mul
    (h6.div_const (2 * π))).prodMk ((hS.contDiffAt (hopen.mem_nhds h4)).comp q₀
      (contDiffAt_snd.norm ℝ h5))))).congr_of_eventuallyEq ?_
  filter_upwards [hn.continuousAt.eventually_mem (hopen.mem_nhds h4),
    continuousAt_snd.eventually_ne h5] with q ⟨t, ht⟩ hq
  have h7 := norm_pos_iff.2 hq
  refine (hG' q.1 (w * (((log (q.2 / q₀.2)).im + arg q₀.2) / (2 * π))) t (ht ▸ h7) q.2 ?_).trans ?_
  · have h8 : (2 * π * (w * (((log (q.2 / q₀.2)).im + arg q₀.2) / (2 * π)) : ℝ) / w * I : ℂ) =
        arg (q.2 / q₀.2) * I + arg q₀.2 * I := by
      have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
      rw [log_im]
      push_cast
      field_simp
    rw [h8, exp_add, ht]
    have h9 : (‖q.2‖ : ℂ) = ‖q.2 / q₀.2‖ * ‖q₀.2‖ := by
      rw [← ofReal_mul, ← norm_mul, div_mul_cancel₀ _ h5]
    rw [h9, mul_mul_mul_comm, norm_mul_exp_arg_mul_I, norm_mul_exp_arg_mul_I, div_mul_cancel₀ _ h5]
  · simp only [comp_apply, ← ht, hSR]

/-- The points with the coordinates `(z, y)` are turned by the angle `B z * κ y` about the axis, and
their heights `y` are moved by the group `φ`, by `M z`. -/
private theorem exists_isotopy {l : ℝ} (hl : 0 < l) {B M : ℝ × ℂ → ℝ} (hB : ContDiff ℝ ∞ B)
    (hM : ContDiff ℝ ∞ M) (hBr : ∀ (s r : ℝ) (z : ℂ), B (s, exp (r * I) * z) = B (s, z))
    (h0 : ∀ z, B (0, z) = 0 ∧ M (0, z) = 0) {C : ℝ}
    (hC : ∀ s z, C ≤ ‖z‖ → B (s, z) = 0 ∧ M (s, z) = 0) :
    ∃ (κ : ℝ → ℝ) (φ : ℝ → ℝ → ℝ)
      (Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)),
      (∀ y, |y| ≤ 2 * l → κ y = 1) ∧ (∀ y, φ 0 y = y) ∧ (∀ c y, l ≤ |y| → φ c y = y) ∧
      (∀ c y, |y| < l → |φ c y| < l) ∧
      (∀ c y, Real.exp (|c| + 1) * |y| ≤ l / 2 → φ c y = Real.exp c * y) ∧
      IsCompactlySupportedIsotopy (𝓡 3) Ψ ∧
      (∀ s p, C ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 4 * l ≤ |p 2| → Ψ s p = p) ∧
      ∀ s (z : ℂ) y, Ψ s (spacePoint (z, y)) =
        spacePoint (exp ((B (s, z) * κ y : ℝ) * I) * z, φ (M (s, z)) y) := by
  obtain ⟨φ, hφ, φ0, φφ, hφl, hφe⟩ := exists_scaling hl
  let κ : ContDiffBump (0 : ℝ) := ⟨2 * l, 4 * l, by linarith, by linarith⟩
  have hκ1 (y : ℝ) (hy : |y| ≤ 2 * l) : κ y = 1 :=
    κ.one_of_mem_closedBall (by simpa [Real.dist_eq] using hy)
  have hφl' (c y : ℝ) (hy : |y| < l) : |φ c y| < l := by
    by_contra! h
    exact hy.not_ge ((φφ c y).symm.trans (hφl _ _ h) ▸ h)
  have hφκ (c y : ℝ) : κ (φ c y) = κ y := by
    obtain hy | hy := le_or_gt l |y|
    · rw [hφl c y hy]
    · rw [hκ1 _ (by linarith [hφl' c y hy]), hκ1 _ (by linarith)]
  let z (p : EuclideanSpace ℝ (Fin 3)) : ℂ := ⟨p 0, p 1⟩
  have hz (p) : spacePoint (z p, p 2) = p := by
    ext i
    fin_cases i <;> rfl
  let f (q : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    spacePoint (exp ((B (q.1, z q.2) * κ (q.2 2) : ℝ) * I) * z q.2, φ (M (q.1, z q.2)) (q.2 2))
  let z' (q : ℝ × EuclideanSpace ℝ (Fin 3)) : ℂ :=
    exp ((-(B (q.1, z q.2) * κ (q.2 2)) : ℝ) * I) * z q.2
  let g (q : ℝ × EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
    spacePoint (z' q, φ (-M (q.1, z' q)) (q.2 2))
  have hexp (r : ℝ) (z : ℂ) : exp ((-r : ℝ) * I) * (exp (r * I) * z) = z ∧
      exp (r * I) * (exp ((-r : ℝ) * I) * z) = z := by
    rw [← mul_assoc, ← mul_assoc, ← exp_add, ← exp_add]
    simp
  have hfg (s p) : g (s, f (s, p)) = p := by
    have h1 : z' (s, f (s, p)) = z p := by
      change exp ((-(B (s, exp ((B (s, z p) * κ (p 2) : ℝ) * I) * z p) *
        κ (φ (M (s, z p)) (p 2))) : ℝ) * I) * (exp ((B (s, z p) * κ (p 2) : ℝ) * I) * z p) = z p
      rw [hBr, hφκ, (hexp _ _).1]
    change spacePoint (z' (s, f (s, p)), φ (-M (s, z' (s, f (s, p)))) (φ (M (s, z p)) (p 2))) = p
    rw [h1, φφ, hz]
  have hgf (s p) : f (s, g (s, p)) = p := by
    change spacePoint (exp ((B (s, z' (s, p)) * κ (φ (-M (s, z' (s, p))) (p 2)) : ℝ) * I) *
      z' (s, p), φ (M (s, z' (s, p))) (φ (-M (s, z' (s, p))) (p 2))) = p
    have h1 := φφ (-M (s, z' (s, p))) (p 2)
    rw [neg_neg] at h1
    rw [h1, hφκ, hBr, (hexp _ _).2, hz]
  have hc (i : Fin 3) : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => q.2 i :=
    (contDiff_euclidean.1 contDiff_id i).comp contDiff_snd
  have hzs : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => z q.2 :=
    equivRealProdCLM.symm.contDiff.comp ((hc 0).prodMk (hc 1))
  have hs {ζ : ℝ × EuclideanSpace ℝ (Fin 3) → ℂ} {c : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
      (hζ : ContDiff ℝ ∞ ζ) (hcs : ContDiff ℝ ∞ c) :
      ContDiff ℝ ∞ fun q => spacePoint (ζ q, φ (c q) (q.2 2)) := contDiff_euclidean.2 fun i => by
    fin_cases i
    exacts [reCLM.contDiff.comp hζ, imCLM.contDiff.comp hζ, hφ.comp (hcs.prodMk (hc 2))]
  have hβ : ContDiff ℝ ∞ fun q : ℝ × EuclideanSpace ℝ (Fin 3) => B (q.1, z q.2) * κ (q.2 2) :=
    (hB.comp (contDiff_fst.prodMk hzs)).mul (κ.contDiff.comp (hc 2))
  have hf : ContDiff ℝ ∞ f := hs (((ofRealCLM.contDiff.comp hβ).mul contDiff_const).cexp.mul hzs)
    (hM.comp (contDiff_fst.prodMk hzs))
  have hzs' : ContDiff ℝ ∞ z' := ((ofRealCLM.contDiff.comp hβ.neg).mul contDiff_const).cexp.mul hzs
  have hg : ContDiff ℝ ∞ g := hs hzs' (hM.comp (contDiff_fst.prodMk hzs')).neg
  have hfp {s p} (h1 : B (s, z p) * κ (p 2) = 0) (h2 : M (s, z p) = 0 ∨ l ≤ |p 2|) :
      f (s, p) = p := by
    have h3 : φ (M (s, z p)) (p 2) = p 2 := by
      obtain h2 | h2 := h2
      · rw [h2, φ0]
      · exact hφl _ _ h2
    change spacePoint (exp ((B (s, z p) * κ (p 2) : ℝ) * I) * z p, φ (M (s, z p)) (p 2)) = p
    rw [h1, h3, ofReal_zero, zero_mul, exp_zero, one_mul, hz]
  have hf1 (s p) (h : C ≤ ‖z p‖ ∨ 4 * l ≤ |p 2|) : f (s, p) = p := by
    obtain h | h := h
    · exact hfp (by rw [(hC s _ h).1, zero_mul]) (.inl (hC s _ h).2)
    · refine hfp ?_ (.inr (by linarith))
      rw [κ.zero_of_le_dist (by simpa [Real.dist_eq] using h), mul_zero]
  refine ⟨κ, φ, fun s => ⟨⟨fun p => f (s, p), fun p => g (s, p), hfg s, hgf s⟩,
    (hf.comp (contDiff_const.prodMk contDiff_id)).contMDiff,
    (hg.comp (contDiff_const.prodMk contDiff_id)).contMDiff⟩, hκ1, φ0, hφl, hφl', hφe,
    ⟨?_, Diffeomorph.ext fun p => hfp (by rw [(h0 _).1, zero_mul]) (.inl (h0 _).2),
      closedBall 0 (|C| + 4 * l), isCompact_closedBall _ _, fun s p hp => hf1 s p ?_⟩,
    fun s p h => hf1 s p (h.imp_left fun h => h.trans_eq (norm_eq_sqrt_sq_add_sq (z p)).symm),
    fun _ _ _ => rfl⟩
  · rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact hf.contMDiff
  · by_contra! h
    have h1 := norm_spacePoint_sq (z p, p 2)
    rw [hz] at h1
    rw [mem_closedBall_zero_iff, not_le] at hp
    nlinarith [norm_nonneg (z p), abs_nonneg (p 2), sq_abs (p 2), le_abs_self C]

/-- Windings may also move the points at larger heights. -/
theorem IsWinding.mono {r l l' : ℝ}
    {Ψ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)} (h : IsWinding r l Ψ)
    (hl : l ≤ l') : IsWinding r l' Ψ where
  sq_add_sq := h.sq_add_sq
  apply_two p hp := h.apply_two p (hp.imp_right hl.trans)
  abs_apply_two_lt p hp := by
    obtain hp' | hp' := lt_or_ge |p 2| l
    · exact (h.abs_apply_two_lt p hp').trans_le hl
    · rwa [h.apply_two p (.inr hp')]
  apply_two_eq_zero := h.apply_two_eq_zero

/-- **Windings of the inner part of a handle.** Near the plane `p 2 = 0` the point `(x, t)` of the
neck is moved by `e (s, t)`, and the heights over it are multiplied by `k (s, x, t)`. -/
theorem exists_winding {w : ℝ} (hw : 0 < w) {R : ℝ → ℝ} (hR : ContDiff ℝ ∞ R)
    (hR1 : ∀ t, 0 < deriv R t) (hR0 : 0 < R 0) {a b l : ℝ} (ha : 0 < a) (hab : a < b) (hl : 0 < l)
    {e : ℝ × ℝ → ℝ} (he : ContDiff ℝ ∞ e) {α : ℝ → ℝ} (he0 : ∀ t, e (0, t) = 0)
    (hea : ∀ s, ∀ t ≤ a, e (s, t) = w * α s) (heb : ∀ s, ∀ t ≥ b, e (s, t) = 0)
    {k : ℝ × ℝ × ℝ → ℝ} (hk : ContDiff ℝ ∞ k) (hk0 : ∀ p, 0 < k p)
    (hkw : ∀ s x t, k (s, x + w, t) = k (s, x, t))
    (hk1 : ∀ s x t, s = 0 ∨ t ≤ a ∨ b ≤ t → k (s, x, t) = 1) :
    ∃ κ > 0, ∃ Ψ : ℝ → EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3),
      IsCompactlySupportedIsotopy (𝓡 3) Ψ ∧ (∀ s, IsWinding (R a) l (Ψ s)) ∧
      (∀ s p, √(p 0 ^ 2 + p 1 ^ 2) ≤ R a → |p 2| ≤ 2 * l → Ψ s p = !₂[
        Real.cos (2 * π * α s) * p 0 - Real.sin (2 * π * α s) * p 1,
        Real.sin (2 * π * α s) * p 0 + Real.cos (2 * π * α s) * p 1, p 2]) ∧
      (∀ s, α s = 0 → ∀ p, √(p 0 ^ 2 + p 1 ^ 2) ≤ R a → Ψ s p = p) ∧
      (∀ s p, R b ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ 4 * l ≤ |p 2| → Ψ s p = p) ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ → Ψ s (neckPoint w R (z, t)) =
        neckPoint w R (⟨z.re + e (s, t), k (s, z.re, t) * z.im⟩, t) := by
  have hm : StrictMono R := strictMono_of_deriv_pos hR1
  have hA : 0 < R a := hR0.trans (hm ha)
  obtain ⟨T, hTa, hTb, hT⟩ := exists_neckTime hw hR hR1 hA hab
  -- the angle and the logarithm of the factor as functions on the plane
  obtain ⟨hE, hEn⟩ := hT (G := fun q => 2 * π / w * e (q.1, q.2.2))
    (contDiff_const.mul (he.comp (contDiff_fst.prodMk (contDiff_snd.comp contDiff_snd))))
    (fun _ _ _ => rfl) (fun s _ t ht => by simp only [hea s t ht, hea s a le_rfl])
    fun s _ t ht => by simp only [heb s t ht, heb s b le_rfl]
  obtain ⟨hL, hLn⟩ := hT (G := fun q => Real.log (k q)) (hk.log fun q => (hk0 q).ne')
    (fun s x t => congrArg Real.log (hkw s x t))
    (fun s x t ht => by simp only [hk1 s x t (.inr (.inl ht)), hk1 s 0 a (.inr (.inl le_rfl))])
    fun s x t ht => by simp only [hk1 s x t (.inr (.inr ht)), hk1 s 0 b (.inr (.inr le_rfl))]
  dsimp only at hE hEn hL hLn
  have hb (s : ℝ) (z : ℂ) (hz : R b ≤ ‖z‖) : 2 * π / w * e (s, T ‖z‖) = 0 ∧
      Real.log (k (s, w * (arg z / (2 * π)), T ‖z‖)) = 0 := by
    rw [hTb _ hz, heb s b le_rfl, hk1 s _ b (.inr (.inr le_rfl)), mul_zero, Real.log_one]
    exact ⟨rfl, rfl⟩
  obtain ⟨κ, φ, Ψ, hκ, φ0, hφl, hφl', hφe, hΨ, hΨ1, hΨf⟩ := exists_isotopy hl hE hL
    (fun s r z => by simp only [norm_mul, norm_exp_ofReal_mul_I, one_mul])
    (fun z => by
      rw [he0, hk1 0 _ _ (.inl rfl), mul_zero, Real.log_one]
      exact ⟨rfl, rfl⟩) hb
  -- the factor is bounded
  obtain ⟨C, hC0, hC⟩ : ∃ C ≥ 0, ∀ s ∈ Icc (0 : ℝ) 1, ∀ z : ℂ,
      |Real.log (k (s, w * (arg z / (2 * π)), T ‖z‖))| ≤ C := by
    obtain ⟨C, hC⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod
      (isCompact_closedBall (0 : ℂ) (R b))).exists_bound_of_continuousOn hL.continuous.continuousOn
    have hC0 := (norm_nonneg _).trans
      (hC (0, 0) ⟨by simp, mem_closedBall_self (hA.trans (hm hab)).le⟩)
    refine ⟨C, hC0, fun s hs z => ?_⟩
    obtain h | h := le_total ‖z‖ (R b)
    · exact hC (s, z) ⟨hs, by simpa using h⟩
    · rwa [(hb s z h).2, abs_zero]
  have hv (s : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : ∃ β c : ℝ, Ψ s p =
      !₂[Real.cos β * p 0 - Real.sin β * p 1, Real.sin β * p 0 + Real.cos β * p 1, φ c (p 2)] ∧
      (√(p 0 ^ 2 + p 1 ^ 2) ≤ R a → c = 0 ∧ (|p 2| ≤ 2 * l ∨ α s = 0 → β = 2 * π * α s)) := by
    let z : ℂ := ⟨p 0, p 1⟩
    have hz : √(p 0 ^ 2 + p 1 ^ 2) = ‖z‖ := (norm_eq_sqrt_sq_add_sq z).symm
    have h1 := hΨf s z (p 2)
    have h2 : spacePoint (z, p 2) = p := by
      ext i
      fin_cases i <;> rfl
    rw [h2] at h1
    refine ⟨2 * π / w * e (s, T ‖z‖) * κ (p 2), Real.log (k (s, w * (arg z / (2 * π)), T ‖z‖)),
      h1.trans ?_, fun hp => ⟨?_, fun hp2 => ?_⟩⟩
    · ext i
      fin_cases i
      · change (_ * _ : ℂ).re = _ - _
        rw [mul_re, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im]
      · change (_ * _ : ℂ).im = _ + _
        rw [mul_im, exp_ofReal_mul_I_re, exp_ofReal_mul_I_im, add_comm]
      · rfl
    · rw [hTa _ (hz ▸ hp), hk1 s _ a (.inr (.inl le_rfl)), Real.log_one]
    · rw [hTa _ (hz ▸ hp), hea s a le_rfl]
      obtain hp2 | h0 := hp2
      · rw [hκ _ hp2]
        field_simp
      · simp [h0]
  refine ⟨l / 2 * Real.exp (-(C + 1)) * (π * R 0 ^ 2) / w, by positivity, Ψ, hΨ,
    fun s => ⟨fun p => ?_, fun p hp => ?_, fun p hp => ?_, fun p hp => ?_⟩, fun s p hp hp2 => ?_,
    fun s hs p hp => ?_, hΨ1, fun s hs ζ t ht hζ => ?_⟩
  · obtain ⟨β, c, h, -⟩ := hv s p
    rw [h]
    change (_ - _) ^ 2 + (_ + _) ^ 2 = _
    linear_combination (p 0 ^ 2 + p 1 ^ 2) * Real.sin_sq_add_cos_sq β
  · obtain ⟨β, c, h, h0⟩ := hv s p
    rw [h]
    obtain hp | hp := hp
    · exact (congrArg (φ · (p 2)) (h0 hp).1).trans (φ0 _)
    · exact hφl _ _ hp
  · obtain ⟨β, c, h, -⟩ := hv s p
    rw [h]
    exact hφl' _ _ hp
  · obtain ⟨β, c, h, -⟩ := hv s p
    rw [h]
    exact (congrArg (φ _) hp).trans ((hφe _ 0 (by simpa using (half_pos hl).le)).trans (mul_zero _))
  · obtain ⟨β, c, h, h0⟩ := hv s p
    rw [h, (h0 hp).1, (h0 hp).2 (.inl hp2), φ0]
  · obtain ⟨β, c, h, h0⟩ := hv s p
    rw [h, (h0 hp).1, (h0 hp).2 (.inr hs), φ0, hs]
    ext i
    fin_cases i <;> simp
  · have hRt : R 0 ≤ R t := hm.monotone ht
    have h0 : 0 < R t := hR0.trans_le hRt
    have h1 := hLn s ζ.re t h0 _ rfl
    have h2 := hEn s ζ.re t h0 _ rfl
    have h3 : |w * ζ.im / (π * R t ^ 2)| ≤ l / 2 * Real.exp (-(C + 1)) := by
      have h3 : 0 < π * R t ^ 2 := by positivity
      refine (abs_div _ _).trans_le ((div_le_iff₀ (abs_pos.2 h3.ne')).2 ?_)
      rw [abs_mul, abs_of_pos hw, abs_of_pos h3]
      refine (mul_le_mul_of_nonneg_left hζ hw.le).trans ?_
      rw [mul_div_cancel₀ _ hw.ne']
      gcongr
    have h4 : |w * ζ.im / (π * R t ^ 2)| ≤ 2 * l :=
      h3.trans ((mul_le_of_le_one_right (half_pos hl).le
        (Real.exp_le_one_iff.2 (by linarith))).trans (by linarith))
    refine (hΨf s _ _).trans ?_
    rw [h2, hκ _ h4, hφe _ _ ((mul_le_mul (Real.exp_le_exp.2 (add_le_add_left (hC s hs _) 1)) h3
      (abs_nonneg _) (Real.exp_pos _).le).trans_eq (by
        rw [mul_left_comm, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one])), h1,
      Real.exp_log (hk0 _), mul_left_comm, ← exp_add]
    refine congrArg spacePoint (Prod.ext (congrArg (_ * exp ·) ?_) ?_)
    · push_cast
      ring
    · ring

end SeibergWitten.HeegaardPlug
