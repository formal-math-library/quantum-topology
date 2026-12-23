/-
Fields that move on the lines behind the pages run forward.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.EdgeWinding
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ForwardField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineExtension
import Canon.Lemmas.SeibergWitten.HeegaardPlug.StoppedField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TimeOnPages

/-!
# A function that grows where the field moves

A field that follows a holomorphic disc moves behind the pages, where nothing is known of the zeros
of the solutions. We construct a function that grows along this field, at all times, where it moves.
It is a function of the time on the lines behind the pages. So the field may also be changed on some
of these lines, together with its frame, if this time still grows along it.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.IsGuided.exists_runsForward`
-/

open Complex Filter Manifold Metric RibbonGraphB Set Topology
open scoped ContDiff

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {K : Fin g ⊕ Fin g → Set (ℝ × ℝ)} {f : M → ℝ}

/-- The derivative of a function in the coordinates of the lines. -/
private theorem fderiv_line (N : AlignedField F A H P ν ε δ μ B) (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f)
    {j : Fin g ⊕ Fin g} {p : ℂ × ℝ} (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (v : ℂ × ℝ) :
    fderiv ℝ (fun y => f (N.line j y)) p v = (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f (N.line j p)
      (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v)) := by
  have h1 := (hf.mdifferentiableAt (by simp) (x := N.line j p)).hasMFDerivAt.comp p
    (((N.isLineStrip j).contMDiffAt p hp).mdifferentiableAt (by simp)).hasMFDerivAt
  exact congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L v) (mfderiv_eq_fderiv.symm.trans h1.mfderiv)

/-- The rate of a function of the time on the lines, along a field. -/
private theorem gradient_dotProduct_line (N : AlignedField F A H P ν ε δ μ B)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : p ∈ lineDomain δ μ (-δ) (N.delay j))
    (hfp : ∀ᶠ y in 𝓝 p, f (N.line j y) = zeroSign j * Real.exp (-Real.exp y.2)) {G : ExactField o}
    {v : ℂ × ℝ} (hv : G.vector (G.field (N.line j p)) (N.line j p) =
      -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v) :
    G.gradient f (N.line j p) ⬝ᵥ G.field (N.line j p) =
      Real.exp (-Real.exp p.2) * Real.exp p.2 * v.2 := by
  have h1 := (((Real.hasDerivAt_exp p.2).neg.exp.comp_hasFDerivAt p
    (hasFDerivAt_snd (𝕜 := ℝ) (E := ℂ) (F := ℝ))).const_mul (zeroSign j)).congr_of_eventuallyEq hfp
  have h2 : G.gradient f (N.line j p) ⬝ᵥ G.field (N.line j p) =
      -zeroSign j * fderiv ℝ (fun y => f (N.line j y)) p v := by
    rw [ExactField.gradient_dotProduct, hv, fderiv_line N hf hp]
    exact map_smul (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
      mfderiv (𝓡 3) 𝓘(ℝ) f (N.line j p)) _ _
  have hσ : zeroSign j * zeroSign j = 1 := by obtain h1 | h1 := zeroSign_eq j <;> simp [h1]
  rw [h2, h1.fderiv, ← one_mul (_ * v.2), ← hσ]
  simp
  ring

/-- A function on the lines behind the pages, which falls with the time on them. -/
private theorem exists_strip_function (N : AlignedField F A H P ν ε δ μ B) (hμ : 0 < μ) (hδ : 0 < δ)
    (hd : 0 ≤ d) (hK : ∀ j, IsCompact (K j)) (hKN : ∀ j, ∀ q ∈ K j, q.2 ≤ N.delay j - μ ∧
      (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j)) :
    ∃ ρ ∈ Ioo 0 (1 / 16 : ℝ), ∃ (k : Fin g ⊕ Fin g → ℝ × ℝ → ℝ)
      (C : Fin g ⊕ Fin g → Set (ℝ × ℝ)), (∀ j, ContDiff ℝ ∞ (k j)) ∧ (∀ j, IsCompact (C j)) ∧
      (∀ j, ∀ q ∈ C j, -(2 * ρ) ≤ q.2 ∧
        (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j)) ∧
      (∀ j, ∀ q ∉ C j, -(2 * ρ) ≤ q.2 → k j q = 0) ∧
      (∀ j q, k j q ∈ Icc 0 1) ∧ (∀ j y, Antitone fun t => k j (y, t)) ∧
      ∀ j, ∀ q ∈ K j, ∀ᶠ q' in 𝓝 q, k j q' = Real.exp (-Real.exp q'.2) := by
  -- the compact sets are smaller than the domain of the lines
  let v (q : ℝ × ℝ) : ℝ := q.1 ^ 2 * Real.exp (4 * q.2 / μ) / δ ^ 2
  have hv : ContDiff ℝ ∞ v := by fun_prop
  have h1 (j) (q : ℝ × ℝ) (hq : q ∈ K j) : v q < 1 := by
    have h1 : |q.1| < δ * Real.exp (-2 * max q.2 0 / μ) := by simpa using (hKN j q hq).2.2
    rw [div_lt_one (by positivity)]
    calc q.1 ^ 2 * Real.exp (4 * q.2 / μ)
        ≤ q.1 ^ 2 * Real.exp (4 * max q.2 0 / μ) := by
          gcongr
          exact le_max_left _ _
      _ < (δ * Real.exp (-2 * max q.2 0 / μ)) ^ 2 * Real.exp (4 * max q.2 0 / μ) :=
          mul_lt_mul_of_pos_right (sq_lt_sq' (abs_lt.1 h1).1 (abs_lt.1 h1).2) (Real.exp_pos _)
      _ = δ ^ 2 := by
          rw [mul_pow, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
          ring_nf
          simp
  obtain ⟨a, ⟨ha, ha0⟩, ha1 : a < 1⟩ : ∃ a : ℝ, ((∀ j, ∀ q ∈ K j, v q < a) ∧ 0 < a) ∧
      a ∈ Iio 1 := by
    have h2 (j) : ∀ᶠ a in 𝓝 (1 : ℝ), ∀ q ∈ K j, v q < a :=
      (hK j).eventually_forall_of_forall_eventually fun q hq =>
        (isOpen_lt (hv.continuous.comp continuous_snd) continuous_fst).mem_nhds (h1 j q hq)
    exact ((((eventually_all.2 h2).and (lt_mem_nhds one_pos)).filter_mono nhdsWithin_le_nhds).and
      eventually_mem_nhdsWithin).exists
  obtain ⟨b, hab, hb1⟩ := exists_between ha1
  have hb0 : 0 < b := ha0.trans hab
  obtain ⟨ρ, ⟨hρb, hρδ, hρ⟩, hρ0 : 0 < ρ⟩ : ∃ ρ : ℝ, (b * Real.exp (8 * ρ / μ) < 1 ∧ 2 * ρ < δ ∧
      ρ < 1 / 16) ∧ ρ ∈ Ioi 0 := by
    have h2 : Continuous fun ρ : ℝ => b * Real.exp (8 * ρ / μ) := by fun_prop
    have h3 : Continuous fun ρ : ℝ => 2 * ρ := by fun_prop
    exact ((((h2.tendsto' 0 b (by simp)).eventually (gt_mem_nhds hb1)).and
      (((h3.tendsto' 0 0 (by simp)).eventually (gt_mem_nhds hδ)).and
        (gt_mem_nhds (by norm_num)))).filter_mono nhdsWithin_le_nhds).and
          eventually_mem_nhdsWithin |>.exists
  have h2 (q : ℝ × ℝ) (hq : v q ≤ b) (hq' : -(2 * ρ) ≤ q.2) :
      |q.1| < δ * Real.exp (-2 * max q.2 0 / μ) := by
    refine abs_lt_of_sq_lt_sq ?_ (by positivity)
    rw [div_le_iff₀ (by positivity)] at hq
    have h3 : max q.2 0 ≤ q.2 + 2 * ρ := max_le (by linarith) (by linarith)
    calc q.1 ^ 2 = q.1 ^ 2 * Real.exp (4 * q.2 / μ) * Real.exp (-(4 * q.2 / μ)) := by
          rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
      _ ≤ b * δ ^ 2 * (Real.exp (8 * ρ / μ) * Real.exp (-(4 * max q.2 0 / μ))) := by
          refine mul_le_mul hq ?_ (Real.exp_pos _).le (by positivity)
          rw [← Real.exp_add, Real.exp_le_exp, ← sub_eq_add_neg, ← sub_div, ← neg_div]
          gcongr
          linarith
      _ = b * Real.exp (8 * ρ / μ) * (δ ^ 2 * Real.exp (-(4 * max q.2 0 / μ))) := by ring
      _ < 1 * (δ ^ 2 * Real.exp (-(4 * max q.2 0 / μ))) := by gcongr
      _ = (δ * Real.exp (-2 * max q.2 0 / μ)) ^ 2 := by
          rw [one_mul, mul_pow, ← Real.exp_nat_mul]
          ring_nf
  have hD (j) : μ < N.delay j := by nlinarith [N.lt_delay j]
  let k (j : Fin g ⊕ Fin g) (q : ℝ × ℝ) : ℝ := Real.exp (-Real.exp q.2) *
    ((1 - smoothStep (N.delay j - μ / 2) (N.delay j - μ / 4) q.2) * (1 - smoothStep a b (v q)))
  have h01 (j) : N.delay j - μ / 2 < N.delay j - μ / 4 := by linarith
  have h02 (s t x : ℝ) : 0 ≤ 1 - smoothStep s t x := sub_nonneg.2 (smoothStep_le_one _ _ _)
  have h03 (s t x : ℝ) : 1 - smoothStep s t x ≤ 1 := sub_le_self _ (smoothStep_nonneg _ _ _)
  refine ⟨ρ, ⟨hρ0, hρ⟩, k,
    fun j => Icc (-δ) δ ×ˢ Icc (-(2 * ρ)) (N.delay j - μ / 4) ∩ {q | v q ≤ b}, fun j => ?_,
    fun j => (isCompact_Icc.prod isCompact_Icc).inter_right
      (isClosed_le hv.continuous continuous_const),
    fun j q hq => ⟨hq.1.2.1, ⟨?_, ?_⟩, ?_⟩, fun j q hq ht => ?_, fun j q => ⟨?_, ?_⟩,
    fun j y s t hst => ?_, fun j q hq => ?_⟩
  · exact (Real.contDiff_exp.comp (Real.contDiff_exp.comp contDiff_snd).neg).mul
      ((contDiff_const.sub ((contDiff_smoothStep _ _).comp contDiff_snd)).mul
        (contDiff_const.sub ((contDiff_smoothStep _ _).comp hv)))
  · linarith [hq.1.2.1]
  · linarith [hq.1.2.2]
  · simpa using h2 q hq.2 hq.1.2.1
  · by_cases hqb : v q ≤ b
    · have h3 := (h2 q hqb ht).trans_le (mul_exp_max_le hδ.le hμ _)
      have h4 : N.delay j - μ / 4 < q.2 := not_le.1 fun h4 =>
        hq ⟨⟨⟨(abs_lt.1 h3).1.le, (abs_lt.1 h3).2.le⟩, ht, h4⟩, hqb⟩
      simp [k, smoothStep_of_ge (h01 j) h4.le]
    · simp [k, smoothStep_of_ge hab (not_le.1 hqb).le]
  · exact mul_nonneg (Real.exp_pos _).le (mul_nonneg (h02 _ _ _) (h02 _ _ _))
  · exact mul_le_one₀ (Real.exp_le_one_iff.2 (neg_nonpos.2 (Real.exp_pos _).le))
      (mul_nonneg (h02 _ _ _) (h02 _ _ _)) (mul_le_one₀ (h03 _ _ _) (h02 _ _ _) (h03 _ _ _))
  · refine mul_le_mul (by gcongr) (mul_le_mul (sub_le_sub_left (monotone_smoothStep (h01 j) hst) 1)
      (sub_le_sub_left (monotone_smoothStep hab ?_) 1) (h02 _ _ _) (h02 _ _ _))
        (mul_nonneg (h02 _ _ _) (h02 _ _ _)) (Real.exp_pos _).le
    change y ^ 2 * Real.exp (4 * s / μ) / δ ^ 2 ≤ y ^ 2 * Real.exp (4 * t / μ) / δ ^ 2
    gcongr
  · filter_upwards [hv.continuous.continuousAt.eventually (gt_mem_nhds (ha j q hq)),
      continuousAt_snd.eventually (gt_mem_nhds (show q.2 < N.delay j - μ / 2 by
        linarith [(hKN j q hq).1]))] with q' h6 h7
    simp [k, smoothStep_of_le hab (le_of_lt h6), smoothStep_of_le (h01 j) (le_of_lt h7)]

/-- A function that does not fall along the aligned field, off some closed pages. In compact parts
of the lines behind the pages it is a function of the time on them. -/
private theorem exists_rising [T2Space M] [CompactSpace M] (N : AlignedField F A H P ν ε δ μ B)
    (hw : 0 < w) (hμ : 0 < μ) (hδ : 0 < δ) (hd : 0 ≤ d) (hε : ε ∈ Ioo 0 (1 / 4))
    (hB : H.radius 0 < B) (hA : IsClosed A)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hK : ∀ j, IsCompact (K j)) (hKN : ∀ j, ∀ q ∈ K j, q.2 ∈ Ioc 0 (N.delay j - μ) ∧
      (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j)) :
    ∃ f : M → ℝ, ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f ∧
      (∀ x ∉ interior F.screen, 0 ≤ N.gradient f x ⬝ᵥ N.field x) ∧
      (∀ j, ∀ p : ℂ × ℝ, (p.1.im, p.2) ∈ K j →
        ∀ᶠ y in 𝓝 p, f (N.line j y) = zeroSign j * Real.exp (-Real.exp y.2)) ∧
      ∀ x ∈ A, (∀ j, ∀ p ∈ lineDomain δ μ (-δ) (N.delay j), N.line j p ≠ x) → f =ᶠ[𝓝 x] 0 := by
  obtain ⟨ρ, hρ, k, C, hk, hC, hCD, hk0, hk1, hka, hks⟩ :=
    N.exists_strip_function hμ hδ hd hK fun j q hq => ⟨(hKN j q hq).1.2, (hKN j q hq).2⟩
  have hρ' : -(2 * ρ) < -ρ := by linarith [hρ.1]
  set m := smoothStep (-(2 * ρ)) (-ρ) with hm
  have hmm : Monotone m := monotone_smoothStep hρ'
  have hmc : ContDiff ℝ ∞ m := contDiff_smoothStep _ _
  have h0 : (23 / 16 : ℝ) < 25 / 16 := by norm_num
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j * zeroSign j = 1 := by
    obtain h1 | h1 := zeroSign_eq j <;> simp [h1]
  -- the time in the pages
  let φ₁ (t : ℝ) : ℝ := 1 - m (1 + ε - t) + m (t - 2 + ε)
  let φ (t : ℝ) : ℝ := φ₁ t - 2 * smoothStep (23 / 16) (25 / 16) t
  have hφ₁ : ContDiff ℝ ∞ φ₁ := (contDiff_const.sub (hmc.comp (by fun_prop))).add
    (hmc.comp (by fun_prop))
  have hφ : ContDiff ℝ ∞ φ := hφ₁.sub (contDiff_const.mul (contDiff_smoothStep _ _))
  have h1 := hε.2
  have h2 := hρ.2
  have hφ0 (j : Fin g ⊕ Fin g) (t : ℝ) (ht : -(1 / 8) < t) (ht' : t ≤ 0) :
      φ (3 / 2 - zeroSign j * (1 / 2 - ε + t)) = zeroSign j * (1 - m t) := by
    have h3 : m (2 * ε - 1 - t) = 0 := smoothStep_of_le hρ' (by linarith)
    obtain hj | hj := zeroSign_eq j
    · have h4 : smoothStep (23 / 16) (25 / 16) (1 + ε - t) = 0 := smoothStep_of_le h0 (by linarith)
      rw [hj, show 3 / 2 - 1 * (1 / 2 - ε + t) = 1 + ε - t by ring]
      change 1 - m (1 + ε - (1 + ε - t)) + m (1 + ε - t - 2 + ε) - 2 * _ = _
      rw [h4, sub_sub_cancel, show 1 + ε - t - 2 + ε = 2 * ε - 1 - t by ring, h3]
      ring
    · have h4 : smoothStep (23 / 16) (25 / 16) (2 - ε + t) = 1 := smoothStep_of_ge h0 (by linarith)
      rw [hj, show 3 / 2 - -1 * (1 / 2 - ε + t) = 2 - ε + t by ring]
      change 1 - m (1 + ε - (2 - ε + t)) + m (2 - ε + t - 2 + ε) - 2 * _ = _
      rw [h4, show 1 + ε - (2 - ε + t) = 2 * ε - 1 - t by ring, h3,
        show 2 - ε + t - 2 + ε = t by ring]
      ring
  obtain ⟨f₁, hf₁, hf₁F, hf₁0⟩ := F.exists_function_of_time hφ (t₁ := 1 + ε + ρ) (t₂ := 2 - ε - ρ)
    (by linarith [hε.1, hρ.1]) (by linarith [hε.1, hρ.1]) fun t ht => by
      change 1 - m (1 + ε - t) + m (t - 2 + ε) - 2 * smoothStep (23 / 16) (25 / 16) t = 0
      obtain h3 | h3 := lt_or_ge t (1 + ε + ρ)
      · rw [hm, smoothStep_of_ge hρ' (by linarith), smoothStep_of_le hρ' (by linarith),
          smoothStep_of_le h0 (by linarith)]
        ring
      · have h4 : 2 - ε - ρ < t := not_le.1 fun h4 => ht ⟨h3, h4⟩
        rw [hm, smoothStep_of_le hρ' (by linarith), smoothStep_of_ge hρ' (by linarith),
          smoothStep_of_ge h0 (by linarith)]
        ring
  have hf₁A (x : M) (hx : x ∈ A) : f₁ =ᶠ[𝓝 x] 0 := hf₁0 x fun q hq ht hqx =>
    hF q hq ⟨by linarith [ht.1, hρ.1], by linarith [ht.2, hρ.1]⟩ (hqx ▸ hx)
  obtain ⟨f₂, hf₂, hf₂N, hf₂0⟩ := N.exists_function_of_lines hw
    (φ := fun j q => zeroSign j * (m q.2 * k j q)) (fun j => contDiff_const.mul
      ((hmc.comp contDiff_snd).mul (hk j))) hC (fun j q hq => (hCD j q hq).2) fun j q hq => by
        obtain h1 | h1 := le_or_gt (-(2 * ρ)) q.2
        · rw [hk0 j q hq h1, mul_zero, mul_zero]
        · rw [hm, smoothStep_of_le hρ' h1.le, zero_mul, mul_zero]
  have hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => f₁ x + f₂ x := hf₁.add hf₂
  have hline (j) (p : ℂ × ℝ) (hp : p ∈ lineDomain δ μ (-δ) (N.delay j)) (hp' : -(1 / 8) < p.2) :
      f₁ (N.line j p) + f₂ (N.line j p) =
        zeroSign j * (1 - m p.2 * (1 - k j (p.1.im, p.2))) := by
    have h3 : f₁ (N.line j p) = zeroSign j * (1 - m p.2) := by
      obtain h3 | h3 := le_or_gt p.2 0
      · have h4 := hp.2.trans_le (mul_exp_max_le hδ.le hμ _)
        have h5 : p.2 ∈ Ioo (-δ) (μ / 16) := ⟨hp.1.1, h3.trans_lt (by positivity)⟩
        have h6 := N.page_mem j p.1 p.2 h4 h5
        rw [N.line_eq_page j p.1 p.2 h4 h5, hf₁F _ h6, N.norm_winding_page h4 h6,
          smoothStep_of_ge (by norm_num) (by norm_num), one_mul, hφ0 j p.2 hp' h3]
      · rw [(hf₁A _ (N.line_mem j p hp h3)).eq_of_nhds, hm,
          smoothStep_of_ge hρ' (by linarith [hρ.1]), sub_self, mul_zero, Pi.zero_apply]
    rw [h3, hf₂N j p hp]
    ring
  refine ⟨fun x => f₁ x + f₂ x, hf, fun x hx => ?_, fun j p hp => ?_, fun x hxA hx => ?_⟩
  · by_cases hxL : ∃ j, ∃ p ∈ lineDomain δ μ (-δ) (N.delay j), (p.1.im, p.2) ∈ C j ∧ N.line j p = x
    · obtain ⟨j, p, hp, hpC, rfl⟩ := hxL
      let r (t : ℝ) : ℝ := m t * (1 - k j (p.1.im, t))
      have hr0 : Monotone r := fun s t hst => mul_le_mul (hmm hst) (sub_le_sub_left (hka j _ hst) 1)
        (sub_nonneg.2 (hk1 j _).2) (smoothStep_nonneg _ _ _)
      have hr : Differentiable ℝ r := (hmc.mul (contDiff_const.sub ((hk j).comp
        (by fun_prop : ContDiff ℝ ∞ fun t : ℝ => (p.1.im, t))))).differentiable (by simp)
      have h3 : fderiv ℝ (fun y => f₁ (N.line j y) + f₂ (N.line j y)) p (0, 1) =
          zeroSign j * -deriv r p.2 := by
        have h3 : HasDerivAt (fun t : ℝ => ((p.1, t) : ℂ × ℝ)) (0, 1) p.2 :=
          (hasDerivAt_const _ _).prodMk (hasDerivAt_id _)
        have h4 : DifferentiableAt ℝ (fun y => f₁ (N.line j y) + f₂ (N.line j y)) (p.1, p.2) :=
          (hf.contMDiffAt.comp p ((N.isLineStrip j).contMDiffAt p hp)).contDiffAt.differentiableAt
            (by simp)
        refine (h4.hasFDerivAt.comp_hasDerivAt p.2 h3).unique
          ((((hr p.2).hasDerivAt.const_sub 1).const_mul _).congr_of_eventuallyEq ?_)
        filter_upwards [h3.continuousAt.eventually ((N.isLineStrip j).isOpen.mem_nhds hp),
          lt_mem_nhds (show -(1 / 8) < p.2 by linarith [(hCD j _ hpC).1])] with t h5 h6
          using hline j (p.1, t) h5 h6
      obtain ⟨l, hl, h4⟩ := (N.isLineStrip j).exists_smul p hp
      rw [fderiv_line N hf hp, h4] at h3
      have h5 := (map_smul (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from mfderiv (𝓡 3) 𝓘(ℝ)
        (fun x => f₁ x + f₂ x) (N.line j p)) _ _).symm.trans h3
      rw [ExactField.gradient_dotProduct]
      set X : ℝ := mfderiv (𝓡 3) 𝓘(ℝ) (fun x => f₁ x + f₂ x) (N.line j p)
        (N.vector (N.field (N.line j p)) (N.line j p))
      replace h5 : -zeroSign j * l * X = zeroSign j * -deriv r p.2 := h5
      refine (mul_nonneg_iff_of_pos_left hl).1 (hr0.deriv_nonneg.trans_eq (?_ : deriv r p.2 = _))
      linear_combination zeroSign j * h5 + (l * X - deriv r p.2) * hσ j
    · have h3 : N.gradient (fun x => f₁ x + f₂ x) x = N.gradient f₁ x := by
        rw [N.gradient_add hf₁ hf₂, N.gradient_eq_zero (hf₂0 x fun j p hp hpC hpx =>
          hxL ⟨j, p, hp, hpC, hpx⟩), add_zero]
      rw [h3]
      by_cases hxF : ∃ q ∈ F.page.source, q.2 ∈ Icc (1 + ε + ρ) (2 - ε - ρ) ∧ F.page q = x
      swap
      · rw [N.gradient_eq_zero (hf₁0 x fun q hq ht hqx => hxF ⟨q, hq, ht, hqx⟩), zero_dotProduct]
      obtain ⟨q, hq, ht, rfl⟩ := hxF
      have h4 : F.page q ∉ A := hF q hq ⟨by linarith [ht.1, hρ.1], by linarith [ht.2, hρ.1]⟩
      obtain ⟨l, hl, h5⟩ := F.vector_page q hq
      have h6 : N.vector (N.field (F.page q)) (F.page q) =
          F.vector (F.field (F.page q)) (F.page q) := by
        rw [(N.field_eq_of_notMem hA hB h4).1]
        exact Finset.sum_congr rfl fun k _ => congrArg _ (N.frame_eq _ h4 k)
      have h7 : deriv φ q.2 = deriv φ₁ q.2 := by
        have h7 : deriv (smoothStep (23 / 16) (25 / 16)) q.2 = 0 := by
          obtain h7 | h7 : q.2 ≤ 11 / 8 ∨ 13 / 8 ≤ q.2 := by
            by_contra! h7
            refine hx (mem_interior_iff_mem_nhds.2 ((F.page.eventually_nhds _ hq).2 ?_))
            filter_upwards [F.page.open_source.mem_nhds hq, continuousAt_snd.eventually
              (isOpen_Ioo.mem_nhds h7)] with y hy hy'
            exact .inl (.inl (F.mem_slab (Ioo_subset_Icc_self hy') (F.winding_page y hy)))
          · exact deriv_smoothStep_of_lt h0 (by linarith)
          · exact deriv_smoothStep_of_gt h0 (by linarith)
        have h8 := ((hφ₁.differentiable (by simp) q.2).hasDerivAt.sub
          (((contDiff_smoothStep (23 / 16) (25 / 16)).differentiable (by simp)
            q.2).hasDerivAt.const_mul 2)).deriv
        rwa [h7, mul_zero, sub_zero] at h8
      have h8 : 0 ≤ deriv φ₁ q.2 := Monotone.deriv_nonneg fun s t hst => by
        change 1 - m (1 + ε - s) + m (s - 2 + ε) ≤ 1 - m (1 + ε - t) + m (t - 2 + ε)
        linarith [hmm (show 1 + ε - t ≤ 1 + ε - s by linarith),
          hmm (show s - 2 + ε ≤ t - 2 + ε by linarith)]
      -- along the lines of the pages the function is a multiple of that of the time
      have h9 : ContinuousAt (fun t : ℝ => (q.1, t)) q.2 := by fun_prop
      have h10 : (fun t => f₁ (F.page (q.1, t))) =ᶠ[𝓝 q.2] fun t =>
          smoothStep (1 / 4) 1 (‖F.winding (F.page q)‖ ^ 2) * φ t := by
        filter_upwards [h9.eventually (F.page.open_source.mem_nhds hq)] with t h10
        rw [hf₁F _ h10, F.winding_page _ h10, F.winding_page _ hq, norm_exp_time, norm_exp_time]
      have h11 := (hf₁.mdifferentiableAt (by simp) (x := F.page q)).hasMFDerivAt.comp q
        (F.isSmoothChart_page.mdifferentiable.mdifferentiableAt hq).hasMFDerivAt
      have h12 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun t : ℝ => (q.1, t)) q.2
          (ContinuousLinearMap.prod 0 (ContinuousLinearMap.id ℝ ℝ)) :=
        (hasMFDerivAt_const q.1 q.2).prodMk (hasMFDerivAt_id q.2)
      have h13 := ((hφ.differentiable (by simp) q.2).hasDerivAt.const_mul
        _).hasFDerivAt.hasMFDerivAt.congr_of_eventuallyEq h10
      have h14 := congrArg (fun L : ℝ →L[ℝ] ℝ => L 1)
        (hasMFDerivAt_unique (HasMFDerivAt.comp q.2 h11 h12) h13)
      have h15 : (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ) f₁ (F.page q)
          (mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q ((0 : ℂ), (1 : ℝ)))) =
            smoothStep (1 / 4) 1 (‖F.winding (F.page q)‖ ^ 2) * deriv φ q.2 :=
        h14.trans (by simp)
      rw [ExactField.gradient_dotProduct, h6, h5]
      refine (mul_nonneg hl.le (h15.trans_ge (mul_nonneg (smoothStep_nonneg _ _ _)
        (h7.symm ▸ h8)))).trans_eq ?_
      exact (map_smul (show EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ from
        mfderiv (𝓡 3) 𝓘(ℝ) f₁ (F.page q)) _ _).symm
  · have h3 : Continuous fun y : ℂ × ℝ => (y.1.im, y.2) := by fun_prop
    have hpD : p ∈ lineDomain δ μ (-δ) (N.delay j) := by simpa [lineDomain] using (hKN j _ hp).2
    filter_upwards [(N.isLineStrip j).isOpen.mem_nhds hpD, h3.continuousAt.eventually
      (hks j _ hp), continuousAt_snd.eventually (lt_mem_nhds (hKN j _ hp).1.1)] with y h4 h5 h6
    rw [hline j y h4 (by linarith), h5, hm, smoothStep_of_ge hρ' (by linarith [hρ.1])]
    ring
  · filter_upwards [hf₁A x hxA, hf₂0 x fun j p hp _ => hx j p hp] with y h1 h2
    rw [h1, h2, Pi.zero_apply, add_zero]

/-- **A field that moves on the lines** behind the pages runs forward, if the time on the lines
grows along it at some rate. -/
private theorem exists_runsForward_of_le [T2Space M] [CompactSpace M]
    (N : AlignedField F A H P ν ε δ μ B) (hw : 0 < w) (hμ : 0 < μ) (hδ : 0 < δ) (hd : 0 ≤ d)
    (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius 0 < B) (hA : IsClosed A)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    (hK : ∀ j, IsCompact (K j)) (hKN : ∀ j, ∀ q ∈ K j, q.2 ∈ Ioc 0 (N.delay j - μ) ∧
      (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j))
    {U : Fin g ⊕ Fin g → Set (ℂ × ℝ)} (hU : ∀ j, ∀ p ∈ U j, (p.1.im, p.2) ∈ K j)
    {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} {G : ℝ → ExactField o}
    (he : ∀ s, (G s).frame = e) (hGD : ∃ D, ∀ s x, ‖(G s).field x‖ ≤ D)
    (hG : ∀ s x, (∀ j, ∀ p ∈ U j, N.line j p ≠ x) →
      (G s).form x = N.form x ∧ ∀ k, (G s).frame k x = N.frame k x) {r : ℝ} (hr : 0 < r)
    (hGU : ∀ s j, ∀ p ∈ U j, ∃ v : ℂ × ℝ, r ≤ v.2 ∧
      (G s).vector ((G s).field (N.line j p)) (N.line j p) =
        -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v) :
    ∃ C, N.RunsForward e C G := by
  obtain ⟨f, hf, hfN, hfK, hf0⟩ := N.exists_rising hw hμ hδ hd hε hB hA hF hK hKN
  have hUD (j) (p) (hp : p ∈ U j) : p ∈ lineDomain δ μ (-δ) (N.delay j) := by
    simpa [lineDomain] using (hKN j _ (hU j p hp)).2
  set E : Set M := {x | ∃ j, ∃ p ∈ U j, N.line j p = x}
  have hE (x : M) (hx : x ∉ closure E) (j) (p) (hp : p ∈ U j) : N.line j p ≠ x := fun h =>
    hx (subset_closure ⟨j, p, hp, h⟩)
  have hball : (0 : EuclideanSpace ℝ (Fin 3)) ∈ closedBall 0 (H.radius 0) :=
    mem_closedBall_self (H.radius_pos le_rfl).le
  have h0 (j : Fin g ⊕ Fin g) : N.handle j 0 ∈ (N.handle j).target :=
    (N.handle j).map_source ((N.isScaled j).source_eq ▸ closedBall_subset_ball hB hball)
  obtain ⟨R, hR⟩ := (finite_range N.delay).bddAbove
  refine ⟨closure E, isClosed_closure, closure_minimal ?_ hA, he, fun x hx k => ?_,
    fun s _ hx => ExactField.field_eq_of_eventually ?_ (hG s _ (hE _ hx)).2, hGD, f, hf,
    fun j => ?_, fun x hx _ => hfN x hx, Real.exp (-Real.exp R) * r, by positivity, fun s x hx =>
      closure_minimal ?_ (isClosed_le continuous_const
        ((G s).continuous_gradient_dotProduct hf)) hx⟩
  · rintro _ ⟨j, p, hp, rfl⟩
    exact N.line_mem j p (hUD j p hp) (hKN j _ (hU j p hp)).1.1
  · rw [← he 0]
    exact (hG 0 x (hE x hx)).2 k
  · filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy using (hG s y (hE y hy)).1
  · have h1 : f =ᶠ[𝓝 (N.handle j 0)] 0 := hf0 _ (N.handle_subset j (h0 j)) fun i p hp h2 => by
      obtain rfl | hij := eq_or_ne i j
      · exact N.line_notMem i p hp ⟨0, hball, h2.symm⟩
      · exact disjoint_left.1 (N.disjoint hij) (.inr ⟨p, hp, rfl⟩) (h2 ▸ .inl (h0 j))
    exact h1.mono fun y hy => hy.trans h1.eq_of_nhds.symm
  · rintro _ ⟨j, p, hp, rfl⟩
    obtain ⟨v, hv, h1⟩ := hGU s j p hp
    have h2 := (hKN j _ (hU j p hp)).1
    refine le_of_le_of_eq ?_
      (N.gradient_dotProduct_line hf (hUD j p hp) (hfK j p (hU j p hp)) h1).symm
    refine mul_le_mul ?_ hv hr.le (by positivity)
    refine le_trans ?_ (le_mul_of_one_le_right (Real.exp_pos _).le (Real.one_le_exp h2.1.le))
    gcongr
    linarith [hR (mem_range_self j), h2.2]

/-- Where a function grows along a moving field at all times and along its limits, it grows at one
rate. -/
private theorem _root_.SeibergWitten.HeegaardPlug.IsMovingField.exists_forall_le [T2Space M]
    [CompactSpace M] {G : ℝ → ExactField o} {G₁ G₂ : ExactField o} (hG : IsMovingField G A G₁ G₂)
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ f) {C : Set M} (hC : IsCompact C)
    (h : ∀ E ∈ insert G₁ (insert G₂ (range G)), ∀ x ∈ C, 0 < E.gradient f x ⬝ᵥ E.field x) :
    ∃ r > 0, ∀ s, ∀ x ∈ C, r ≤ (G s).gradient f x ⬝ᵥ (G s).field x := by
  have hcont (E : ExactField o) : Continuous fun x => E.gradient f x ⬝ᵥ E.field x :=
    E.continuous_gradient_dotProduct hf
  have hG₁ : Continuous (G₁.gradient f) :=
    (FrameHodge.contMDiff_frameDeriv_pi G₁.isFrame hf).continuous
  obtain ⟨D, hD⟩ := isCompact_univ.exists_bound_of_continuousOn hG₁.continuousOn
  obtain ⟨K, κ, hκ, hK⟩ := hG.exists_norm_sub_le
  obtain ⟨m₁, hm₁, h1⟩ := hC.exists_forall_le' (hcont G₁).continuousOn (h _ (by simp))
  obtain ⟨m₂, hm₂, h2⟩ := hC.exists_forall_le' (hcont G₂).continuousOn (h _ (by simp))
  have hgr (s : ℝ) : (G s).gradient f = G₁.gradient f := funext fun x => funext fun k => by
    rw [ExactField.gradient, ExactField.gradient, hG.frame_eq]
  have hgr₂ : G₂.gradient f = G₁.gradient f := funext fun x => funext fun k => by
    rw [ExactField.gradient, ExactField.gradient, hG.frame_end_eq]
  simp only [hgr, hgr₂] at h2 ⊢
  -- at late times
  obtain ⟨T, hT, h3⟩ : ∃ T ≥ 0, ∀ t ≥ T, 3 * (D * (K * Real.exp (-(κ * t)))) < min m₁ m₂ / 2 := by
    have h3 : Tendsto (fun t => 3 * (D * (K * Real.exp (-(κ * t))))) atTop (𝓝 0) := by
      have h3 := Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hκ)
      simpa using ((h3.const_mul K).const_mul D).const_mul 3
    obtain ⟨T, hT⟩ := eventually_atTop.1 (h3.eventually_lt_const
      (show 0 < min m₁ m₂ / 2 from half_pos (lt_min hm₁ hm₂)))
    exact ⟨max T 0, le_max_right _ _, fun t ht => hT t ((le_max_left _ _).trans ht)⟩
  have h4 (u v : Fin 3 → ℝ) (x : M) {t : ℝ} (ht : T ≤ t) (huv : ‖u - v‖ ≤ K * Real.exp (-(κ * t)))
      (hu : min m₁ m₂ ≤ G₁.gradient f x ⬝ᵥ u) : min m₁ m₂ / 2 ≤ G₁.gradient f x ⬝ᵥ v := by
    have h4 := (le_abs_self _).trans (LargeField.abs_dotProduct_le (G₁.gradient f x) (u - v))
    have h5 := mul_le_mul (hD x trivial) huv (norm_nonneg _) ((norm_nonneg _).trans (hD x trivial))
    rw [dotProduct_sub] at h4
    linarith [h3 t ht]
  -- and in between
  have h5 : Continuous fun p : ℝ × M => G₁.gradient f p.2 ⬝ᵥ (G p.1).field p.2 :=
    (hG₁.comp continuous_snd).dotProduct hG.isSteady.1.contMDiff.continuous
  obtain ⟨m, hm, h6⟩ := ((isCompact_Icc (a := -T) (b := T)).prod hC).exists_forall_le'
    h5.continuousOn fun p hp => (h (G p.1) (by simp) _ hp.2).trans_eq (by rw [hgr p.1])
  refine ⟨min m (min m₁ m₂ / 2), lt_min hm (half_pos (lt_min hm₁ hm₂)), fun s x hx => ?_⟩
  by_cases hs : s ∈ Icc (-T) T
  · exact (min_le_left _ _).trans (h6 (s, x) ⟨hs, hx⟩)
  refine (min_le_right _ _).trans ?_
  obtain hs' | hs' := lt_or_ge T s
  · exact h4 _ _ x hs'.le (hK s (hT.trans hs'.le) x).2 ((min_le_right _ _).trans (h2 x hx))
  · have hs'' : T ≤ -s := by
      by_contra! h7
      exact hs ⟨by linarith, hs'⟩
    have h7 := (hK (-s) (hT.trans hs'') x).1
    rw [neg_neg] at h7
    exact h4 _ _ x hs'' h7 ((min_le_left _ _).trans (h1 x hx))

variable {K₀ κ ℓ η : ℝ} {q : ℂ → SymmetricProductSpace S g} {G : ℝ → ExactField o}
  {ξ : Fin g ⊕ Fin g → ℝ × ℝ → ℂ} {V : Fin g ⊕ Fin g → ℝ × ℂ × ℝ → ℂ × ℝ}

/-- **Fields that follow a disc** run forward. They may be changed on compact parts of the lines
behind the pages, together with their frame, if the time on these lines still grows along them. -/
theorem IsGuided.exists_runsForward [T2Space M] [CompactSpace M]
    (h : N.IsGuided K₀ κ ℓ η q G ξ V) (hw : 0 < w) (hμ : 0 < μ) (hδ : 0 < δ) (hd : 0 ≤ d)
    (hε : ε ∈ Ioo 0 (1 / 4)) (hB : H.radius 0 < B) (hA : IsClosed A)
    (hF : ∀ x ∈ F.page.source, x.2 ∈ Ioo (1 + ε) (2 - ε) → F.page x ∉ A)
    {G' : ℝ → ExactField o} {G₁ G₂ : ExactField o} (hG' : IsMovingField G' A G₁ G₂)
    (hK : ∀ j, IsCompact (K j)) (hKN : ∀ j, ∀ q ∈ K j, q.2 ∈ Ioc 0 (N.delay j - μ) ∧
      (((q.1 : ℂ) * I, q.2) : ℂ × ℝ) ∈ lineDomain δ μ (-δ) (N.delay j))
    (hGG' : ∀ s x, (∀ j, ∀ p : ℂ × ℝ, (p.1.im, p.2) ∈ K j → N.line j p ≠ x) →
      (G' s).form x = (G s).form x ∧ ∀ k, (G' s).frame k x = N.frame k x)
    (hGK : ∀ E ∈ insert G₁ (insert G₂ (range G')), ∀ j, ∀ p : ℂ × ℝ, (p.1.im, p.2) ∈ K j →
      ∃ v : ℂ × ℝ, 0 < v.2 ∧ E.vector (E.field (N.line j p)) (N.line j p) =
        -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v) :
    ∃ C, N.RunsForward G₁.frame C G' := by
  have hD (j) (p : ℂ × ℝ) (hp : (p.1.im, p.2) ∈ K j) : p ∈ lineDomain δ μ (-δ) (N.delay j) := by
    simpa [lineDomain] using (hKN j _ hp).2
  -- the changed lines
  set C : Set M :=
    ⋃ j, {x | ∃ p ∈ lineDomain δ μ (-δ) (N.delay j), (p.1.im, p.2) ∈ K j ∧ N.line j p = x}
  have hC : IsCompact C := isCompact_iUnion fun j =>
    N.isCompact_lines hw j (hK j) fun q hq => (hKN j q hq).2
  have hKC (j) (p : ℂ × ℝ) (hp : (p.1.im, p.2) ∈ K j) : N.line j p ∈ C :=
    mem_iUnion.2 ⟨j, p, hD j p hp, hp, rfl⟩
  have hGC (s) (x) (hx : x ∉ C) := hGG' s x fun j p hp h1 => hx (h1 ▸ hKC j p hp)
  obtain ⟨r, hr, hrK⟩ : ∃ r > 0, ∀ s j, ∀ p : ℂ × ℝ, (p.1.im, p.2) ∈ K j → ∃ v : ℂ × ℝ, r ≤ v.2 ∧
      (G' s).vector ((G' s).field (N.line j p)) (N.line j p) =
        -zeroSign j • mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (N.line j) p v := by
    obtain ⟨f, hf, -, hfK, -⟩ := N.exists_rising hw hμ hδ hd hε hB hA hF hK hKN
    obtain ⟨r, hr, h1⟩ := hG'.exists_forall_le hf hC fun E hE x hx => by
      obtain ⟨j, p, hp, hpK, rfl⟩ := mem_iUnion.1 hx
      obtain ⟨v, hv, h1⟩ := hGK E hE j p hpK
      rw [N.gradient_dotProduct_line hf hp (hfK j p hpK) h1]
      positivity
    refine ⟨r, hr, fun s j p hp => ?_⟩
    obtain ⟨v, hv, h2⟩ := hGK (G' s) (by simp) j p hp
    refine ⟨v, ?_, h2⟩
    have h3 := h1 s _ (hKC j p hp)
    rw [N.gradient_dotProduct_line hf (hD j p hp) (hfK j p hp) h2, ← Real.exp_add] at h3
    refine h3.trans (mul_le_of_le_one_left hv.le (Real.exp_le_one_iff.2 ?_))
    linarith [Real.add_one_le_exp p.2]
  -- the strips
  let K' (j : Fin g ⊕ Fin g) : Set (ℝ × ℝ) :=
    {q | q.2 ∈ Icc (μ / 16) (N.delay j - μ) ∧ |q.1| ≤ η * N.height j q.2}
  let U (j : Fin g ⊕ Fin g) : Set (ℂ × ℝ) :=
    {p | p ∈ N.strip η j ∧ p.2 ∈ Ioo (μ / 16) (N.delay j - μ) ∧ N.line j p ∉ C} ∪
      {p | (p.1.im, p.2) ∈ K j}
  have hK' (j) : IsCompact (K' j) := by
    have hh : Continuous fun t => η * N.height j t :=
      continuous_const.mul (contDiff_neckHeight H.contDiff_stretch).continuous
    obtain ⟨R, hR⟩ := isCompact_Icc.exists_bound_of_continuousOn
      (s := Icc (μ / 16) (N.delay j - μ)) hh.continuousOn
    refine ((isCompact_Icc (a := -R) (b := R)).prod isCompact_Icc).of_isClosed_subset
      ((isClosed_Icc.preimage continuous_snd).inter
        (isClosed_le continuous_fst.abs (hh.comp continuous_snd)))
      fun q hq => ⟨abs_le.1 (hq.2.trans ((le_abs_self _).trans (hR q.2 hq.1))), hq.1⟩
  refine N.exists_runsForward_of_le hw hμ hδ hd hε hB hA hF (K := fun j => K' j ∪ K j)
    (fun j => (hK' j).union (hK j)) (fun j q hq => hq.elim (fun hq => ⟨⟨?_, hq.1.2⟩, ?_⟩) (hKN j q))
    (U := U) (fun j p hp => ?_) hG'.frame_eq
    (hG'.isSteady.1.toHasBoundedDerivs.exists_norm_le []) (fun s x hx => ?_)
    (r := min r (15 / 16)) (by positivity) fun s j p hp => ?_
  · linarith [hq.1.1]
  · refine h.mem_lineDomain j _ ⟨by linarith [hq.1.1], by linarith [hq.1.2]⟩ ?_
    simpa using hq.2
  · obtain ⟨h1, h2, -⟩ | hp := hp
    exacts [.inl ⟨Ioo_subset_Icc_self h2, h1.2.le⟩, .inr hp]
  · have hxC : x ∉ C := fun hxC => by
      obtain ⟨j, p, -, hp, h1⟩ := mem_iUnion.1 hxC
      exact hx j p (.inr hp) h1
    obtain ⟨h1, h2⟩ := hGC s x hxC
    refine ⟨h1.trans (h.form_eq s x fun j p hp ht h3 => hx j p (.inl ⟨hp, ht, ?_⟩) h3), h2⟩
    rwa [h3]
  · obtain ⟨h1, h2, h3⟩ | hp := hp
    · have h4 : (G' s).field (N.line j p) = (G s).field (N.line j p) := by
        refine ExactField.field_eq_of_eventually ?_ fun k => ?_
        · filter_upwards [hC.isClosed.isOpen_compl.mem_nhds h3] with y hy using (hGC s y hy).1
        · rw [(hGC s _ h3).2, h.frame_eq]
      have h5 : (G' s).vector ((G' s).field (N.line j p)) (N.line j p) =
          (G s).vector ((G s).field (N.line j p)) (N.line j p) := by
        rw [h4]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [(hGC s _ h3).2, h.frame_eq]
      have h6 : |(V j (s, p)).2 - 1| ≤ 1 / 16 := by
        refine le_trans ?_ ((h.isGuide j).stripNorm_sub_le s p h1)
        rw [stripNorm]
        exact le_add_of_nonneg_left (by positivity)
      exact ⟨V j (s, p), (min_le_right _ _).trans (by linarith [(abs_le.1 h6).1]),
        h5.trans (h.vector_field j s p h1)⟩
    · obtain ⟨v, hv, h1⟩ := hrK s j p hp
      exact ⟨v, (min_le_left _ _).trans hv, h1⟩

end SeibergWitten.HeegaardPlug.AlignedField
