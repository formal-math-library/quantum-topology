/-
The functions in the flat balls give barriers.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BackForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.GrowingTime
import Canon.Lemmas.SeibergWitten.HeegaardPlug.QuadraticBounds

/-!
# Barriers

An aligned field has a barrier if there are functions in the flat balls that fit to it, and if the
field is fast enough where these functions are large.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.HasFlatBarrier.exists_isBarrier`
-/

open Complex Filter Manifold Metric Set Topology
open SeibergWitten.MovingPath
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug.AlignedField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}
  {N : AlignedField F A H P ν ε δ μ B} {ρ r r₀ r' s B' k : ℝ}
  {φ : Fin g ⊕ Fin g → OpenPartialHomeomorph (ℂ × ℝ) M} {t : Fin g ⊕ Fin g → ℂ × ℝ → ℝ}
  {e : ℝ → ℝ} {m : Fin g ⊕ Fin g → ℝ → ℝ} {G : EuclideanSpace ℝ (Fin 3) → ℝ}
  {u : Fin g ⊕ Fin g → ℂ × ℝ → ℝ} {F₀ : ExactField o} {K C : ℝ} {f : M → ℝ}

namespace HasFlatBarrier

variable (h : N.HasFlatBarrier F₀ ρ r r₀ s B' k K C φ t e m G u)

include h in
/-- A barrier is small on the lines behind the pages. -/
theorem factor_mul_le (hμ : 0 < μ) (hδ : δ ∈ Ioc 0 1) {j : Fin g ⊕ Fin g} {p : ℂ × ℝ}
    (hp : p ∈ lineDomain (δ / 4) μ (-(δ / 4)) (N.delay j - μ)) :
    |zeroSign j * (m j p.2 * p.1.im ^ 2)| ≤ 1 / 4 := by
  have hσ : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
  have h2 := (h.isBarrierFactor j).le_exp p.2 (by linarith [hp.1.2])
  have h3 := ((h.isBarrierFactor j).pos p.2 (by linarith [hp.1.2])).1
  rw [abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)]
  have h4 : p.1.im ^ 2 ≤ (δ / 4 * Real.exp (-2 * max p.2 0 / μ)) ^ 2 :=
    sq_le_sq' (neg_le_of_abs_le hp.2.le) (le_of_abs_le hp.2.le)
  have h5 : Real.exp (4 * max p.2 0 / μ) * Real.exp (-2 * max p.2 0 / μ) ^ 2 = 1 := by
    rw [← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_zero]
    congr 1
    push_cast
    ring
  calc m j p.2 * p.1.im ^ 2
      ≤ 4 * Real.exp (4 * max p.2 0 / μ) * (δ / 4 * Real.exp (-2 * max p.2 0 / μ)) ^ 2 := by gcongr
    _ = δ ^ 2 / 4 * (Real.exp (4 * max p.2 0 / μ) * Real.exp (-2 * max p.2 0 / μ) ^ 2) := by ring
    _ ≤ 1 / 4 := by
      rw [h5, mul_one]
      nlinarith [hδ.1, hδ.2]

include h in
/-- A barrier is small near the pages. -/
theorem factor_mul_square_le (hμ : 0 < μ) (hd : 0 ≤ d) (he : ∀ y, e y ∈ Icc 0 (1 / 32))
    {j : Fin g ⊕ Fin g} {t' : ℝ} (ht : t' ≤ μ / 64) (y : ℝ) :
    |zeroSign j * (m j t' * e y)| ≤ 1 / 4 := by
  have hσ : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
  have h1 : t' < N.delay j := by nlinarith [N.lt_delay j]
  have h2 := ((h.isBarrierFactor j).pos t' h1).1
  have h3 : 4 * max t' 0 / μ ≤ 1 / 16 := by
    rw [div_le_iff₀ hμ]
    have h3 : max t' 0 ≤ μ / 64 := max_le ht (by positivity)
    linarith
  have h4 : Real.exp (4 * max t' 0 / μ) ≤ 2 := by
    have h4 := Real.exp_bound_div_one_sub_of_interval (by positivity) (h3.trans_lt (by norm_num))
    refine h4.trans ?_
    rw [div_le_iff₀ (by linarith)]
    linarith
  have h5 := (h.isBarrierFactor j).le_exp t' h1
  obtain ⟨h6, h7⟩ := he y
  rw [abs_mul, hσ, one_mul, abs_of_nonneg (by positivity)]
  nlinarith

include h in
/-- **Barriers exist** if there are functions in the flat balls that fit to the field. -/
theorem exists_isBarrier [T2Space M] [CompactSpace M] (hT : 6 < T) (hw : 0 < w) (hd : 0 ≤ d)
    (hμ : 0 < μ) (hδ : δ ∈ Ioc 0 1) (hε : ε ∈ Ioo 0 (1 / 8)) (hρ : 0 < ρ) (hK : K ∈ Ioc 0 (1 / 4))
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ f)
    (hfφ : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → f (φ j q) = -zeroSign j * u j q)
    -- the square
    {κ : ℝ} (he : ContDiff ℝ ∞ e) (he1 : ∀ y, e y ≤ y ^ 2) (he2 : ∀ y, y ^ 2 ≤ κ → e y = y ^ 2)
    (he3 : ∀ y, κ ≤ y ^ 2 → κ ≤ e y) (he4 : ∀ y, e y ∈ Icc 0 (1 / 32))
    -- the handles
    (hk : 0 < k) (hG : ContDiff ℝ ∞ G)
    (hG0 : ∀ p, p 2 ≠ 0 → 0 < G p ∧ fderiv ℝ G p (H.vector (H.field p) p) < 0)
    (hG1 : ∀ b, ∃ c > 0, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) b, c * G p ≤ p 2 ^ 2 ∧
      c * p 2 ^ 2 ≤ -fderiv ℝ G p (H.vector (H.field p) p))
    (hkG : ∀ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) B', k * G p ≤ 1 / 4) (hB : B' ≤ B) {b : ℝ}
    (hbB : b < B') (hHb : H.radius 1 < b)
    (hneck : ∀ t ∈ Ioc 0 (d + 1), ∀ z : ℂ, |z.im| < H.stretch t ^ 2 →
      neckPoint w H.radius (z, t) ∈ ball 0 b)
    -- the faster field
    {Φ : ℝ → ℝ} (hΦ : ContDiff ℝ ∞ Φ) (hΦ0 : ∀ s, |s| ≤ 1 / 4 → Φ s = s)
    (hΦ1 : ∀ s, deriv Φ s ∈ Ioc 0 1) {N' : AlignedField F A H P ν ε (δ / 4) μ b}
    (hN'e : N'.form = N.form) (hN'l : N'.line = N.line) (hN'd : N'.delay = N.delay)
    (hN'h : ∀ j p, N'.handle j p = N.handle j p) {ℓ : ℝ}
    (hℓ : ℓ ∈ Ioo 0 (1 / 8)) (hℓδ : ℓ < δ / 4) (hr' : 0 ≤ r') (hrr : r' < r₀)
    (htr : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r' ^ 2 → |t j q| < 1 / 4)
    (hN' : ∀ x ∈ N.back r' ℓ φ, IsPositiveAt (N'.field x) (N'.gradient (Φ ∘ f) x) (K • N'.field x))
    -- the pages
    {δ₁ : ℝ} (hP : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → ∀ t' ∈ Icc (-ℓ) (μ / 64), ∃ q ∈ (φ j).source,
      ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ (r' / 2) ^ 2 ∧ flatArea (zeroSign j) ρ w q = z.im ∧ t j q = t' ∧
        N.edgePoint j (P j z) t' ∈ F.page.source ∧ F.page (N.edgePoint j (P j z) t') = φ j q ∧
          ∀ (v : ℂ) (s : ℝ), ∃ v' : ℂ × ℝ, mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (φ j) q v' =
              mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page (N.edgePoint j (P j z) t')
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z v, s) ∧
            zeroSign j * ρ ^ 2 / 2 * (q.2 * (conj q.1 * v'.1).im) = z.im * v.re) :
    ∃ α, N'.IsBarrier r' δ₁ ℓ φ κ K C e m (Φ ∘ f) α := by
  have hR := H.strictMono_radius
  have hD (j) : μ < N.delay j := by nlinarith [N.lt_delay j]
  have hrr2 : r' ^ 2 < r₀ ^ 2 := pow_lt_pow_left₀ hrr hr' two_ne_zero
  have hG2 (p : EuclideanSpace ℝ (Fin 3)) (hp : p 2 = 0) : G p = 0 := by
    obtain ⟨c, hc, h1⟩ := hG1 ‖p‖
    have h2 := (h1 p (by simp)).1
    rw [hp] at h2
    refine le_antisymm (by nlinarith) ?_
    have h3 : Continuous fun s : ℝ => G (p + s • EuclideanSpace.single 2 1) := by
      have h3 := hG.continuous
      fun_prop
    refine ge_of_tendsto ((h3.tendsto' 0 (G p) (by simp)).mono_left nhdsWithin_le_nhds :
      Tendsto _ (𝓝[≠] (0 : ℝ)) _) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hG0 _ (by simpa [hp] using hs)).1.le
  have hG3 (p : EuclideanSpace ℝ (Fin 3)) : 0 ≤ G p := by
    by_cases hp : p 2 = 0
    exacts [(hG2 p hp).ge, (hG0 p hp).1.le]
  have hσ (j : Fin g ⊕ Fin g) : |(zeroSign j : ℝ)| = 1 := by cases j <;> simp [zeroSign]
  have hturn : N'.turn = N.turn := by
    funext j p
    simp only [turn, height, hN'd]
  have hf' : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ (Φ ∘ f) := hΦ.contMDiff.comp hf
  have hΦ00 : Φ 0 = 0 := hΦ0 0 (by simp)
  -- the function on the lines and in the handles
  have hline (j) (p : ℂ × ℝ) (hp : p ∈ lineDomain (δ / 4) μ (-(δ / 4)) (N.delay j - μ)) :
      (Φ ∘ f) (N'.line j p) = -zeroSign j * (m j p.2 * p.1.im ^ 2) := by
    have h1 := h.apply_line (j := j) hw hμ hδ.1 hρ hfφ (lineDomain_mono (by linarith [hδ.1])
      (by linarith [hδ.1]) (by linarith) hp)
    rw [hN'l, Function.comp_apply, h1]
    refine hΦ0 _ ?_
    rw [neg_mul, abs_neg]
    exact h.factor_mul_le hμ hδ hp
  have hhandle (j) (p) (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) b) :
      (Φ ∘ f) (N'.handle j p) = -zeroSign j * (k * G p) := by
    have h1 := ball_subset_ball hbB.le hp
    rw [hN'h, Function.comp_apply, h.apply_handle hfφ h1]
    refine hΦ0 _ ?_
    rw [abs_mul, abs_neg, hσ, one_mul, abs_of_nonneg (mul_nonneg hk.le (hG3 p))]
    exact hkG p h1
  obtain ⟨α, e₀, C₀, hα, hαd, hαl, hαφ, hαH, hC₀⟩ := h.exists_form hw hρ hμ hB hbB hHb
    (by linarith [hδ.1]) hN'l hN'h
  -- the growth
  have hback (x : M) (hx : x ∈ N'.back r' ℓ φ) :
      ∃ j, ∃ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r' ^ 2 ∧ φ j q = x ∧ -ℓ ≤ t j q :=
    N.exists_of_mem_back hT hε hℓ (fun j q hq =>
      ⟨htr j q hq, h.winding_eq j q (h.mem_source (hq.trans hrr2.le))⟩) hx
  have hgrow (x : M) (hx : x ∈ N'.back r' ℓ φ) (hx0 : (Φ ∘ f) x ≠ 0) :
      0 < N'.gradient (Φ ∘ f) x ⬝ᵥ N'.field x := by
    obtain ⟨j, q, hq, rfl, hqt⟩ := hback x hx
    have h1 := h.dotProduct_pos_of_ne hw hμ hδ.1 hρ hfφ hd hf hk hG (fun p hp => (hG0 p hp).2) hG2
      hB (hHb.trans hbB) (hq.trans_lt hrr2) (by linarith [hδ.1]) (j := j) fun h1 => hx0 (by
        rw [Function.comp_apply, h1, hΦ00])
    obtain ⟨c, hc, h2⟩ := ExactField.exists_vector_eq_smul_vector (F := N.toExactField)
      (N := N'.toExactField) (x := φ j q) (by rw [hN'e])
    rw [ExactField.gradient_dotProduct] at h1
    rw [ExactField.gradient_comp hf (hΦ.differentiable (by simp)), smul_dotProduct,
      ExactField.gradient_dotProduct, h2, map_smul]
    exact mul_pos (hΦ1 _).1 (mul_pos hc h1)
  have hzero (x : M) (hx : x ∈ N'.back r' ℓ φ) (hx0 : (Φ ∘ f) x = 0) : ∃ j,
      (∃ p ∈ lineDomain (δ / 4) μ (-(δ / 4)) (N'.delay j - μ), p.1.im = 0 ∧ N'.line j p = x) ∨
        ∃ p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) b, p 2 = 0 ∧ N'.handle j p = x := by
    obtain ⟨j, q, hq, rfl, hqt⟩ := hback x hx
    have h1 := (strictMono_of_deriv_pos fun s => (hΦ1 s).1).injective (hx0.trans hΦ00.symm)
    have h2 := h.exists_of_apply_eq_zero hfφ hw hμ hρ one_pos hHb (hbB.le.trans hB) (j := j)
      (by linarith [hD j]) (η := δ / 4) ⟨by linarith [hδ.1], by linarith [hδ.1]⟩
      (hq.trans hrr2.le) h1 (by linarith)
    simp only [mul_one, ← hN'd, ← hN'l, ← hN'h] at h2
    exact ⟨j, h2⟩
  rw [← hN'd] at hline hαl
  have him {p : ℂ × ℝ} {s s' : ℝ} (hp : p ∈ lineDomain (δ / 4) μ s s') : |p.1.im| ≤ δ :=
    (hp.2.trans_le (mul_exp_max_le (by linarith [hδ.1]) hμ _)).le.trans (by linarith [hδ.1])
  have hsub {s s' s₀ : ℝ} (hs : -(δ / 4) ≤ s) (hs' : s' ≤ s₀) : lineDomain (δ / 4) μ s s' ⊆
      lineDomain (δ / 4) μ (-(δ / 4)) s₀ := lineDomain_mono le_rfl hs hs'
  refine ⟨α,
    { contMDiff := hf'
      isSmoothForm := hα
      extDeriv_eq := congrFun hαd
      contDiff_square := he
      square_le := he1
      square_eq := he2
      le_square := he3
      contDiff_factor := fun j => (h.isBarrierFactor j).contDiff
      factor_eq := fun j => (h.isBarrierFactor j).eq_div
      function_line := fun j p hp => ?_
      form_line := fun j p hp v => ?_
      turn_mul_le := fun j p hp => ?_
      le_turn_mul := fun j p hp => ?_
      sq_mul_turn_mul_le := fun j p hp => ?_
      page_mem_back := fun j z hz t' ht' => ?_
      function_page := fun j z hz t' ht' => ?_
      form_page := fun j z hz t' ht' v s => ?_
      isPositiveAt := hN'
      dotProduct_pos := hgrow
      exists_eq_of_eq_zero := fun x hx hx0 => ?_
      exists_isPositiveAt := ?_
      exists_abs_le := ?_ }⟩
  · rw [hline j p (hsub (by linarith) le_rfl hp), mul_assoc]
  · exact hαl j p (hsub (by linarith) le_rfl hp) v
  · rw [hturn]
    exact (h.isBarrierFactor j).turn_mul_le p (him hp) (by rw [← hN'd]; linarith [hp.1.2])
  · rw [hturn]
    exact (h.isBarrierFactor j).le_turn_mul p (him hp)
      ⟨hp.1.1, by rw [← hN'd]; linarith [hp.1.2]⟩
  · rw [hturn]
    exact (h.isBarrierFactor j).sq_mul_turn_mul_le p (him hp)
      ⟨hp.1.1, by rw [← hN'd]; linarith [hp.1.2]⟩
  · obtain ⟨q, hq, hqr, -, -, h1, h2, -⟩ := hP j z hz t' ht'
    refine ⟨h1, ⟨j, q, hqr, h2.symm⟩, fun p hp hpt h4 => ?_⟩
    rw [F.page.injOn hp h1 h4] at hpt
    have h5 : (zeroSign j : ℝ) = 1 ∨ (zeroSign j : ℝ) = -1 := by cases j <;> simp [zeroSign]
    have h6 := ht'.1
    rcases h5 with h5 | h5 <;> simp only [edgePoint, h5, mem_Ioo] at hpt <;> linarith
  · obtain ⟨q, hq, hqr, hqz, hqt, -, h2, -⟩ := hP j z hz t' ht'
    change Φ (f (F.page (N.edgePoint j (P j z) t'))) = _
    rw [h2, hfφ j q (by nlinarith), h.isFlatBarrier.eq_page j q hq (hqt.trans_le ht'.2), hqt, hqz,
      mul_assoc]
    refine hΦ0 _ ?_
    rw [neg_mul, abs_neg]
    exact h.factor_mul_square_le hμ hd he4 ht'.2 _
  · obtain ⟨q, hq, hqr, -, hqt, -, h2, h3⟩ := hP j z hz t' ht'
    obtain ⟨v', h4, h5⟩ := h3 v s
    have h6 := hαφ j q (by nlinarith) (hqt.trans_le ht'.2) v'
    rw [h5, h4] at h6
    rw [neg_mul, ← h6]
    change α (F.page (N.edgePoint j (P j z) t')) _ = _
    rw [h2]
    rfl
  · obtain ⟨j, ⟨p, hp, h1⟩ | h1⟩ := hzero x hx hx0
    exacts [⟨j, Or.inl ⟨p, hsub le_rfl (sub_le_self _ hμ.le) hp, h1⟩⟩, ⟨j, Or.inr h1⟩]
  · obtain ⟨c₀, hc₀, h1⟩ := hG1 b
    exact N'.exists_isPositiveAt_back hμ (by linarith [hδ.1]) hneck hf' hα
      (N'.isClosed_back fun j q hq => h.mem_source (hq.trans hrr2.le)) hK hN' hgrow hzero
      (fun j => (h.isBarrierFactor j).contDiff)
      (fun j t' ht' => ((h.isBarrierFactor j).pos t' (hN'd ▸ ht')).2) hline hαl hk hG hc₀
      (fun p hp => (h1 p hp).2) (fun p hp => ⟨(hC₀ p hp).1, fun v => ((hC₀ p hp).2 v).1⟩)
      hhandle hαH
  · obtain ⟨c₀, hc₀, h1⟩ := hG1 b
    have hb : 0 < b := (H.radius_pos zero_le_one).trans hHb
    have hbb : closedBall (0 : EuclideanSpace ℝ (Fin 3)) (b / 2) ⊆ ball 0 b :=
      closedBall_subset_ball (half_lt_self hb)
    refine N'.exists_abs_le hμ ((H.le_radius 1 zero_le_one).trans_lt hHb) hf' hα
      (C := k / c₀ + μ ^ 2 * |C₀|) (r := b / 2) ⟨half_pos hb, half_lt_self hb⟩
      (fun j p hp => ?_) fun j p hp v => ?_
    · rw [hhandle j p (hbb hp), abs_mul, abs_neg, hσ, one_mul,
        abs_of_nonneg (mul_nonneg hk.le (hG3 p)), add_mul, div_mul_eq_mul_div]
      refine le_add_of_le_of_nonneg ?_ (by positivity)
      rw [le_div_iff₀ hc₀, mul_right_comm, mul_assoc]
      exact mul_le_mul_of_nonneg_left (h1 p (ball_subset_closedBall (hbb hp))).1 hk.le
    · have h2 := ((hC₀ p (ball_subset_closedBall (hbb hp))).2 v).2
      have h3 : 0 ≤ H.field p ⬝ᵥ H.field p := Finset.sum_nonneg fun _ _ => mul_self_nonneg _
      rw [hαH j p (hbb hp), mul_assoc, abs_mul, hσ, one_mul, abs_mul, abs_of_nonneg (sq_nonneg μ)]
      calc μ ^ 2 * |H.form p (fun _ => v) - fderiv ℝ e₀ p v|
          ≤ μ ^ 2 * (|C₀| * (H.field p ⬝ᵥ H.field p) * ‖v‖) := by
            gcongr
            exact h2.trans (by gcongr; exact le_abs_self C₀)
        _ = μ ^ 2 * |C₀| * (H.field p ⬝ᵥ H.field p) * ‖v‖ := by ring
        _ ≤ (k / c₀ + μ ^ 2 * |C₀|) * (H.field p ⬝ᵥ H.field p) * ‖v‖ := by
          gcongr
          exact le_add_of_nonneg_left (by positivity)

end HasFlatBarrier

end SeibergWitten.HeegaardPlug.AlignedField
