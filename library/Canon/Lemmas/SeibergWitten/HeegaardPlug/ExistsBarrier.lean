/-
Barriers for the aligned fields with small handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.BoundedSquare
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FittingBarrier
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FlatBarrierClauses
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleSquare

/-!
# Barriers exist

An aligned field with small handles has a barrier, if its frame is changed where the barrier is
large.

## Main result

* `SeibergWitten.HeegaardPlug.exists_isBarrier`
-/

open Complex Filter Manifold Metric Set Topology
open scoped ComplexConjugate ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {w d : ℝ}

/-- The square of a gradient on a handle is bounded by the growth of the function. -/
private theorem Handle.exists_gradient_le (H : Handle w d) {G : EuclideanSpace ℝ (Fin 3) → ℝ}
    {c B : ℝ} (hc : 0 < c) (h : ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) B,
      c * p 2 ^ 2 ≤ -fderiv ℝ G p (H.vector (H.field p) p) ∧
        ∀ v, c * |fderiv ℝ G p v| ≤ |p 2| * ‖v‖) :
    ∃ C > 0, ∀ p ∈ closedBall (0 : EuclideanSpace ℝ (Fin 3)) B,
      H.gradient G p ⬝ᵥ H.gradient G p ≤ C * -fderiv ℝ G p (H.vector (H.field p) p) := by
  have h0 (i : Fin 3) : Continuous fun p : EuclideanSpace ℝ (Fin 3) =>
      (H.frame i p : EuclideanSpace ℝ (Fin 3)) :=
    (contMDiff_vectorSpace_iff_contDiff.1
      (contMDiff_totalSpace_of_isLocalFrameOn H.isFrame i)).continuous
  choose Q hQ using fun i => (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    B).exists_bound_of_continuousOn (h0 i).continuousOn
  refine ⟨(∑ i, Q i ^ 2) / c ^ 3 + 1, by positivity, fun p hp => ?_⟩
  obtain ⟨h1, h2⟩ := h p hp
  have h3 (i : Fin 3) : H.gradient G p i * H.gradient G p i ≤ Q i ^ 2 * (p 2 ^ 2 / c ^ 2) := by
    have h3 : H.gradient G p i = fderiv ℝ G p (H.frame i p) := by
      change mfderiv (𝓡 3) 𝓘(ℝ, ℝ) G p (H.frame i p) = _
      rw [mfderiv_eq_fderiv]
      rfl
    have h4 := (h2 (H.frame i p)).trans (mul_le_mul_of_nonneg_left (hQ i p hp) (abs_nonneg _))
    rw [h3, mul_div_assoc', le_div_iff₀ (by positivity), ← abs_mul_abs_self, ← sq, ← mul_pow,
      mul_comm, ← sq_abs (p 2), mul_comm (Q i ^ 2), ← mul_pow]
    exact pow_le_pow_left₀ (by positivity) h4 2
  calc H.gradient G p ⬝ᵥ H.gradient G p ≤ ∑ i, Q i ^ 2 * (p 2 ^ 2 / c ^ 2) :=
        Finset.sum_le_sum fun i _ => h3 i
    _ = (∑ i, Q i ^ 2) / c ^ 3 * (c * p 2 ^ 2) := by
      rw [← Finset.sum_mul]
      field_simp
    _ ≤ ((∑ i, Q i ^ 2) / c ^ 3 + 1) * -fderiv ℝ G p (H.vector (H.field p) p) := by
      gcongr
      exact le_add_of_nonneg_right zero_le_one

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin thin₀ : Set (S × ℝ)} {T L : ℝ}
  {F₀ : PlugField o ι a b c thin₀ T L} {F : PlugField o ι a b c thin T L} {A : Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ δ₀ r : ℝ}

/-- **Barriers exist** for small handles, after a change of the frame. The new volume is small. -/
theorem exists_isBarrier [T2Space M] [CompactSpace M] (hD : IsPlugDiagram a b c T)
    (hform : F.form = F₀.form) (hpage : F.page = F₀.page) (hwind : F.winding = F₀.winding)
    (hw : 0 < w) (hd : 0 < d) (hν : ∀ j, IsSqueeze w δ₀ (P j) (ν j))
    (hP : ∀ j, ∀ z : ℂ, |z.im| < δ₀ → Function.Injective (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z))
    (hε : ε ∈ Ioo 0 (1 / 8)) (hδ : δ ∈ Ioo 0 δ₀) (hδ4 : δ ≤ 1 / 4) (hδw : 8 * g * w * δ ^ 2 < 1)
    {r₀ : ℝ} (hr₀ : r₀ ∈ Ioo 0 1)
    (hr : r ^ 2 + (w * r / (π * F₀.scale ^ 2)) ^ 2 ≤ r₀ ^ 2) {τ : Fin g ⊕ Fin g → ℂ × ℝ → ℝ}
    (hτ : ∀ j, ContDiffOn ℝ ∞ (τ j) (Sum.elim F₀.lower F₀.upper j).source)
    (hτ0 : ∀ j, τ j 0 = (3 - zeroSign j) / 2)
    (hτF : ∀ j, ∀ p ∈ (Sum.elim F₀.lower F₀.upper j).source,
      F₀.winding (Sum.elim F₀.lower F₀.upper j p) = exp (2 * π / T * (τ j p * I)) ∧
      (p ≠ 0 → 0 < zeroSign j * fderiv ℝ (τ j) p (p.1, -2 * p.2)))
    -- the set where the frame can be changed
    (hA : IsClosed A) (hFA : F.handles ⊆ interior A) {s₀ : ℝ} (hs₀ : 0 < s₀)
    (hAs : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r₀ ^ 2 → |q.2| < s₀ →
      0 < backTime (zeroSign j) ε (τ j) q → Sum.elim F₀.lower F₀.upper j q ∈ interior A)
    (hdisj : Pairwise fun i j => Disjoint (Sum.elim F₀.lower F₀.upper i).target
      (Sum.elim F₀.lower F₀.upper j).target)
    -- the points behind the pages
    {r' : ℝ} (hr' : r' ∈ Ico 0 r₀) (hrt : ∀ j, ∀ q : ℂ × ℝ, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ r' ^ 2 →
      |backTime (zeroSign j) ε (τ j) q| < 1 / 4)
    {ℓ : ℝ} (hℓ : ℓ ∈ Ioo 0 (1 / 8)) (hℓδ : ℓ < δ / 4) {δ₁ t₁ : ℝ} (ht₁ : ε + ℓ < t₁)
    (hpages : ∀ j, ∀ z : ℂ, |z.im| < δ₁ → ∀ t ∈ Ioo 0 t₁, let φ := Sum.elim F₀.lower F₀.upper j
      let t' := (3 - zeroSign j) / 2 + zeroSign j * t
      ∃ q ∈ φ.source, ‖q.1‖ ^ 2 + q.2 ^ 2 ≤ (r' / 2) ^ 2 ∧
        flatArea (zeroSign j) F₀.scale w q = z.im ∧ τ j q = t' ∧ (P j z, t') ∈ F₀.page.source ∧
          F₀.page (P j z, t') = φ q ∧ ∀ (v : ℂ) (s : ℝ), ∃ u : ℂ × ℝ,
            mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) φ q u =
              mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F₀.page (P j z, t')
                (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (P j) z v, s) ∧
            zeroSign j * F₀.scale ^ 2 / 2 * (q.2 * (conj q.1 * u.1).im) = z.im * v.re)
    (H : Handle w d) :
    ∃ κ > 0, ∃ e : ℝ → ℝ, ∀ᶠ B in atTop, ∃ B₁, ∃ k > 0, ∀ C, ∀ᶠ μ in 𝓝[>] (0 : ℝ),
      ∀ N : AlignedField F A H P ν ε δ μ B₁,
        N.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper) →
        N.HasFlatLines F₀.scale r (Sum.elim F₀.lower F₀.upper) →
        ∃ N' : AlignedField F A H P ν ε (δ / 4) μ B,
          N'.IsFlat F₀.scale (Sum.elim F₀.lower F₀.upper) ∧ N'.HasSmallVolume ∧
          JoinedFrames {x | F.field x = 0} N.frame N'.frame ∧ ∃ m f α,
            N'.IsBarrier r' δ₁ ℓ (Sum.elim F₀.lower F₀.upper) κ (k * μ) C e m f α := by
  obtain ⟨e, E, he, he1, he2, he3, he4, hE, heE⟩ := exists_bounded_square
  obtain ⟨G, hG, hG', hG0, hGB⟩ := H.exists_square hw
  have hr₀1 : r₀ ^ 2 < 1 := pow_lt_one₀ hr₀.1.le hr₀.2 two_ne_zero
  have hsrc (j) : (Sum.elim F₀.lower F₀.upper j).source = {q | ‖q.1‖ ^ 2 + q.2 ^ 2 < 1} :=
    (F₀.isFlatZero j).source_eq
  have hφ (j) := (F₀.isFlatZero j).isSmoothChart
  obtain ⟨y, hy, hyφ⟩ := exists_eq_on_flatBalls hφ hsrc hdisj
    (φ := fun j => flatArea (zeroSign j) F₀.scale w) (fun j => (contDiff_flatArea _ _ _).contDiffOn)
    hr₀1
  obtain ⟨Y, hY⟩ : ∃ Y, ∀ x, F.gradient y x ⬝ᵥ F.gradient y x ≤ Y := by
    have h1 := ExactField.continuous_gradient (N := F.toExactField) hy
    obtain ⟨Y, hY⟩ := isCompact_univ.exists_bound_of_continuousOn
      (h1.dotProduct h1).continuousOn
    exact ⟨Y, fun x => (le_abs_self _).trans (hY x (mem_univ x))⟩
  refine ⟨1 / 64, by norm_num, e, ?_⟩
  have he5 (y : ℝ) (hy : y ≠ 0) : 0 < e y := by
    obtain h1 | h1 := le_total (y ^ 2) (1 / 64)
    exacts [he2 y h1 ▸ by positivity, (by norm_num : (0 : ℝ) < 1 / 64).trans_le (he3 y h1)]
  have he6 (y : ℝ) : 0 ≤ e y := by
    obtain rfl | h1 := eq_or_ne y 0
    exacts [(he2 0 (by norm_num)).ge.trans' (sq_nonneg 0), (he5 y h1).le]
  obtain ⟨B₀, -, hB₀, hneck₀⟩ := H.exists_neckPoint_mem_ball hw.le (d + 1) 0
  filter_upwards [eventually_ge_atTop B₀] with b hb
  have hHb : H.radius 1 < b := (H.strictMono_radius.monotone (by linarith)).trans_lt
    (hB₀.trans_le hb)
  obtain ⟨B₁, hB₁, hneck, k, hk, h1⟩ := exists_hasFlatBarrier (A := A) hD hform hpage hwind hw hd hν
    hP hε.1 hδ hr₀ hr hτ hτ0 hτF he (fun y => ⟨he1 y, he5 y⟩) (fun y hy => he2 y (by
      rw [← sq_abs]
      nlinarith [abs_nonneg y])) hs₀ hAs hdisj H hG hG' hG0 (b + 1)
  obtain ⟨c₀, hc₀, hGc⟩ := hGB (b + 1)
  obtain ⟨C₀, hC₀, hGC⟩ := H.exists_gradient_le hc₀ fun p hp => (hGc p hp).2
  refine ⟨B₁, k + 9 * E * |Y|, by positivity, fun C => ?_⟩
  obtain ⟨M₀, hM₀, h1⟩ := h1 (k + 9 * E * |Y|) (le_add_of_nonneg_right (by positivity)) C
  have hev {x : ℝ → ℝ} (hx : Continuous x) (hx0 : x 0 = 0) {q : ℝ} (hq : 0 < q) :
      ∀ᶠ μ in 𝓝[>] (0 : ℝ), x μ < q :=
    ((hx.tendsto' 0 0 hx0).mono_left nhdsWithin_le_nhds).eventually_lt_const hq
  have hk' : 0 < k + 9 * E * |Y| := by positivity
  have h4pos : (0 : ℝ) < 1 / 4 := by norm_num
  filter_upwards [self_mem_nhdsWithin, h1, hev continuous_id rfl hε.1,
    hev (x := fun μ => C₀ * M₀ * μ) (by fun_prop) (by simp) hk',
    hev (x := fun μ => M₀ * μ ^ 3 * ((b + 1) ^ 2 / c₀)) (by fun_prop) (by simp) h4pos,
    hev (x := fun μ => (k + 9 * E * |Y|) * μ) (by fun_prop) (by simp) h4pos,
    H.eventually_volume_lt hδw B₁] with μ hμ h1 hμε hμC hμG hμk hvol N hN hN'
  have hμ0 : 0 < μ := hμ
  obtain ⟨m, u, h⟩ := h1 N hN hN'
  obtain ⟨f, hf, hfφ⟩ := exists_eq_on_flatBalls hφ hsrc hdisj (φ := fun j q => -zeroSign j * u j q)
    (fun j => contDiffOn_const.mul (h.isFlatBarrier.contDiffOn j)) hr₀1
  have hKpos : 0 < (k + 9 * E * |Y|) * μ := mul_pos hk' hμ0
  have hK1 : 9 * μ * E * Y < 4 * ((k + 9 * E * |Y|) * μ) := by
    have h2 : 9 * μ * E * Y ≤ 9 * μ * E * |Y| :=
      mul_le_mul_of_nonneg_left (le_abs_self Y) (by positivity)
    have h3 : 0 ≤ 9 * μ * E * |Y| := by positivity
    nlinarith [mul_pos hk hμ0]
  have hK2 : C₀ * (M₀ * μ ^ 3) ≤ 4 * ((k + 9 * E * |Y|) * μ) * μ := by
    have h2 := mul_le_mul_of_nonneg_right hμC.le (sq_nonneg μ)
    have h3 := mul_pos hKpos hμ0
    linarith
  have hGμ (p) (hp : p ∈ ball (0 : EuclideanSpace ℝ (Fin 3)) (b + 1)) :
      M₀ * μ ^ 3 * G p ≤ 1 / 4 := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ (by positivity)) hμG.le
    rw [le_div_iff₀ hc₀, mul_comm]
    refine (hGc p (ball_subset_closedBall hp)).1.trans ?_
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _)
      ((PiLp.norm_apply_le p 2).trans (mem_ball_zero_iff.1 hp).le) 2
  obtain ⟨Φ, N', hΦ, hΦ0, hΦ1, -, hN'e, hN'l, hN'd, hN'h, hN'j, hN'v, hN'p⟩ := h.exists_faster
    hD.lt hw hd.le hμ0 hδ.1 hε F₀.scale_pos hKpos hA hFA hf hfφ he hE heE hK1 hy hyφ hY
    (by positivity) hG hC₀ (fun p hp => hGC p (ball_subset_closedBall hp)) hK2 hB₁.le
    (lt_add_one b) hHb (fun t ht z hz => hneck t ht z hz.le) (fun t ht z hz =>
      ball_subset_closedBall (ball_subset_ball hb (hneck₀ t ⟨ht.1, by linarith [ht.2]⟩ z hz.le)))
    hℓ (by linarith [hδ.1]) hr'.1 hr'.2 hrt hvol
  obtain ⟨α, hα⟩ := h.exists_isBarrier hD.lt hw hd.le hμ0 ⟨hδ.1, by linarith⟩ hε F₀.scale_pos
    ⟨hKpos, hμk.le⟩ hf hfφ he he1 he2 he3 (fun y => ⟨he6 y, he4 y⟩) (by positivity) hG hG0
    (fun b => (hGB b).imp fun c hc => ⟨hc.1, fun p hp => ⟨(hc.2 p hp).1, (hc.2 p hp).2.1⟩⟩) hGμ
    hB₁.le (lt_add_one b) hHb (fun t ht z hz => ball_subset_ball hb
      (hneck₀ t ht z hz.le)) hΦ hΦ0 hΦ1 hN'e hN'l hN'd hN'h hℓ hℓδ hr'.1 hr'.2 hrt hN'p (δ₁ := δ₁)
      fun j z hz t' ht' => by
        have hσ : zeroSign j * zeroSign j = 1 := by cases j <;> simp [zeroSign]
        obtain ⟨q, hq, hqr, hqz, hqt, h2, h3, h4⟩ := hpages j z hz (ε - t')
          ⟨by linarith [ht'.2, show μ < ε from hμε], by linarith [ht'.1]⟩
        have h5 : N.edgePoint j (P j z) t' =
            (P j z, (3 - zeroSign j) / 2 + zeroSign j * (ε - t')) := by
          refine Prod.ext rfl ?_
          change 3 / 2 - zeroSign j * (1 / 2 - ε + t') = _
          ring
        refine ⟨q, hq, hqr, hqz, ?_, ?_⟩
        · rw [backTime, hqt]
          linear_combination (t' - ε) * hσ
        · rw [hpage, h5]
          exact ⟨h2, h3, h4⟩
  refine ⟨N', fun j => ?_, hN'v, hN'j.mono fun x hx => ?_, m, Φ ∘ f, α, hα⟩
  · obtain ⟨l, β, hl, h2, h3⟩ := hN j
    exact ⟨l, β, hl, h2, fun p hp => by
      rw [hN'h]
      exact h3 p (ball_subset_ball (by linarith) hp)⟩
  · obtain ⟨i, h2 | h2⟩ := F.eq_of_field_eq_zero x hx
    exacts [⟨.inl i, (N.handle_zero _).trans h2.symm⟩, ⟨.inr i, (N.handle_zero _).trans h2.symm⟩]

end SeibergWitten.HeegaardPlug
