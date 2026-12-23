/-
The metric of the first slide of the closed way.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedSlides
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NeckFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PolarFrame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SlideMetric
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedNecks

/-!
# The metric of the first slide

The first slide of the closed way runs in a metric between that of an aligned field and the one that
a full turn of a handle carries to it. In the neck of the handle it is the metric of the slide, and
elsewhere it is that of the aligned field.

## Main result

* `SeibergWitten.HeegaardPlug.AlignedField.hasNeckMetric_outSlide`
-/

open Complex Filter HeegaardFloer Manifold Matrix Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L w d : ℝ}
  {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d} {P : Fin g ⊕ Fin g → ℂ → S}
  {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The metric of the first slide**, between that of the aligned field and the one that the full
turn `W` of a handle carries to it. -/
theorem AlignedField.hasNeckMetric_outSlide [T2Space M] (N : AlignedField F A H P ν ε δ μ B)
    {j : Fin g ⊕ Fin g} {κ l x C₀ : ℝ} (hμ : 0 < μ) (hw : 0 < w) (hd : 0 < d) (hl : 1 ≤ l)
    (hl' : w / (π * H.core ^ 2) < l) (hκ : κ ∈ Ioc 0 1)
    (hB : ∀ p : ℂ × ℝ, |p.1.im| ≤ 1 → p.2 ∈ Icc 0 d → ‖neckPoint w H.radius p‖ < B)
    (hC₀ : C₀ < B) {φ : EuclideanSpace ℝ (Fin 3) ≃ₘ⟮𝓡 3, 𝓡 3⟯ EuclideanSpace ℝ (Fin 3)}
    (hφ : ∀ p, √(p 0 ^ 2 + p 1 ^ 2) ≤ H.radius (2 * d / 5) → |p 2| ≤ 2 * l → φ p = p)
    (hφ' : ∀ p, H.radius (3 * d / 5) ≤ √(p 0 ^ 2 + p 1 ^ 2) ∨ C₀ ≤ ‖p‖ → φ p = p)
    (hφκ : ∀ (z : ℂ) (t : ℝ), 0 ≤ t → |z.im| ≤ κ → φ (neckPoint w H.radius (z, t)) =
      neckPoint w H.radius (z + (w * (1 - neckStep d t) : ℝ), t)) {W : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
    (hW : ∀ p ∈ ball 0 B, W (N.handle j p) = N.handle j (φ p))
    (hW' : ∀ y ∉ (N.handle j).target, W y = y) {f : Fin 3 → (y : M) → TangentSpace (𝓡 3) y}
    (hf : ∀ y k, mfderiv (𝓡 3) (𝓡 3) W y (f k y) = N.frame k (W y)) {θ : M → ℝ}
    (hθ0 : ∀ y ∉ N.handle j '' {p ∈ ball 0 B | |p 2| ≤ 1}, θ y = 0)
    (hθ : ∀ (z : ℂ) (t : ℝ), t ∈ Icc (2 * d / 5) (3 * d / 5) → |z.im| ≤ κ →
      θ (N.neck j (z, t)) = sideFactor w d x (z.re, t)) {Q : M → Matrix (Fin 3) (Fin 3) ℝ}
    {K : ExactField o} (hKQ : ∀ y, (∀ i, K.frame i y = ∑ k, Q y i k • N.frame k y) ∧ (Q y).PosDef ∧
      Q y * Q y = 1 + θ y • ((frameMatrix N.isFrame f y)ᵀ * frameMatrix N.isFrame f y - 1)) :
    N.HasNeckMetric j (outSlide w d x) κ K ∧
      ∀ y ∉ N.handle j '' (outSlide w d x).part H, ∀ k, K.frame k y = N.frame k y := by
  have hs (j) : ball 0 B ⊆ (N.handle j).source := (N.isScaled j).source_eq.ge
  -- the metrics agree where the diffeomorphism rests
  have h1 {y : M} (h : ∀ᶠ z in 𝓝 y, W z = z) : frameMatrix N.isFrame f y = 1 := by
    have h2 (k) : f k y = N.frame k y := by
      have h3 : mfderiv (𝓡 3) (𝓡 3) W y = .id ℝ _ := (EventuallyEq.mfderiv_eq h).trans mfderiv_id
      have h4 := hf y k
      rw [h3] at h4
      exact h4.trans (congrArg (fun z => (N.frame k z : EuclideanSpace ℝ (Fin 3))) h.self_of_nhds)
    exact frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun i => by simp [h2, one_apply]
  have hQ1 {y : M} (h : θ y = 0 ∨ ∀ᶠ z in 𝓝 y, W z = z) (k) : K.frame k y = N.frame k y := by
    have h2 : Q y = 1 := by
      refine eq_of_mul_self_eq (hKQ y).2.1 PosDef.one ?_
      rw [(hKQ y).2.2]
      rcases h with h | h
      · simp [h]
      · simp [h1 h]
    simp [(hKQ y).1, h2, one_apply]
  have hrest {p} (hp : p ∈ ball 0 B) (h : ∀ᶠ q in 𝓝 p, φ q = q) :
      ∀ᶠ z in 𝓝 (N.handle j p), W z = z := by
    rw [← (N.handle j).map_nhds_eq (hs j hp), eventually_map]
    filter_upwards [isOpen_ball.mem_nhds hp, h] with q hq hq'
    rw [hW q hq, hq']
  have hr : Continuous fun p : EuclideanSpace ℝ (Fin 3) => √(p 0 ^ 2 + p 1 ^ 2) := by fun_prop
  have hr' : Continuous fun p : EuclideanSpace ℝ (Fin 3) => |p 2| := by fun_prop
  have hin {p : EuclideanSpace ℝ (Fin 3)} (h : √(p 0 ^ 2 + p 1 ^ 2) < H.radius (2 * d / 5))
      (h' : |p 2| < 2 * l) : ∀ᶠ q in 𝓝 p, φ q = q := by
    filter_upwards [(hr.tendsto p).eventually_lt_const h, (hr'.tendsto p).eventually_lt_const h']
      with q hq hq' using hφ q hq.le hq'.le
  have hout {p : EuclideanSpace ℝ (Fin 3)} (h : H.radius (3 * d / 5) < √(p 0 ^ 2 + p 1 ^ 2)) :
      ∀ᶠ q in 𝓝 p, φ q = q := by
    filter_upwards [(hr.tendsto p).eventually_const_lt h] with q hq using hφ' q (.inl hq.le)
  have hm := H.strictMono_radius
  refine ⟨N.hasNeckMetric_of_mul_self_eq hμ hB hκ (χ := neckStep d)
    (Real.smoothTransition.contDiff.comp (by fun_prop)) (fun z t ht hz => ?_) hf
    (θ := sideFactor w d x) (fun i y => (hKQ y).1 i)
    (fun z t ht hz => ⟨(hKQ _).2.1, (hKQ _).2.2.trans ?_⟩) fun _ _ => ⟨rfl, rfl⟩,
    fun y hy => hQ1 ?_⟩
  · exact (hW _ (mem_ball_zero_iff.2 (hB (z, t) (hz.trans hκ.2) ⟨ht.1.le, ht.2.le⟩))).trans
      (congrArg (N.handle j) (hφκ z t ht.1.le hz))
  · by_cases ht' : t ∈ Icc (2 * d / 5) (3 * d / 5)
    · rw [hθ z t ht' hz]
    have h2 : √(neckPoint w H.radius (z, t) 0 ^ 2 + neckPoint w H.radius (z, t) 1 ^ 2) =
        H.radius t := by
      rw [neckPoint_sq_add_sq, Real.sqrt_sq (H.radius_pos ht.1.le).le]
    have h3 : frameMatrix N.isFrame f (N.neck j (z, t)) = 1 := by
      refine h1 (hrest (mem_ball_zero_iff.2 (hB (z, t) (hz.trans hκ.2) ⟨ht.1.le, ht.2.le⟩)) ?_)
      rcases lt_or_ge t (2 * d / 5) with h | h
      · refine hin (h2 ▸ hm h) (lt_of_le_of_lt ?_ (hl'.trans (by linarith)))
        have h3 := H.core_pos
        have h4 := pow_le_pow_left₀ h3.le (H.le_radius t ht.1.le) 2
        change |w * z.im / (π * H.radius t ^ 2)| ≤ _
        rw [abs_div, abs_mul, abs_of_pos hw, abs_of_nonneg (by positivity : 0 ≤ π * H.radius t ^ 2)]
        exact div_le_div₀ hw.le (mul_le_of_le_one_right hw.le (hz.trans hκ.2)) (by positivity)
          (mul_le_mul_of_nonneg_left h4 Real.pi_pos.le)
      · exact hout (h2 ▸ hm (not_le.1 fun h' => ht' ⟨h, h'⟩))
    simp [h3]
  · by_cases h2 : y ∈ N.handle j '' closedBall 0 C₀
    · obtain ⟨p, hp, rfl⟩ := h2
      have hpB := closedBall_subset_ball hC₀ hp
      by_cases hp2 : |p 2| ≤ 1
      · refine .inr (hrest hpB ?_)
        rcases lt_or_ge √(p 0 ^ 2 + p 1 ^ 2) (H.radius (d / 5)) with h | h
        · exact hin (h.trans (hm (by linarith))) (by linarith)
        · exact hout ((hm (show 3 * d / 5 < 4 * d / 5 by linarith)).trans
            (not_le.1 fun h' => hy ⟨p, ⟨⟨h, h'⟩, hp2⟩, rfl⟩))
      · refine .inl (hθ0 _ ?_)
        rintro ⟨q, hq, h⟩
        exact hp2 ((N.eq_of_handle_eq_handle hq.1 hpB h).2 ▸ hq.2)
    · refine .inr ?_
      filter_upwards [(N.isClosed_handle_image (isCompact_closedBall 0 C₀)
        (closedBall_subset_ball hC₀) j).isOpen_compl.mem_nhds h2] with z hz
      by_cases hz' : z ∈ (N.handle j).target
      · have h3 := (N.handle j).map_target hz'
        have h4 := (N.handle j).right_inv hz'
        rw [(N.isScaled j).source_eq] at h3
        rw [← h4, hW _ h3, hφ' _ (.inr (not_lt.1 fun h =>
          hz ⟨_, mem_closedBall_zero_iff.2 h.le, h4⟩))]
      · exact hW' z hz'

end SeibergWitten.HeegaardPlug
