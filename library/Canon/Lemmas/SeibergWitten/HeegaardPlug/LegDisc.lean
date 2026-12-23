/-
Discs of frames for the parts of a way in which the frames move.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FrameDisc

/-!
# Discs for the moving frames of ways through copies

The frames of a way through copies move in three parts and rest between them. So a closed way that
runs through these parts only has the same frames, and it shrinks to its beginning over a disc.

## Main result

* `SeibergWitten.HeegaardPlug.IsCopyWay.exists_dataPath_legs`: **the discs for the three parts.**
-/

open Complex Manifold Metric Set
open FurtherProofs.MonopoleKnot (DataPath)
open scoped ContDiff Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- Times of a way through copies at which the frames move, in three equal parts of `[0, 1]`. -/
private def legTime (t : ℝ) : ℝ :=
  if t ≤ 1 / 3 then Real.smoothTransition (3 * t) else
    if t ≤ 2 / 3 then 2 + Real.smoothTransition (3 * t - 1) else
      3 + Real.smoothTransition (3 * t - 2)

private theorem apply_legTime {E : Type*} [AddCommGroup E] {a : ℝ → E} (h : a 2 = a 1) (t : ℝ) :
    a (legTime t) = a (Real.smoothTransition (3 * t)) +
      (a (2 + Real.smoothTransition (3 * t - 1)) - a 2) +
        (a (3 + Real.smoothTransition (3 * t - 2)) - a 3) := by
  have h0 {x : ℝ} (hx : x ≤ 0) := Real.smoothTransition.zero_of_nonpos hx
  have h1 {x : ℝ} (hx : 1 ≤ x) := Real.smoothTransition.one_of_one_le hx
  unfold legTime
  split_ifs with h2 h3
  · rw [h0 (x := 3 * t - 1) (by linarith), h0 (x := 3 * t - 2) (by linarith)]
    simp
  · rw [h1 (x := 3 * t) (by linarith), h0 (x := 3 * t - 2) (by linarith), h]
    simp
  · rw [h1 (x := 3 * t) (by linarith), h1 (x := 3 * t - 1) (by linarith), h]
    norm_num

private theorem apply_legTime_of_mem {E : Type*} [AddCommGroup E] {a : ℝ → E} (h : a 2 = a 1)
    (j : Fin 3) {t : ℝ} (ht : 3 * t ∈ Icc (j : ℝ) (j + 1)) :
    a (legTime t) = a (![0, 2, 3] j + Real.smoothTransition (3 * t - j)) := by
  have h0 {x : ℝ} (hx : x ≤ 0) := Real.smoothTransition.zero_of_nonpos hx
  have h1 {x : ℝ} (hx : 1 ≤ x) := Real.smoothTransition.one_of_one_le hx
  rw [apply_legTime h]
  fin_cases j
  · norm_num at ht ⊢
    rw [h0 (x := 3 * t - 1) (by linarith), h0 (x := 3 * t - 2) (by linarith)]
    simp
  · norm_num at ht ⊢
    rw [h1 (x := 3 * t) (by linarith), h0 (x := 3 * t - 2) (by linarith), h]
    simp
  · norm_num at ht ⊢
    rw [h1 (x := 3 * t) (by linarith), h1 (x := 3 * t - 1) (by linarith), h]
    norm_num

/-- A way along the circle which moves through one of the three parts. -/
private theorem exists_circle_leg {j s s' : ℝ} (hs : 0 ≤ s) (hs' : s' ≤ 1) (h : s ≤ s')
    (hj : 3 * Real.smoothTransition (2 * s - 1 / 2) = j)
    (hj' : 3 * Real.smoothTransition (2 * s' - 1 / 2) = j + 1) :
    ∃ (γ : ℝ → ℂ) (ψ : ℝ → ℝ), ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ ψ ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧
      γ 0 = exp (2 * π * s * I) ∧ γ 1 = exp (2 * π * s' * I) ∧ ∀ t, ‖γ t‖ ≤ 1 ∧ ψ t ∈ Icc 0 1 ∧
        ∃ r ∈ Icc (0 : ℝ) 1, γ t = exp (2 * π * r * I) ∧
          3 * Real.smoothTransition (2 * r - 1 / 2) ∈ Icc j (j + 1) ∧
            ψ t = Real.smoothTransition (3 * Real.smoothTransition (2 * r - 1 / 2) - j) := by
  let q := Real.smoothTransition
  let r (t : ℝ) : ℝ := s + (s' - s) * q t
  have hq : ContDiff ℝ ∞ q := Real.smoothTransition.contDiff
  have hr : ContDiff ℝ ∞ r := contDiff_const.add (contDiff_const.mul hq)
  have hr0 (t : ℝ) : s ≤ r t :=
    le_add_of_nonneg_right (mul_nonneg (sub_nonneg.2 h) (Real.smoothTransition.nonneg t))
  have hr1 (t : ℝ) : r t ≤ s' := by
    have := mul_le_mul_of_nonneg_left (Real.smoothTransition.le_one t) (sub_nonneg.2 h)
    simp only [r]
    linarith
  have h0 : r 0 = s := by simp [r, q]
  have h1 : r 1 = s' := by simp [r, q]
  refine ⟨fun t => exp (2 * π * r t * I), fun t => q (3 * q (2 * r t - 1 / 2) - j), ?_, ?_, ?_, ?_,
    by simp only [h0], by simp only [h1], fun t => ⟨?_, ⟨Real.smoothTransition.nonneg _,
      Real.smoothTransition.le_one _⟩, r t, ⟨hs.trans (hr0 t), (hr1 t).trans hs'⟩, rfl,
        ⟨?_, ?_⟩, rfl⟩⟩
  · exact ((contDiff_const.mul (ofRealCLM.contDiff.comp hr)).mul contDiff_const).cexp
  · exact hq.comp ((contDiff_const.mul (hq.comp ((contDiff_const.mul hr).sub contDiff_const))).sub
      contDiff_const)
  · simp only [h0, q, hj, sub_self, Real.smoothTransition.zero]
  · simp only [h1, q, hj', add_sub_cancel_left, Real.smoothTransition.one]
  · have h2 := norm_exp_ofReal_mul_I (2 * π * r t)
    push_cast at h2
    exact h2.le
  · rw [← hj]
    gcongr
    exact Real.smoothTransition.monotone (by linarith [hr0 t])
  · rw [← hj']
    gcongr
    exact Real.smoothTransition.monotone (by linarith [hr1 t])

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]
  {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {o : Manifold.Orientation (𝓡 3) M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **Discs for the parts of two ways through copies in which the frames move.**
The ways run along `[0, 1]`, `[2, 3]` and `[3, 4]`; between them the frames rest, so there are only
three stops `w`. -/
theorem IsCopyWay.exists_dataPath_legs (N : AlignedField F A H P ν ε δ μ B) (hμ : μ ≠ 0)
    (hB : H.radius 0 ≤ B) {G G' : ExactField o} {L' L'' : Set M}
    {Φ Θ Θ₁ Φ' Θ' Θ₁' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
    (hK : IsCopyWay G L' Φ Θ Θ₁ K) (hK' : IsCopyWay G' L'' Φ' Θ' Θ₁' K') {E μ' : ℝ}
    (hF : F.IsVariantFamily A E μ' K) (hF' : F.IsVariantFamily A E μ' K') (hG : G.frame = N.frame)
    (hG' : G'.frame = N.frame) (hL : ∀ k, N.handle k '' ball 0 (H.radius 0) ⊆ L' ∩ L'')
    {i h : Fin g ⊕ Fin g} (hT : N.IsFullTurn i Φ Θ) (hT' : N.IsFullTurn h Φ' Θ')
    {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm0 : ∀ y, m y ≠ 0) :
    ∃ (Q Q' : DataPath M ℂ) (w : Fin 3 → ℂ), Q.direction = m ∧ Q'.direction = m ∧
      (∀ z, Q.form z = 0 ∧ Q'.form z = 0) ∧
      (∀ k x, Q.frame (w 0) k x = -N.frame k x ∧ Q'.frame (w 0) k x = -N.frame k x) ∧
      (∀ z k, IsFrameIdentification (Q.frame z) (Q'.frame z)
        (N.exchange k (Equiv.swap i h k) (H.radius 0))) ∧
      ∀ j : Fin 3, ∃ (γ : ℝ → ℂ) (ψ : ℝ → ℝ), ContDiff ℝ ∞ γ ∧ ContDiff ℝ ∞ ψ ∧
        (∀ t, ‖γ t‖ ≤ 1 ∧ ψ t ∈ Icc 0 1) ∧ ψ 0 = 0 ∧ ψ 1 = 1 ∧ γ 0 = w j ∧ γ 1 = w (j + 1) ∧
        ∀ t k x, let u : ℝ := ![0, 2, 3] j + ψ t
          Q.frame (γ t) k x = -(K (u, 0)).frame k x ∧
            Q'.frame (γ t) k x = -(K' (u, 0)).frame k x := by
  obtain ⟨τ, ρ, hd⟩ := exists_forall_exists_dataPath (M := M)
  have h1 {G₁ : ExactField o} {L₁ : Set M} {Φ₁ Ψ Ψ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
      {K₁ : ℝ × ℝ → ExactField o} (hK₁ : IsCopyWay G₁ L₁ Φ₁ Ψ Ψ' K₁)
      (hF₁ : F.IsVariantFamily A E μ' K₁) (hG₁ : G₁.frame = N.frame) :=
    hd N.isFrame (f := fun t => (K₁ (legTime t, 0)).frame) (fun i j => by
      have h2 {v : ℝ → ℝ} (hv : ContDiff ℝ ∞ v) : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
          fun p : ℝ × M => frameMatrix N.isFrame (K₁ (v p.1, 0)).frame p.2 i j := by
        refine ContMDiff.congr (f := fun p : ℝ × M => ∑ k, frameMatrix F.isFrame
          (K₁ (v p.1, 0)).frame p.2 i k * frameMatrix N.isFrame F.frame p.2 k j) ?_ fun p => ?_
        · exact contMDiff_finsetSum fun k _ => ((hF₁.contMDiff_frame i k).comp
            (f := fun p : ℝ × M => ((v p.1, (0 : ℝ)), p.2))
            (((hv.prodMk contDiff_const).contMDiff.comp contMDiff_fst).prodMk
              contMDiff_snd)).mul
            ((contMDiff_frameMatrix N.isFrame F.isFrame k j).comp contMDiff_snd)
        · rw [← frameMatrix_mul N.isFrame F.isFrame]
          rfl
      have hq {n : ℝ} : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (3 * t - n) :=
        Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)
      refine (((h2 (v := fun t => Real.smoothTransition (3 * t)) (by simpa using hq (n := 0))).add
        ((h2 (contDiff_const (c := 2).add (hq (n := 1)))).sub (h2 (contDiff_const (c := 2))))).add
          ((h2 (contDiff_const (c := 3).add (hq (n := 2)))).sub
            (h2 (contDiff_const (c := 3))))).congr fun p => ?_
      exact apply_legTime (a := fun u => frameMatrix N.isFrame (K₁ (u, 0)).frame p.2 i j)
        (by simp only [hK₁.frame_slide 2 (by norm_num)]) p.1) (fun t x => by
      have h4 {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : G₁.frame = e)
          (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
          frameMatrix G₁.isFrame (K₁ (legTime t, 0)).frame x =
            frameMatrix he' (K₁ (legTime t, 0)).frame x := by
        subst he
        rfl
      exact h4 hG₁ N.isFrame ▸ hK₁.posDef (legTime t, 0) x)
      (by
        have h5 : legTime 0 = 0 := by norm_num [legTime]
        simp only [h5]
        exact (hK₁.start 0).1.trans hG₁)
      (by
        have h5 : legTime 1 = 4 := by norm_num [legTime]
        simp only [h5]
        exact (hK₁.frame_slide' 4 le_rfl).trans hG₁) hm hm0
  obtain ⟨Q, hQm, hQf, hQ, hQs⟩ := h1 hK hF hG
  obtain ⟨Q', hQm', hQf', hQ', hQs'⟩ := h1 hK' hF' hG'
  have hq (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) :
      ∃ s ∈ Icc (0 : ℝ) 1, Real.smoothTransition (2 * s - 1 / 2) = y := by
    refine intermediate_value_Icc zero_le_one (f := fun s =>
      Real.smoothTransition (2 * s - 1 / 2)) (Real.smoothTransition.continuous.comp
        ((continuous_const.mul continuous_id).sub continuous_const)).continuousOn ?_
    rwa [Real.smoothTransition.zero_of_nonpos (by norm_num),
      Real.smoothTransition.one_of_one_le (by norm_num)]
  obtain ⟨s₁, hs₁, hs₁'⟩ := hq (1 / 3) (by norm_num)
  obtain ⟨s₂, hs₂, hs₂'⟩ := hq (2 / 3) (by norm_num)
  have hs : s₁ ≤ s₂ := by
    by_contra! h2
    have h3 := Real.smoothTransition.monotone (show 2 * s₂ - 1 / 2 ≤ 2 * s₁ - 1 / 2 by linarith)
    rw [hs₁', hs₂'] at h3
    norm_num at h3
  have hs1 : 3 * Real.smoothTransition (2 * 1 - 1 / 2) = 3 := by
    rw [Real.smoothTransition.one_of_one_le (by norm_num), mul_one]
  have hw (j : Fin 3) : ∃ s s' : ℝ, 0 ≤ s ∧ s' ≤ 1 ∧ s ≤ s' ∧
      3 * Real.smoothTransition (2 * s - 1 / 2) = j ∧
      3 * Real.smoothTransition (2 * s' - 1 / 2) = j + 1 ∧
      exp (2 * π * s * I) = exp (2 * π * (![0, s₁, s₂] j : ℝ) * I) ∧
      exp (2 * π * s' * I) = exp (2 * π * (![0, s₁, s₂] (j + 1) : ℝ) * I) := by
    fin_cases j
    · exact ⟨0, s₁, le_rfl, hs₁.2, hs₁.1, by simp, by norm_num [hs₁'], rfl, rfl⟩
    · exact ⟨s₁, s₂, hs₁.1, hs₂.2, hs, by norm_num [hs₁'], by norm_num [hs₂'], rfl, rfl⟩
    · refine ⟨s₂, 1, hs₂.1, le_rfl, hs₂.2, by norm_num [hs₂'], hs1.trans (by norm_num), rfl, ?_⟩
      change exp (2 * π * (1 : ℝ) * I) = exp (2 * π * (0 : ℝ) * I)
      simp
  refine ⟨Q, Q', fun j => exp (2 * π * (![0, s₁, s₂] j : ℝ) * I), hQm, hQm',
    fun z => ⟨hQf z, hQf' z⟩, fun k x => ?_, fun z k => N.isFrameIdentification_exchange hμ
      fun p hp => ?_, fun j => ?_⟩
  · have h2 : legTime (Real.smoothTransition (2 * 0 - 1 / 2)) = 0 := by
      rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
      norm_num [legTime]
    have h3 := hQs 0 (by simp) k x
    have h4 := hQs' 0 (by simp) k x
    rw [h2, (hK.start 0).1, hG] at h3
    rw [h2, (hK'.start 0).1, hG'] at h4
    exact ⟨h3, h4⟩
  · have h2 {f e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
        (h : ∀ k x, e' k x = -(ρ z • f k x + (1 - ρ z) • N.frame k x)) (x : M) :
        frameMatrix N.isFrame e' x = -(ρ z • frameMatrix N.isFrame f x + (1 - ρ z) • 1) :=
      frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun k => by
        rw [h, ← sum_frameMatrix_smul N.isFrame f k x, Finset.smul_sum]
        simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_smul,
          add_smul, mul_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Matrix.one_apply,
          ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
          if_true]
    rw [h2 (hQ z), h2 (hQ' z), hK.frameMatrix_swap N hμ hB hK' hG hG' hL hT hT' _ k hp]
  · obtain ⟨s, s', h2, h3, h4, h5, h6, h7, h8⟩ := hw j
    obtain ⟨γ, ψ, hγ, hψ, hψ0, hψ1, hγ0, hγ1, h9⟩ := exists_circle_leg h2 h3 h4 h5 h6
    refine ⟨γ, ψ, hγ, hψ, fun t => ⟨(h9 t).1, (h9 t).2.1⟩, hψ0, hψ1, hγ0.trans h7, hγ1.trans h8,
      fun t k x => ?_⟩
    obtain ⟨-, -, r, hr, hr1, hr2, hr3⟩ := h9 t
    have h10 {G₁ : ExactField o} {L₁ : Set M} {Φ₁ Ψ Ψ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
        {K₁ : ℝ × ℝ → ExactField o} (hK₁ : IsCopyWay G₁ L₁ Φ₁ Ψ Ψ' K₁) :=
      apply_legTime_of_mem (a := fun u => (K₁ (u, 0)).frame k x)
        (by simp only [hK₁.frame_slide 2 (by norm_num)]) j hr2
    simp only [hr1, hr3]
    exact ⟨(hQs r hr k x).trans (congrArg _ (h10 hK)), (hQs' r hr k x).trans (congrArg _ (h10 hK'))⟩

end SeibergWitten.HeegaardPlug
