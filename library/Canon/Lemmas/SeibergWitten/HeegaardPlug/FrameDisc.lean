/-
Closed ways of frames over the boundary of a disc.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DataPath
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Tame.ZeroTame
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandleExchange

/-!
# Discs of frames

Positive matrices are convex, so a closed way of positive frames shrinks to its beginning. The
frames over a disc give data of monopole Floer theory. If two handles are turned in two ways, then
their discs agree in all handles, as soon as we exchange these two.

## Main results

* `SeibergWitten.HeegaardPlug.exists_forall_exists_dataPath`: closed ways of frames.
* `SeibergWitten.HeegaardPlug.IsCopyWay.exists_dataPath`: **the discs of two ways through copies.**
-/

open Complex Filter Manifold Matrix Metric Set Topology
open FurtherProofs.MonopoleKnot (DataPath isTame_zero_of_frame)
open scoped ContDiff Manifold Matrix Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

/-- The angle as a time in `[0, 1]`, which rests on the right side of the disc. -/
private def discTime (z : ℂ) : ℝ := Real.smoothTransition ((log (-z)).im / π + 1 / 2)

/-- The distance from the centre: zero near the centre and one on the circle. -/
private def discScale (z : ℂ) : ℝ := Real.smoothTransition (2 * normSq z - 1)

private theorem contDiff_discScale : ContDiff ℝ ∞ discScale := by
  have h : ContDiff ℝ ∞ fun z : ℂ => 2 * normSq z - 1 := by
    simp only [normSq_apply]
    exact (contDiff_const.mul ((reCLM.contDiff.mul reCLM.contDiff).add
      (imCLM.contDiff.mul imCLM.contDiff))).sub contDiff_const
  exact Real.smoothTransition.contDiff.comp h

private theorem eventually_discTime_of_pos {z : ℂ} (hz : 0 < z.re) :
    ∀ᶠ w in 𝓝 z, discTime w = 0 ∨ discTime w = 1 := by
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds hz] with w hw
  have h1 : π / 2 < |arg (-w)| := by
    by_contra! h
    have h2 := abs_arg_le_pi_div_two_iff.1 h
    rw [neg_re, neg_nonneg] at h2
    exact absurd h2 (not_le.2 hw)
  rw [lt_abs] at h1
  simp only [discTime, log_im]
  rcases h1 with h1 | h1
  · refine .inr (Real.smoothTransition.one_of_one_le ?_)
    have h2 : 1 / 2 < arg (-w) / π := by rw [lt_div_iff₀ Real.pi_pos]; linarith
    linarith
  · refine .inl (Real.smoothTransition.zero_of_nonpos ?_)
    have h2 : arg (-w) / π < -(1 / 2) := by rw [div_lt_iff₀ Real.pi_pos]; linarith
    linarith

private theorem contDiffAt_discTime {z : ℂ} (hz : z.re ≤ 0) (h0 : z ≠ 0) :
    ContDiffAt ℝ ∞ discTime z := by
  have h1 : -z ∈ slitPlane := by
    refine mem_slitPlane_iff.2 ?_
    by_contra! h
    refine h0 (Complex.ext ?_ ?_)
    · simpa using le_antisymm hz (by simpa using h.1)
    · simpa using h.2
  have h2 : ContDiffAt ℝ ∞ (fun w : ℂ => log (-w)) z :=
    ((contDiffAt_log h1).restrict_scalars ℝ).comp z contDiff_neg.contDiffAt
  exact Real.smoothTransition.contDiff.contDiffAt.comp z
    (((imCLM.contDiff.contDiffAt.comp z h2).div_const π).add contDiffAt_const)

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

private theorem contMDiff_disc {a : ℝ → M → ℝ}
    (ha : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞ fun p : ℝ × M => a p.1 p.2)
    (h0 : ∀ x, a 0 x = 0) (h1 : ∀ x, a 1 x = 0) : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℂ × M => discScale p.1 * a (discTime p.1) p.2 := by
  intro p
  by_cases hp : 0 < p.1.re ∨ p.1 = 0
  · have h2 : ∀ᶠ z in 𝓝 p.1, discScale z = 0 ∨ discTime z = 0 ∨ discTime z = 1 := by
      rcases hp with hp | hp
      · exact (eventually_discTime_of_pos hp).mono fun z hz => .inr hz
      · rw [hp]
        have h3 : ∀ᶠ z : ℂ in 𝓝 0, 2 * normSq z - 1 < 0 :=
          (((continuous_const.mul continuous_normSq).sub continuous_const).tendsto' 0 (-1)
            (by simp)).eventually_lt_const (by norm_num)
        exact h3.mono fun z hz => .inl (Real.smoothTransition.zero_of_nonpos hz.le)
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [continuousAt_fst.eventually h2] with z hz
    rcases hz with hz | hz | hz <;> simp [hz, h0, h1]
  · push Not at hp
    exact ((contDiff_discScale.contMDiff.comp contMDiff_fst) p).mul <|
      (ha _).comp p (f := fun p : ℂ × M => (discTime p.1, p.2)) <|
        ((contDiffAt_discTime hp.1 hp.2).contMDiffAt.comp p contMDiffAt_fst).prodMk contMDiffAt_snd

private theorem discTime_exp {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    discScale (exp (2 * π * s * I)) = 1 ∧ (discTime (exp (2 * π * s * I)) =
      Real.smoothTransition (2 * s - 1 / 2) ∨ discTime (exp (2 * π * s * I)) = 1 ∧ s = 0) := by
  refine ⟨?_, ?_⟩
  · have h1 : normSq (exp (2 * π * s * I)) = 1 := by
      rw [show (2 * π * s * I : ℂ) = ((2 * π * s : ℝ) : ℂ) * I by push_cast; ring,
        normSq_eq_norm_sq, norm_exp_ofReal_mul_I, one_pow]
    rw [discScale, h1]
    exact Real.smoothTransition.one_of_one_le (by norm_num)
  · obtain h | h := hs.1.eq_or_lt
    · refine .inr ⟨?_, h.symm⟩
      simp only [← h, discTime, log_im]
      simp [arg_neg_one, Real.smoothTransition.one_of_one_le]
    · refine .inl (congrArg Real.smoothTransition ?_)
      have h1 : -exp (2 * π * s * I) = exp (((2 * π * s - π : ℝ) : ℂ) * I) := by
        rw [show ((2 * π * s - π : ℝ) : ℂ) * I = 2 * π * s * I - π * I by push_cast; ring, exp_sub,
          exp_pi_mul_I, div_neg, div_one]
      rw [log_im, h1, arg_exp_mul_I, (toIocMod_eq_self _).2]
      · field_simp
        ring
      · constructor
        · have := mul_pos Real.pi_pos h
          linarith
        · have := mul_le_mul_of_nonneg_left hs.2 Real.pi_pos.le
          linarith

variable [IsManifold (𝓡 3) ∞ M] [CompactSpace M] [T2Space M] [ConnectedSpace M]

/-- **Closed ways of frames shrink.** Data over a disc lead the closed way `f`, which begins and
ends with the frame `e`, to a point. The functions `τ` and `ρ` are the same for all ways. -/
theorem exists_forall_exists_dataPath : ∃ τ ρ : ℂ → ℝ,
    ∀ {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
      (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
      {f : ℝ → Fin 3 → (x : M) → TangentSpace (𝓡 3) x}, (∀ i j, ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ) ∞
        fun p : ℝ × M => frameMatrix he (f p.1) p.2 i j) →
      (∀ t x, (frameMatrix he (f t) x).PosDef) → f 0 = e → f 1 = e → ∀ {m : M → Fin 3 → ℝ},
        ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m → (∀ y, m y ≠ 0) → ∃ P : DataPath M ℂ,
          P.direction = m ∧ (∀ z, P.form z = 0) ∧
            (∀ z k x, P.frame z k x = -(ρ z • f (τ z) k x + (1 - ρ z) • e k x)) ∧
              ∀ s ∈ Icc (0 : ℝ) 1, ∀ k x, P.frame (exp (2 * π * s * I)) k x =
                -f (Real.smoothTransition (2 * s - 1 / 2)) k x := by
  refine ⟨discTime, discScale, fun {e} he {f} hf hP h0 h1 {m} hm hm0 => ?_⟩
  suffices h : ∃ P : DataPath M ℂ, P.direction = m ∧ (∀ z, P.form z = 0) ∧ ∀ z k x,
      P.frame z k x = -(discScale z • f (discTime z) k x + (1 - discScale z) • e k x) by
    obtain ⟨P, hPm, hPf, hPe⟩ := h
    refine ⟨P, hPm, hPf, hPe, fun s hs k x => ?_⟩
    obtain ⟨h2, h3⟩ := discTime_exp hs
    rw [hPe, h2, one_smul, sub_self, zero_smul, add_zero]
    rcases h3 with h3 | ⟨h3, rfl⟩
    · rw [h3]
    · rw [h3, h1, Real.smoothTransition.zero_of_nonpos (by norm_num), h0]
  have hρ (z : ℂ) : discScale z ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
  let A (z : ℂ) (x : M) : Matrix (Fin 3) (Fin 3) ℝ :=
    discScale z • frameMatrix he (f (discTime z)) x + (1 - discScale z) • 1
  have he1 (x : M) : frameMatrix he e x = 1 :=
    frameMatrix_eq_of_forall_eq_sum_smul he fun i => by simp [Matrix.one_apply]
  have hA0 (z : ℂ) (x : M) : (A z x).PosDef := by
    rcases (hρ z).1.eq_or_lt with h | h
    · simp only [A, ← h, sub_zero, one_smul, zero_smul, zero_add]
      exact PosDef.one
    · exact PosDef.add_posSemidef ((hP _ x).smul h) (PosDef.one.posSemidef.smul
        (sub_nonneg.2 (hρ z).2))
  have hA1 (i j : Fin 3) : ContMDiff (𝓘(ℝ, ℂ).prod (𝓡 3)) 𝓘(ℝ) ∞
      fun p : ℂ × M => A p.1 p.2 i j := by
    let δ := (1 : Matrix (Fin 3) (Fin 3) ℝ) i j
    refine ((contMDiff_disc (a := fun t x => frameMatrix he (f t) x i j - δ)
      ((hf i j).sub contMDiff_const) (fun x => ?_) fun x => ?_).add
        (contMDiff_const (c := δ))).congr fun p => ?_
    · rw [h0, he1, sub_self]
    · rw [h1, he1, sub_self]
    · simp only [A, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Pi.add_apply]
      ring
  have hA2 (z : ℂ) (i j : Fin 3) : ContMDiff (𝓡 3) 𝓘(ℝ) ∞ fun x => (-A z x) i j :=
    ((hA1 i j).comp ((contMDiff_const (c := z)).prodMk (contMDiff_id (I := 𝓡 3)))).neg
  have hB (z : ℂ) : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞
      (fun k x => ∑ j, (-A z x) k j • e j x) univ :=
    isLocalFrameOn_sum_smul he (hA2 z) fun x => by
      rw [det_neg]
      exact ((isUnit_one.neg).pow _).mul (hA0 z x).det_pos.ne'.isUnit
  have hm' (z : ℂ) := ContMDiff.sum_section (I := 𝓡 3) (s := Finset.univ) fun k _ =>
    (contMDiff_pi_space.1 hm k).smul_section (contMDiffOn_univ.1 ((hB z).contMDiffOn k))
  refine ⟨{
    frame := fun z k x => ∑ j, (-A z x) k j • e j x
    isLocalFrameOn := hB
    contMDiff_frame := fun i j => ?_
    direction := m
    contMDiff_direction := hm
    direction_ne_zero := hm0
    form := fun _ => 0
    contMDiff_form := contMDiff_const
    isTame := fun z => ?_ }, rfl, fun _ => rfl, fun z k x => ?_⟩
  · refine ContMDiff.congr (f := fun p : ℂ × M =>
      ∑ k, -A p.1 p.2 i k * frameMatrix (hB 0) e p.2 k j) ?_ fun p => ?_
    · exact contMDiff_finsetSum fun k _ => (hA1 i k).neg.mul
        ((contMDiff_frameMatrix (hB 0) he k j).comp contMDiff_snd)
    · rw [← frameMatrix_mul (hB 0) he, frameMatrix_eq_of_forall_eq_sum_smul he fun i => rfl]
      rfl
  · borelize M
    exact isTame_zero_of_frame (hm' z) fun x h => hm0 x <| funext <|
      Fintype.linearIndependent_iff.1 ((hB z).linearIndependent (mem_univ x)) _ h
  · rw [← sum_frameMatrix_smul he (f (discTime z)) k x, Finset.smul_sum]
    simp only [A, Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_smul,
      add_smul, mul_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Matrix.one_apply,
      ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      if_true]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {ι : S → M}
  {o : Manifold.Orientation (𝓡 3) M} {a b : Fin g → Circle → S} {c : OpenPartialHomeomorph S ℂ}
  {thin : Set (S × ℝ)} {T L w d : ℝ} {F : PlugField o ι a b c thin T L} {A : Set M} {H : Handle w d}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ μ B : ℝ}

/-- **The discs of two ways through copies**, in which the handles `i` and `h` are turned. The
exchange of these two handles carries the frames of one disc to those of the other, in all
handles. -/
theorem IsCopyWay.exists_dataPath (N : AlignedField F A H P ν ε δ μ B) (hμ : μ ≠ 0)
    (hB : H.radius 0 ≤ B) {G G' : ExactField o} {L' L'' : Set M}
    {Φ Θ Θ₁ Φ' Θ' Θ₁' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M} {K K' : ℝ × ℝ → ExactField o}
    (hK : IsCopyWay G L' Φ Θ Θ₁ K) (hK' : IsCopyWay G' L'' Φ' Θ' Θ₁' K') {E μ' : ℝ}
    (hF : F.IsVariantFamily A E μ' K) (hF' : F.IsVariantFamily A E μ' K') (hG : G.frame = N.frame)
    (hG' : G'.frame = N.frame) (hL : ∀ k, N.handle k '' ball 0 (H.radius 0) ⊆ L' ∩ L'')
    {i h : Fin g ⊕ Fin g} (hT : N.IsFullTurn i Φ Θ) (hT' : N.IsFullTurn h Φ' Θ')
    {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) (hm0 : ∀ y, m y ≠ 0) :
    ∃ Q Q' : DataPath M ℂ, Q.direction = m ∧ Q'.direction = m ∧
      (∀ z, Q.form z = 0 ∧ Q'.form z = 0) ∧
      (∀ s ∈ Icc (0 : ℝ) 1, let u := 6 * Real.smoothTransition (2 * s - 1 / 2)
        ∀ k x, Q.frame (exp (2 * π * s * I)) k x = -(K (u, 0)).frame k x ∧
          Q'.frame (exp (2 * π * s * I)) k x = -(K' (u, 0)).frame k x) ∧
      ∀ z k, IsFrameIdentification (Q.frame z) (Q'.frame z)
        (N.exchange k (Equiv.swap i h k) (H.radius 0)) := by
  obtain ⟨τ, ρ, hd⟩ := exists_forall_exists_dataPath (M := M)
  have h1 {G₁ : ExactField o} {L₁ : Set M} {Φ₁ Ψ Ψ' : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
      {K₁ : ℝ × ℝ → ExactField o} (hK₁ : IsCopyWay G₁ L₁ Φ₁ Ψ Ψ' K₁)
      (hF₁ : F.IsVariantFamily A E μ' K₁) (hG₁ : G₁.frame = N.frame) :=
    hd N.isFrame (f := fun t => (K₁ (6 * t, 0)).frame) (fun i j => by
      refine ContMDiff.congr (f := fun p : ℝ × M => ∑ k, frameMatrix F.isFrame
        (K₁ (6 * p.1, 0)).frame p.2 i k * frameMatrix N.isFrame F.frame p.2 k j) ?_ fun p => ?_
      · exact contMDiff_finsetSum fun k _ => ((hF₁.contMDiff_frame i k).comp
          (f := fun p : ℝ × M => ((6 * p.1, (0 : ℝ)), p.2))
          ((((contDiff_const.mul contDiff_id).prodMk contDiff_const).contMDiff.comp
            contMDiff_fst).prodMk contMDiff_snd)).mul
          ((contMDiff_frameMatrix N.isFrame F.isFrame k j).comp contMDiff_snd)
      · rw [← frameMatrix_mul N.isFrame F.isFrame]
        rfl) (fun t x => by
      have h4 {e : Fin 3 → (x : M) → TangentSpace (𝓡 3) x} (he : G₁.frame = e)
          (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
          frameMatrix G₁.isFrame (K₁ (6 * t, 0)).frame x =
            frameMatrix he' (K₁ (6 * t, 0)).frame x := by
        subst he
        rfl
      exact h4 hG₁ N.isFrame ▸ hK₁.posDef (6 * t, 0) x)
      (by simp only [mul_zero]; exact (hK₁.start 0).1.trans hG₁)
      (by simp only [mul_one]; exact (hK₁.finish 0).1.trans hG₁) hm hm0
  obtain ⟨Q, hQm, hQf, hQ, hQs⟩ := h1 hK hF hG
  obtain ⟨Q', hQm', hQf', hQ', hQs'⟩ := h1 hK' hF' hG'
  refine ⟨Q, Q', hQm, hQm', fun z => ⟨hQf z, hQf' z⟩, fun s hs k x => ⟨hQs s hs k x, hQs' s hs k x⟩,
    fun z k => N.isFrameIdentification_exchange hμ fun p hp => ?_⟩
  have h2 {f e' : Fin 3 → (x : M) → TangentSpace (𝓡 3) x}
      (h : ∀ k x, e' k x = -(ρ z • f k x + (1 - ρ z) • N.frame k x)) (x : M) :
      frameMatrix N.isFrame e' x = -(ρ z • frameMatrix N.isFrame f x + (1 - ρ z) • 1) :=
    frameMatrix_eq_of_forall_eq_sum_smul N.isFrame fun k => by
      rw [h, ← sum_frameMatrix_smul N.isFrame f k x, Finset.smul_sum]
      simp only [Matrix.neg_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, neg_smul,
        add_smul, mul_smul, Finset.sum_neg_distrib, Finset.sum_add_distrib, Matrix.one_apply,
        ite_smul, one_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
        if_true]
  rw [h2 (hQ z), h2 (hQ' z), hK.frameMatrix_swap N hμ hB hK' hG hG' hL hT hT' _ k hp]

end SeibergWitten.HeegaardPlug
