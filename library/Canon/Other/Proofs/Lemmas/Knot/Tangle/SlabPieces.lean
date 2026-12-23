import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabGeneric
import Canon.Other.Proofs.Lemmas.Knot.Tangle.SlabTurns

/-!
# Turns of a band tiled by framed paths

A straight band is tiled by framed paths when these have all its points with their fields and meet
only at their ends, where the field is towards the eye, unless they are closed. Its turns are the
sum of the changes of logarithms along the paths that read the normal coordinates up to a turn by
less than a half.

## Main definitions

* `Canon.IsFramedTiling`

## Main results

* `Canon.IsFramedTiling.turns_eq`
-/

noncomputable section

open scoped ContDiff Real ComplexConjugate Topology
open Set Filter Complex Function

namespace Canon

private abbrev E := EuclideanSpace ℝ (Fin 3)

/-- Positive multiples of a point off the negative numbers stay off them. -/
lemma mem_slitPlane_of_pos_smul {p : ℝ} (hp : 0 < p) {z : ℂ} (hz : z ∈ slitPlane) :
    p • z ∈ slitPlane := by
  rw [mem_slitPlane_iff] at hz ⊢
  refine hz.imp (fun h => ?_) fun h => ?_
  · simpa using mul_pos hp h
  · simpa [hp.ne'] using h

/-- Over an immersed velocity a field towards the eye has a positive imaginary coordinate. -/
lemma frontNormalCoord_smul_sightVector {v : E} (hv : frontProjection v ≠ 0) {t : ℝ} :
    frontNormalCoord v (t • sightVector) = t • I := by
  have hP : v 0 ^ 2 + v 2 ^ 2 ≠ 0 := fun e => hv (by
    rw [frontProjection_apply]
    exact Prod.ext (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (v 2)]))
      (sq_eq_zero_iff.1 (by nlinarith [sq_nonneg (v 0)])))
  rw [frontNormalCoord, div_eq_iff (ofReal_ne_zero.2 hP)]
  apply Complex.ext <;> simp [sightVector, -ofReal_pow]

variable {n m a l : ℕ} {e : Fin a × Fin 2 ≃ Fin n ⊕ Fin m} {γ W : Fin a ⊕ Fin l → ℝ → E}

namespace IsStraightBand

/-- At its ends a straight band is vertical and framed by the line of sight. -/
lemma end_vertical (h : IsStraightBand e γ W) (i : Fin a) (b : Fin 2) :
    deriv (γ (.inl i)) ((b : ℕ) : ℝ) 0 = 0 ∧ deriv (γ (.inl i)) ((b : ℕ) : ℝ) 2 ≠ 0 ∧
      W (.inl i) ((b : ℕ) : ℝ) = sightVector := by
  have hc : h.tangle.curve = γ := funext fun c => by cases c <;> rfl
  have hA := h.tangle.admits_curve
  rw [hc] at hA
  obtain ⟨η, hη, hW⟩ := h.exists_isEndFramed
  exact ⟨(hA.deriv_end_eq_zero i b).1, (hA.deriv_end_eq_zero i b).2,
    hW.end_eq i b _ (by simpa using hη)⟩

/-- Logarithms of the normal coordinates along the components of a band with given turns. -/
lemma exists_lifts (h : IsStraightBand e γ W) {F : ℤ} (hF : Tangle.HasTurns (T := h.tangle) γ W F) :
    ∃ (η : Fin a ⊕ Fin l → ℝ → ℂ) (f : Fin a ⊕ Fin l → ℤ), ∑ c, f c = F ∧ ∀ c,
      Continuous (η c) ∧ (∀ t ∈ slabTimes c,
        exp (η c t) = frontNormalCoord (deriv (γ c) t) (W c t)) ∧
      η c 1 = η c 0 + f c * (2 * π * I) ∧
      ∀ i, c = .inr i → ∀ (j : ℤ) t, η c (t + j) = η c t + j * (f c * (2 * π * I)) := by
  obtain ⟨f, hf, hsum⟩ : ∃ f : Fin a ⊕ Fin l → ℤ, (∀ c : Fin a ⊕ Fin l,
      HasLogShift (Tangle.turnLoop (T := h.tangle) γ W c) (f c)) ∧ ∑ c, f c = F := hF
  choose θ hθ eθ pθ using hf
  have hshift : ∀ c (j : ℤ) t, θ c (t + j) = θ c t + j * (f c * (2 * π * I)) := fun c j t => by
    have hper : Periodic (fun x : ℝ => θ c x - x * (f c * (2 * π * I))) 1 := fun x => by
      simp only [pθ]; push_cast; ring
    have e := hper.int_mul j t
    simp only [mul_one] at e
    push_cast at e
    linear_combination e
  refine ⟨Sum.elim (fun i t => θ (.inl i) (max 0 (min 1 t) / 2)) fun i => θ (.inr i), f, hsum, ?_⟩
  rintro (i | i)
  · refine ⟨(hθ _).comp (by fun_prop), fun t ht => ?_, ?_, fun _ h' => absurd h' Sum.inl_ne_inr⟩
    · have ht' : t ∈ Icc (0 : ℝ) 1 := ht
      have hfr : Int.fract (t / 2) = t / 2 :=
        Int.fract_eq_self.2 ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      have := eθ (.inl i) (t / 2)
      simp only [Tangle.turnLoop, hfr, mul_div_cancel₀ t two_ne_zero,
        if_pos (show t / 2 ≤ 1 / 2 by linarith [ht'.2])] at this
      show exp (θ (.inl i) (max 0 (min 1 t) / 2)) = _
      rw [min_eq_right ht'.2, max_eq_right ht'.1]
      exact this
    · -- the second half of the loop does not turn
      have hI : ∀ t ∈ Icc (1 / 2 : ℝ) 1, exp (θ (.inl i) t - 0) = I := fun t ht => by
        rw [sub_zero]
        have := eθ (.inl i) t
        obtain ⟨h1, h2, h3⟩ := h.end_vertical i 1
        obtain ⟨h4, h5, h6⟩ := h.end_vertical i 0
        simp only [Fin.val_one, Nat.cast_one, Fin.val_zero, Nat.cast_zero] at h1 h2 h3 h4 h5 h6
        rw [this]
        simp only [Tangle.turnLoop]
        rcases ht.2.eq_or_lt with rfl | hlt
        · norm_num
          exact (congrArg (frontNormalCoord _) h6).trans (frontNormalCoord_sightVector h4 h5)
        rw [Int.fract_eq_self.2 ⟨by linarith [ht.1], hlt⟩]
        rcases ht.1.eq_or_lt with rfl | hlt'
        · norm_num
          exact (congrArg (frontNormalCoord _) h3).trans (frontNormalCoord_sightVector h1 h2)
        · rw [if_neg (not_le.2 hlt')]
      have e := sub_eq_sub_of_ratio (show (1 / 2 : ℝ) ≤ 1 by norm_num)
        (B := fun _ => (0 : ℂ)) (hθ (.inl i)).continuousOn continuousOn_const
        (fun t ht => by rw [hI t ht]; simp [mem_slitPlane_iff])
        (by rw [hI _ (left_mem_Icc.2 (by norm_num)), hI _ (right_mem_Icc.2 (by norm_num))])
      have e' := pθ (.inl i) 0
      rw [zero_add] at e'
      simp only [Sum.elim_inl]
      norm_num
      linear_combination e' - e
  · refine ⟨hθ _, fun t _ => ?_, ?_, fun _ _ j t => hshift _ j t⟩
    · exact eθ (.inr i) t
    · have := hshift (.inr i) 1 0
      norm_num at this ⊢
      exact this

/-- Points of a band coincide only as ends of a period. -/
lemma eq_or_ends (h : IsStraightBand e γ W) {c d : Fin a ⊕ Fin l} {s t : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (he : γ c s = γ d t) :
    c = d ∧ (s = t ∨ c.isLeft = false ∧ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1)) := by
  obtain ⟨rfl, h'⟩ :=
    h.eq_imp c d s (Icc_subset_slabTimes c hs) t (Icc_subset_slabTimes d ht) he
  refine ⟨rfl, ?_⟩
  rcases h' with h' | ⟨⟨i, rfl⟩, j, rfl⟩
  · exact .inl h'
  rcases eq_or_ne j 0 with rfl | hj0
  · exact .inl (by simp)
  refine .inr ⟨rfl, ?_⟩
  rcases hj0.lt_or_gt with hj | hj
  · have : (j : ℝ) ≤ -1 := by exact_mod_cast (show j ≤ -1 by omega)
    exact ⟨.inr (by linarith [hs.2, ht.1]), .inl (by linarith [hs.2, ht.1])⟩
  · have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    exact ⟨.inl (by linarith [hs.1, ht.2]), .inr (by linarith [hs.1, ht.2])⟩

/-- The levels of the points of a band: the faces hold only ends. -/
lemma level (h : IsStraightBand e γ W) (c : Fin a ⊕ Fin l) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    γ c t 2 ∈ Icc (0 : ℝ) 1 ∧
      (γ c t 2 = 0 ∨ γ c t 2 = 1 → c.isLeft = true ∧ (t = 0 ∨ t = 1)) := by
  rcases c with i | i
  · rcases eq_endpoints_or_mem_Ioo_of_mem_Icc ht with rfl | rfl | h'
    · have := h.end_height i 0
      simp only [Fin.val_zero, Nat.cast_zero] at this
      refine ⟨?_, fun _ => ⟨rfl, .inl rfl⟩⟩
      rw [this]
      rcases e (i, 0) with p | p <;> simp [tangleBoundaryPoint]
    · have := h.end_height i 1
      simp only [Fin.val_one, Nat.cast_one] at this
      refine ⟨?_, fun _ => ⟨rfl, .inr rfl⟩⟩
      rw [this]
      rcases e (i, 1) with p | p <;> simp [tangleBoundaryPoint]
    · have := h.arc_mem_slab i t h'
      exact ⟨Ioo_subset_Icc_self this, fun h'' => by
        rcases h'' with h'' | h'' <;> linarith [this.1, this.2]⟩
  · have := h.circle_mem_slab i t
    exact ⟨Ioo_subset_Icc_self this, fun h'' => by
      rcases h'' with h'' | h'' <;> linarith [this.1, this.2]⟩

/-- Every point of a band has a parameter in the unit interval, with its field. -/
lemma exists_mem_Icc (h : IsStraightBand e γ W) {q : E × E} (hq : q ∈ slabFramedPoints γ W) :
    ∃ c, ∃ s ∈ Icc (0 : ℝ) 1, (γ c s, W c s) = q := by
  obtain ⟨c, t, ht, rfl⟩ := mem_iUnion.1 hq
  rcases c with i | i
  · exact ⟨_, t, ht, rfl⟩
  · refine ⟨.inr i, Int.fract t, ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩, ?_⟩
    have e₁ := (h.periodic i).sub_int_mul_eq (x := t) ⌊t⌋
    have e₂ := (h.periodic_field i).sub_int_mul_eq (x := t) ⌊t⌋
    rw [mul_one, Int.self_sub_floor] at e₁ e₂
    rw [e₁, e₂]

end IsStraightBand

/-- The band `(γ, W)` is tiled by the paths `β` with fields `U`, those marked `closed` being loops;
`η` follows their normal coordinates up to less than a half turn. -/
structure IsFramedTiling {ι : Type*} (γ W : Fin a ⊕ Fin l → ℝ → E) (β U : ι → ℝ → E)
    (η : ι → ℝ → ℂ) (closed : ι → Bool) : Prop where
  differentiable : ∀ x, Differentiable ℝ (β x)
  front_ne : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, frontProjection (deriv (β x) s) ≠ 0
  mem : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, (β x s, U x s) ∈ slabFramedPoints γ W
  cover : ∀ q ∈ slabFramedPoints γ W, ∃ x, ∃ s ∈ Icc (0 : ℝ) 1, β x s = q.1
  eq_or_ends : ∀ x y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, β x s = β y t →
    (x = y ∧ s = t) ∨ ((s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1))
  continuous_log : ∀ x, ContinuousOn (η x) (Icc 0 1)
  log_rep : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∀ r : ℝ, 0 < r →
    frontNormalCoord (r • deriv (β x) s) (U x s) / exp (η x s) ∈ slitPlane
  open_end : ∀ x, closed x = false → ∀ b : Fin 2,
    (∃ t : ℝ, 0 < t ∧ U x ((b : ℕ) : ℝ) = t • sightVector) ∧ exp (η x ((b : ℕ) : ℝ)) = I
  closed_end : ∀ x, closed x = true → β x 1 = β x 0 ∧ exp (η x 1) = exp (η x 0)

/-- **Turns of a tiled band.** The turns are the sum of the changes along the tiles. -/
theorem IsFramedTiling.turns_eq {ι : Type*} [Fintype ι] {β U : ι → ℝ → E} {η : ι → ℝ → ℂ}
    {closed : ι → Bool} (H : IsFramedTiling γ W β U η closed) (h : IsStraightBand e γ W)
    (hg : h.tangle.IsGeneric) {F : ℤ} (hF : Tangle.HasTurns (T := h.tangle) γ W F) :
    (F : ℂ) * (2 * π * I) = ∑ x, (η x 1 - η x 0) := by
  classical
  obtain ⟨θ', f, hs, hθ'⟩ := h.exists_lifts hF
  -- the logarithms of the directions of the coordinates
  set θ : Fin a ⊕ Fin l → ℝ → ℂ := fun c t => ((θ' c t).im : ℂ) * I
  have hdir : ∀ c t, exp (θ c t) = (‖exp (θ' c t)‖⁻¹ : ℝ) • exp (θ' c t) := fun c t => by
    simp only [θ, Complex.norm_exp, Complex.real_smul, ← Real.exp_neg, ofReal_exp, ← exp_add]
    congr 1
    apply Complex.ext <;> simp
  have hθ : ∀ c, Continuous (θ c) ∧ (∀ t ∈ slabTimes c, ∃ p : ℝ, 0 < p ∧
      exp (θ c t) = p • frontNormalCoord (deriv (γ c) t) (W c t)) ∧
      (∀ {t}, ‖exp (θ c t)‖ = 1) ∧ θ c 1 = θ c 0 + f c * (2 * π * I) ∧
      (∀ i, c = .inl i → exp (θ c 0) = I) ∧
      ∀ i, c = .inr i → ∀ (j : ℤ) t, θ c (t + j) = θ c t + j * (f c * (2 * π * I)) := by
    intro c
    obtain ⟨h1, h2, h3, h4⟩ := hθ' c
    refine ⟨(continuous_ofReal.comp (continuous_im.comp h1)).mul continuous_const,
      fun t ht => ⟨‖exp (θ' c t)‖⁻¹, inv_pos.2 (norm_pos_iff.2 (exp_ne_zero _)), by
        rw [hdir, h2 t ht]⟩,
      fun {t} => Complex.norm_exp_ofReal_mul_I _, ?_, ?_, fun i hi j t => ?_⟩
    · simp only [θ, h3]
      apply Complex.ext <;> simp
    · rintro i rfl
      obtain ⟨g1, g2, g3⟩ := h.end_vertical i 0
      simp only [Fin.val_zero, Nat.cast_zero] at g1 g2 g3
      rw [hdir, h2 0 (Icc_subset_slabTimes _ (left_mem_Icc.2 zero_le_one)), g3,
        frontNormalCoord_sightVector g1 g2]
      simp
    · simp only [θ, h4 i hi j t]
      apply Complex.ext <;> simp
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 ∧ (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
  -- their parameters in the band
  choose d g hgc hgs using fun x =>
    h.exists_paramLift (H.differentiable x).continuous.continuousOn (H.mem x)
  have hsame : ∀ x y, ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, d x = d y →
      ∀ j : ℤ, (∀ i, d x = .inl i → j = 0) → g y t = g x s + j → β x s = β y t := by
    intro x y s hs t ht hd j hj e
    rw [← (hgs x s hs).2.1, ← (hgs y t ht).2.1, ← hd, e]
    rcases hx : d x with i | i
    · simp [hj i hx]
    · simpa using ((h.periodic i).int_mul j (g x s)).symm
  have hne : ∀ x, g x 0 ≠ g x 1 := by
    intro x e
    have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    have key : ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, g x s = g x t →
        s = t ∨ (s = 0 ∨ s = 1) ∧ (t = 0 ∨ t = 1) := fun s hs t ht he =>
      (H.eq_or_ends x x s hs t ht (hsame x x s hs t ht rfl 0 (fun _ _ => rfl) (by simp [he]))).imp
        And.right id
    have hv : g x 0 ≠ g x (1 / 2) := fun he => by
      rcases key 0 h01.1 _ h2 he with h' | ⟨-, h' | h'⟩ <;> norm_num at h'
    set v := (g x 0 + g x (1 / 2)) / 2
    have hlr : ∃ s ∈ Ioo (0 : ℝ) (1 / 2), g x s = v ∧ ∃ t ∈ Ioo (1 / 2 : ℝ) 1, g x t = v := by
      rcases hv.lt_or_gt with hv | hv
      · obtain ⟨s, hs, es⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1 / 2)
          ((hgc x).mono (Icc_subset_Icc le_rfl (by norm_num)))
          (show v ∈ Ioo _ _ from ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩)
        obtain ⟨t, ht, et⟩ := intermediate_value_Ioo' (by norm_num : (1 / 2 : ℝ) ≤ 1)
          ((hgc x).mono (Icc_subset_Icc (by norm_num) le_rfl))
          (show v ∈ Ioo (g x 1) _ from ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩)
        exact ⟨s, hs, es, t, ht, et⟩
      · obtain ⟨s, hs, es⟩ := intermediate_value_Ioo' (by norm_num : (0 : ℝ) ≤ 1 / 2)
          ((hgc x).mono (Icc_subset_Icc le_rfl (by norm_num)))
          (show v ∈ Ioo _ _ from ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩)
        obtain ⟨t, ht, et⟩ := intermediate_value_Ioo (by norm_num : (1 / 2 : ℝ) ≤ 1)
          ((hgc x).mono (Icc_subset_Icc (by norm_num) le_rfl))
          (show v ∈ Ioo _ (g x 1) from ⟨by simp only [v]; linarith, by simp only [v]; linarith⟩)
        exact ⟨s, hs, es, t, ht, et⟩
    obtain ⟨s, hs, es, t, ht, et⟩ := hlr
    rcases key s ⟨hs.1.le, by linarith [hs.2]⟩ t ⟨by linarith [ht.1], ht.2.le⟩
      (es.trans et.symm) with h' | ⟨h' | h', -⟩ <;> linarith [hs.1, hs.2, ht.1]
  have hinj : ∀ x, InjOn (g x) (Icc 0 1) := fun x s hs t ht he => by
    rcases H.eq_or_ends x x s hs t ht (hsame x x s hs t ht rfl 0 (fun _ _ => rfl) (by simp [he]))
      with ⟨-, h'⟩ | ⟨hs', ht'⟩
    · exact h'
    · rcases hs' with rfl | rfl <;> rcases ht' with rfl | rfl
      exacts [rfl, absurd he (hne x), absurd he.symm (hne x), rfl]
  have hmono := fun x => ContinuousOn.strictMonoOn_of_injOn_Icc' zero_le_one (hgc x) (hinj x)
  let lo : ι → ℝ := fun x => min (g x 0) (g x 1)
  let hi : ι → ℝ := fun x => max (g x 0) (g x 1)
  have hrange : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, g x s ∈ Icc (lo x) (hi x) := fun x s hs => by
    rcases hmono x with hm | hm
    · exact ⟨(min_le_left _ _).trans (hm.monotoneOn h01.1 hs hs.1),
        (hm.monotoneOn hs h01.2 hs.2).trans (le_max_right _ _)⟩
    · exact ⟨(min_le_right _ _).trans (hm.antitoneOn hs h01.2 hs.2),
        (hm.antitoneOn h01.1 hs hs.1).trans (le_max_left _ _)⟩
  have hsurj : ∀ x, ∀ u ∈ Icc (lo x) (hi x), ∃ s ∈ Icc (0 : ℝ) 1, g x s = u := fun x u hu => by
    rcases le_total (g x 0) (g x 1) with hle | hle
    · simp only [lo, hi, min_eq_left hle, max_eq_right hle] at hu
      exact intermediate_value_Icc zero_le_one (hgc x) hu
    · simp only [lo, hi, min_eq_right hle, max_eq_left hle] at hu
      exact intermediate_value_Icc' zero_le_one (hgc x) hu
  have hinner : ∀ x, ∀ u ∈ Ioo (lo x) (hi x), ∃ s ∈ Ioo (0 : ℝ) 1, g x s = u := fun x u hu => by
    obtain ⟨s, hs, rfl⟩ := hsurj x u (Ioo_subset_Icc_self hu)
    refine ⟨s, ⟨hs.1.lt_of_ne fun e => ?_, hs.2.lt_of_ne fun e => ?_⟩, rfl⟩ <;>
      subst e <;> rcases le_total (g x 0) (g x 1) with hle | hle <;>
      simp [lo, hi, hle] at hu
  have hbdry : ∀ x, ∀ u, u = lo x ∨ u = hi x → ∃ b : Fin 2, g x ((b : ℕ) : ℝ) = u :=
    fun x u hu => by
    rcases hu with rfl | rfl <;> rcases le_total (g x 0) (g x 1) with hle | hle
    exacts [⟨0, by simp [lo, hle]⟩, ⟨1, by simp [lo, hle]⟩, ⟨1, by simp [hi, hle]⟩,
      ⟨0, by simp [hi, hle]⟩]
  have hb01 : ∀ b : Fin 2, ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by fin_cases b <;> simp
  have hdper : ∀ c (j : ℤ) t, (∀ i, c = .inl i → j = 0) → θ c (t + j) =
      θ c t + j * (f c * (2 * π * I)) := by
    rintro (i | i) j t hj
    · simp [hj i rfl]
    · exact (hθ _).2.2.2.2.2 i rfl j t
  have hexp : ∀ c (j : ℤ) t, (∀ i, c = .inl i → j = 0) → exp (θ c (t + j)) = exp (θ c t) :=
    fun c j t hj => by
      rw [hdper c j t hj, exp_add, ← mul_assoc, ← Int.cast_mul, exp_int_mul_two_pi_mul_I, mul_one]
  -- along a piece the logarithms change alike
  have hvel : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ deriv (γ (d x)) (g x s) =
      ((if g x 0 < g x 1 then 1 else -1) * r) • deriv (β x) s := by
    intro x s hs
    have hbd : HasDerivAt (β x) (deriv (β x) s) s := (H.differentiable x s).hasDerivAt
    have hne' : deriv (β x) s ≠ 0 := fun e0 =>
      H.front_ne x s hs (by rw [e0, map_zero])
    obtain ⟨σ, hσ, hin⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧
        ∀ᶠ u in 𝓝[≥] (0 : ℝ), s + σ * u ∈ Icc (0 : ℝ) 1 := by
      rcases hs.2.eq_or_lt with rfl | hlt
      · refine ⟨-1, .inr rfl, ?_⟩
        filter_upwards [Icc_mem_nhdsGE zero_lt_one] with u hu
        exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
      · refine ⟨1, .inl rfl, ?_⟩
        filter_upwards [Icc_mem_nhdsGE (sub_pos.2 hlt)] with u hu
        exact ⟨by linarith [hu.1, hs.1], by linarith [hu.2]⟩
    have hσ0 : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
    set ρ : ℝ := if g x 0 < g x 1 then 1 else -1 with hρ
    have hρ' : ρ = 1 ∨ ρ = -1 := by rw [hρ]; split_ifs <;> simp
    have hordered : ∀ u ∈ Icc (0 : ℝ) 1, u ≠ s → 0 < ρ * (u - s) * (g x u - g x s) := by
      intro u hu hus
      rcases hmono x with hm | hm
      · rw [hρ, if_pos (hm h01.1 h01.2 zero_lt_one), one_mul]
        rcases hus.lt_or_gt with h' | h'
        · nlinarith [hm hu hs h']
        · nlinarith [hm hs hu h']
      · rw [hρ, if_neg (hm h01.1 h01.2 zero_lt_one).not_gt]
        rcases hus.lt_or_gt with h' | h'
        · nlinarith [hm hu hs h']
        · nlinarith [hm hs hu h']
    obtain ⟨r, hr, hder⟩ := exists_smul_deriv (γ := γ (d x)) (h := g x) hσ hbd.differentiableAt
      ((h.contDiff _).differentiable (by simp) _)
      (hin.mono fun u hu => (hgs x _ hu).2.1)
      ((hgc x s hs).tendsto.comp (tendsto_nhdsWithin_iff.2
        ⟨((show Continuous fun u : ℝ => s + σ * u by fun_prop).tendsto' 0 s (by simp)).mono_left
            nhdsWithin_le_nhds,
          hin.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self)⟩))
      (ρ := σ * ρ) (by rcases hσ with rfl | rfl <;> rcases hρ' with h' | h' <;> simp [h'])
      (by
        filter_upwards [hin.filter_mono (nhdsWithin_mono _ Ioi_subset_Ici_self),
          self_mem_nhdsWithin] with u hu hu0
        have := hordered _ hu (by simp [hσ0, hu0.out.ne'])
        rcases hσ with rfl | rfl <;> nlinarith [hu0.out])
      hne' (fun e => h.frontProjection_deriv_ne_zero hg _ (hgs x s hs).1 (by rw [e, map_zero]))
    refine ⟨r, hr, ?_⟩
    rw [hder, ← mul_assoc,
      show σ * σ = 1 by rcases hσ with rfl | rfl <;> norm_num, one_mul]
  have hcoord : ∀ x, ∀ s ∈ Icc (0 : ℝ) 1, ∃ r : ℝ, 0 < r ∧ ∃ p : ℝ, 0 < p ∧
      exp (θ (d x) (g x s)) = p • frontNormalCoord
        (((if g x 0 < g x 1 then 1 else -1) * r) • deriv (β x) s) (U x s) := by
    intro x s hs
    obtain ⟨r, hr, hd⟩ := hvel x s hs
    obtain ⟨p, hp, e⟩ := (hθ _).2.1 _ (hgs x s hs).1
    exact ⟨r, hr, p, hp, by rw [e, hd, (hgs x s hs).2.2]⟩
  have harcI : ∀ x, closed x = false → ∀ b : Fin 2,
      exp (θ (d x) (g x ((b : ℕ) : ℝ))) = I := by
    intro x hx b
    obtain ⟨t, ht, e'⟩ := (H.open_end x hx b).1
    obtain ⟨r, hr, p, hp, e⟩ := hcoord x _ (hb01 b)
    have hv : frontProjection (((if g x 0 < g x 1 then (1 : ℝ) else -1) * r) •
        deriv (β x) ((b : ℕ) : ℝ)) ≠ 0 := by
      rw [map_smul, smul_ne_zero_iff]
      exact ⟨mul_ne_zero (by split_ifs <;> norm_num) hr.ne', H.front_ne x _ (hb01 b)⟩
    rw [e', frontNormalCoord_smul_sightVector hv] at e
    have hu := congrArg norm e
    exact show exp (θ (d x) (g x ((b : ℕ) : ℝ))) = I by
      rw [(hθ _).2.2.1, norm_smul, norm_smul, Complex.norm_I, Real.norm_of_nonneg hp.le,
        Real.norm_of_nonneg ht.le, mul_one] at hu
      rw [e, smul_smul, ← hu, one_smul]
  have hlen : ∀ x, hi x - lo x ≤ 1 ∧ 0 < hi x - lo x ∧
      ∀ i, d x = .inl i → 0 ≤ lo x ∧ hi x ≤ 1 := by
    intro x
    have hlt : lo x < hi x := by
      rcases (hne x).lt_or_gt with h' | h' <;> simp [lo, hi, h'.le, h']
    refine ⟨le_of_not_gt fun hgt => ?_, sub_pos.2 hlt, fun i hi' => ?_⟩
    · rcases hd : d x with i | i
      · have hI : ∀ b : Fin 2, g x ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := fun b => by
          have := (hgs x _ (hb01 b)).1
          rwa [hd] at this
        obtain ⟨b, hb⟩ := hbdry x (lo x) (.inl rfl)
        obtain ⟨b', hb'⟩ := hbdry x (hi x) (.inr rfl)
        linarith [(hI b).1, (hI b').2]
      · obtain ⟨b, hb⟩ := hbdry x (lo x) (.inl rfl)
        obtain ⟨s, hs, e⟩ := hinner x (lo x + 1) ⟨by linarith, by linarith⟩
        rcases H.eq_or_ends x x _ (hb01 b) s (Ioo_subset_Icc_self hs)
          (hsame x x _ (hb01 b) s (Ioo_subset_Icc_self hs) rfl 1
            (fun i' h' => by rw [hd] at h'; cases h') (by push_cast; linarith)) with
          ⟨-, h'⟩ | ⟨-, h' | h'⟩
        · fin_cases b <;> simp at h' <;> linarith [hs.1, hs.2]
        all_goals linarith [hs.1, hs.2]
    · obtain ⟨b, hb⟩ := hbdry x (lo x) (.inl rfl)
      obtain ⟨b', hb'⟩ := hbdry x (hi x) (.inr rfl)
      have h1 := (hgs x _ (hb01 b)).1
      have h2 := (hgs x _ (hb01 b')).1
      rw [hi'] at h1 h2
      exact ⟨hb ▸ h1.1, hb' ▸ h2.2⟩
  have hclosed : ∀ x, closed x = true → hi x = lo x + 1 ∧ ∀ i, d x ≠ .inl i := by
    intro x hx
    have hp : β x 1 = β x 0 := (H.closed_end x hx).1
    obtain ⟨hdd, hcase⟩ := h.eq_imp (d x) (d x) _ (hgs x 1 h01.2).1 _ (hgs x 0 h01.1).1
      ((hgs x 1 h01.2).2.1.trans (hp.trans (hgs x 0 h01.1).2.1.symm))
    rcases hcase with e | ⟨⟨i, hdi⟩, j, hj⟩
    · exact absurd e.symm (hne x)
    refine ⟨?_, fun i' => by simp [hdi]⟩
    obtain ⟨h1, h2, -⟩ := hlen x
    rcases le_total (g x 0) (g x 1) with hle | hle <;>
      simp only [lo, hi, min_eq_left, min_eq_right, max_eq_left, max_eq_right, hle] at h1 h2 ⊢
    · have : j = -1 := by
        have a1 : (-1 : ℝ) ≤ j := by linarith
        have a2 : (j : ℝ) < 0 := by linarith
        have b1 : -1 ≤ j := by exact_mod_cast a1
        have b2 : j < 0 := by exact_mod_cast a2
        omega
      subst this; push_cast at hj; linarith
    · have : j = 1 := by
        have a1 : (j : ℝ) ≤ 1 := by linarith
        have a2 : (0 : ℝ) < j := by linarith
        have b1 : j ≤ 1 := by exact_mod_cast a1
        have b2 : 0 < j := by exact_mod_cast a2
        omega
      subst this; push_cast at hj; linarith
  have hpiece : ∀ x, θ (d x) (hi x) - θ (d x) (lo x) = η x 1 - η x 0 := by
    intro x
    rw [sub_eq_sub_of_lift (hgc x) (hθ _).1 (H.continuous_log x) (hmono x) (fun s hs => ?_) ?_ ?_]
    · cases hx : closed x
      · rw [show exp (η x 0) = I by simpa using (H.open_end x hx 0).2]
        simpa using (H.open_end x hx 1).2.symm
      · exact (H.closed_end x hx).2.symm
    · cases hx : closed x
      · simpa using (harcI x hx 0).trans (harcI x hx 1).symm
      · obtain ⟨e, hdx⟩ := hclosed x hx
        have := hexp (d x) 1 (lo x) fun i hi' => absurd hi' (hdx i)
        rw [Int.cast_one, ← e] at this
        rcases le_total (g x 0) (g x 1) with hle | hle <;> simp [lo, hi, hle] at this
        exacts [this.symm, this]
    · obtain ⟨r, hr, p, hp, e⟩ := hcoord x s hs
      have key := mem_slitPlane_of_pos_smul hp (H.log_rep x s hs r hr)
      rw [e]
      split_ifs
      · rwa [one_mul, ← smul_div_assoc] at *
      · rw [neg_one_mul, neg_smul, frontNormalCoord_neg, Complex.real_smul, map_mul, map_neg,
          Complex.conj_conj, Complex.conj_ofReal, mul_neg, neg_neg]
        rwa [Complex.real_smul, ← mul_div_assoc] at key
  -- a closed piece is alone in its component
  have hsole : ∀ x y, d x = d y → closed x = true → y = x := by
    intro x y hd hx
    obtain ⟨e, hdx⟩ := hclosed x hx
    have h2 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
    obtain ⟨s, hs, es⟩ := hsurj x (g y (1 / 2) - ⌊g y (1 / 2) - lo x⌋)
      ⟨by linarith [Int.floor_le (g y (1 / 2) - lo x)],
        by linarith [Int.lt_floor_add_one (g y (1 / 2) - lo x)]⟩
    rcases H.eq_or_ends x y s hs _ h2 (hsame x y s hs _ h2 hd _ (fun i hi' => absurd hi' (hdx i))
      (by rw [es]; ring)) with ⟨h', -⟩ | ⟨-, h' | h'⟩
    · exact h'.symm
    all_goals norm_num at h'
  -- in each component the pieces tile a period
  have key : ∀ c, (f c : ℂ) * (2 * π * I) =
      ∑ x ∈ Finset.univ.filter (fun x => d x = c), (η x 1 - η x 0) := by
    intro c
    have hhalf : (1 / 2 : ℝ) ∈ slabTimes c := Icc_subset_slabTimes c (by norm_num)
    obtain ⟨x₀, hx₀⟩ : ∃ x, d x = c := by
      obtain ⟨x, s, hs, e⟩ := H.cover _ (mem_iUnion.2 ⟨c, _, hhalf, rfl⟩)
      exact ⟨x, (h.eq_imp (d x) c _ (hgs x s hs).1 _ hhalf ((hgs x s hs).2.1.trans e)).1⟩
    obtain ⟨a', j, ha, hj0, hturn, hin, hval⟩ : ∃ (a' : ℝ) (j : ι → ℤ),
        (∀ i, c = .inl i → a' = 0) ∧ (∀ x, d x = c → ∀ i, c = .inl i → j x = 0) ∧
        θ c (a' + 1) - θ c a' = f c * (2 * π * I) ∧
        (∀ x, d x = c → a' ≤ lo x - j x ∧ hi x - j x ≤ a' + 1) ∧
        ∀ x, d x = c → ∀ b : Fin 2, exp (θ c (g x ((b : ℕ) : ℝ))) = exp (θ c a') := by
      rcases c with i | i
      · refine ⟨0, fun _ => 0, fun _ _ => rfl, fun _ _ _ _ => rfl, ?_, fun x hx => ?_,
          fun x hx b => ?_⟩
        · rw [zero_add, (hθ _).2.2.2.1, add_sub_cancel_left]
        · obtain ⟨-, -, h'⟩ := hlen x
          simpa using h' i hx
        · have hxa : closed x = false := by
            by_contra h'
            exact (hclosed x (by simpa using h')).2 i hx
          rw [(hθ (.inl i)).2.2.2.2.1 i rfl, ← hx]
          exact harcI x hxa b
      · have hper : ∀ (k : ℤ) (i' : Fin a), (Sum.inr i : Fin a ⊕ Fin l) = .inl i' → k = 0 :=
          fun k i' h' => absurd h'.symm Sum.inl_ne_inr
        refine ⟨lo x₀, fun x => ⌊lo x - lo x₀⌋, fun _ h' => absurd h'.symm Sum.inl_ne_inr,
          fun _ _ i' h' => absurd h'.symm Sum.inl_ne_inr, ?_, fun x hx => ?_, fun x hx b => ?_⟩
        · have e := hdper (.inr i) 1 (lo x₀) (hper 1)
          push_cast at e
          linear_combination e
        · refine ⟨by linarith [Int.floor_le (lo x - lo x₀)], le_of_not_gt fun hgt => ?_⟩
          obtain ⟨b, hb⟩ := hbdry x₀ (lo x₀) (.inl rfl)
          obtain ⟨s, hs, e⟩ := hinner x (lo x₀ + (1 + ⌊lo x - lo x₀⌋ : ℤ))
            ⟨by push_cast; linarith [Int.lt_floor_add_one (lo x - lo x₀)],
              by push_cast; linarith⟩
          rcases H.eq_or_ends x₀ x _ (hb01 b) s (Ioo_subset_Icc_self hs)
            (hsame x₀ x _ (hb01 b) s (Ioo_subset_Icc_self hs) (hx₀.trans hx.symm) _
              (fun i' h' => hper _ i' (hx₀ ▸ h')) (by rw [e, hb])) with ⟨-, h'⟩ | ⟨-, h' | h'⟩
          · fin_cases b <;> simp at h' <;> linarith [hs.1, hs.2]
          all_goals linarith [hs.1, hs.2]
        · cases hx₀a : closed x₀
          swap
          · obtain rfl := hsole x₀ x (hx₀.trans hx.symm) hx₀a
            have hcl := (hclosed x hx₀a).1
            have e := hexp (.inr i) 1 (lo x) (hper 1)
            rw [Int.cast_one, ← hcl] at e
            rcases le_total (g x 0) (g x 1) with hle | hle <;> fin_cases b <;>
              simp [lo, hi, hle] at e ⊢
            exacts [e, e]
          · have hxa : closed x = false := by
              by_contra h'
              have := hsole x x₀ (hx.trans hx₀.symm) (by simpa using h')
              rw [this] at hx₀a
              exact h' hx₀a
            obtain ⟨b₀, hb₀⟩ := hbdry x₀ (lo x₀) (.inl rfl)
            rw [← hb₀]
            have e1 := harcI x hxa b
            have e2 := harcI x₀ hx₀a b₀
            rw [hx] at e1
            rw [hx₀] at e2
            exact e1.trans e2.symm
    have hshift : ∀ x, d x = c → ∀ t, θ c t = θ c (t - j x) + j x * (f c * (2 * π * I)) :=
      fun x hx t => by rw [← hdper c (j x) _ (hj0 x hx), sub_add_cancel]
    have hshiftexp : ∀ x, d x = c → ∀ t, exp (θ c (t - j x)) = exp (θ c t) := fun x hx t => by
      rw [← hexp c (j x) (t - j x) (hj0 x hx), sub_add_cancel]
    rw [← hturn, sub_eq_sum_of_tiling (ι := {x // d x = c}) (by linarith)
      (hθ c).1.continuousOn (p := fun x => lo x.1 - j x.1) (q := fun x => hi x.1 - j x.1)
      (fun x => ⟨(hin _ x.2).1, by linarith [(hlen x.1).2.1], (hin _ x.2).2⟩) ?_ (fun x => ?_) ?_]
    · rw [← Finset.sum_subtype (Finset.univ.filter fun x => d x = c) (by simp)
        (fun x => θ c (hi x - j x) - θ c (lo x - j x))]
      refine Finset.sum_congr rfl fun x hx => ?_
      have hxc : d x = c := (Finset.mem_filter.1 hx).2
      have e := hpiece x
      rw [hxc] at e
      linear_combination e - hshift x hxc (hi x) + hshift x hxc (lo x)
    · -- they cover it
      have hcl : IsClosed (⋃ x : {x // d x = c}, Icc (lo x.1 - j x.1) (hi x.1 - j x.1)) :=
        isClosed_iUnion_of_finite fun _ => isClosed_Icc
      have hsub : Ioo a' (a' + 1) ⊆
          ⋃ x : {x // d x = c}, Icc (lo x.1 - j x.1) (hi x.1 - j x.1) := by
        intro t ht
        have htc : t ∈ slabTimes c := by
          rcases c with i | i
          · obtain rfl := ha i rfl
            exact ⟨ht.1.le, by linarith [ht.2]⟩
          · exact mem_univ t
        obtain ⟨x, s, hs, e⟩ := H.cover _ (mem_iUnion.2 ⟨c, t, htc, rfl⟩)
        obtain ⟨hxc, hcase⟩ := h.eq_imp (d x) c _ (hgs x s hs).1 _ htc ((hgs x s hs).2.1.trans e)
        refine mem_iUnion.2 ⟨⟨x, hxc⟩, ?_⟩
        obtain ⟨m', hm⟩ : ∃ m' : ℤ, t = g x s - j x + m' := by
          rcases hcase with e' | ⟨-, k', e'⟩
          · exact ⟨j x, by rw [← e']; ring⟩
          · exact ⟨j x + k', by rw [e']; push_cast; ring⟩
        have hr := hrange x s hs
        have hi' := hin x hxc
        obtain rfl : m' = 0 := by
          have a1 : (-1 : ℝ) < m' := by linarith [ht.1, hr.2]
          have a2 : (m' : ℝ) < 1 := by linarith [ht.2, hr.1]
          have b1 : -1 < m' := by exact_mod_cast a1
          have b2 : m' < 1 := by exact_mod_cast a2
          omega
        rw [Int.cast_zero, add_zero] at hm
        show t ∈ Icc (lo x - j x) (hi x - j x)
        exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
      intro t ht
      rw [← closure_Ioo (by linarith : a' ≠ a' + 1)] at ht
      exact mem_iUnion.1 (hcl.closure_subset_iff.2 hsub ht)
    · intro x y hxy t ht ht'
      obtain ⟨s, hs, es⟩ := hsurj x.1 (t + j x.1) ⟨by linarith [ht.1], by linarith [ht.2]⟩
      obtain ⟨s', hs', es'⟩ := hsurj y.1 (t + j y.1) ⟨by linarith [ht'.1], by linarith [ht'.2]⟩
      rcases H.eq_or_ends x.1 y.1 s hs s' hs' (hsame x.1 y.1 s hs s' hs' (x.2.trans y.2.symm)
        (j y.1 - j x.1) (fun i hi' => by
          rw [hj0 _ y.2 i (x.2 ▸ hi'), hj0 _ x.2 i (x.2 ▸ hi'), sub_self])
        (by rw [es, es']; push_cast; ring)) with ⟨e, -⟩ | ⟨he, -⟩
      · exact absurd (Subtype.ext e) hxy
      · rw [← hexp c (j x.1) t (hj0 _ x.2), ← es]
        rcases he with rfl | rfl
        · simpa using hval _ x.2 0
        · simpa using hval _ x.2 1
    · refine ⟨?_, ?_⟩ <;> rw [hshiftexp _ x.2]
      · obtain ⟨b, hb⟩ := hbdry x.1 (lo x.1) (.inl rfl)
        exact hb ▸ hval _ x.2 b
      · obtain ⟨b, hb⟩ := hbdry x.1 (hi x.1) (.inr rfl)
        exact hb ▸ hval _ x.2 b
  have h2 : (2 * π * I : ℂ) ≠ 0 := by simp [Real.pi_ne_zero, I_ne_zero]
  have e : (F : ℂ) * (2 * π * I) = ∑ x, (η x 1 - η x 0) := by
    rw [← hs, Int.cast_sum, Finset.sum_mul, Finset.sum_congr rfl fun c _ => key c]
    exact Finset.sum_fiberwise _ d _
  exact e

end Canon
