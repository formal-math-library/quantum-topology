/-
An open book turned so that a given point is on the page of the annulus of a twist.
-/
import Canon.Lemmas.RefinedNotions.OpenBookClass.TurnedPage

/-!
# The page of a point

Let the twist of an annulus be removed from an open book.  If the orbits of the annulus miss the
image of a point off the binding, the open books can be turned so that the point is on the page of
the annulus, off the annulus, and keeps its image.

## Main results

* `RefinedNotions.OpenBookClass.exists_isUntwisted_page`
-/

open Set Function Manifold FurtherProofs.ContactClass
open scoped Manifold ContDiff Real

noncomputable section

namespace RefinedNotions.OpenBookClass

variable {M N : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M]
  [TopologicalSpace N] [T2Space N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {n : ℕ} {L : Knot.Link (𝓡 3) M n} {L' : Knot.Link (𝓡 3) N n}
  {o : Manifold.Orientation (𝓡 3) M} {T : Knot.Tube L} {ρ : M → ℂ} {H : ℝ → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}
  {o' : Manifold.Orientation (𝓡 3) N} {T' : Knot.Tube L'} {ρ' : N → ℂ}
  {H' : ℝ → N ≃ₘ⟮𝓡 3, 𝓡 3⟯ N} {A : ℂ → M} {ι : M → N}

/-- The angle of the cut is taken once in a turn. -/
theorem eq_neg_half_of_exp {s : ℝ} (hs : s ∈ Ico (-(π / 2)) (3 * π / 2))
    (h : -(Circle.exp s : ℂ) = Complex.I) : s = -(π / 2) := by
  have hp := Real.pi_pos
  have h1 : Circle.exp s = Circle.exp (-(π / 2)) := Circle.ext (by
    rw [← neg_inj, h, Circle.coe_exp, Complex.ofReal_neg, neg_mul, Complex.exp_neg,
      Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I, Complex.inv_I,
      neg_neg])
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h1
  have h2 : (-1 : ℝ) < m := by nlinarith [hs.1]
  have h3 : (m : ℝ) < 1 := by nlinarith [hs.2]
  have h4 : -1 < m := by exact_mod_cast h2
  have h5 : m < 1 := by exact_mod_cast h3
  rw [hm, show m = 0 by omega, Int.cast_zero, zero_mul, add_zero]

/-- **The page of a point.**  If the orbits of the annulus miss the image of a point, the open books
can be turned so that the point is on the page of the annulus, off the annulus, and keeps its
image. -/
theorem exists_isUntwisted_page (h : IsTurnedBook o T ρ H) (hA : IsTwistAnnulus o L ρ A)
    (h' : IsTurnedBook o' T' ρ' H') (hU : IsUntwisted o T ρ H o' T' ρ' H' A ι) {q : M}
    (hq : q ∉ L.carrier) (hqA : ∀ t, |t| ≤ 2 * π → ∀ z ∈ ring, H' t (ι (A z)) ≠ ι q) :
    ∃ (a : ℝ) (T₁ : Knot.Tube L) (T₁' : Knot.Tube L'),
      (∀ i p, T₁ i p = H a (T i p)) ∧ (∀ i p, T₁' i p = H' a (T' i p)) ∧
      IsTurnedBook o T₁ (fun q => (Circle.exp (-a) : ℂ) * ρ q) H ∧
      IsTwistAnnulus o L (fun q => (Circle.exp (-a) : ℂ) * ρ q) (H a ∘ A) ∧
      IsTurnedBook o' T₁' (fun q => (Circle.exp (-a) : ℂ) * ρ' q) H' ∧
      IsUntwisted o T₁ (fun q => (Circle.exp (-a) : ℂ) * ρ q) H o' T₁'
        (fun q => (Circle.exp (-a) : ℂ) * ρ' q) H' (H a ∘ A) (H' a ∘ ι ∘ H (-a)) ∧
      (Circle.exp (-a) : ℂ) * ρ q = -1 ∧ H' a (ι (H (-a) q)) = ι q ∧ ∀ z ∈ ring, H a (A z) ≠ q := by
  have hp := Real.pi_pos
  -- the points of the cut go to the orbits of the annulus
  have hcut : q ∉ cutRing H A := fun hc => by
    have hq' : ι q ∉ L'.carrier := fun hc => hq (hU.mem_carrier_iff.1 hc)
    obtain ⟨p, hp'⟩ := hU.bijective.2 (H' (π / 2) (ι q))
    have hpL : p ∉ L.carrier := fun hc => h'.turn_notMem (π / 2) hq' (hp' ▸ hU.mem_carrier_iff.2 hc)
    have hρ : ρ p = -1 := by
      rw [← hU.angle_apply, hp', h'.angle_turn _ hq', hU.angle_apply, h.angle_of_mem_cutRing hA hc,
        Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
        Complex.I_mul_I]
    have hback : H' (-(π / 2)) (ι p) = ι q := by rw [hp', turn_neg_turn h']
    by_cases hpA : ∃ z : ℂ, (1 ≤ ‖z‖ ∧ ‖z‖ ≤ 2) ∧ A z = p
    · obtain ⟨z, hz, rfl⟩ := hpA
      refine hqA (-(π / 2)) (by rw [abs_neg, abs_of_pos (by positivity)]; linarith) z
        ⟨lt_of_lt_of_le (by norm_num) hz.1, hz.2.trans_lt (by norm_num)⟩ hback
    · have hne : H (-(π / 2)) p ∉ cutRing H A := by
        rintro ⟨z, hz, he⟩
        exact hpA ⟨z, hz, (H (-(π / 2))).injective he⟩
      have h1 := hU.turn_apply p (-(π / 2)) fun s hs hcs => hne ?_
      · exact hne ((hU.bijective.1 (h1.symm.trans hback)).symm ▸ hc)
      · rw [uIcc_of_ge (by linarith)] at hs
        have h2 := h.angle_of_mem_cutRing hA hcs
        rw [h.angle_turn s hpL, hρ, mul_neg_one] at h2
        rwa [← eq_neg_half_of_exp ⟨hs.1, by linarith [hs.2]⟩ h2]
  obtain ⟨a, ha, hρ⟩ : ∃ a ∈ Ico (-(π / 2)) (3 * π / 2), ρ q = -(Circle.exp a : ℂ) := by
    have h1 := toIcoMod_mem_Ico Real.two_pi_pos (-(π / 2)) (Complex.arg (-ρ q))
    refine ⟨_, ⟨h1.1, by linarith [h1.2]⟩, ?_⟩
    have h2 : Circle.exp (toIcoMod Real.two_pi_pos (-(π / 2)) (Complex.arg (-ρ q))) =
        Circle.exp (Complex.arg (-ρ q)) := by
      rw [toIcoMod, Circle.exp_eq_exp]
      exact ⟨-toIcoDiv Real.two_pi_pos (-(π / 2)) (Complex.arg (-ρ q)), by simp [sub_eq_add_neg]⟩
    have h3 := Complex.norm_mul_exp_arg_mul_I (-ρ q)
    rw [norm_neg, h.norm_angle q hq, Complex.ofReal_one, one_mul] at h3
    rw [h2, Circle.coe_exp, h3, neg_neg]
  have hle : |a| ≤ 2 * π := abs_le.2 ⟨by linarith [ha.1], by linarith [ha.2]⟩
  -- between the page of the annulus and that of the point the cut is met at the point only
  have hend : ∀ s ∈ uIcc 0 a, -(Circle.exp s : ℂ) = Complex.I → s = a := fun s hs h1 => by
    have h2 : s = -(π / 2) := eq_neg_half_of_exp ⟨(le_inf (by linarith) ha.1).trans hs.1,
      hs.2.trans_lt (max_lt (by linarith) ha.2)⟩ h1
    rcases mem_uIcc.1 hs with h3 | h3 <;> linarith [ha.1]
  have hoff : ∀ z ∈ ring, H a (A z) ≠ q := fun z hz he => by
    refine hqA a hle z hz ?_
    rw [hU.turn_apply (A z) a fun s hs hc => hcut ?_, he]
    have h1 := (hA.angle_sweep h.isPageTurn (p := (s, z)) hz).symm.trans
      (h.angle_of_mem_cutRing hA hc)
    rwa [← he, ← hend s hs h1]
  have hι : H' (-a) (ι q) = ι (H (-a) q) := hU.turn_apply q (-a) fun s hs hc => hcut <| by
    have h1 := h.angle_of_mem_cutRing hA hc
    rw [h.angle_turn s hq, hρ, mul_neg, ← Circle.coe_mul, ← Circle.exp_add] at h1
    have h2 := hend (s + a) (by
      rcases mem_uIcc.1 hs with h3 | h3
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)) h1
    rwa [show s = 0 by linarith, h.turn_zero] at hc
  obtain ⟨T₁, T₁', hT, hT', h1, h2, h3, h4⟩ := exists_isUntwisted_turn h hA h' hU a
  refine ⟨a, T₁, T₁', hT, hT', h1, h2, h3, h4, ?_, ?_, hoff⟩
  · rw [hρ, mul_neg, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero,
      Circle.coe_one]
  · rw [← hι]
    exact turn_turn_neg h' a _

end RefinedNotions.OpenBookClass

end
