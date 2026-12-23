import Canon.Lemmas.VonNeumann.FiniteFactor.Basic
import Canon.Lemmas.VonNeumann.InfiniteFactor
import Canon.Lemmas.VonNeumann.NontrivialProjection
import Canon.Lemmas.VonNeumann.NormalHom.SupProjection

/-!
# Uniform partitions of a finite factor

A finite factor other than the scalars has a partition of the identity into `m ≥ 2` equivalent
projections: a maximal partial isometry with orthogonal initial and final projection either has
these summing to one or leaves a minimal projection, and then finitely many copies of that fill
the identity.

## Main results

* `VonNeumannAlgebra.IsFiniteFactor.eq_zero_of_orthogonal_sequence`: no infinite orthogonal
  sequence of equivalent nonzero projections.
* `VonNeumannAlgebra.IsFiniteFactor.exists_isUniformPartition`: the partition.
-/

open scoped InnerProductSpace

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- In a finite factor an orthogonal sequence of equivalent projections starts with zero. -/
theorem IsFiniteFactor.eq_zero_of_orthogonal_sequence (hM : M.IsFiniteFactor)
    (r : ℕ → H →L[ℂ] H) (hr : ∀ n, IsStarProjection (r n))
    (horth : ∀ i j, i ≠ j → r i * r j = 0)
    (hequiv : ∀ n, ProjEquiv M.toStarSubalgebra (r n) (r (n + 1))) : r 0 = 0 := by
  choose a haM ha1 ha2 using hequiv
  have har : ∀ n, a n * r n = a n := fun n => mul_eq_of_star_mul_self (hr n) (ha1 n)
  have hpi : ∀ n, a n * star (a n) * a n = a n := fun n =>
    mul_star_mul_of_isStarProjection ((ha1 n).symm ▸ hr n)
  have hra : ∀ n, r (n + 1) * a n = a n := fun n => by rw [← ha2 n]; exact hpi n
  have hrs : ∀ n, star (r n) = r n := fun n => (hr n).isSelfAdjoint.star_eq
  obtain ⟨S, hSM, hS, hSinv⟩ := exists_orthogonal_sum M a haM hpi
    (fun i j hij => by
      rw [← har i, ← har j, star_mul, hrs, mul_assoc, ← mul_assoc (r i), horth i j hij, zero_mul,
        mul_zero])
    (fun i j hij => by
      rw [← hra i, ← hra j, star_mul, hrs, mul_assoc, ← mul_assoc (r (i + 1)),
        horth _ _ (fun h => hij (Nat.succ_injective h)), zero_mul, mul_zero])
  set P := star S * S with hPdef
  have hP : ∀ v, HasSum (fun n => r n v) (P v) := fun v => by
    have h1 := (hS v).mapL (star S)
    simp only [hSinv] at h1
    convert h1 using 1
    · funext n
      rw [← mul_apply_eq_comp, ha1]
    · rw [hPdef, mul_apply_eq_comp]
  have hPr : ∀ n v, P (r n v) = r n v := fun n v => by
    refine (hP (r n v)).unique ?_
    convert hasSum_single n fun m hm => ?_ using 1
    · rw [← mul_apply_eq_comp, (hr n).isIdempotentElem.eq]
    · rw [← mul_apply_eq_comp, horth m n hm, zero_apply]
  have hPP : IsStarProjection P := by
    refine ⟨?_, IsSelfAdjoint.star_mul_self S⟩
    refine ContinuousLinearMap.ext fun v => ((hP v).mapL P).unique ?_
    simpa only [hPr] using hP v
  have hPS : P * S = S := ContinuousLinearMap.ext fun v => by
    refine ((hS v).mapL P).unique ?_
    convert hS v using 2 with n
    calc P (a n v) = P (r (n + 1) (a n v)) := by rw [← mul_apply_eq_comp (r (n + 1)), hra]
      _ = r (n + 1) (a n v) := hPr _ _
      _ = a n v := by rw [← mul_apply_eq_comp (r (n + 1)), hra]
  have h1 := hM.eq_of_projEquiv (p := S * star S) hPP (by rw [← mul_assoc, hPS])
    ⟨S, hSM, hPdef.symm, rfl⟩
  have h0S : r 0 * S = 0 := ContinuousLinearMap.ext fun v => by
    refine ((hS v).mapL (r 0)).unique ?_
    have : ∀ n, r 0 (a n v) = 0 := fun n => by
      rw [← hra n, mul_apply_eq_comp, ← mul_apply_eq_comp (r 0), horth 0 (n + 1)
        (Nat.succ_ne_zero n).symm, zero_apply]
    simpa only [this, zero_apply] using hasSum_zero
  refine ContinuousLinearMap.ext fun v => ?_
  calc r 0 v = r 0 (P (r 0 v)) := by rw [hPr, ← mul_apply_eq_comp, (hr 0).isIdempotentElem.eq]
    _ = (r 0 * (S * star S)) (r 0 v) := by rw [h1]; rfl
    _ = 0 := by rw [← mul_assoc, h0S, zero_mul, zero_apply]

/-- A maximal partial isometry of square zero. -/
theorem exists_maximal_squareZero (M : VonNeumannAlgebra H) :
    ∃ v ∈ M, v * star v * v = v ∧ v * v = 0 ∧
      ∀ w ∈ M, w * star w * w = w → w * w = 0 → w * (star v * v) = v →
        v * (star w * w) = w := by
  set W : Set (H →L[ℂ] H) := {v | v ∈ M ∧ v * star v * v = v ∧ v * v = 0}
  obtain ⟨m, hmax⟩ := exists_maximal_of_chains_bounded
    (r := fun a b : W => (b : H →L[ℂ] H) * (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) = a)
    (by
      intro c hc
      rcases c.eq_empty_or_nonempty with rfl | hne
      · exact ⟨⟨0, zero_mem M, by simp, by simp⟩, by simp⟩
      set C : Set (H →L[ℂ] H) := Subtype.val '' c
      have hC : ∀ v ∈ C, v ∈ M ∧ v * star v * v = v ∧ v * v = 0 := by
        rintro _ ⟨v, -, rfl⟩; exact v.2
      have hchain : ∀ v ∈ C, ∀ w ∈ C, w * (star v * v) = v ∨ v * (star w * w) = w := by
        rintro _ ⟨v, hv, rfl⟩ _ ⟨w, hw, rfl⟩
        rcases eq_or_ne v w with rfl | hvw
        · exact Or.inl (by rw [← mul_assoc]; exact v.2.2.1)
        · exact hc hv hw hvw
      obtain ⟨u, huM, hu, -, -, hext⟩ := exists_partialIsometry_extending_chain M 1 1 C
        (hne.image _) (fun v hv => (hC v hv).1) (fun v hv => (hC v hv).2.1)
        (fun v _ => mul_one v) (fun v _ => one_mul v) hchain
      obtain ⟨P, hPM, hP⟩ := exists_supProjection M
        (P := (fun v => star v * v) '' C)
        (by rintro _ ⟨v, hv, rfl⟩; exact mul_mem (star_mem (hC v hv).1) (hC v hv).1)
      have hPs := hP.isStarProjection.isSelfAdjoint.star_eq
      have huP : star (u * P) * (u * P) = P := by
        have h1 : star u * u * P = P := hP.mul_eq_of_forall (by
          rintro _ ⟨v, hv, rfl⟩
          exact star_mul_self_mul_of_extends (hC v hv).2.1 hu (hext v hv))
        calc star (u * P) * (u * P) = P * (star u * u * P) := by
              simp only [star_mul, hPs, mul_assoc]
          _ = P := by rw [h1, hP.isStarProjection.isIdempotentElem.eq]
      -- the initial projections are orthogonal to the final ones
      have hprod : ∀ v ∈ C, ∀ w ∈ C, star v * v * w = 0 := by
        intro v hv w hw
        obtain ⟨-, hv1, hv2⟩ := hC v hv
        obtain ⟨-, hw1, hw2⟩ := hC w hw
        rcases hchain v hv w hw with h | h
        · calc star v * v * w = star (star w * w * (star v * v)) * w := by
                rw [star_mul_self_mul_of_extends hv1 hw1 h]; simp only [star_mul, star_star]
            _ = star v * v * star w * (w * w) := by simp only [star_mul, star_star, mul_assoc]
            _ = 0 := by rw [hw2, mul_zero]
        · calc star v * v * w = star v * (v * v) * (star w * w) := by
                conv_lhs => rw [← h]
                simp only [mul_assoc]
            _ = 0 := by rw [hv2, mul_zero, zero_mul]
      have hPw : ∀ w ∈ C, P * w = 0 := fun w hw => by
        have h1 := hP.mul_eq_of_forall (f := 1 - w * star w) (by
          rintro _ ⟨v, hv, rfl⟩
          have h2 := congrArg star (hprod v hv w hw)
          simp only [star_mul, star_star, star_zero] at h2
          rw [sub_mul, one_mul, mul_assoc, h2, mul_zero, sub_zero])
        rw [sub_mul, one_mul, sub_eq_self] at h1
        have h3 := congrArg star h1
        simp only [star_mul, star_star, star_zero, hPs] at h3
        calc P * w = P * (w * star w) * w := by rw [mul_assoc, (hC w hw).2.1]
          _ = 0 := by rw [h3, zero_mul]
      have hsq : u * P * u * P = 0 := by
        have h2 := hP.mul_eq_of_forall (f := 1 - u * P * u) (by
          rintro _ ⟨v, hv, rfl⟩
          rw [sub_mul, one_mul, mul_assoc (u * P), hext v hv, mul_assoc, hPw v hv, mul_zero,
            sub_zero])
        rwa [sub_mul, one_mul, sub_eq_self] at h2
      refine ⟨⟨u * P, mul_mem huM hPM, mul_star_mul_of_isStarProjection (huP.symm ▸
        hP.isStarProjection), by rw [← mul_assoc, hsq]⟩, fun a ha => ?_⟩
      show u * P * (star (a : H →L[ℂ] H) * (a : H →L[ℂ] H)) = a
      rw [mul_assoc u, hP.mul_eq _ ⟨a, ⟨a, ha, rfl⟩, rfl⟩, hext _ ⟨a, ha, rfl⟩])
    (fun {a b c} hab hbc => extends_trans a.2.2.1 b.2.2.1 hab hbc)
  exact ⟨m, m.2.1, m.2.2.1, m.2.2.2, fun w hwM hw hw2 hext => hmax ⟨w, hwM, hw, hw2⟩ hext⟩

/-- **A finite factor other than the scalars has a uniform partition into at least two
members.** -/
theorem IsFiniteFactor.exists_isUniformPartition [Nontrivial H] (hM : M.IsFiniteFactor)
    (hns : ∃ x ∈ M, ∀ c : ℂ, x ≠ c • (1 : H →L[ℂ] H)) :
    ∃ m, 2 ≤ m ∧ ∃ e : Fin m → H →L[ℂ] H, IsUniformPartition M.toStarSubalgebra e := by
  classical
  obtain ⟨v, hvM, hv, hvv, hmax⟩ := exists_maximal_squareZero M
  have hv' : star v * star v = 0 := by rw [← star_mul, hvv, star_zero]
  set P := star v * v with hP
  set Q := v * star v with hQ
  have hPp : IsStarProjection P := isStarProjection_star_mul_self_of_partialIsometry hv
  have hQp : IsStarProjection Q := isStarProjection_mul_star hPp rfl
  have hPQ : P * Q = 0 := by
    rw [hP, hQ, mul_assoc, ← mul_assoc v, hvv, zero_mul, mul_zero]
  have hQP : Q * P = 0 := by
    rw [hP, hQ, mul_assoc, ← mul_assoc (star v), hv', zero_mul, mul_zero]
  set R := 1 - (P + Q) with hR
  have hPQp : IsStarProjection (P + Q) := by
    refine ⟨?_, hPp.isSelfAdjoint.add hQp.isSelfAdjoint⟩
    rw [IsIdempotentElem, add_mul, mul_add, mul_add, hPQ, hQP, hPp.isIdempotentElem.eq,
      hQp.isIdempotentElem.eq, add_zero, zero_add]
  have hPM : P ∈ M := mul_mem (star_mem hvM) hvM
  have hQM : Q ∈ M := mul_mem hvM (star_mem hvM)
  by_cases hR0 : R = 0
  · -- two halves
    rw [hR, sub_eq_zero] at hR0
    have hequiv : ProjEquiv M.toStarSubalgebra P Q := ⟨v, hvM, hP.symm, hQ.symm⟩
    refine ⟨2, le_rfl, ![P, Q], ⟨?_, ?_, ?_, ?_⟩⟩
    · intro a; fin_cases a
      exacts [hPp, hQp]
    · intro a b hab; fin_cases a <;> fin_cases b <;> first | exact absurd rfl hab | simp [hPQ, hQP]
    · simp [Fin.sum_univ_two, ← hR0]
    · intro a b; fin_cases a <;> fin_cases b
      exacts [.refl hPp hPM, hequiv, hequiv.symm, .refl hQp hQM]
  -- the rest is minimal
  have hRp : IsStarProjection R := hPQp.one_sub
  have hRM : R ∈ M := sub_mem (one_mem M) (add_mem hPM hQM)
  have hnone : ∀ a b, IsStarProjection a → R * a = a → R * b = b → a * b = 0 →
      ProjEquiv M.toStarSubalgebra a b → a = 0 := by
    intro a b ha hRa hRb hab hequiv
    have hb := hequiv.isStarProjection ha
    obtain ⟨w, hwM, hw1, hw2⟩ := hequiv
    have hwa : w * a = w := mul_eq_of_star_mul_self ha hw1
    have hbw : b * w = w := by
      rw [← hw2]; exact mul_star_mul_of_isStarProjection (hw1.symm ▸ ha)
    have hRPQ : P * R = 0 ∧ Q * R = 0 := by
      constructor
      · rw [hR, mul_sub, mul_one, mul_add, hPp.isIdempotentElem.eq, hPQ, add_zero, sub_self]
      · rw [hR, mul_sub, mul_one, mul_add, hQP, hQp.isIdempotentElem.eq, zero_add, sub_self]
    have hPv : v * P = v := mul_eq_of_star_mul_self hPp rfl
    have hQv : Q * v = v := hv
    have hRs := hRp.isSelfAdjoint.star_eq
    have hbs : star b = b := hb.isSelfAdjoint.star_eq
    have has : star a = a := ha.isSelfAdjoint.star_eq
    have hba : b * a = 0 := by simpa [has, hbs] using congrArg star hab
    have hvw : v * w = 0 := by
      rw [← hPv, ← hbw, ← hRb]
      simp only [← mul_assoc]
      rw [mul_assoc v P R, hRPQ.1, mul_zero, zero_mul, zero_mul]
    have hwv : w * v = 0 := by
      have haR : a * R = a := by simpa [has, hRs] using congrArg star hRa
      have hRQ : R * Q = 0 := by
        simpa [hQp.isSelfAdjoint.star_eq, hRs] using congrArg star hRPQ.2
      rw [← hwa, ← hQv, ← haR]
      simp only [← mul_assoc]
      rw [mul_assoc (w * a) R Q, hRQ, mul_zero, zero_mul]
    have hww : w * w = 0 := by
      calc w * w = w * a * (b * w) := by rw [hwa, hbw]
        _ = w * (a * b) * w := by simp only [mul_assoc]
        _ = 0 := by rw [hab, mul_zero, zero_mul]
    have hvw' : star v * w = 0 := by
      rw [← hQv, ← hbw, ← hRb, star_mul, hQp.isSelfAdjoint.star_eq]
      simp only [← mul_assoc]
      rw [mul_assoc (star v) Q R, hRPQ.2, mul_zero, zero_mul, zero_mul]
    have hwv' : star w * v = 0 := by simpa using congrArg star hvw'
    have hinit : star (v + w) * (v + w) = P + a := by
      rw [star_add, add_mul, mul_add, mul_add, hvw', hwv', hw1, add_zero, zero_add]
    have hPa : P * a = 0 := by rw [← hRa, ← mul_assoc, hRPQ.1, zero_mul]
    have haP : a * P = 0 := by
      simpa [has, hPp.isSelfAdjoint.star_eq] using congrArg star hPa
    have hwP : w * P = 0 := by rw [← hwa, mul_assoc, haP, mul_zero]
    have hpi : (v + w) * star (v + w) * (v + w) = v + w := by
      refine mul_star_mul_of_isStarProjection ?_
      rw [hinit]
      refine ⟨?_, hPp.isSelfAdjoint.add ha.isSelfAdjoint⟩
      rw [IsIdempotentElem, add_mul, mul_add, mul_add, hPa, haP, hPp.isIdempotentElem.eq,
        ha.isIdempotentElem.eq, add_zero, zero_add]
    have h1 := hmax (v + w) (add_mem hvM hwM) hpi
      (by rw [add_mul, mul_add, mul_add, hvv, hvw, hwv, hww]; simp)
      (by rw [add_mul, hPv, hwP, add_zero])
    rw [hinit, mul_add, hPv] at h1
    have h2 : v * a = 0 := by rw [← hPv, mul_assoc, hPa, mul_zero]
    rw [h2, add_zero] at h1
    rw [← hw1, show w = 0 by simpa using h1.symm, mul_zero]
  have hmin : ∀ a ∈ M, IsStarProjection a → R * a = a → a = 0 ∨ a = R := by
    intro a haM ha hRa
    have haR : a * R = a := by
      simpa [ha.isSelfAdjoint.star_eq, hRp.isSelfAdjoint.star_eq] using congrArg star hRa
    have hb : IsStarProjection (R - a) := by
      refine ⟨?_, hRp.isSelfAdjoint.sub ha.isSelfAdjoint⟩
      rw [IsIdempotentElem, mul_sub (R - a) R a, sub_mul R a R, sub_mul R a a,
        hRp.isIdempotentElem.eq, hRa, haR, ha.isIdempotentElem.eq, sub_self, sub_zero]
    have hab : a * (R - a) = 0 := by rw [mul_sub, haR, ha.isIdempotentElem.eq, sub_self]
    have hRb : R * (R - a) = R - a := by rw [mul_sub, hRp.isIdempotentElem.eq, hRa]
    rcases hM.projLE_total haM (sub_mem hRM haM) ha hb with h | h
    · obtain ⟨r, -, hr1, hr2⟩ := h.exists_projEquiv ha
      exact Or.inl (hnone a r ha hRa (by rw [← hr2, ← mul_assoc, hRb])
        (by rw [← hr2, ← mul_assoc, hab, zero_mul]) hr1)
    · obtain ⟨r, -, hr1, hr2⟩ := h.exists_projEquiv hb
      have hab' : (R - a) * a = 0 := by rw [sub_mul, hRa, ha.isIdempotentElem.eq, sub_self]
      exact Or.inr (sub_eq_zero.1 (hnone (R - a) r hb hRb (by rw [← hr2, ← mul_assoc, hRa])
        (by rw [← hr2, ← mul_assoc, hab', zero_mul]) hr1)).symm
  -- copies of the minimal projection
  have hcopy : ∀ s ∈ M, IsStarProjection s → s ≠ 1 → ∃ c, IsStarProjection c ∧
      ProjEquiv M.toStarSubalgebra R c ∧ s * c = 0 := by
    intro s hsM hs hs1
    suffices hle : ProjLE M.toStarSubalgebra R (1 - s) by
      obtain ⟨c, hc, hc1, hc2⟩ := hle.exists_projEquiv hRp
      exact ⟨c, hc, hc1, by
        rw [← hc2, ← mul_assoc, mul_sub, mul_one, hs.isIdempotentElem.eq, sub_self, zero_mul]⟩
    rcases hM.projLE_total hRM (sub_mem (one_mem M) hsM) hRp hs.one_sub with h | h
    · exact h
    · obtain ⟨r, hr, hr1, hr2⟩ := h.exists_projEquiv hs.one_sub
      rcases hmin r hr1.mem_right hr hr2 with h0 | hR'
      · have := (hr1.projLE hs.one_sub)
        rw [h0] at this
        exact absurd (sub_eq_zero.1 this.eq_zero).symm hs1
      · exact (hR' ▸ hr1.symm).projLE hRp
  let next : (H →L[ℂ] H) → (H →L[ℂ] H) := fun s =>
    if h : s ∈ M ∧ IsStarProjection s ∧ s ≠ 1 then
      Classical.choose (hcopy s h.1 h.2.1 h.2.2) else 0
  have hnext : ∀ s ∈ M, IsStarProjection s → s ≠ 1 → IsStarProjection (next s) ∧
      ProjEquiv M.toStarSubalgebra R (next s) ∧ s * next s = 0 := fun s h1 h2 h3 => by
    simp only [next, dif_pos (show _ ∧ _ ∧ _ from ⟨h1, h2, h3⟩)]
    exact Classical.choose_spec (hcopy s h1 h2 h3)
  let S : ℕ → (H →L[ℂ] H) := fun n => Nat.rec 0 (fun _ s => s + next s) n
  let r : ℕ → (H →L[ℂ] H) := fun n => next (S n)
  have hS : ∀ n, S n = ∑ i ∈ Finset.range n, r i := fun n => by
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [Finset.sum_range_succ, ← ih]
  have inv : ∀ n, (∀ k < n, S k ≠ 1) → S n ∈ M ∧ IsStarProjection (S n) ∧ ∀ i < n,
      IsStarProjection (r i) ∧ ProjEquiv M.toStarSubalgebra R (r i) ∧
        S n * r i = r i ∧ ∀ j < n, i ≠ j → r i * r j = 0 := by
    intro n
    induction n with
    | zero => exact fun _ => ⟨zero_mem M, .zero _, fun i hi => absurd hi (Nat.not_lt_zero i)⟩
    | succ n ih =>
      intro hne
      obtain ⟨hSM, hSp, hold⟩ := ih fun k hk => hne k (hk.trans n.lt_succ_self)
      obtain ⟨hn1, hn2, hn3⟩ := hnext _ hSM hSp (hne n n.lt_succ_self)
      have hn3' : r n * S n = 0 := by
        simpa [r, hn1.isSelfAdjoint.star_eq, hSp.isSelfAdjoint.star_eq] using congrArg star hn3
      have hor : ∀ i < n, r i * r n = 0 ∧ r n * r i = 0 := fun i hi => by
        obtain ⟨hi1, -, hi3, -⟩ := hold i hi
        have h1 : r n * r i = 0 := by rw [← hi3, ← mul_assoc, hn3', zero_mul]
        exact ⟨by simpa [r, hn1.isSelfAdjoint.star_eq, hi1.isSelfAdjoint.star_eq]
          using congrArg star h1, h1⟩
      have hSucc : S (n + 1) = S n + r n := rfl
      refine ⟨by rw [hSucc]; exact add_mem hSM hn2.mem_right, ?_, fun i hi => ?_⟩
      · rw [hSucc]
        refine ⟨?_, hSp.isSelfAdjoint.add hn1.isSelfAdjoint⟩
        rw [IsIdempotentElem, add_mul, mul_add, mul_add, hn3', hSp.isIdempotentElem.eq,
          show S n * r n = 0 from hn3, show r n * r n = r n from hn1.isIdempotentElem.eq,
          add_zero, zero_add]
      rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi' | rfl
      · obtain ⟨hi1, hi2, hi3, hi4⟩ := hold i hi'
        refine ⟨hi1, hi2, by rw [hSucc, add_mul, hi3, (hor i hi').2, add_zero], fun j hj hij => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj' | rfl
        exacts [hi4 j hj' hij, (hor i hi').1]
      · refine ⟨hn1, hn2, ?_, fun j hj hij => ?_⟩
        · rw [hSucc, add_mul, show S i * r i = 0 from hn3,
            show r i * r i = r i from hn1.isIdempotentElem.eq, zero_add]
        · exact (hor j ((Nat.lt_succ_iff_lt_or_eq.1 hj).resolve_right (Ne.symm hij))).2
  rcases (Classical.em (∃ n, S n = (1 : H →L[ℂ] H))).symm with hterm | hterm
  · push Not at hterm
    have hall := fun n i (h : i < n) => (inv n fun k _ => hterm k).2.2 i h
    have h0 := hM.eq_zero_of_orthogonal_sequence r (fun n => (hall (n + 1) n n.lt_succ_self).1)
      (fun i j hij => (hall (i + j + 1) i (by omega)).2.2.2 j (by omega) hij)
      (fun n => ((hall (n + 1) n n.lt_succ_self).2.1.symm).trans
        (hall (n + 1) n n.lt_succ_self).1 (hall (n + 2) (n + 1) (by omega)).2.1)
    have h1 := (hall 1 0 one_pos).2.1.projLE hRp
    rw [h0] at h1
    exact absurd h1.eq_zero hR0
  obtain ⟨m, hlast, hfirst⟩ : ∃ m, S m = 1 ∧ ∀ k < m, S k ≠ 1 :=
    ⟨@Nat.find _ (Classical.decPred _) hterm, @Nat.find_spec _ (Classical.decPred _) hterm,
      fun _ hk => @Nat.find_min _ (Classical.decPred _) hterm _ hk⟩
  obtain ⟨-, -, hi⟩ := inv m hfirst
  refine ⟨m, ?_, fun i => r i, ⟨fun i => (hi i i.2).1, fun i j hij =>
    (hi i i.2).2.2.2 j j.2 fun h => hij (Fin.ext h), ?_, fun i j =>
      ((hi i i.2).2.1.symm).trans (hi i i.2).1 (hi j j.2).2.1⟩⟩
  · by_contra hlt
    have hm01 : m = 0 ∨ m = 1 := by omega
    rcases hm01 with h | h <;> rw [h] at hlast hi
    · exact zero_ne_one hlast
    · -- the identity is minimal
      rw [hS, Finset.sum_range_one] at hlast
      obtain ⟨x, hx, hxs⟩ := hns
      obtain ⟨e, heM, he, he0, he1⟩ := exists_isStarProjection_ne_zero_ne_one M hx hxs
      have hR1 : R = 1 := by
        have h2 : ProjEquiv M.toStarSubalgebra R 1 := hlast ▸ (hi 0 one_pos).2.1
        exact hM.eq_one_of_projLE (h2.symm.projLE (.one _))
      rcases hmin e heM he (by rw [hR1, one_mul]) with h' | h'
      exacts [he0 h', he1 (h'.trans hR1)]
  · rw [← hlast, hS, Fin.sum_univ_eq_sum_range]

end VonNeumannAlgebra
