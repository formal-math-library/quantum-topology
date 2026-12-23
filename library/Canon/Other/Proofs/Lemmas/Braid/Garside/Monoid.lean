import Mathlib.Algebra.Group.Submonoid.Membership
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Set.Finite.Lemmas
import Mathlib.Algebra.Group.Commute.Basic

/-!
# Garside monoids

The properties of a Garside monoid used for braids, and their derivation from what is known of
the generators: how two generators factor in a common multiple, an anti-involution, and how the
generators sit under the Garside element.
-/

namespace Canon.Garside

variable {M : Type*} [Monoid M]

/-- The properties of a Garside monoid with Garside element `Δ` that are used for braids. -/
structure IsGarsideMonoid (Δ : M) : Prop where
  mul_left_cancel : ∀ a b c : M, a * b = a * c → b = c
  mul_right_cancel : ∀ a b c : M, b * a = c * a → b = c
  eq_one_of_mul_eq_one : ∀ a b : M, a * b = 1 → a = 1
  finite_dvd : ∀ a : M, {d | d ∣ a}.Finite
  exists_lcm : ∀ a b : M, ∃ m, a ∣ m ∧ b ∣ m ∧ ∀ c, a ∣ c → b ∣ c → m ∣ c
  exists_gcd : ∀ a b : M, ∃ d, d ∣ a ∧ d ∣ b ∧ ∀ c, c ∣ a → c ∣ b → c ∣ d
  exists_mul_eq_pow : ∀ a : M, ∃ (k : ℕ) (b : M), b * a = Δ ^ k
  exists_mul_eq : ∀ a : M, ∃ b, a * Δ = Δ * b
  exists_eq_mul : ∀ b : M, ∃ a, a * Δ = Δ * b

section Atoms

variable {α : Type*} {e : α → M} {θ : α → α → M} {ℓ : M → ℕ}

/-- An additive length vanishes at the identity. -/
theorem length_one (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) : ℓ 1 = 0 := by
  have := hℓ 1 1
  rw [one_mul] at this
  omega

/-- An element other than the identity begins with a generator. -/
theorem eq_one_or_atom_dvd (hgen : Submonoid.closure (Set.range e) = ⊤) (x : M) :
    x = 1 ∨ ∃ a y, x = e a * y := by
  induction x using Submonoid.induction_of_closure_eq_top_left hgen with
  | one => exact .inl rfl
  | mul_left x hx y _ =>
    obtain ⟨a, rfl⟩ := hx
    exact .inr ⟨a, y, rfl⟩

/-- A left divisor is no longer than what it divides. -/
theorem length_le_of_dvd (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) {x y : M} (h : x ∣ y) :
    ℓ x ≤ ℓ y := by
  obtain ⟨z, rfl⟩ := h
  rw [hℓ]
  omega

/-- Only the identity has length zero. -/
theorem eq_one_of_length_eq_zero (hgen : Submonoid.closure (Set.range e) = ⊤)
    (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (he : ∀ a, ℓ (e a) = 1) {x : M} (h : ℓ x = 0) :
    x = 1 := by
  obtain rfl | ⟨a, y, rfl⟩ := eq_one_or_atom_dvd hgen x
  · rfl
  · rw [hℓ, he] at h
    omega

/-- For finitely many generators there are finitely many elements of bounded length. -/
theorem finite_length_le [Finite α] (hgen : Submonoid.closure (Set.range e) = ⊤)
    (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (he : ∀ a, ℓ (e a) = 1) (n : ℕ) :
    {x | ℓ x ≤ n}.Finite := by
  induction n with
  | zero =>
    refine (Set.finite_singleton (1 : M)).subset fun x hx => ?_
    exact eq_one_of_length_eq_zero hgen hℓ he (Nat.le_zero.1 hx)
  | succ n ih =>
    refine ((Set.finite_singleton (1 : M)).union
      (Set.Finite.image2 (fun a y => e a * y) Set.finite_univ ih)).subset fun x hx => ?_
    obtain rfl | ⟨a, y, rfl⟩ := eq_one_or_atom_dvd hgen x
    · exact .inl rfl
    · refine .inr ⟨a, trivial, y, ?_, rfl⟩
      simp only [Set.mem_ofPred_eq, hℓ, he] at hx ⊢
      omega

/-- Two elements with a common right multiple have a least one. -/
theorem exists_lcm_of_common (hgen : Submonoid.closure (Set.range e) = ⊤)
    (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (he : ∀ a, ℓ (e a) = 1)
    (hrel : ∀ a b, e a * θ a b = e b * θ b a)
    (hatom : ∀ a b X Y, e a * X = e b * Y → ∃ W, X = θ a b * W ∧ Y = θ b a * W)
    (hcancel : ∀ a b c : M, a * b = a * c → b = c) :
    ∀ (n : ℕ) (a b c : M), ℓ c ≤ n → a ∣ c → b ∣ c →
      ∃ m, a ∣ m ∧ b ∣ m ∧ ∀ d, a ∣ d → b ∣ d → m ∣ d := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n IH =>
    intro a b c hn hac hbc
    obtain rfl | ⟨s, a', rfl⟩ := eq_one_or_atom_dvd hgen a
    · exact ⟨b, one_dvd b, dvd_refl b, fun d _ h => h⟩
    obtain rfl | ⟨t, b', rfl⟩ := eq_one_or_atom_dvd hgen b
    · exact ⟨_, dvd_refl _, one_dvd _, fun d h _ => h⟩
    obtain ⟨u, hu⟩ := hac
    obtain ⟨v, hv⟩ := hbc
    obtain ⟨W, hW, hW'⟩ := hatom s t (a' * u) (b' * v) (by rw [← mul_assoc, ← hu, hv, mul_assoc])
    have hc : ℓ c = 1 + ℓ (a' * u) := by rw [hu, mul_assoc, hℓ, he]
    have hc' : ℓ c = 1 + ℓ (b' * v) := by rw [hv, mul_assoc, hℓ, he]
    obtain ⟨m₁, ha₁, ⟨p, rfl⟩, h₁⟩ :=
      IH (ℓ (a' * u)) (by omega) a' (θ s t) (a' * u) le_rfl (dvd_mul_right ..) ⟨W, hW⟩
    obtain ⟨m₂, hb₂, ⟨q, rfl⟩, h₂⟩ :=
      IH (ℓ (b' * v)) (by omega) b' (θ t s) (b' * v) le_rfl (dvd_mul_right ..) ⟨W, hW'⟩
    obtain ⟨p', hp⟩ := h₁ _ (dvd_mul_right a' u) ⟨W, hW⟩
    obtain ⟨q', hq⟩ := h₂ _ (dvd_mul_right b' v) ⟨W, hW'⟩
    have hp' : p ∣ W := ⟨p', hcancel (θ s t) _ _ (by rw [← hW, hp, mul_assoc])⟩
    have hq' : q ∣ W := ⟨q', hcancel (θ t s) _ _ (by rw [← hW', hq, mul_assoc])⟩
    have hWlen : ℓ W ≤ ℓ (a' * u) := by rw [hW, hℓ (θ s t)]; omega
    obtain ⟨r, hpr, hqr, hr⟩ := IH (ℓ W) (by omega) p q W le_rfl hp' hq'
    refine ⟨e s * (θ s t * r), ?_, ?_, fun d had hbd => ?_⟩
    · exact mul_dvd_mul_left _ (dvd_trans ha₁ (mul_dvd_mul_left _ hpr))
    · rw [← mul_assoc, hrel, mul_assoc]
      exact mul_dvd_mul_left _ (dvd_trans hb₂ (mul_dvd_mul_left _ hqr))
    · obtain ⟨u', hu'⟩ := had
      obtain ⟨v', hv'⟩ := hbd
      obtain ⟨W', hX, hY⟩ :=
        hatom s t (a' * u') (b' * v') (by rw [← mul_assoc, ← hu', hv', mul_assoc])
      obtain ⟨p'', hp''⟩ := h₁ _ (dvd_mul_right a' u') ⟨W', hX⟩
      obtain ⟨q'', hq''⟩ := h₂ _ (dvd_mul_right b' v') ⟨W', hY⟩
      rw [hu', mul_assoc, hX]
      refine mul_dvd_mul_left _ (mul_dvd_mul_left _ (hr W' ⟨p'', ?_⟩ ⟨q'', ?_⟩))
      · exact hcancel (θ s t) _ _ (by rw [← hX, hp'', mul_assoc])
      · exact hcancel (θ t s) _ _ (by rw [← hY, hq'', mul_assoc])

/-- A monoid whose generators factor in common multiples as complements, with an anti-involution,
and whose generators left divide `Δ` and are permuted by it, is a Garside monoid. -/
theorem IsGarsideMonoid.of_atoms [Finite α] {Δ : M}
    (hgen : Submonoid.closure (Set.range e) = ⊤)
    (hℓ : ∀ x y, ℓ (x * y) = ℓ x + ℓ y) (he : ∀ a, ℓ (e a) = 1)
    (hrel : ∀ a b, e a * θ a b = e b * θ b a)
    (hatom : ∀ a b X Y, e a * X = e b * Y → ∃ W, X = θ a b * W ∧ Y = θ b a * W)
    (rev : M → M) (hrev : ∀ x y, rev (x * y) = rev y * rev x) (hrev' : ∀ x, rev (rev x) = x)
    (hdvd : ∀ a, e a ∣ Δ) (τ : α → α) (hτ : Function.Surjective τ)
    (hconj : ∀ a, e a * Δ = Δ * e (τ a)) : IsGarsideMonoid Δ := by
  have hleft : ∀ a b c : M, a * b = a * c → b = c := by
    intro a
    induction a using Submonoid.induction_of_closure_eq_top_left hgen with
    | one => simp
    | mul_left x hx y ih =>
      obtain ⟨s, rfl⟩ := hx
      intro b c h
      rw [mul_assoc, mul_assoc] at h
      obtain ⟨W, hW, hW'⟩ := hatom s s _ _ h
      exact ih b c (hW.trans hW'.symm)
  have hright : ∀ a b c : M, b * a = c * a → b = c := fun a b c h => by
    have := hleft (rev a) (rev b) (rev c) (by rw [← hrev, ← hrev, h])
    rw [← hrev' b, this, hrev']
  have hmul : ∀ a : M, ∃ b, a * Δ = Δ * b := by
    intro a
    induction a using Submonoid.induction_of_closure_eq_top_left hgen with
    | one => exact ⟨1, by simp⟩
    | mul_left x hx y ih =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨b, hb⟩ := ih
      exact ⟨e (τ s) * b, by rw [mul_assoc, hb, ← mul_assoc, hconj, mul_assoc]⟩
  have hmul' : ∀ b : M, ∃ a, a * Δ = Δ * b := by
    intro b
    induction b using Submonoid.induction_of_closure_eq_top_left hgen with
    | one => exact ⟨1, by simp⟩
    | mul_left x hx y ih =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨r, rfl⟩ := hτ s
      obtain ⟨a, ha⟩ := ih
      exact ⟨e r * a, by rw [mul_assoc, ha, ← mul_assoc, hconj, mul_assoc]⟩
  have hmulpow : ∀ (k : ℕ) (b : M), ∃ a, a * Δ ^ k = Δ ^ k * b := by
    intro k
    induction k with
    | zero => exact fun b => ⟨b, by simp⟩
    | succ k ih =>
      intro b
      obtain ⟨c, hc⟩ := ih b
      obtain ⟨d, hd⟩ := hmul' c
      refine ⟨d, ?_⟩
      rw [pow_succ', ← mul_assoc, hd, mul_assoc, hc, mul_assoc]
  have hdvdpow : ∀ a : M, ∃ k : ℕ, a ∣ Δ ^ k := by
    intro a
    induction a using Submonoid.induction_of_closure_eq_top_left hgen with
    | one => exact ⟨0, one_dvd _⟩
    | mul_left x hx y ih =>
      obtain ⟨s, rfl⟩ := hx
      obtain ⟨k, c, hc⟩ := ih
      obtain ⟨d, hd⟩ := hdvd (τ^[k] s)
      have hs : ∀ j : ℕ, e s * Δ ^ j = Δ ^ j * e (τ^[j] s) := by
        intro j
        induction j with
        | zero => simp
        | succ j ihj =>
          rw [pow_succ, ← mul_assoc, ihj, mul_assoc, hconj, Function.iterate_succ_apply',
            ← mul_assoc]
      refine ⟨k + 1, c * d, ?_⟩
      rw [pow_succ, mul_assoc, ← mul_assoc y, ← hc, ← mul_assoc, hs, mul_assoc, ← hd]
  have hlcm := exists_lcm_of_common hgen hℓ he hrel hatom hleft
  refine ⟨hleft, hright, fun a b h => ?_, fun a => ?_, fun a b => ?_, fun a b => ?_,
    fun a => ?_, hmul, hmul'⟩
  · exact eq_one_of_length_eq_zero hgen hℓ he
      (by have := congrArg ℓ h; rw [hℓ, length_one hℓ] at this; omega)
  · exact (finite_length_le hgen hℓ he (ℓ a)).subset fun d hd => length_le_of_dvd hℓ hd
  · obtain ⟨i, u, hu⟩ := hdvdpow a
    obtain ⟨j, v, hv⟩ := hdvdpow b
    have h : ∀ k l : ℕ, Δ ^ k ∣ Δ ^ (k + l) := fun k l => ⟨Δ ^ l, pow_add Δ k l⟩
    exact hlcm _ a b (Δ ^ (i + j)) le_rfl (dvd_trans ⟨u, hu⟩ (h i j))
      (dvd_trans ⟨v, hv⟩ (Nat.add_comm i j ▸ h j i))
  · have hfin : {d | d ∣ a ∧ d ∣ b}.Finite :=
      (finite_length_le hgen hℓ he (ℓ a)).subset fun d hd => length_le_of_dvd hℓ hd.1
    obtain ⟨D, ⟨hDa, hDb⟩, hmax⟩ :=
      Set.exists_max_image _ ℓ hfin ⟨1, one_dvd a, one_dvd b⟩
    refine ⟨D, hDa, hDb, fun c hca hcb => ?_⟩
    obtain ⟨m, hDm, hcm, hm⟩ := hlcm _ D c a le_rfl hDa hca
    obtain ⟨r, rfl⟩ := hDm
    have := hmax _ ⟨hm a hDa hca, hm b hDb hcb⟩
    rw [hℓ] at this
    rwa [eq_one_of_length_eq_zero hgen hℓ he (x := r) (by omega), mul_one] at hcm
  · obtain ⟨k, c, hc⟩ := hdvdpow a
    obtain ⟨y, hy⟩ := hmulpow k c
    exact ⟨k, y, hright c _ _ (by rw [mul_assoc, ← hc, hy])⟩

end Atoms

end Canon.Garside
