import Canon.Lemmas.SharedLemmas.Switch.BraidConjugacy.Cycling
import Canon.Lemmas.Garside.SuperSummitConj

/-!
# The super summit set is swept out by conjugation with simple elements

Let `S`, `Δ` and `ℓ` satisfy the hypotheses `Garside.Summit.Hyp S Δ ℓ`. The super summit set of an
element is convex: if it contains `V` and the conjugate of `V` by a positive element `b`, then it
contains the conjugate of `V` by the head of `b`. Hence it is the
least set that contains one of its elements `V` and is closed under conjugation by simple elements
whenever the conjugate has the infimum and the supremum of `V` (`superSummitSet_eq_sInter`).
-/

namespace SharedLemmas.BraidConjugacy

open Garside Garside.Summit

variable {G : Type*} [Group G] {S : Set G} {Δ : G} {ℓ : G → ℤ}

/-- The head `x` of a positive element `z` is the greatest lower bound of `z` and `Δ` in the
prefix order of the group, and so are its translates: a common prefix of `g * z` and `g * Δ` is a
prefix of `g * x`. -/
theorem le_mul_head (h : Hyp S Δ ℓ) {z x g t : G} (hz : z ∈ Submonoid.closure S)
    (hx : IsHead (Submonoid.closure S) Δ z x) (htz : Le S t (g * z)) (htΔ : Le S t (g * Δ)) :
    Le S t (g * x) := by
  have e : ∀ y, Le S (g⁻¹ * t) y ↔ Le S t (g * y) := fun y => by
    rw [← le_mul_left_iff g, mul_inv_cancel_left]
  rw [← e] at htz htΔ ⊢
  obtain ⟨m, h1m, htm, hm⟩ := h.exists_join 1 (g⁻¹ * t)
  exact htm.trans (hx.2.2 m ⟨(one_le_iff m).1 h1m, hm Δ ((one_le_iff Δ).2 h.delta_mem) htΔ⟩
    (hm z ((one_le_iff z).2 hz) htz))

/-- Conjugation by a power of `Δ` does not change the supremum. -/
theorem sup_conj_zpow (h : Hyp S Δ ℓ) (V : G) (k : ℤ) :
    sup S Δ (Δ ^ k * V * (Δ ^ k)⁻¹) = sup S Δ V := by
  have e : (Δ ^ k * V * (Δ ^ k)⁻¹)⁻¹ = Δ ^ k * V⁻¹ * (Δ ^ k)⁻¹ := by group
  rw [sup_eq_neg_inf_inv h, sup_eq_neg_inf_inv h V, e, inf_conj_zpow h]

/-- **Convexity.** If an element `V` and its conjugate by a positive element `b` both have infimum
at least `r` and supremum at most `s`, then so has the conjugate of `V` by the head of `b`. -/
theorem bounds_conj_head (h : Hyp S Δ ℓ) {V b x : G} {r s : ℤ} (hb : b ∈ Submonoid.closure S)
    (hV : r ≤ inf S Δ V ∧ sup S Δ V ≤ s)
    (hbV : r ≤ inf S Δ (b⁻¹ * V * b) ∧ sup S Δ (b⁻¹ * V * b) ≤ s)
    (hx : IsHead (Submonoid.closure S) Δ b x) :
    r ≤ inf S Δ (x⁻¹ * V * x) ∧ sup S Δ (x⁻¹ * V * x) ≤ s := by
  have hΔinf := inf_conj_zpow h V (-1)
  have hΔsup := sup_conj_zpow h V (-1)
  rw [zpow_neg_one, inv_inv] at hΔinf hΔsup
  rw [← hΔinf, h.le_inf_iff, h.sup_le_iff] at hV
  rw [h.le_inf_iff, h.sup_le_iff] at hbV ⊢
  constructor
  · -- `x * Δ ^ r` is a prefix of `V * b` and of `V * Δ`
    have h₁ : Le S (x * Δ ^ r) (V * b) := by
      refine Le.trans ((h.le_mul_zpow_iff _ x b).2 hx.2.1) ?_
      simpa [Le, mul_assoc] using hbV.1
    have h₂ : Le S (x * Δ ^ r) (V * Δ) := by
      refine Le.trans ((h.le_mul_zpow_iff _ x Δ).2 hx.1.2) ?_
      simpa [Le, mul_assoc] using hV.1
    simpa [Le, mul_assoc] using le_mul_head h hb hx h₁ h₂
  · -- `V * x * Δ ^ (-s)` is a prefix of `b` and of `Δ`
    have e : ∀ y, Le S (V * x * Δ ^ (-s)) (1 * y) ↔ Le S (V * x) (y * Δ ^ s) := fun y => by
      rw [one_mul, ← h.le_mul_zpow_iff s, mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, mul_one]
    have h₁ : Le S (V * x) (b * Δ ^ s) := by
      refine Le.trans ((le_mul_left_iff V x b).2 hx.2.1) ?_
      simpa [Le, mul_assoc] using hbV.2
    have h₂ : Le S (V * x) (Δ * Δ ^ s) := by
      refine Le.trans ((le_mul_left_iff V x Δ).2 hx.1.2) ?_
      have := (hΔsup.trans_le (h.sup_le_iff.2 hV.2))
      simpa [Le, mul_assoc] using h.sup_le_iff.1 this
    have h₃ := (e x).1 (le_mul_head h hb hx ((e b).2 h₁) ((e Δ).2 h₂))
    simpa [Le, mul_assoc] using h₃

/-- Conjugation by a suitable positive power of `Δ` fixes a given element. -/
theorem exists_pow_conj_eq (h : Hyp S Δ ℓ) (X : G) :
    ∃ M : ℕ, 0 < M ∧ (Δ ^ M)⁻¹ * X * Δ ^ M = X := by
  have hf : ∀ (k : ℕ) (Y : G), (fun Y => Δ⁻¹ * Y * Δ)^[k] Y = (Δ ^ k)⁻¹ * Y * Δ ^ k := by
    intro k Y
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, pow_succ]
      group
  obtain ⟨j, hj, heq⟩ := exists_lt_iterate_eq h (f := fun Y => Δ⁻¹ * Y * Δ) (W := X)
    (fun Y => by
      have h₁ := inf_conj_zpow h Y (-1)
      have h₂ := sup_conj_zpow h Y (-1)
      rw [zpow_neg_one, inv_inv] at h₁ h₂
      exact ⟨h₁.ge, h₂.le⟩) le_rfl
  generalize Set.ncard _ = N at hj heq
  refine ⟨j - N, Nat.sub_pos_of_lt hj, ?_⟩
  have hpow : Δ ^ j = Δ ^ (j - N) * Δ ^ N := by rw [← pow_add, Nat.sub_add_cancel hj.le]
  rw [hf, hf, hpow] at heq
  have e : (Δ ^ (j - N) * Δ ^ N)⁻¹ * X * (Δ ^ (j - N) * Δ ^ N) =
      (Δ ^ N)⁻¹ * ((Δ ^ (j - N))⁻¹ * X * Δ ^ (j - N)) * Δ ^ N := by group
  rw [e] at heq
  exact (mul_left_cancel (mul_right_cancel heq)).symm

/-- Let a set `T` contain, with an element, each of its conjugates by simple elements that has
infimum at least `r` and supremum at most `s`. If `X` lies in `T`, and `X` and its conjugate by a
positive element `b` satisfy these bounds, then the conjugate lies in `T`. -/
theorem conj_mem_of_closed (h : Hyp S Δ ℓ) {r s : ℤ} {T : Set G}
    (hT : ∀ X ∈ T, ∀ t ∈ simples S Δ, r ≤ inf S Δ (t⁻¹ * X * t) → sup S Δ (t⁻¹ * X * t) ≤ s →
      t⁻¹ * X * t ∈ T) (n : ℕ) {X b : G} (hXT : X ∈ T) (hX : r ≤ inf S Δ X ∧ sup S Δ X ≤ s)
    (hb : b ∈ Submonoid.closure S) (hn : ℓ b < n)
    (hbX : r ≤ inf S Δ (b⁻¹ * X * b) ∧ sup S Δ (b⁻¹ * X * b) ≤ s) : b⁻¹ * X * b ∈ T := by
  induction n generalizing X b with
  | zero => exact absurd (h.len_nonneg hb).1 (not_le.2 (by simpa using hn))
  | succ n ih =>
    by_cases hb1 : b = 1
    · simpa [hb1] using hXT
    obtain ⟨x, hx⟩ := h.isGarside.exists_isHead hb
    have hxX := bounds_conj_head h hb hX hbX hx
    have hlen := h.isGarside.len_pos x hx.1.1 (h.isGarside.isHead_ne_one hx hb hb1)
    have e : (x⁻¹ * b)⁻¹ * (x⁻¹ * X * x) * (x⁻¹ * b) = b⁻¹ * X * b := by group
    rw [← e]
    exact ih (hT X hXT x hx.1 hxX.1 hxX.2) hxX hx.2.1
      (by rw [h.len_mul, h.len_inv]; push_cast at hn; linarith) (by rwa [e])

/-- **Bounded conjugates are connected by simple elements.** Let a set `T` contain, with an
element, each of its conjugates by simple elements that has infimum at least `r` and supremum at
most `s`. Then `T` contains, with an element that satisfies these bounds, each of its conjugates
that satisfies them. -/
theorem mem_of_closed_of_isConj (h : Hyp S Δ ℓ) {r s : ℤ} {T : Set G}
    (hT : ∀ X ∈ T, ∀ t ∈ simples S Δ, r ≤ inf S Δ (t⁻¹ * X * t) → sup S Δ (t⁻¹ * X * t) ≤ s →
      t⁻¹ * X * t ∈ T) {X Y : G} (hXT : X ∈ T) (hX : r ≤ inf S Δ X ∧ sup S Δ X ≤ s)
    (hY : r ≤ inf S Δ Y ∧ sup S Δ Y ≤ s) (hXY : IsConj X Y) : Y ∈ T := by
  obtain ⟨g, hg⟩ := isConj_iff.1 hXY
  -- a power of `Δ` that fixes `Y` and makes the conjugator positive
  obtain ⟨M, hM, hMY⟩ := exists_pow_conj_eq h Y
  obtain ⟨j, hj⟩ := h.exists_le_zpow g
  have hfix : (Δ ^ (M * j.toNat))⁻¹ * Y * Δ ^ (M * j.toNat) = Y := by
    induction j.toNat with
    | zero => simp
    | succ k ih =>
      have e : (Δ ^ (M * (k + 1)))⁻¹ * Y * Δ ^ (M * (k + 1)) =
          (Δ ^ M)⁻¹ * ((Δ ^ (M * k))⁻¹ * Y * Δ ^ (M * k)) * Δ ^ M := by
        rw [Nat.mul_succ, pow_add]
        group
      rw [e, ih, hMY]
  have hpos : g⁻¹ * Δ ^ (M * j.toNat) ∈ Submonoid.closure S := by
    have hle : j ≤ ((M * j.toNat : ℕ) : ℤ) :=
      (Int.self_le_toNat j).trans (by exact_mod_cast Nat.le_mul_of_pos_left _ hM)
    have := Le.trans hj (h.zpow_le_zpow hle)
    rwa [zpow_natCast] at this
  have e : (g⁻¹ * Δ ^ (M * j.toNat))⁻¹ * X * (g⁻¹ * Δ ^ (M * j.toNat)) = Y := by
    have : (g⁻¹ * Δ ^ (M * j.toNat))⁻¹ * X * (g⁻¹ * Δ ^ (M * j.toNat)) =
        (Δ ^ (M * j.toNat))⁻¹ * (g * X * g⁻¹) * Δ ^ (M * j.toNat) := by group
    rw [this, hg, hfix]
  rw [← e]
  exact conj_mem_of_closed h hT ((ℓ (g⁻¹ * Δ ^ (M * j.toNat))).toNat + 1) hXT hX hpos
    (by push_cast; linarith [Int.self_le_toNat (ℓ (g⁻¹ * Δ ^ (M * j.toNat)))]) (by rwa [e])

/-! ### The super summit set -/

/-- Two elements of one super summit set have the same infimum and the same supremum. -/
theorem bounds_eq_of_mem_superSummitSet {W V V' : G} (hV : V ∈ superSummitSet S Δ W)
    (hV' : V' ∈ superSummitSet S Δ W) : inf S Δ V = inf S Δ V' ∧ sup S Δ V = sup S Δ V' :=
  ⟨le_antisymm (hV'.2.1 V hV.1) (hV.2.1 V' hV'.1), le_antisymm (hV.2.2 V' hV'.1) (hV'.2.2 V hV.1)⟩

/-- **The super summit set is the least set that contains one of its elements `V` and is closed
under conjugation by simple elements** whenever the conjugate has the infimum and the supremum
of `V`. -/
theorem superSummitSet_eq_sInter (h : Hyp S Δ ℓ) {W V : G} (hV : V ∈ superSummitSet S Δ W) :
    superSummitSet S Δ W = ⋂₀ {T : Set G | V ∈ T ∧ ∀ X ∈ T, ∀ t ∈ simples S Δ,
      inf S Δ (t⁻¹ * X * t) = inf S Δ V → sup S Δ (t⁻¹ * X * t) = sup S Δ V →
        t⁻¹ * X * t ∈ T} := by
  have hconj : ∀ X t : G, IsConj X (t⁻¹ * X * t) := fun X t =>
    isConj_iff.2 ⟨t⁻¹, by rw [inv_inv]⟩
  refine Set.Subset.antisymm (fun V' hV' T hT => ?_)
    (Set.sInter_subset_of_mem ⟨hV, fun X hX t _ hinf hsup => ?_⟩)
  · obtain ⟨hinf, hsup⟩ := bounds_eq_of_mem_superSummitSet hV hV'
    refine (mem_of_closed_of_isConj h (r := inf S Δ V) (s := sup S Δ V)
      (T := {X | X ∈ T ∧ IsConj W X}) (fun X hX t ht h₁ h₂ => ?_) ⟨hT.1, hV.1⟩ ⟨le_rfl, le_rfl⟩
      ⟨hinf.le, hsup.ge⟩ (hV.1.symm.trans hV'.1)).1
    have hXt := hX.2.trans (hconj X t)
    exact ⟨hT.2 X hX.1 t ht (le_antisymm (hV.2.1 _ hXt) h₁) (le_antisymm h₂ (hV.2.2 _ hXt)), hXt⟩
  · exact ⟨hX.1.trans (hconj X t), fun V' hV' => (hV.2.1 V' hV').trans hinf.ge,
      fun V' hV' => hsup.le.trans (hV.2.2 V' hV')⟩

/-! ### The conjugacy criterion -/

/-- Two elements are conjugate exactly when an element of the super summit set of the first lies
in the super summit set of the second. -/
theorem isConj_iff_mem_superSummitSet {W V W' : G} (hW' : W' ∈ superSummitSet S Δ W) :
    IsConj W V ↔ W' ∈ superSummitSet S Δ V :=
  ⟨fun hconj => by rwa [superSummitSet_eq_of_isConj S Δ hconj], fun hV => hW'.1.trans hV.1.symm⟩

/-- Two elements whose super summit sets hold elements of different infimum or of different
supremum are not conjugate. -/
theorem not_isConj_of_inf_ne_or_sup_ne {W V W' V' : G} (hW' : W' ∈ superSummitSet S Δ W)
    (hV' : V' ∈ superSummitSet S Δ V) (hne : inf S Δ W' ≠ inf S Δ V' ∨ sup S Δ W' ≠ sup S Δ V') :
    ¬IsConj W V := fun hconj => by
  have := bounds_eq_of_mem_superSummitSet hW' (superSummitSet_eq_of_isConj S Δ hconj ▸ hV')
  tauto

end SharedLemmas.BraidConjugacy
