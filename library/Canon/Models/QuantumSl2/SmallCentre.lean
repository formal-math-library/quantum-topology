import Canon.Models.QuantumSl2.SmallWeightBasis

/-!
# The centre of the small quantum group in Harish-Chandra coordinates

An element of weight zero of `u_q(sl₂)` is `∑ p a h F ^ a π_h E ^ a`. It is central exactly when
`p a (h - 2) + [a+1][h-a] p (a+1) h = p a h` for `a + 1 < ℓ`. Products of central elements are
convolutions of the coefficients, the leading coefficient `p 0` is invariant under
`h ↦ -2 - h`, and two central elements with vanishing leading coefficient multiply to `0`.
-/

noncomputable section

open UqSl2

namespace HenningsSmall

variable {k : Type*} [Field k] {q : kˣ} {ℓ : ℕ} [NeZero ℓ]

variable (q) in
/-- The element `∑_{a,h} p a h F ^ a π_h E ^ a` of weight zero. -/
def weightZeroElt (p : ℕ → ZMod ℓ → k) : SmallU q ℓ :=
  ∑ a ∈ Finset.range ℓ, ∑ h : ZMod ℓ, p a h • weightMon q a h a

variable (q) in
/-- The recursion satisfied by the coefficients of a central element. -/
def IsHarishChandra (p : ℕ → ZMod ℓ → k) : Prop :=
  ∀ a : ℕ, a + 1 < ℓ → ∀ h : ZMod ℓ,
    p a (h - 2) +
      quantumNumber q ((a : ZMod ℓ) + 1) * quantumNumber q (h - (a : ZMod ℓ)) * p (a + 1) h =
        p a h

/-- The convolution giving the coefficients of a product of central elements. -/
def hcMul (p p' : ℕ → ZMod ℓ → k) (n : ℕ) (h : ZMod ℓ) : k :=
  ∑ a ∈ Finset.range (n + 1), p a h * p' (n - a) (h - 2 * (a : ZMod ℓ))

omit [NeZero ℓ] in
/-- A residue below `ℓ` determines a natural number in a window of width `ℓ`. -/
theorem eq_of_natCast_eq {x a : ℕ} (ha : a < ℓ) (hx : x < a + ℓ)
    (h : (x : ZMod ℓ) = (a : ZMod ℓ)) : x = a := by
  have h' := (ZMod.natCast_eq_natCast_iff' x a ℓ).1 h
  rw [Nat.mod_eq_of_lt ha] at h'
  rcases Nat.lt_or_ge x ℓ with hl | hl
  · rwa [Nat.mod_eq_of_lt hl] at h'
  · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at h'
    omega

variable [IsSmallRoot q ℓ]

/-- `E (F ^ a π_h E ^ c)`, uniformly in `a`. -/
theorem E_mul_weightMon (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (a : ℕ) (h : ZMod ℓ)
    (c : ℕ) :
    (toSmall q ℓ (gen Gen.E)) * weightMon q a h c = weightMon q a (h + 2) (c + 1) +
      (quantumNumber q (a : ZMod ℓ) * quantumNumber q (h - (a : ZMod ℓ) + 1)) •
        weightMon q (a - 1) h c := by
  cases a with
  | zero => simp [E_mul_weightMon_zero hζ.pow_eq_one]
  | succ a =>
    rw [E_mul_weightMon_succ hζ hℓ, Nat.add_sub_cancel]
    congr 3 <;> push_cast <;> ring_nf

/-- `(F ^ a π_h E ^ c) F`, uniformly in `c`. -/
theorem weightMon_mul_F (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ) (a : ℕ) (h : ZMod ℓ)
    (c : ℕ) :
    weightMon q a h c * (toSmall q ℓ (gen Gen.F)) = weightMon q (a + 1) (h + 2) c +
      (quantumNumber q (c : ZMod ℓ) * quantumNumber q (h - (c : ZMod ℓ) + 1)) •
        weightMon q a h (c - 1) := by
  cases c with
  | zero => simp [weightMon_zero_mul_F hζ.pow_eq_one]
  | succ c =>
    rw [weightMon_succ_mul_F hζ hℓ, Nat.add_sub_cancel]
    congr 3 <;> push_cast <;> ring_nf

/-- The coordinates of an element of weight zero. -/
theorem weightCoeff_weightZeroElt (hζ : IsPrimitiveRoot (q : k) ℓ) (p : ℕ → ZMod ℓ → k)
    {a c : ℕ} (ha : a < ℓ) (hc : c < ℓ) (h : ZMod ℓ) :
    weightCoeff hζ a h c (weightZeroElt q p) = if a = c then p a h else 0 := by
  simp only [weightZeroElt, map_sum, map_smul, weightCoeff_weightMon hζ ha hc, smul_eq_mul,
    mul_ite, mul_one, mul_zero]
  rw [Finset.sum_eq_single a]
  · split_ifs with e <;> simp [e]
  · intro b _ hb; simp [hb]
  · intro h'; exact absurd (Finset.mem_range.2 ha) h'

omit [IsSmallRoot q ℓ] in
/-- Equal coefficients give equal elements of weight zero. -/
theorem weightZeroElt_congr {p p' : ℕ → ZMod ℓ → k}
    (h : ∀ a < ℓ, ∀ g, p a g = p' a g) : weightZeroElt q p = weightZeroElt q p' :=
  Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun g _ => by
    rw [h a (Finset.mem_range.1 ha) g]

/-- An element commuting with `K` has weight zero. -/
theorem eq_weightZeroElt_of_commute (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ)
    {z : SmallU q ℓ} (hz : Commute (toSmall q ℓ (gen Gen.K)) z) :
    z = weightZeroElt q fun a h => weightCoeff hζ a h a z := by
  refine weightCoeff_ext hζ fun a h c ha hc => ?_
  rw [weightCoeff_weightZeroElt hζ _ ha hc]
  split_ifs with hac
  · rw [hac]
  · have hl : weightCoeff hζ a h c ((toSmall q ℓ (gen Gen.K)) * z) =
        rootExp q (h - 2 * (a : ZMod ℓ)) * weightCoeff hζ a h c z := by
      conv_lhs => rw [← sum_weightCoeff_smul hζ z]
      simp only [Finset.mul_sum, mul_smul_comm, K_mul_weightMon hζ.pow_eq_one, map_sum, map_smul,
        weightCoeff_weightMon hζ ha hc, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_eq_single (⟨a, ha⟩, h, ⟨c, hc⟩)]
      · simp [mul_comm]
      · intro σ hσ
        rw [if_neg fun e => hσ ?_]
        exact Prod.ext (Fin.ext e.1) (Prod.ext e.2.1 (Fin.ext e.2.2))
    have hr : weightCoeff hζ a h c (z * (toSmall q ℓ (gen Gen.K))) =
        rootExp q (h - 2 * (c : ZMod ℓ)) * weightCoeff hζ a h c z := by
      conv_lhs => rw [← sum_weightCoeff_smul hζ z]
      simp only [Finset.sum_mul, smul_mul_assoc, weightMon_mul_K hζ.pow_eq_one, map_sum, map_smul,
        weightCoeff_weightMon hζ ha hc, smul_eq_mul, mul_ite, mul_one, mul_zero]
      rw [Fintype.sum_eq_single (⟨a, ha⟩, h, ⟨c, hc⟩)]
      · simp [mul_comm]
      · intro σ hσ
        rw [if_neg fun e => hσ ?_]
        exact Prod.ext (Fin.ext e.1) (Prod.ext e.2.1 (Fin.ext e.2.2))
    rw [hz.eq] at hl
    have e := hl.symm.trans hr
    by_contra h0
    have e' := mul_right_cancel₀ h0 e
    refine hac (eq_of_natCast_eq hc (by omega) ?_)
    have e2 : rootExp q ((h - 2 * (a : ZMod ℓ)) - (h - 2 * (c : ZMod ℓ))) = 1 := by
      rw [rootExp_sub hζ.pow_eq_one, e', mul_inv_cancel₀ (rootExp_ne_zero _)]
    have e3 := (rootExp_eq_one_iff hζ).1 e2
    have e4 : (2 : ZMod ℓ) * ((c : ZMod ℓ) - (a : ZMod ℓ)) = 0 := by rw [← e3]; ring
    exact (sub_eq_zero.1 ((isUnit_two hodd).mul_right_eq_zero.1 e4)).symm

/-- The coordinates of `E z` for `z` of weight zero. -/
theorem weightCoeff_E_mul (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ)
    (p : ℕ → ZMod ℓ → k) {a c : ℕ} (ha : a < ℓ) (hc : c < ℓ) (h : ZMod ℓ) :
    weightCoeff hζ a h c ((toSmall q ℓ (gen Gen.E)) * weightZeroElt q p) = if c = a +
      1 then p a (h - 2) +
      quantumNumber q ((a : ZMod ℓ) + 1) * quantumNumber q (h - (a : ZMod ℓ)) * p (a + 1) h
      else 0 := by
  simp only [weightZeroElt, Finset.mul_sum, mul_smul_comm, E_mul_weightMon hζ hℓ, map_sum,
    map_add, map_smul, weightCoeff_weightMon hζ ha hc, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have h1 : ∑ b ∈ Finset.range ℓ, ∑ g : ZMod ℓ,
      p b g * (if b = a ∧ g + 2 = h ∧ b + 1 = c then 1 else 0) =
        if c = a + 1 then p a (h - 2) else 0 := by
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun h' => absurd (Finset.mem_range.2 ha) h'),
      Fintype.sum_eq_single (h - 2) (fun g hg => by
        rw [if_neg (fun e => hg (eq_sub_of_add_eq e.2.1)), mul_zero])]
    simp [eq_comm]
  have h2 : ∑ b ∈ Finset.range ℓ, ∑ g : ZMod ℓ,
      p b g * (quantumNumber q (b : ZMod ℓ) * quantumNumber q (g - (b : ZMod ℓ) + 1) *
        (if b - 1 = a ∧ g = h ∧ b = c then 1 else 0)) =
      if c = a + 1 then
        quantumNumber q ((a : ZMod ℓ) + 1) * quantumNumber q (h - (a : ZMod ℓ)) * p (a + 1) h
      else 0 := by
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb])
      (fun h' => absurd (Finset.mem_range.2 hc) h'),
      Fintype.sum_eq_single h (fun g hg => by simp [hg])]
    rcases Nat.eq_zero_or_pos c with rfl | hc0
    · simp
    · by_cases e : c = a + 1
      · subst e
        simp only [Nat.add_sub_cancel, true_and, if_true, Nat.cast_add, Nat.cast_one]
        rw [show h - ((a : ZMod ℓ) + 1) + 1 = h - (a : ZMod ℓ) by ring, mul_one, mul_comm]
      · rw [if_neg e, if_neg (fun e' => e (by omega))]
        simp
  rw [h1, h2]
  split_ifs <;> simp

/-- The coordinates of `z E` for `z` of weight zero. -/
theorem weightCoeff_mul_E (hζ : IsPrimitiveRoot (q : k) ℓ) (p : ℕ → ZMod ℓ → k) {a c : ℕ}
    (ha : a < ℓ) (hc : c < ℓ) (h : ZMod ℓ) :
    weightCoeff hζ a h c (weightZeroElt q p * (toSmall q ℓ (gen Gen.E))) = if c = a +
      1 then p a h else 0 := by
  simp only [weightZeroElt, Finset.sum_mul, smul_mul_assoc, weightMon_mul_E, map_sum, map_smul,
    weightCoeff_weightMon hζ ha hc, smul_eq_mul]
  rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
    (fun h' => absurd (Finset.mem_range.2 ha) h'),
    Fintype.sum_eq_single h (fun g hg => by simp [hg])]
  simp [eq_comm]

/-- The coordinates of `z F` for `z` of weight zero. -/
theorem weightCoeff_mul_F (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ)
    (p : ℕ → ZMod ℓ → k) {a c : ℕ} (ha : a < ℓ) (hc : c < ℓ) (h : ZMod ℓ) :
    weightCoeff hζ a h c (weightZeroElt q p * (toSmall q ℓ (gen Gen.F))) = if a = c +
      1 then p c (h - 2) +
      quantumNumber q ((c : ZMod ℓ) + 1) * quantumNumber q (h - (c : ZMod ℓ)) * p (c + 1) h
      else 0 := by
  simp only [weightZeroElt, Finset.sum_mul, smul_mul_assoc, weightMon_mul_F hζ hℓ, map_sum,
    map_add, map_smul, weightCoeff_weightMon hζ ha hc, smul_eq_mul, mul_add,
    Finset.sum_add_distrib]
  have h1 : ∑ b ∈ Finset.range ℓ, ∑ g : ZMod ℓ,
      p b g * (if b + 1 = a ∧ g + 2 = h ∧ b = c then 1 else 0) =
        if a = c + 1 then p c (h - 2) else 0 := by
    rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb])
      (fun h' => absurd (Finset.mem_range.2 hc) h'),
      Fintype.sum_eq_single (h - 2) (fun g hg => by
        rw [if_neg (fun e => hg (eq_sub_of_add_eq e.2.1)), mul_zero])]
    simp [eq_comm]
  have h2 : ∑ b ∈ Finset.range ℓ, ∑ g : ZMod ℓ,
      p b g * (quantumNumber q (b : ZMod ℓ) * quantumNumber q (g - (b : ZMod ℓ) + 1) *
        (if b = a ∧ g = h ∧ b - 1 = c then 1 else 0)) =
      if a = c + 1 then
        quantumNumber q ((c : ZMod ℓ) + 1) * quantumNumber q (h - (c : ZMod ℓ)) * p (c + 1) h
      else 0 := by
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb])
      (fun h' => absurd (Finset.mem_range.2 ha) h'),
      Fintype.sum_eq_single h (fun g hg => by simp [hg])]
    rcases Nat.eq_zero_or_pos a with rfl | ha0
    · simp
    · by_cases e : a = c + 1
      · subst e
        simp only [Nat.add_sub_cancel, and_true, if_true, Nat.cast_add, Nat.cast_one]
        rw [show h - ((c : ZMod ℓ) + 1) + 1 = h - (c : ZMod ℓ) by ring, mul_one, mul_comm]
      · rw [if_neg e, if_neg (fun e' => e (by omega))]
        simp
  rw [h1, h2]
  split_ifs <;> simp

/-- The coordinates of `F z` for `z` of weight zero. -/
theorem weightCoeff_F_mul (hζ : IsPrimitiveRoot (q : k) ℓ) (p : ℕ → ZMod ℓ → k) {a c : ℕ}
    (ha : a < ℓ) (hc : c < ℓ) (h : ZMod ℓ) :
    weightCoeff hζ a h c ((toSmall q ℓ (gen Gen.F)) * weightZeroElt q p) = if a = c +
      1 then p c h else 0 := by
  simp only [weightZeroElt, Finset.mul_sum, mul_smul_comm, F_mul_weightMon, map_sum, map_smul,
    weightCoeff_weightMon hζ ha hc, smul_eq_mul]
  rw [Finset.sum_eq_single c (fun b _ hb => by simp [hb])
    (fun h' => absurd (Finset.mem_range.2 hc) h'),
    Fintype.sum_eq_single h (fun g hg => by simp [hg])]
  simp [eq_comm]

/-- The coefficients of an element commuting with `E` satisfy the recursion. -/
theorem IsHarishChandra.of_commute (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ)
    {p : ℕ → ZMod ℓ → k} (hp : Commute (toSmall q ℓ (gen Gen.E)) (weightZeroElt q p)) :
      IsHarishChandra q p := by
  intro a ha h
  have e := congrArg (weightCoeff hζ a h (a + 1)) hp.eq
  rwa [weightCoeff_E_mul hζ hℓ _ (by omega) ha, weightCoeff_mul_E hζ _ (by omega) ha, if_pos rfl,
    if_pos rfl] at e

/-- An element of weight zero whose coefficients satisfy the recursion is central. -/
theorem IsHarishChandra.commute (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ)
    {p : ℕ → ZMod ℓ → k} (hp : IsHarishChandra q p) (x : SmallU q ℓ) :
    Commute (weightZeroElt q p) x := by
  have hK : Commute (weightZeroElt q p) (toSmall q ℓ (gen Gen.K)) := by
    simp only [Commute, SemiconjBy, weightZeroElt, Finset.sum_mul, Finset.mul_sum, smul_mul_assoc,
      mul_smul_comm, K_mul_weightMon hζ.pow_eq_one, weightMon_mul_K hζ.pow_eq_one]
  refine SmallDrinfeld.commute_small_of_gen (fun g => ?_) x
  cases g with
  | E =>
    refine (weightCoeff_ext hζ fun a h c ha hc => ?_).symm
    rw [weightCoeff_E_mul hζ hℓ _ ha hc, weightCoeff_mul_E hζ _ ha hc]
    split_ifs with e
    · exact hp a (e ▸ hc) h
    · rfl
  | F =>
    refine weightCoeff_ext hζ fun a h c ha hc => ?_
    rw [weightCoeff_mul_F hζ hℓ _ ha hc, weightCoeff_F_mul hζ _ ha hc]
    split_ifs with e
    · exact hp c (e ▸ ha) h
    · rfl
  | K => exact hK
  | Kinv => exact SmallDrinfeld.commute_K_of_Kinv hK

/-- A central element is given by coefficients satisfying the recursion. -/
theorem exists_isHarishChandra (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {z : SmallU q ℓ} (hz : ∀ x, Commute z x) :
    ∃ p, IsHarishChandra q p ∧ z = weightZeroElt q p := by
  refine ⟨_, ?_, eq_weightZeroElt_of_commute hζ hodd (hz _).symm⟩
  refine IsHarishChandra.of_commute hζ hℓ ?_
  rw [← eq_weightZeroElt_of_commute hζ hodd (hz _).symm]
  exact (hz _).symm

omit [IsSmallRoot q ℓ] in
/-- Right multiplication of an element of weight zero by `π_g`. -/
theorem weightZeroElt_mul_weightIdem (hζ : IsPrimitiveRoot (q : k) ℓ) (p : ℕ → ZMod ℓ → k)
    (g : ZMod ℓ) :
    weightZeroElt q p * weightIdem q g = ∑ a ∈ Finset.range ℓ,
      p a (g + 2 * (a : ZMod ℓ)) • weightMon q a (g + 2 * (a : ZMod ℓ)) a := by
  rw [weightZeroElt, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_mul, Fintype.sum_eq_single (g + 2 * (a : ZMod ℓ))]
  · rw [smul_mul_assoc, weightMon, mul_assoc, E_pow_mul_weightIdem hζ.pow_eq_one, ← mul_assoc,
      mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ a), weightIdem_mul_weightIdem hζ, if_pos rfl]
  · intro h hh
    rw [smul_mul_assoc, weightMon, mul_assoc, E_pow_mul_weightIdem hζ.pow_eq_one, ← mul_assoc,
      mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ a), weightIdem_mul_weightIdem hζ, if_neg hh]
    simp

/-- The product of central elements has the convolution as coefficients. -/
theorem weightZeroElt_mul (hζ : IsPrimitiveRoot (q : k) ℓ) {p p' : ℕ → ZMod ℓ → k}
    (hp : ∀ x, Commute (weightZeroElt q p) x) :
    weightZeroElt q p * weightZeroElt q p' = weightZeroElt q (hcMul p p') := by
  have e : ∀ b g, weightZeroElt q p * weightMon q b g b = ∑ a ∈ Finset.range ℓ,
      p a (g + 2 * (a : ZMod ℓ)) • weightMon q (b + a) (g + 2 * (a : ZMod ℓ)) (a + b) := by
    intro b g
    rw [weightMon, ← mul_assoc, ← mul_assoc, (hp _).eq, mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ b),
      weightZeroElt_mul_weightIdem hζ, Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [weightMon, mul_smul_comm, smul_mul_assoc, pow_add, mul_assoc]
  refine weightCoeff_ext hζ fun n h c hn hc => ?_
  conv_lhs => enter [2, 2]; rw [weightZeroElt]
  simp only [Finset.mul_sum, mul_smul_comm, e, map_sum, map_smul,
    weightCoeff_weightMon hζ hn hc, smul_eq_mul]
  rw [weightCoeff_weightZeroElt hζ _ hn hc]
  split_ifs with hnc
  · subst hnc
    have key : ∀ b ∈ Finset.range ℓ, ∑ g : ZMod ℓ, ∑ a ∈ Finset.range ℓ,
        p' b g * (p a (g + 2 * (a : ZMod ℓ)) *
          if b + a = n ∧ g + 2 * (a : ZMod ℓ) = h ∧ a + b = n then 1 else 0) =
        if b ≤ n then p (n - b) h * p' b (h - 2 * ((n - b : ℕ) : ZMod ℓ)) else 0 := by
      intro b hb
      rw [Finset.sum_comm]
      split_ifs with hbn
      · rw [Finset.sum_eq_single (n - b) (fun a _ ha => Finset.sum_eq_zero fun g _ => by
          rw [if_neg (fun e => ha (by omega)), mul_zero, mul_zero])
          (fun h' => absurd (Finset.mem_range.2 (by omega)) h'),
          Fintype.sum_eq_single (h - 2 * ((n - b : ℕ) : ZMod ℓ)) (fun g hg => by
            rw [if_neg (fun e => hg (eq_sub_of_add_eq e.2.1)), mul_zero, mul_zero])]
        rw [sub_add_cancel, if_pos ⟨by omega, rfl, by omega⟩]; ring
      · exact Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun g _ => by
          rw [if_neg (fun e => hbn (by omega)), mul_zero, mul_zero]
    rw [Finset.sum_congr rfl key, ← Finset.sum_filter,
      show (Finset.range ℓ).filter (fun b => b ≤ n) = Finset.range (n + 1) by
        ext b; simp; omega, ← Finset.sum_range_reflect, hcMul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mem_range] at ha
    rw [show n - (n + 1 - 1 - a) = a by omega, show n + 1 - 1 - a = n - a by omega]
  · refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun g _ => ?_
    exact Finset.sum_eq_zero fun a _ => by
      rw [if_neg (fun e => hnc (by omega)), mul_zero, mul_zero]

omit [IsSmallRoot q ℓ] in
/-- A central element with leading coefficient `0` is supported on short weight intervals. -/
theorem IsHarishChandra.support (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {p : ℕ → ZMod ℓ → k} (hp : IsHarishChandra q p) (h0 : ∀ h, p 0 h = 0) :
    ∀ a, 1 ≤ a → a < ℓ → ∀ h, p a h ≠ 0 → ∃ x : ℕ, x + 2 ≤ 2 * a ∧ (x : ZMod ℓ) = h := by
  intro a
  induction a with
  | zero => omega
  | succ a ih =>
    intro _ ha h hne
    by_cases hh : h = (a : ZMod ℓ)
    · exact ⟨a, by omega, hh.symm⟩
    · have e := hp a ha h
      have hn : ((a : ZMod ℓ) + 1) ≠ 0 := by
        intro e'
        have := (ZMod.natCast_eq_zero_iff (a + 1) ℓ).1 (by push_cast; exact e')
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      have hcoef := mul_ne_zero (mul_ne_zero (quantumNumber_ne_zero hζ hodd hℓ hn)
        (quantumNumber_ne_zero hζ hodd hℓ (sub_ne_zero.2 hh))) hne
      rcases Nat.eq_zero_or_pos a with rfl | ha0
      · rw [h0, h0, zero_add] at e
        exact absurd e hcoef
      · by_cases h2 : p a (h - 2) = 0
        · rw [h2, zero_add] at e
          obtain ⟨x, hx, hxh⟩ := ih ha0 (by omega) h (by rw [← e]; exact hcoef)
          exact ⟨x, by omega, hxh⟩
        · obtain ⟨x, hx, hxh⟩ := ih ha0 (by omega) _ h2
          exact ⟨x + 2, by omega, by rw [Nat.cast_add, hxh]; push_cast; ring⟩

omit [IsSmallRoot q ℓ] in
/-- The coefficients are determined by the leading one and the seeds `p (a+1) a`. -/
theorem IsHarishChandra.eq_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {p : ℕ → ZMod ℓ → k} (hp : IsHarishChandra q p) (h0 : ∀ h, p 0 h = 0)
    (hseed : ∀ a : ℕ, a + 1 < ℓ → p (a + 1) (a : ZMod ℓ) = 0) :
    ∀ a < ℓ, ∀ h, p a h = 0 := by
  intro a
  induction a with
  | zero => exact fun _ h => h0 h
  | succ a ih =>
    intro ha h
    by_cases hh : h = (a : ZMod ℓ)
    · rw [hh]; exact hseed a ha
    · have hn : ((a : ZMod ℓ) + 1) ≠ 0 := by
        intro e'
        have := (ZMod.natCast_eq_zero_iff (a + 1) ℓ).1 (by push_cast; exact e')
        exact absurd (Nat.le_of_dvd (by omega) this) (by omega)
      have e := hp a ha h
      rw [ih (by omega), ih (by omega), zero_add] at e
      exact (mul_eq_zero.1 e).resolve_left (mul_ne_zero (quantumNumber_ne_zero hζ hodd hℓ hn)
        (quantumNumber_ne_zero hζ hodd hℓ (sub_ne_zero.2 hh)))

/-- Two central elements with leading coefficient `0` multiply to `0`. -/
theorem weightZeroElt_mul_eq_zero (hζ : IsPrimitiveRoot (q : k) ℓ) (hodd : Odd ℓ) (hℓ : 3 ≤ ℓ)
    {p p' : ℕ → ZMod ℓ → k} (hp : IsHarishChandra q p) (hp' : IsHarishChandra q p')
    (h0 : ∀ h, p 0 h = 0) (h0' : ∀ h, p' 0 h = 0) :
    weightZeroElt q p * weightZeroElt q p' = 0 := by
  have hc := hp.commute hζ hℓ
  rw [weightZeroElt_mul hζ hc]
  have hhc : IsHarishChandra q (hcMul p p') := by
    refine IsHarishChandra.of_commute hζ hℓ ?_
    rw [← weightZeroElt_mul hζ hc]
    exact ((hc _).symm).mul_right ((hp'.commute hζ hℓ _).symm)
  have hz := hhc.eq_zero hζ hodd hℓ (fun h => by simp [hcMul, h0]) fun a ha => ?_
  · refine (weightZeroElt_congr (p' := fun _ _ => 0) fun a ha g => hz a ha g).trans ?_
    simp [weightZeroElt]
  · refine Finset.sum_eq_zero fun i hi => ?_
    rw [Finset.mem_range] at hi
    by_contra hne
    obtain ⟨hne1, hne2⟩ := mul_ne_zero_iff.1 hne
    have hi0 : 1 ≤ i := Nat.one_le_iff_ne_zero.2 fun e => hne1 (by rw [e]; exact h0 _)
    have hi1 : i ≤ a := by
      by_contra e
      exact hne2 (by rw [show a + 1 - i = 0 by omega]; exact h0' _)
    obtain ⟨x, hx, hxh⟩ := hp.support hζ hodd hℓ h0 i hi0 (by omega) _ hne1
    obtain ⟨y, hy, hyh⟩ := hp'.support hζ hodd hℓ h0' (a + 1 - i) (by omega) (by omega) _ hne2
    have hxa : x = a := eq_of_natCast_eq (by omega) (by omega) hxh
    have hya : y + 2 * i = a := eq_of_natCast_eq (ℓ := ℓ) (by omega) (by omega) (by
      push_cast; rw [hyh]; ring)
    omega

omit [IsSmallRoot q ℓ] in
/-- An element of weight zero acts on a highest weight element by its leading coefficient. -/
theorem weightZeroElt_mul_highest (hζ : IsPrimitiveRoot (q : k) ℓ) (p : ℕ → ZMod ℓ → k)
    (j : ℕ) (h : ZMod ℓ) (c : ℕ) (hE : (toSmall q ℓ (gen Gen.E)) * weightMon q j h c = 0) :
    weightZeroElt q p * weightMon q j h c =
      p 0 (h - 2 * (j : ZMod ℓ)) • weightMon q j h c := by
  rw [weightZeroElt, Finset.sum_mul, Finset.sum_eq_single 0]
  · rw [Finset.sum_mul, Fintype.sum_eq_single (h - 2 * (j : ZMod ℓ))]
    · simp only [smul_mul_assoc, weightMon, pow_zero, one_mul, mul_one, ← mul_assoc]
      rw [mul_assoc, mul_assoc (weightIdem q _), ← mul_assoc (weightIdem q _) ((toSmall q ℓ (gen
        Gen.F)) ^ j),
        ← F_pow_mul_weightIdem hζ.pow_eq_one, mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ j),
        ← mul_assoc (weightIdem q h) (weightIdem q h), weightIdem_mul_weightIdem hζ, if_pos rfl,
        mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ j)]
    · intro g hg
      simp only [smul_mul_assoc, weightMon, pow_zero, one_mul, mul_one, ← mul_assoc]
      rw [show weightIdem q g * (toSmall q ℓ (gen Gen.F)) ^ j = (toSmall q ℓ (gen Gen.F)) ^ j *
        weightIdem q (g + 2 * (j : ZMod ℓ)) by
        rw [F_pow_mul_weightIdem hζ.pow_eq_one, add_sub_cancel_right],
        mul_assoc ((toSmall q ℓ (gen Gen.F)) ^ j), weightIdem_mul_weightIdem hζ,
        if_neg (fun e => hg (eq_sub_of_add_eq e))]
      simp
  · intro a _ ha
    refine (Finset.sum_mul _ _ _).trans (Finset.sum_eq_zero fun g _ => ?_)
    rw [smul_mul_assoc, weightMon, mul_assoc, show (toSmall q ℓ (gen Gen.E)) ^ a =
      (toSmall q ℓ (gen Gen.E)) ^ (a - 1) * (toSmall q ℓ (gen Gen.E)) by
      rw [← pow_succ, Nat.sub_add_cancel (Nat.pos_of_ne_zero ha)],
        mul_assoc ((toSmall q ℓ (gen Gen.E)) ^ (a - 1)), hE]
    simp
  · intro h'; exact absurd (Finset.mem_range.2 (NeZero.pos ℓ)) h'

/-- The leading coefficient of a central element is invariant under `h ↦ -2 - h`. -/
theorem IsHarishChandra.apply_zero_symm (hζ : IsPrimitiveRoot (q : k) ℓ) (hℓ : 3 ≤ ℓ)
    {p : ℕ → ZMod ℓ → k} (hp : IsHarishChandra q p) (h : ZMod ℓ) :
    p 0 (-2 - h) = p 0 h := by
  by_cases hh : h = -1
  · subst hh; norm_num
  set j := (h + 1).val
  have hj : 1 ≤ j ∧ j < ℓ :=
    ⟨Nat.one_le_iff_ne_zero.2 fun e => hh (by
      rw [← add_sub_cancel_right h 1, (ZMod.val_eq_zero _).1 e, zero_sub]), ZMod.val_lt _⟩
  have hjh : (j : ZMod ℓ) = h + 1 := ZMod.natCast_zmod_val _
  have hw : (toSmall q ℓ (gen Gen.E)) * weightMon q j h (ℓ - 1) = 0 := by
    rw [E_mul_weightMon hζ hℓ, weightMon_eq_zero _ (Or.inr (by omega)), hjh,
      show h - (h + 1) + 1 = 0 by ring, quantumNumber_zero]
    simp
  have hw0 : (toSmall q ℓ (gen Gen.E)) * weightMon q 0 h (ℓ - 1) = 0 := by
    rw [E_mul_weightMon hζ hℓ, weightMon_eq_zero _ (Or.inr (by omega))]
    simp
  have e1 := weightZeroElt_mul_highest hζ p j h (ℓ - 1) hw
  have e2 := weightZeroElt_mul_highest hζ p 0 h (ℓ - 1) hw0
  rw [show weightMon q j h (ℓ - 1) = (toSmall q ℓ (gen Gen.F)) ^ j * weightMon q 0 h (ℓ - 1) by
    simp [weightMon, mul_assoc]] at e1
  rw [← mul_assoc, (hp.commute hζ hℓ _).eq, mul_assoc, e2, mul_smul_comm,
    show (toSmall q ℓ (gen Gen.F)) ^ j * weightMon q 0 h (ℓ - 1) = weightMon q j h (ℓ - 1) by
      simp [weightMon, mul_assoc], hjh, show h - 2 * (h + 1) = -2 - h by ring,
    Nat.cast_zero, mul_zero, sub_zero] at e1
  have e3 := congrArg (weightCoeff hζ j h (ℓ - 1)) e1
  rw [map_smul, map_smul, weightCoeff_weightMon hζ hj.2 (by omega), if_pos ⟨rfl, rfl, rfl⟩] at e3
  simpa using e3.symm

end HenningsSmall
