/-
Isomorphisms of two-cone groups that keep the boundary group and the meridian.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.ConeProduct
import Mathlib.Tactic.LinearCombination

/-!
# Isomorphisms of two-cone groups

An isomorphism of two-cone groups, not both cones of order two, that keeps the boundary group and
the meridian up to conjugation, for equal Euler numbers not zero, takes the fibre to the fibre or
its inverse and the two cone generators to one conjugate of such generators with the same sign,
keeping the multiplicities and the invariants. So it is determined, up to an inner automorphism,
by the sign and the matching of the cones.

## Main definitions

* `Manifold3.peripheralMeridian`: the meridian of the third fibre in the group.

## Main results

* `Manifold3.IsTwoConeGroup.exists_conj_form`
-/

universe u v

namespace Manifold3

open Monoid

/-- The meridian of the third fibre: `((x y)⁻¹ h ^ c) ^ α h ^ β`. -/
def peripheralMeridian {P : Type u} [Group P] (x y h : P) (α : ℕ) (β c : ℤ) : P :=
  ((x * y)⁻¹ * h ^ c) ^ α * h ^ β

namespace IsTwoConeGroup

variable {P : Type u} [Group P] {q r : ℕ} {a b : ℤ} {x y h : P}
  {P' : Type v} [Group P'] {q' r' : ℕ} {a' b' : ℤ} {x' y' h' : P'}

/-- An isomorphism keeps the fibre up to sign. -/
theorem exists_sign (hP : IsTwoConeGroup q r a b x y h)
    (hP' : IsTwoConeGroup q' r' a' b' x' y' h') (hq : 2 ≤ q) (hr : 2 ≤ r) (hq' : 2 ≤ q')
    (hr' : 2 ≤ r') (Φ : P ≃* P') : ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧ Φ h = h' ^ ε := by
  have hc : h ∈ Subgroup.center P :=
    Subgroup.mem_center_iff.2 fun g => (hP.commute_fibre g).eq
  have hc' : h' ∈ Subgroup.center P' :=
    Subgroup.mem_center_iff.2 fun g => (hP'.commute_fibre g).eq
  have h₁ : Φ h ∈ Subgroup.center P' := Subgroup.mem_center_iff.2 fun g => by
    simpa using congrArg Φ (Subgroup.mem_center_iff.1 hc (Φ.symm g))
  have h₂ : Φ.symm h' ∈ Subgroup.center P := Subgroup.mem_center_iff.2 fun g => by
    simpa using congrArg Φ.symm (Subgroup.mem_center_iff.1 hc' (Φ g))
  obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 (hP'.mem_zpowers_of_mem_center hq' hr' h₁)
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hP.mem_zpowers_of_mem_center hq hr h₂)
  have hnm : n * m - 1 = 0 := by
    refine hP'.eq_zero_of_zpow_eq_one (by omega) (by omega) ?_
    rw [zpow_sub, zpow_mul, hn, zpow_one, ← map_zpow, hm, Φ.apply_symm_apply, mul_inv_cancel]
  exact ⟨n, Int.eq_one_or_neg_one_of_mul_eq_one (by omega : n * m = 1), hn.symm⟩

/-- An element over a power of a cone element is a conjugate of that power times a power of the
fibre. -/
theorem exists_eq_conj_mul_zpow {π : P →* CoprodI (ConeFactor q r)}
    (hs : Function.Surjective π) (hk : ∀ g, π g = 1 → g ∈ Subgroup.zpowers h) {g z : P}
    {u : CoprodI (ConeFactor q r)} {k : ℤ} (hg : π g = u * π z ^ k * u⁻¹) :
    ∃ (U : P) (m : ℤ), π U = u ∧ g = U * z ^ k * U⁻¹ * h ^ m := by
  obtain ⟨U, rfl⟩ := hs u
  obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 (hk ((U * z ^ k * U⁻¹)⁻¹ * g)
    (by simp only [map_mul, map_inv, map_zpow, hg, inv_mul_cancel]))
  exact ⟨U, m, rfl, by rw [hm, mul_inv_cancel_left]⟩

/-- The images of the cones are conjugate into different factors. -/
theorem exists_cone_form (hP : IsTwoConeGroup q r a b x y h)
    (hP' : IsTwoConeGroup q' r' a' b' x' y' h') (hq : 2 ≤ q) (hr : 2 ≤ r) (hq' : 2 ≤ q')
    (hr' : 2 ≤ r') (Φ : P ≃* P') :
    (∃ (U V : P') (k l m n : ℤ), Φ x = U * x' ^ k * U⁻¹ * h' ^ m ∧
      Φ y = V * y' ^ l * V⁻¹ * h' ^ n) ∨
    ∃ (U V : P') (k l m n : ℤ), Φ x = U * y' ^ k * U⁻¹ * h' ^ m ∧
      Φ y = V * x' ^ l * V⁻¹ * h' ^ n := by
  classical
  obtain ⟨ε, -, hΦh⟩ := hP.exists_sign hP' hq hr hq' hr' Φ
  obtain ⟨π', hx', hy', hh', hsurj', hker'⟩ := hP'.exists_proj
  have hroot : ∀ {g : P} {p : ℕ} {d : ℤ}, 0 < p → g ^ p * h ^ d = 1 →
      IsOfFinOrder (π' (Φ g)) := fun {g p d} hp hg =>
    isOfFinOrder_iff_pow_eq_one.2 ⟨p, hp, by
      have := congrArg (fun w => π' (Φ w)) hg
      simpa [hΦh, hh'] using this⟩
  obtain ⟨i, s, u, hu⟩ := CoprodI.exists_conj_of_isOfFinOrder
    (hroot (by omega) hP.rel_left)
  obtain ⟨j, t, v, hv⟩ := CoprodI.exists_conj_of_isOfFinOrder
    (hroot (by omega) hP.rel_right)
  have hij : i ≠ j := by
    rintro rfl
    have hall : ((coneProjection q' r' (!i)).comp π').comp Φ.toMonoidHom = 1 := by
      refine MonoidHom.eq_of_eqOn_dense hP.closure_eq ?_
      rintro z (rfl | rfl | rfl)
      · simp [hu, coneProjection_of_ne]
      · simp [hv, coneProjection_of_ne]
      · simp [hΦh, hh']
    obtain ⟨w, hw⟩ := (hsurj'.comp Φ.surjective) (coneElem q' r' (!i))
    refine coneFactorGen_ne_one (q := q') (r := r') (i := !i) (by cases i <;> simpa) ?_
    rw [← coneProjection_coneElem (!i), ← hw]
    exact DFunLike.congr_fun hall w
  have hfac : ∀ (i : Bool) (s : ConeFactor q' r' i),
      ∃ k : ℤ, CoprodI.of s = π' (cond i y' x') ^ k := by
    intro i s
    obtain ⟨k, hk⟩ := ZMod.intCast_surjective (Multiplicative.toAdd s)
    refine ⟨k, ?_⟩
    have : s = coneFactorGen q' r' i ^ k := by
      rw [coneFactorGen, ← ofAdd_zsmul, zsmul_one, hk, ofAdd_toAdd]
    rw [this, map_zpow]
    cases i
    · simp [hx', coneElem]
    · simp [hy', coneElem]
  obtain ⟨k, hk⟩ := hfac i s
  obtain ⟨l, hl⟩ := hfac j t
  rw [hk] at hu
  rw [hl] at hv
  obtain ⟨U, m, -, hU⟩ := exists_eq_conj_mul_zpow hsurj' hker' hu
  obtain ⟨V, n, -, hV⟩ := exists_eq_conj_mul_zpow hsurj' hker' hv
  cases i <;> cases j
  · exact absurd rfl hij
  · exact Or.inl ⟨U, V, k, l, m, n, hU, hV⟩
  · exact Or.inr ⟨U, V, k, l, m, n, hU, hV⟩
  · exact absurd rfl hij

/-- The rational value of an element a power of which is a power of the fibre. -/
theorem toRat_map_of_rel {ψ' : P' →* Multiplicative ℚ}
    (hψ' : ψ' h' = Multiplicative.ofAdd 1) {Φ : P ≃* P'} {ε : ℤ} (hΦh : Φ h = h' ^ ε) {g : P}
    {p : ℕ} {d : ℤ} (hp : p ≠ 0) (hg : g ^ p * h ^ d = 1) :
    Multiplicative.toAdd (ψ' (Φ g)) = -(ε : ℚ) * d / p := by
  have := congrArg (fun w => Multiplicative.toAdd (ψ' (Φ w))) hg
  simp only [map_mul, map_pow, map_zpow, map_one, hΦh, hψ', toAdd_mul, toAdd_pow, toAdd_zpow,
    toAdd_ofAdd, toAdd_one, nsmul_eq_mul, zsmul_eq_mul, mul_one] at this
  have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hp
  rw [eq_div_iff hp']
  linarith

/-- With the first cone going to the first, the form of the isomorphism. -/
theorem exists_conj_form_of_left (hP : IsTwoConeGroup q r a b x y h)
    (hP' : IsTwoConeGroup q' r' a' b' x' y' h') (hq : 2 ≤ q) (hr : 2 ≤ r) (hq' : 2 ≤ q')
    (hr' : 2 ≤ r') (hqr : ¬(q = 2 ∧ r = 2)) (ha : 0 < a ∧ a < q) (hb : 0 < b ∧ b < r)
    (ha' : 0 < a' ∧ a' < q') (hb' : 0 < b' ∧ b' < r') {α α' : ℕ} (hα : α ≠ 0) (hα' : α' ≠ 0)
    {β β' c c' : ℤ} (Φ : P ≃* P')
    (hz : ∃ (u : P') (n k : ℤ), Φ (x * y) = u * ((x' * y') ^ n * h' ^ k) * u⁻¹)
    (hz' : ∃ (u : P) (n k : ℤ), Φ.symm (x' * y') = u * ((x * y) ^ n * h ^ k) * u⁻¹)
    (hμ : ∃ (u : P') (s : ℤ), Φ (peripheralMeridian x y h α β c) =
      u * peripheralMeridian x' y' h' α' β' c' ^ s * u⁻¹)
    (hμ' : ∃ (u : P) (s : ℤ), Φ.symm (peripheralMeridian x' y' h' α' β' c') =
      u * peripheralMeridian x y h α β c ^ s * u⁻¹)
    (he : (c : ℚ) + β / α + a / q + b / r = c' + β' / α' + a' / q' + b' / r')
    (he0 : (c : ℚ) + β / α + a / q + b / r ≠ 0)
    (hform : ∃ (U V : P') (k l m n : ℤ), Φ x = U * x' ^ k * U⁻¹ * h' ^ m ∧
      Φ y = V * y' ^ l * V⁻¹ * h' ^ n) :
    ∃ (ε : ℤ) (U : P'), (ε = 1 ∨ ε = -1) ∧ Φ h = h' ^ ε ∧ α = α' ∧ q = q' ∧ r = r' ∧
      a = a' ∧ b = b' ∧ Φ x = U * x' ^ ε * U⁻¹ ∧ Φ y = U * y' ^ ε * U⁻¹ := by
  classical
  obtain ⟨ε, hε, hΦh⟩ := hP.exists_sign hP' hq hr hq' hr' Φ
  obtain ⟨π, hx, hy, hh, -, hker⟩ := hP.exists_proj
  obtain ⟨π', hx', hy', hh', hsurj', hker'⟩ := hP'.exists_proj
  obtain ⟨U₀, V₀, k₀, l₀, m₀, n₀, hU₀, hV₀⟩ := hform
  have hX₀ : π' (Φ x) = π' U₀ * coneElem q' r' false ^ k₀ * (π' U₀)⁻¹ := by simp [hU₀, hx', hh']
  have hY₀ : π' (Φ y) = π' V₀ * coneElem q' r' true ^ l₀ * (π' V₀)⁻¹ := by simp [hV₀, hy', hh']
  -- the map of the quotients
  have hdown : ∀ g, π g = 1 → π' (Φ g) = 1 := fun g hg => by
    obtain ⟨k, rfl⟩ := Subgroup.mem_zpowers_iff.1 (hker g hg)
    simp [hΦh, hh']
  have hup : ∀ g, π' (Φ g) = 1 → π g = 1 := fun g hg => by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.1 (hker' _ hg)
    have : g = (Φ.symm h') ^ k := by rw [← map_zpow, hk, Φ.symm_apply_apply]
    have hΦ' : Φ.symm h' = h ^ ε := by
      apply Φ.injective
      rw [Φ.apply_symm_apply, map_zpow, hΦh, ← zpow_mul]
      rcases hε with rfl | rfl <;> simp
    simp [this, hΦ', hh]
  have hzz : π (x * y) = coneProd q r := by rw [map_mul, hx, hy]; rfl
  have hzz' : π' (x' * y') = coneProd q' r' := by rw [map_mul, hx', hy']; rfl
  -- the boundary class
  obtain ⟨u, n, k, hu⟩ := hz
  have hu' : π' (Φ (x * y)) = π' u * coneProd q' r' ^ n * (π' u)⁻¹ := by
    rw [hu]; simp [hh', ← hzz']
  have hn : n = 1 ∨ n = -1 := by
    obtain ⟨v, m, l, hv⟩ := hz'
    have key : coneProd q' r' ^ (1 : ℤ) = π' (Φ v) * π' u * coneProd q' r' ^ (n * m) *
        (π' (Φ v) * π' u)⁻¹ := by
      have h1 : π' (x' * y') = π' (Φ (v * ((x * y) ^ m * h ^ l) * v⁻¹)) := by
        rw [← hv, Φ.apply_symm_apply]
      rw [zpow_one]
      conv_lhs => rw [← hzz', h1]
      simp only [map_mul Φ v, map_mul Φ (_ ^ m), map_mul Φ (v * _), map_mul π', map_inv, map_zpow,
        hΦh, hh', one_zpow, mul_one, hu', conj_zpow, ← zpow_mul, mul_inv_rev]
      simp only [mul_assoc]
    have h₁ := natAbs_le_of_conj_coneProd hq' hr' key.symm
    have h₂ := natAbs_le_of_conj_coneProd hq' hr' (m := (1 : ℤ)) (n := n * m)
      (u := (π' (Φ v) * π' u)⁻¹) (by rw [key]; group)
    have h3 : n.natAbs * m.natAbs = 1 := by rw [← Int.natAbs_mul]; omega
    exact Int.natAbs_eq_iff.1 (Nat.eq_one_of_mul_eq_one_right h3)
  -- one conjugating element
  have hne : ∀ g : P, (g = x ∨ g = y) → π' (Φ g) ≠ 1 := by
    rintro g (rfl | rfl) hg
    · refine coneFactorGen_ne_one (q := q) (r := r) (i := false) hq ?_
      rw [← coneProjection_coneElem, ← hx, hup _ hg, map_one]
    · refine coneFactorGen_ne_one (q := q) (r := r) (i := true) hr ?_
      rw [← coneProjection_coneElem, ← hy, hup _ hg, map_one]
  have hk₀ : coneFactorGen q' r' false ^ k₀ ≠ 1 := fun e => hne x (Or.inl rfl) (by
    rw [hX₀, coneElem, ← map_zpow, e, map_one, mul_one, mul_inv_cancel])
  have hl₀ : coneFactorGen q' r' true ^ l₀ ≠ 1 := fun e => hne y (Or.inr rfl) (by
    rw [hY₀, coneElem, ← map_zpow, e, map_one, mul_one, mul_inv_cancel])
  have hlen : CoprodI.syllableLength (coneProd q' r' ^ n) ≤ 2 := by
    have h1 : CoprodI.syllableLength (coneProd q' r') ≤ 2 :=
      (CoprodI.syllableLength_mul_le _ _).trans
        (Nat.add_le_add (CoprodI.syllableLength_of_le _) (CoprodI.syllableLength_of_le _))
    rcases hn with rfl | rfl
    · simpa using h1
    · simpa [CoprodI.syllableLength_inv] using h1
  obtain ⟨s, t, hst⟩ := CoprodI.exists_eq_of_mul_conj_of_le_two Bool.false_ne_true hk₀ hl₀
    (v := (π' U₀)⁻¹ * π' V₀) (u := (π' U₀)⁻¹ * π' u * 1) (g := coneProd q' r' ^ n) (by
      have h1 : π' (Φ x) * π' (Φ y) = π' u * coneProd q' r' ^ n * (π' u)⁻¹ := by
        rw [← map_mul, ← map_mul, hu']
      rw [hX₀, hY₀, coneElem, coneElem, ← map_zpow, ← map_zpow] at h1
      calc _ = (π' U₀)⁻¹ * (π' u * coneProd q' r' ^ n * (π' u)⁻¹) * π' U₀ := by group
        _ = _ := by rw [← h1]; group) hlen
  set W := π' U₀ * CoprodI.of s
  have hX : π' (Φ x) = W * CoprodI.of (coneFactorGen q' r' false ^ k₀) * W⁻¹ := by
    simp only [W]
    rw [hX₀, coneElem, ← map_zpow, mul_inv_rev, ← map_inv (CoprodI.of (M := ConeFactor q' r')),
      mul_assoc (π' U₀) (CoprodI.of s), ← map_mul, mul_assoc _ _ (_ * _), ← mul_assoc
      (CoprodI.of _) (CoprodI.of s⁻¹), ← map_mul, mul_comm s, mul_inv_cancel_right]
    simp only [mul_assoc]
  have hY : π' (Φ y) = W * CoprodI.of (coneFactorGen q' r' true ^ l₀) * W⁻¹ := by
    have hV : π' V₀ = W * CoprodI.of t := by
      simp only [W]
      rw [mul_assoc, ← hst, mul_inv_cancel_left]
    rw [hY₀, hV, coneElem, ← map_zpow, mul_inv_rev, ← map_inv (CoprodI.of (M := ConeFactor q' r')),
      mul_assoc W (CoprodI.of t), ← map_mul, mul_assoc W, mul_assoc W, ← mul_assoc _
      (CoprodI.of t⁻¹), ← map_mul, mul_comm t, mul_inv_cancel_right]
  -- the exponents
  have hexp : ∀ i : Bool, coneProjection q' r' i (π' (Φ (x * y))) =
      coneFactorGen q' r' i ^ n := fun i => by
    rw [hu', map_mul, map_mul, map_inv, map_zpow, coneProjection_coneProd, mul_comm,
      inv_mul_cancel_left]
  have hk : coneFactorGen q' r' false ^ k₀ = coneFactorGen q' r' false ^ n := by
    rw [← hexp false, map_mul, map_mul π', hX, hY]
    simp [coneProjection_of, coneProjection_of_ne]
  have hl : coneFactorGen q' r' true ^ l₀ = coneFactorGen q' r' true ^ n := by
    rw [← hexp true, map_mul, map_mul π', hX, hY]
    simp [coneProjection_of, coneProjection_of_ne]
  rw [hk] at hX
  rw [hl] at hY
  -- the multiplicities
  have hord : ∀ {p : ℕ} (j : Bool) {g : P},
      π' (Φ g) = W * CoprodI.of (coneFactorGen q' r' j ^ n) * W⁻¹ →
      π g ^ p = 1 → (∀ k : ℕ, π g ^ k = 1 → p ∣ k) → p = cond j r' q' := by
    intro p j g hg h1 h2
    have e : ∀ k : ℕ, π' (Φ (g ^ k)) = 1 ↔ cond j r' q' ∣ k := fun k => by
      rw [map_pow, map_pow, hg, conj_pow, conj_eq_one_iff, ← map_pow,
        map_eq_one_iff _ (CoprodI.of_injective j), ← ZMod.natCast_eq_zero_iff]
      rcases hn with rfl | rfl
      · simp only [zpow_one, coneFactorGen, ← ofAdd_nsmul, nsmul_one]
        exact ⟨fun e => congrArg Multiplicative.toAdd e, fun e => by rw [e, ofAdd_zero]⟩
      · simp only [zpow_neg_one, inv_pow, inv_eq_one, coneFactorGen, ← ofAdd_nsmul, nsmul_one]
        exact ⟨fun e => congrArg Multiplicative.toAdd e, fun e => by rw [e, ofAdd_zero]⟩
    refine Nat.dvd_antisymm (h2 _ ?_) ((e p).1 (hdown _ (by rw [map_pow, h1])))
    rw [← map_pow]
    exact hup _ ((e _).2 dvd_rfl)
  have hconeOrd : ∀ (i : Bool) (k : ℕ), coneElem q r i ^ k = 1 ↔ cond i r q ∣ k := fun i k => by
    rw [coneElem, ← map_pow, map_eq_one_iff _ (CoprodI.of_injective i),
      ← ZMod.natCast_eq_zero_iff, coneFactorGen, ← ofAdd_nsmul, nsmul_one]
    exact ⟨fun e => congrArg Multiplicative.toAdd e, fun e => by rw [e, ofAdd_zero]⟩
  obtain rfl : q = q' := hord false hX (by rw [hx]; exact (hconeOrd false q).2 dvd_rfl)
    fun k hk' => by rw [hx] at hk'; exact (hconeOrd false k).1 hk'
  obtain rfl : r = r' := hord true hY (by rw [hy]; exact (hconeOrd true r).2 dvd_rfl)
    fun k hk' => by rw [hy] at hk'; exact (hconeOrd true k).1 hk'
  -- the rational values
  obtain ⟨ψ, hψx, hψy, hψh⟩ := hP'.exists_toRat (by omega) (by omega)
  obtain ⟨w, s, hs₁'⟩ := hμ
  have hμπ : π (peripheralMeridian x y h α β c) = coneProd q r ^ (-(α : ℤ)) := by
    rw [peripheralMeridian, map_mul, map_pow, map_mul, map_inv, hzz, map_zpow, map_zpow, hh,
      one_zpow, one_zpow, mul_one, mul_one, zpow_neg, zpow_natCast, inv_pow]
  have hμπ' : π' (peripheralMeridian x' y' h' α' β' c') = coneProd q r ^ (-(α' : ℤ)) := by
    rw [peripheralMeridian, map_mul, map_pow, map_mul, map_inv, hzz', map_zpow, map_zpow, hh',
      one_zpow, one_zpow, mul_one, mul_one, zpow_neg, zpow_natCast, inv_pow]
  have hconj : π' (Φ (peripheralMeridian x y h α β c)) =
      π' u * coneProd q r ^ (-(α : ℤ) * n) * (π' u)⁻¹ := by
    have h1 : π' (Φ (peripheralMeridian x y h α β c)) = (π' (Φ (x * y)))⁻¹ ^ α := by
      simp [peripheralMeridian, hΦh, hh']
    rw [h1, hu', conj_inv, conj_pow, ← zpow_neg, ← zpow_natCast, ← zpow_mul,
      show -n * (α : ℤ) = -(α : ℤ) * n by ring]
  have hconj' : π' (Φ (peripheralMeridian x y h α β c)) =
      π' w * coneProd q r ^ (-(α' : ℤ) * s) * (π' w)⁻¹ := by
    rw [hs₁', map_mul, map_mul, map_inv, map_zpow, hμπ', ← zpow_mul]
  have hsame : -(α : ℤ) * n = -(α' : ℤ) * s := by
    refine eq_of_conj_coneProd_zpow hq hr hqr (u := (π' w)⁻¹ * π' u) ?_ |>.symm
    calc _ = (π' w)⁻¹ * (π' u * coneProd q r ^ (-(α : ℤ) * n) * (π' u)⁻¹) * π' w := by group
      _ = _ := by rw [← hconj, hconj']; group
  have hα₂ : α = α' ∧ (s = 1 ∨ s = -1) := by
    obtain ⟨v, t, hv⟩ := hμ'
    have h1 : α = α' * s.natAbs := by
      have := congrArg Int.natAbs hsame
      rcases hn with rfl | rfl <;> simpa [Int.natAbs_mul] using this
    have h2 : (α' : ℤ).natAbs ≤ ((α : ℤ) * t).natAbs := by
      have e := congrArg (fun g => π' (Φ g)) hv
      simp only [Φ.apply_symm_apply, map_mul, map_inv, map_zpow, hμπ', hconj] at e
      rw [conj_zpow, ← zpow_mul] at e
      have := natAbs_le_of_conj_coneProd hq hr (u := π' (Φ v) * π' u)
        (m := -(α : ℤ) * n * t) (n := -(α' : ℤ)) (by rw [e]; group)
      rcases hn with rfl | rfl <;> simpa using this
    have h3 : ((α : ℤ) * t).natAbs ≤ (α' : ℤ).natAbs := by
      have e := congrArg (fun g => π' (Φ g)) hv
      simp only [Φ.apply_symm_apply, map_mul, map_inv, map_zpow, hμπ', hconj] at e
      rw [conj_zpow, ← zpow_mul] at e
      have := natAbs_le_of_conj_coneProd hq hr (u := (π' (Φ v) * π' u)⁻¹)
        (n := -(α : ℤ) * n * t) (m := -(α' : ℤ)) (by rw [e]; group)
      rcases hn with rfl | rfl <;> simpa using this
    simp only [Int.natAbs_mul, Int.natAbs_natCast] at h2 h3
    have h4 : s.natAbs * t.natAbs = 1 := by
      have h5 : α' * (s.natAbs * t.natAbs) = α' * 1 := by
        rw [← mul_assoc, ← h1, mul_one]
        omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) h5
    have hs : s.natAbs = 1 := Nat.eq_one_of_mul_eq_one_right h4
    exact ⟨by rw [h1, hs, mul_one], Int.natAbs_eq_iff.1 hs⟩
  obtain ⟨rfl, hs⟩ := hα₂
  have hns : s = n := by
    refine (mul_left_cancel₀ (a := -(α : ℤ)) (by omega) hsame).symm
  subst hns
  have hrat : (ε : ℚ) = s := by
    have e := congrArg (fun g => Multiplicative.toAdd (ψ g)) hs₁'
    simp only [peripheralMeridian, map_mul, map_inv, map_zpow, map_pow, hΦh, hψh, hψx, hψy,
      toAdd_mul, toAdd_inv, toAdd_pow, toAdd_zpow, toAdd_ofAdd, nsmul_eq_mul, zsmul_eq_mul,
      mul_one, toRat_map_of_rel hψh hΦh (show q ≠ 0 by omega) hP.rel_left,
      toRat_map_of_rel hψh hΦh (show r ≠ 0 by omega) hP.rel_right] at e
    have hα0 : (α : ℚ) ≠ 0 := Nat.cast_ne_zero.2 hα
    have h1 : ((ε : ℚ) - s) * ((α : ℚ) * (c + β / α + a / q + b / r)) = 0 := by
      have e2 : (α : ℚ) * (c' + β' / α + a' / q + b' / r) =
          α * (c + β / α + a / q + b / r) := by rw [he]
      field_simp at e e2 ⊢
      linear_combination e + (s : ℚ) * e2
    rcases mul_eq_zero.1 h1 with h1 | h1
    · linarith
    · exact absurd h1 (mul_ne_zero hα0 he0)
  obtain rfl : ε = s := by exact_mod_cast hrat
  -- the lifts
  have hlift : π' (Φ x) = W * π' x' ^ ε * W⁻¹ ∧ π' (Φ y) = W * π' y' ^ ε * W⁻¹ := by
    rw [hX, hY, hx', hy', coneElem, coneElem, ← map_zpow, ← map_zpow]
    exact ⟨rfl, rfl⟩
  obtain ⟨U, m₁, hπU, hU⟩ := exists_eq_conj_mul_zpow hsurj' hker' hlift.1
  obtain ⟨m₂, hV⟩ : ∃ m₂ : ℤ, Φ y = U * y' ^ ε * U⁻¹ * h' ^ m₂ := by
    obtain ⟨m₂, hm⟩ := Subgroup.mem_zpowers_iff.1
      (hker' ((U * y' ^ ε * U⁻¹)⁻¹ * Φ y)
        (by simp only [map_mul, map_inv, map_zpow, hπU, hlift.2, inv_mul_cancel]))
    exact ⟨m₂, by rw [hm, mul_inv_cancel_left]⟩
  have hzero : ∀ {p : ℕ} {d d' : ℤ} {g : P} {g' : P'} {m : ℤ}, 2 ≤ p → (0 < d ∧ d < p) →
      (0 < d' ∧ d' < p) → g ^ p * h ^ d = 1 →
      Multiplicative.toAdd (ψ g') = -(d' : ℚ) / p →
      Φ g = U * g' ^ ε * U⁻¹ * h' ^ m → d = d' ∧ m = 0 := by
    intro p d d' g g' m hp hd hd' hg hg' hΦg
    have e := toRat_map_of_rel hψh hΦh (show p ≠ 0 by omega) hg
    rw [hΦg] at e
    simp only [map_mul, map_inv, map_zpow, toAdd_mul, toAdd_inv, toAdd_zpow, zsmul_eq_mul, hψh,
      hg', toAdd_ofAdd, mul_one] at e
    have hp' : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
    field_simp at e
    have e' : (ε * (d - d') + p * m : ℤ) = 0 := by
      have : ((ε * (d - d') + p * m : ℤ) : ℚ) = 0 := by push_cast; linear_combination e
      exact_mod_cast this
    have hm : m = 0 := by
      rcases hε with rfl | rfl <;> rcases lt_trichotomy m 0 with h | h | h <;>
        first | exact h | nlinarith
    refine ⟨?_, hm⟩
    rw [hm, mul_zero, add_zero] at e'
    rcases hε with rfl | rfl <;> linarith
  obtain ⟨rfl, rfl⟩ := hzero hq ha ha' hP.rel_left (by simp [hψx]) hU
  obtain ⟨rfl, rfl⟩ := hzero hr hb hb' hP.rel_right (by simp [hψy]) hV
  exact ⟨ε, U, hε, hΦh, rfl, rfl, rfl, rfl, rfl, by simpa using hU, by simpa using hV⟩

/-- **The form of an isomorphism of two-cone groups.** -/
theorem exists_conj_form (hP : IsTwoConeGroup q r a b x y h)
    (hP' : IsTwoConeGroup q' r' a' b' x' y' h') (hq : 2 ≤ q) (hr : 2 ≤ r) (hq' : 2 ≤ q')
    (hr' : 2 ≤ r') (hqr : ¬(q = 2 ∧ r = 2)) (ha : 0 < a ∧ a < q) (hb : 0 < b ∧ b < r)
    (ha' : 0 < a' ∧ a' < q') (hb' : 0 < b' ∧ b' < r') {α α' : ℕ} (hα : α ≠ 0) (hα' : α' ≠ 0)
    {β β' c c' : ℤ} (Φ : P ≃* P')
    (hz : ∃ (u : P') (n k : ℤ), Φ (x * y) = u * ((x' * y') ^ n * h' ^ k) * u⁻¹)
    (hz' : ∃ (u : P) (n k : ℤ), Φ.symm (x' * y') = u * ((x * y) ^ n * h ^ k) * u⁻¹)
    (hμ : ∃ (u : P') (s : ℤ), Φ (peripheralMeridian x y h α β c) =
      u * peripheralMeridian x' y' h' α' β' c' ^ s * u⁻¹)
    (hμ' : ∃ (u : P) (s : ℤ), Φ.symm (peripheralMeridian x' y' h' α' β' c') =
      u * peripheralMeridian x y h α β c ^ s * u⁻¹)
    (he : (c : ℚ) + β / α + a / q + b / r = c' + β' / α' + a' / q' + b' / r')
    (he0 : (c : ℚ) + β / α + a / q + b / r ≠ 0) :
    ∃ (ε : ℤ) (U : P'), (ε = 1 ∨ ε = -1) ∧ Φ h = h' ^ ε ∧ α = α' ∧
      ((q = q' ∧ r = r' ∧ a = a' ∧ b = b' ∧ Φ x = U * x' ^ ε * U⁻¹ ∧ Φ y = U * y' ^ ε * U⁻¹) ∨
        (q = r' ∧ r = q' ∧ a = b' ∧ b = a' ∧ Φ x = U * y' ^ ε * U⁻¹ ∧
          Φ y = U * x' ^ ε * U⁻¹)) := by
  rcases hP.exists_cone_form hP' hq hr hq' hr' Φ with hform | hform
  · obtain ⟨ε, U, h1, h2, h3, h4⟩ :=
      hP.exists_conj_form_of_left hP' hq hr hq' hr' hqr ha hb ha' hb' hα hα' Φ hz hz' hμ hμ' he
        he0 hform
    exact ⟨ε, U, h1, h2, h3, Or.inl h4⟩
  -- read the target in the other order
  have hh' : ∀ g, Commute g h' := hP'.commute_fibre
  have hswap : ∀ (u : P') (n k : ℤ), u * ((x' * y') ^ n * h' ^ k) * u⁻¹ =
      u * x' * ((y' * x') ^ n * h' ^ k) * (u * x')⁻¹ := fun u n k => by
    rw [show x' * y' = x' * (y' * x') * x'⁻¹ by group, conj_zpow,
      mul_assoc (x' * (y' * x') ^ n), ((hh' x').inv_left.zpow_right k).eq]
    group
  have hmer : peripheralMeridian x' y' h' α' β' c' =
      x' * peripheralMeridian y' x' h' α' β' c' * x'⁻¹ := by
    simp only [peripheralMeridian]
    rw [show x' * y' = x' * (y' * x') * x'⁻¹ by group, conj_inv, mul_assoc (x' * (y' * x')⁻¹),
      ((hh' x').inv_left.zpow_right c').eq, show x' * (y' * x')⁻¹ * (h' ^ c' * x'⁻¹) =
        x' * ((y' * x')⁻¹ * h' ^ c') * x'⁻¹ by group, conj_pow, mul_assoc (x' * _),
      ((hh' x').inv_left.zpow_right β').eq]
    group
  obtain ⟨ε, U, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
    hP.exists_conj_form_of_left hP'.symm hq hr hr' hq' hqr ha hb hb' ha' hα hα' (β := β)
      (β' := β') (c := c) (c' := c') Φ
      (let ⟨u, n, k, e⟩ := hz; ⟨u * x', n, k, e.trans (hswap u n k)⟩)
      (by
        obtain ⟨u, n, k, e⟩ := hz'
        refine ⟨Φ.symm x'⁻¹ * u, n, k, ?_⟩
        rw [show y' * x' = x'⁻¹ * (x' * y') * x' by group, map_mul, map_mul, e, mul_inv_rev,
          ← map_inv, inv_inv]
        simp only [mul_assoc])
      (by
        obtain ⟨u, s, e⟩ := hμ
        refine ⟨u * x', s, ?_⟩
        rw [e, hmer, conj_zpow]
        group)
      (by
        obtain ⟨u, s, e⟩ := hμ'
        refine ⟨Φ.symm x'⁻¹ * u, s, ?_⟩
        rw [hmer, map_mul, map_mul, map_inv, mul_inv_eq_iff_eq_mul,
          ← eq_inv_mul_iff_mul_eq] at e
        rw [e, mul_inv_rev, map_inv, inv_inv]
        simp only [mul_assoc])
      (by rw [he]; ring) he0 hform
  exact ⟨ε, U, h1, h2, h3, Or.inr ⟨h4, h5, h6, h7, h8, h9⟩⟩

end IsTwoConeGroup

end Manifold3
