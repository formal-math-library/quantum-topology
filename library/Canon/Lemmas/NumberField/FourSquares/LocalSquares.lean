import Mathlib.NumberTheory.NumberField.Basic
import Mathlib.RingTheory.DedekindDomain.AdicValuation
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.NumberTheory.NumberField.Ideal.Basic

/-!
# Local squares at a finite place, without completions

An element of a number field is a square at a finite place `v` when a square multiple of it is
congruent to `1` modulo a power of `v` beyond `4`. This file defines the subgroup of such elements
and computes its index, `4` times the absolute norm of the part of `2` at `v`.
-/

open IsDedekindDomain WithZero NumberField

namespace NumberField.LocalSquares

variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))

open scoped Classical in
/-- The exponent of `v` in the ideal `(2)`. -/
noncomputable def twoExp : ℕ :=
  (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {(2 : 𝓞 K)} : Ideal (𝓞 K))).factors

/-- The valuation of `2` in terms of the exponent of `v` in `(2)`. -/
theorem valuation_two : v.valuation K 2 = exp (-(twoExp v : ℤ)) := by
  classical
  rw [show (2 : K) = algebraMap (𝓞 K) K 2 from (map_ofNat _ 2).symm,
    v.valuation_of_algebraMap, v.intValuation_if_neg two_ne_zero]
  rfl

/-- The valuation of `4` in terms of the exponent of `v` in `(2)`. -/
theorem valuation_four : v.valuation K 4 = exp (-(2 * twoExp v : ℤ)) := by
  rw [show (4 : K) = 2 * 2 by norm_num, map_mul, valuation_two, ← exp_add]
  ring_nf

/-- The valuation of `4` is positive. -/
theorem valuation_four_pos : 0 < v.valuation K 4 := by
  rw [valuation_four]; exact exp_pos

/-- The valuation of `2` is at most one. -/
theorem valuation_two_le_one : v.valuation K 2 ≤ 1 := by
  rw [show (2 : K) = algebraMap (𝓞 K) K 2 from (map_ofNat _ 2).symm]
  exact v.valuation_le_one _

/-- The valuation of `4` is at most one. -/
theorem valuation_four_le_one : v.valuation K 4 ≤ 1 := by
  rw [show (4 : K) = algebraMap (𝓞 K) K 4 from (map_ofNat _ 4).symm]
  exact v.valuation_le_one _

/-- An element with a square multiple congruent to `1` beyond `4` has unit square multiple. -/
theorem valuation_eq_one_of_close {x : K} (h : v.valuation K (x - 1) < v.valuation K 4) :
    v.valuation K x = 1 := by
  have := v.valuation K |>.map_one_add_of_lt (h.trans_le (valuation_four_le_one v))
  simpa using this

/-- The subgroup of elements that are squares at `v`: a square multiple is congruent to `1`
modulo more than `4`. -/
def localSquares : Subgroup Kˣ where
  carrier := {x | ∃ y : K, v.valuation K ((x : K) * y ^ 2 - 1) < v.valuation K 4}
  one_mem' := ⟨1, by simpa using valuation_four_pos v⟩
  mul_mem' := by
    rintro a b ⟨y, hy⟩ ⟨z, hz⟩
    refine ⟨y * z, ?_⟩
    have h1 : v.valuation K ((a : K) * y ^ 2) = 1 := valuation_eq_one_of_close v hy
    have : ((a * b : Kˣ) : K) * (y * z) ^ 2 - 1
        = (a : K) * y ^ 2 * ((b : K) * z ^ 2 - 1) + ((a : K) * y ^ 2 - 1) := by
      push_cast; ring
    rw [this]
    refine (v.valuation K).map_add_lt ?_ hy
    rwa [map_mul, h1, one_mul]
  inv_mem' := by
    rintro a ⟨y, hy⟩
    refine ⟨(a : K) * y, ?_⟩
    have : ((a⁻¹ : Kˣ) : K) * ((a : K) * y) ^ 2 - 1 = (a : K) * y ^ 2 - 1 := by
      rw [Units.val_inv_eq_inv_val]; field_simp
    rwa [this]

/-- Membership in the subgroup of squares at `v`. -/
theorem mem_localSquares {x : Kˣ} :
    x ∈ localSquares v ↔ ∃ y : K, v.valuation K ((x : K) * y ^ 2 - 1) < v.valuation K 4 :=
  Iff.rfl

/-- Squares are squares at every place. -/
theorem sq_mem_localSquares (y : Kˣ) : y ^ 2 ∈ localSquares v :=
  ⟨((y⁻¹ : Kˣ) : K), by
    rw [← Units.val_pow_eq_pow_val, ← Units.val_mul, inv_pow, mul_inv_cancel]
    simpa using valuation_four_pos v⟩

/-- The elements of valuation one at `v`. -/
noncomputable def unitsAt : Subgroup Kˣ :=
  ((v.valuation K).toMonoidWithZeroHom.toMonoidHom.comp (Units.coeHom K)).ker

/-- Membership in the subgroup of units at `v`. -/
theorem mem_unitsAt {x : Kˣ} : x ∈ unitsAt v ↔ v.valuation K (x : K) = 1 := Iff.rfl

/-- The exponent of the congruence that decides whether a unit at `v` is a square there. -/
noncomputable abbrev deepExp : ℕ := 2 * twoExp v + 1

/-- Being smaller than `4` at `v` means lying in the corresponding power of `v`. -/
theorem valuation_lt_four_iff (r : 𝓞 K) :
    v.valuation K (algebraMap _ K r) < v.valuation K 4 ↔ r ∈ v.asIdeal ^ deepExp v := by
  rw [← v.intValuation_le_pow_iff_mem, valuation_four, v.valuation_of_algebraMap]
  rcases eq_or_ne (v.intValuation r) 0 with h | h
  · simp [h]
  · rw [← exp_log h, exp_lt_exp, exp_le_exp]; push_cast [deepExp]; omega

/-- Being smaller than `2` at `v` means lying in the corresponding power of `v`. -/
theorem valuation_lt_two_iff (r : 𝓞 K) :
    v.valuation K (algebraMap _ K r) < v.valuation K 2 ↔ r ∈ v.asIdeal ^ (twoExp v + 1) := by
  rw [← v.intValuation_le_pow_iff_mem, valuation_two, v.valuation_of_algebraMap]
  rcases eq_or_ne (v.intValuation r) 0 with h | h
  · simp [h]
  · rw [← exp_log h, exp_lt_exp, exp_le_exp]; push_cast; omega

/-- Every unit at `v` is congruent to an integer beyond `4`. -/
theorem exists_integer_close {x : K} (hx : v.valuation K x ≤ 1) :
    ∃ a : 𝓞 K, v.valuation K (algebraMap _ K a - x) < v.valuation K 4 :=
  v.exists_valuation_sub_lt_of_integer hx (Units.mk0 _ (valuation_four_pos v).ne')

/-- The image of an integer congruent to a unit beyond `4` is a unit modulo that power. -/
theorem isUnit_mk_of_close {x : K} {a : 𝓞 K} (hx : v.valuation K x = 1)
    (h : v.valuation K (algebraMap _ K a - x) < v.valuation K 4) :
    IsUnit (Ideal.Quotient.mk (v.asIdeal ^ deepExp v) a) := by
  obtain ⟨b, hb⟩ := exists_integer_close v (x := x⁻¹) (by simp [hx])
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ b) ?_
  rw [← map_mul, ← (Ideal.Quotient.mk _).map_one, Ideal.Quotient.eq, ← valuation_lt_four_iff]
  have hx0 : x ≠ 0 := fun h0 => by simp [h0] at hx
  have : algebraMap (𝓞 K) K (a * b - 1)
      = algebraMap _ K b * (algebraMap _ K a - x) + x * (algebraMap _ K b - x⁻¹) := by
    rw [map_sub, map_mul, map_one]; field_simp; ring
  rw [this]
  refine (v.valuation K).map_add_lt ?_ ?_
  · rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left' (v.valuation_le_one _)) h
  · rwa [map_mul, hx, one_mul]

/-- Reduction of the units at `v` modulo the power of `v` beyond `4`. -/
noncomputable def unitReduction :
    unitsAt v →* (𝓞 K ⧸ v.asIdeal ^ deepExp v)ˣ :=
  MonoidHom.mk'
    (fun x => (isUnit_mk_of_close v ((mem_unitsAt v).1 x.2)
      (exists_integer_close v ((mem_unitsAt v).1 x.2).le).choose_spec).unit)
    (by
      intro x y
      ext
      simp only [IsUnit.unit_spec, Units.val_mul]
      rw [← map_mul, Ideal.Quotient.eq, ← valuation_lt_four_iff]
      set a := (exists_integer_close v ((mem_unitsAt v).1 x.2).le).choose
      set b := (exists_integer_close v ((mem_unitsAt v).1 y.2).le).choose
      set c := (exists_integer_close v ((mem_unitsAt v).1 (x * y).2).le).choose
      have ha := (exists_integer_close v ((mem_unitsAt v).1 x.2).le).choose_spec
      have hb := (exists_integer_close v ((mem_unitsAt v).1 y.2).le).choose_spec
      have hc := (exists_integer_close v ((mem_unitsAt v).1 (x * y).2).le).choose_spec
      have : algebraMap (𝓞 K) K (c - a * b)
          = (algebraMap _ K c - ((x * y : unitsAt v) : Kˣ)) -
            (algebraMap _ K b * (algebraMap _ K a - ((x : Kˣ) : K))
              + ((x : Kˣ) : K) * (algebraMap _ K b - ((y : Kˣ) : K))) := by
        rw [map_sub, map_mul]; push_cast; ring
      rw [this]
      refine (v.valuation K).map_sub_lt hc ((v.valuation K).map_add_lt ?_ ?_)
      · rw [map_mul]
        exact lt_of_le_of_lt (mul_le_of_le_one_left' (v.valuation_le_one _)) ha
      · rwa [map_mul, (mem_unitsAt v).1 x.2, one_mul])

/-- The reduction of a unit is the class of any integer congruent to it beyond `4`. -/
theorem unitReduction_eq_of_close (x : unitsAt v) {a : 𝓞 K}
    (h : v.valuation K (algebraMap _ K a - ((x : Kˣ) : K)) < v.valuation K 4) :
    (unitReduction v x : 𝓞 K ⧸ v.asIdeal ^ deepExp v) = Ideal.Quotient.mk _ a := by
  simp only [unitReduction, MonoidHom.mk'_apply, IsUnit.unit_spec]
  rw [Ideal.Quotient.eq, ← valuation_lt_four_iff, map_sub]
  have := (exists_integer_close v ((mem_unitsAt v).1 x.2).le).choose_spec
  simpa using (v.valuation K).map_sub_lt this h

/-- Reduction of units at `v` is surjective. -/
theorem unitReduction_surjective : Function.Surjective (unitReduction v) := by
  intro g
  obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (g : 𝓞 K ⧸ v.asIdeal ^ deepExp v)
  have hmem : a ∉ v.asIdeal := by
    intro hm
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑g⁻¹ : 𝓞 K ⧸ v.asIdeal ^ deepExp v)
    have h1 : a * b - 1 ∈ v.asIdeal ^ deepExp v := by
      rw [← Ideal.Quotient.eq, map_mul, ha, hb, Units.mul_inv, map_one]
    have h2 : a * b - 1 ∈ v.asIdeal := Ideal.pow_le_self (by simp [deepExp]) h1
    exact v.isPrime.ne_top ((Ideal.eq_top_iff_one _).2
      (by simpa using v.asIdeal.sub_mem (v.asIdeal.mul_mem_right b hm) h2))
  have hval : v.valuation K (algebraMap _ K a) = 1 := v.valuation_eq_one_iff_notMem.2 hmem
  have h0 : algebraMap (𝓞 K) K a ≠ 0 := fun h => by simp [h] at hval
  refine ⟨⟨Units.mk0 _ h0, hval⟩, Units.ext ?_⟩
  rw [unitReduction_eq_of_close v _ (a := a), ha]
  simpa using valuation_four_pos v

/-- A unit at `v` is a square there exactly when its reduction beyond `4` is a square. -/
theorem comap_range_sq :
    (powMonoidHom 2 : (𝓞 K ⧸ v.asIdeal ^ deepExp v)ˣ →* _).range.comap (unitReduction v)
      = (localSquares v).subgroupOf (unitsAt v) := by
  ext x
  simp only [Subgroup.mem_comap, MonoidHom.mem_range, powMonoidHom_apply,
    Subgroup.mem_subgroupOf, mem_localSquares]
  obtain ⟨a, ha⟩ := exists_integer_close v ((mem_unitsAt v).1 x.2).le
  constructor
  · rintro ⟨g, hg⟩
    obtain ⟨b, hb⟩ := Ideal.Quotient.mk_surjective (↑g⁻¹ : 𝓞 K ⧸ v.asIdeal ^ deepExp v)
    refine ⟨algebraMap _ K b, ?_⟩
    have h1 : a * b ^ 2 - 1 ∈ v.asIdeal ^ deepExp v := by
      rw [← Ideal.Quotient.eq, map_mul, map_pow, hb, map_one,
        ← unitReduction_eq_of_close v x ha, ← hg, Units.val_pow_eq_pow_val, ← mul_pow,
        Units.mul_inv, one_pow]
    rw [← valuation_lt_four_iff, map_sub, map_mul, map_pow, map_one] at h1
    have : ((x : Kˣ) : K) * algebraMap _ K b ^ 2 - 1
        = (algebraMap _ K a * algebraMap _ K b ^ 2 - 1)
          - (algebraMap _ K a - ((x : Kˣ) : K)) * algebraMap _ K b ^ 2 := by ring
    rw [this]
    refine (v.valuation K).map_sub_lt h1 ?_
    rw [map_mul, map_pow]
    exact lt_of_le_of_lt (mul_le_of_le_one_right' (pow_le_one' (v.valuation_le_one b) 2)) ha
  · rintro ⟨y, hy⟩
    have h1 := valuation_eq_one_of_close v hy
    rw [map_mul, (mem_unitsAt v).1 x.2, one_mul, map_pow, pow_eq_one_iff, or_iff_left two_ne_zero] at h1
    have hy0 : y ≠ 0 := fun h => by simp [h] at h1
    have hu : Units.mk0 y hy0 ∈ unitsAt v := (mem_unitsAt v).2 h1
    refine ⟨(unitReduction v ⟨_, hu⟩)⁻¹, ?_⟩
    rw [← map_inv, ← map_pow]
    ext
    rw [unitReduction_eq_of_close v x ha, unitReduction_eq_of_close]
    have hyv : v.valuation K (y ^ 2) = 1 := by rw [map_pow, h1, one_pow]
    have : algebraMap (𝓞 K) K a - (((⟨_, hu⟩ : unitsAt v)⁻¹ ^ 2 : unitsAt v) : Kˣ)
        = (algebraMap _ K a - ((x : Kˣ) : K)) + (((x : Kˣ) : K) * y ^ 2 - 1) * (y ^ 2)⁻¹ := by
      push_cast [Units.val_mk0]; field_simp; ring
    rw [this]
    refine (v.valuation K).map_add_lt ha ?_
    rw [map_mul, map_inv₀, hyv, inv_one, mul_one]
    exact hy

/-- The number of square roots of `1` modulo the power of `v` beyond `4`. -/
theorem card_ker_sq :
    Nat.card (powMonoidHom 2 : (𝓞 K ⧸ v.asIdeal ^ deepExp v)ˣ →* _).ker
      = 2 * Ideal.absNorm v.asIdeal ^ twoExp v := by
  classical
  set N := v.asIdeal ^ deepExp v with hN
  set J := v.asIdeal ^ (twoExp v + 1) with hJ
  set π := Ideal.Quotient.mk N
  have hNJ : N ≤ J := Ideal.pow_le_pow_right (by simp [deepExp]; omega)
  have hfin : Finite (𝓞 K ⧸ N) := Ideal.finiteQuotientOfFreeOfNeBot N (pow_ne_zero _ v.ne_bot)
  let A : Set (𝓞 K ⧸ N) := π '' (J : Set (𝓞 K))
  have hA : Nat.card A = Ideal.absNorm v.asIdeal ^ twoExp v := by
    have h1 := Subgroup.relIndex_mul_index (K := AddSubgroup.toSubgroup J.toAddSubgroup)
      (H := AddSubgroup.toSubgroup N.toAddSubgroup) hNJ
    rw [AddSubgroup.relIndex_toSubgroup, AddSubgroup.index_toSubgroup,
      AddSubgroup.index_toSubgroup, ← Ideal.absNorm_eq_index, ← Ideal.absNorm_eq_index, hN, hJ,
      map_pow, map_pow] at h1
    have h2 : N.toAddSubgroup.relIndex J.toAddSubgroup = Nat.card A := by
      have := AddSubgroup.relIndex_ker J.toAddSubgroup π.toAddMonoidHom
      rw [show π.toAddMonoidHom.ker = N.toAddSubgroup from by
        ext z; simp [π, Ideal.Quotient.eq_zero_iff_mem]] at this
      rw [this]
      exact Nat.card_congr (Equiv.setCongr (by simp [A, π]))
    rw [h2, show deepExp v = twoExp v + (twoExp v + 1) by simp [deepExp]; omega, pow_add _ (twoExp v) (twoExp v + 1)] at h1
    exact Nat.eq_of_mul_eq_mul_right
      (pow_pos (Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.2 v.ne_bot)) _) h1
  have hmem : ∀ r : 𝓞 K, π r ∈ A ↔ v.valuation K (algebraMap _ K r) < v.valuation K 2 := by
    intro r
    rw [valuation_lt_two_iff]
    constructor
    · rintro ⟨j, hj, hjr⟩
      have := hNJ (Ideal.Quotient.eq.1 hjr.symm)
      simpa using J.add_mem this hj
    · exact fun h => ⟨r, h, rfl⟩
  have hsq : ∀ r : 𝓞 K, π r * π r = 1 ↔ π r - 1 ∈ A ∨ π r + 1 ∈ A := by
    intro r
    have e1 : π r - 1 = π (r - 1) := by simp
    have e2 : π r + 1 = π (r + 1) := by simp
    rw [e1, e2, hmem, hmem, ← map_mul, ← π.map_one, Ideal.Quotient.eq, ← valuation_lt_four_iff,
      show r * r - 1 = (r - 1) * (r + 1) by ring, map_mul, map_mul,
      show (4 : K) = 2 * 2 by norm_num, map_mul]
    have h20 : 0 < v.valuation K 2 := by rw [valuation_two]; exact exp_pos
    have hs : algebraMap (𝓞 K) K (r + 1) = algebraMap _ K (r - 1) + 2 := by simp; ring
    have hd : algebraMap (𝓞 K) K (r - 1) = algebraMap _ K (r + 1) - 2 := by simp; ring
    constructor
    · intro h
      by_contra! hh
      exact (mul_le_mul' hh.1 hh.2).not_gt h
    · rintro (h | h)
      · calc _ ≤ v.valuation K (algebraMap _ K (r - 1)) * v.valuation K 2 :=
              mul_le_mul' le_rfl (hs ▸ (v.valuation K).map_add_le h.le le_rfl)
          _ < _ := mul_lt_mul_of_pos_right h h20
      · calc _ ≤ v.valuation K 2 * v.valuation K (algebraMap _ K (r + 1)) :=
              mul_le_mul' (hd ▸ (v.valuation K).map_sub_le h.le le_rfl) le_rfl
          _ < _ := mul_lt_mul_of_pos_left h h20
  have e : (powMonoidHom 2 : (𝓞 K ⧸ N)ˣ →* _).ker ≃ {x : 𝓞 K ⧸ N // x * x = 1} :=
    { toFun := fun g => ⟨g.1, by
        have := congrArg Units.val (MonoidHom.mem_ker.1 g.2)
        simpa [sq] using this⟩
      invFun := fun x => ⟨⟨x.1, x.1, x.2, x.2⟩, MonoidHom.mem_ker.2 (Units.ext (by simpa [sq] using x.2))⟩
      left_inv := fun g => Subtype.ext (Units.ext rfl)
      right_inv := fun x => rfl }
  rw [Nat.card_congr e]
  let P : Set (𝓞 K ⧸ N) := (fun z => z + 1) '' A
  let Q : Set (𝓞 K ⧸ N) := (fun z => z - 1) '' A
  have hset : {x : 𝓞 K ⧸ N | x * x = 1} = P ∪ Q := by
    ext x
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
    refine (hsq r).trans ?_
    simp only [Set.mem_union, P, Q, Set.mem_image]
    constructor
    · rintro (h | h)
      · exact Or.inl ⟨_, h, sub_add_cancel _ _⟩
      · exact Or.inr ⟨_, h, add_sub_cancel_right _ _⟩
    · rintro (⟨z, hz, h⟩ | ⟨z, hz, h⟩)
      · left; rw [show π r = z + 1 from h.symm, add_sub_cancel_right]; exact hz
      · right; rw [show π r = z - 1 from h.symm, sub_add_cancel]; exact hz
  have hdisj : Disjoint P Q := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ ⟨w, hw, h⟩
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective z
    obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective w
    rw [hmem] at hz hw
    have hNm : (b - 1) - (a + 1) ∈ N := by
      rw [← Ideal.Quotient.eq]; simpa [π] using h
    rw [← valuation_lt_four_iff] at hNm
    have h4 : v.valuation K 4 ≤ v.valuation K 2 := by
      rw [show (4 : K) = 2 * 2 by norm_num, map_mul]
      exact mul_le_of_le_one_left' (valuation_two_le_one v)
    have : (2 : K) = algebraMap _ K b - algebraMap _ K a - algebraMap _ K ((b - 1) - (a + 1)) := by
      simp; ring
    have hlt := (v.valuation K).map_sub_lt ((v.valuation K).map_sub_lt hw hz) (hNm.trans_le h4)
    rw [← this] at hlt
    exact lt_irrefl _ hlt
  calc Nat.card {x : 𝓞 K ⧸ N // x * x = 1}
      = Set.ncard (P ∪ Q) := by rw [← Nat.card_coe_set_eq, ← hset]; rfl
    _ = P.ncard + Q.ncard := Set.ncard_union_eq hdisj
    _ = _ := by
      rw [show P.ncard = A.ncard from Set.ncard_image_of_injective _ (fun a b h => by simpa using h),
        show Q.ncard = A.ncard from Set.ncard_image_of_injective _ (fun a b h => by simpa using h),
        ← Nat.card_coe_set_eq, hA]
      omega

/-- The index of the squares at `v` among the units at `v`. -/
theorem relIndex_localSquares :
    (localSquares v).relIndex (unitsAt v) = 2 * Ideal.absNorm v.asIdeal ^ twoExp v := by
  classical
  have hfin : Finite (𝓞 K ⧸ v.asIdeal ^ deepExp v) :=
    Ideal.finiteQuotientOfFreeOfNeBot _ (pow_ne_zero _ v.ne_bot)
  rw [Subgroup.relIndex, ← comap_range_sq,
    Subgroup.index_comap_of_surjective _ (unitReduction_surjective v), ← card_ker_sq v]
  have h1 := Subgroup.card_mul_index
    (powMonoidHom 2 : (𝓞 K ⧸ v.asIdeal ^ deepExp v)ˣ →* _).ker
  rw [Subgroup.index_ker] at h1
  have h2 := Subgroup.card_mul_index
    (powMonoidHom 2 : (𝓞 K ⧸ v.asIdeal ^ deepExp v)ˣ →* _).range
  rw [← h2, mul_comm] at h1
  exact Nat.eq_of_mul_eq_mul_left Nat.card_pos h1.symm

/-- The index of the squares at `v` is four times the absolute norm of the part of `2` at `v`. -/
theorem index_localSquares :
    (localSquares v).index = 4 * Ideal.absNorm v.asIdeal ^ twoExp v := by
  classical
  have hU := relIndex_localSquares v
  let f : Kˣ →* Multiplicative (ZMod 2) := MonoidHom.mk'
    (fun x => Multiplicative.ofAdd ((log (v.valuation K (x : K)) : ℤ) : ZMod 2))
    (fun x y => by
      rw [← ofAdd_add, ← Int.cast_add, ← log_mul (by simp) (by simp), ← map_mul,
        Units.val_mul])
  have hsurj : Function.Surjective f := by
    intro z
    obtain ⟨n, hn⟩ := ZMod.intCast_surjective z.toAdd
    obtain ⟨x, hx⟩ := v.valuation_surjective K (exp n)
    exact ⟨Units.mk0 x (fun h => by simp [h] at hx; exact exp_ne_zero hx.symm),
      by simp [f, hx, hn]⟩
  have hle : localSquares v ≤ f.ker := by
    rintro x ⟨y, hy⟩
    have h1 := valuation_eq_one_of_close v hy
    rw [MonoidHom.mem_ker]
    rw [map_mul, map_pow] at h1
    have h2 := congrArg log h1
    rw [log_mul (by simp) (fun h => by simp [h] at h1), log_pow, log_one] at h2
    have h3 : (((log (v.valuation K (x : K))) + 2 • log (v.valuation K y) : ℤ) : ZMod 2) = 0 := by
      rw [h2, Int.cast_zero]
    simpa [f, show (2 : ZMod 2) = 0 from rfl] using h3
  have hker : f.ker = unitsAt v ⊔ localSquares v := by
    refine le_antisymm ?_ (sup_le ?_ hle)
    · intro x hx
      rw [MonoidHom.mem_ker] at hx
      have h0 : ((log (v.valuation K (x : K)) : ℤ) : ZMod 2) = 0 := by simpa [f] using hx
      obtain ⟨m, hm⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 h0
      obtain ⟨z, hz⟩ := v.valuation_surjective K (exp m)
      have hz0 : z ≠ 0 := fun h => by simp [h] at hz; exact exp_ne_zero hz.symm
      rw [show x = (x * (Units.mk0 z hz0 ^ 2)⁻¹) * Units.mk0 z hz0 ^ 2 by simp]
      refine Subgroup.mul_mem_sup ((mem_unitsAt v).2 ?_) (sq_mem_localSquares v _)
      have hx' : v.valuation K (x : K) = exp m ^ 2 := by
        rw [← exp_log (show v.valuation K (x : K) ≠ 0 by simp), hm, ← exp_nsmul]
        congr 1
      simp [hz, hx']
    · intro x hx
      rw [MonoidHom.mem_ker]
      simp [f, (mem_unitsAt v).1 hx]
  rw [← Subgroup.relIndex_mul_index hle, hker, Subgroup.relIndex_sup_right, hU, ← hker,
    Subgroup.index_ker, MonoidHom.range_eq_top.2 hsurj, Subgroup.card_top,
    Nat.card_eq_fintype_card]
  simp
  ring

end NumberField.LocalSquares
