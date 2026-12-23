/-
Products of a Weyl character with the character of a small representation, all of whose weights
have multiplicity one.
-/
import Canon.Lemmas.RootSystem.HighestRootCharacter
import Canon.Lemmas.RootSystem.WeylMultiplicityCount

/-!
# Products with the character of a small representation

Let `C` be a Cartan datum of finite type and `S` a finite set of weights that is stable under the
simple reflections and small: for `ν` in `S` and every index `i` the coordinate `⟨ν, α_i^∨⟩` is at
least `-1`, or `ν = -α_i`.  The weights of the vector representation of a symplectic or orthogonal
Lie algebra form such a set.

* `QuantumGroup.CartanDatum.weylAlternant_add_of_small`: for a dominant weight `x`, the alternant
  of `x + ν + ρ` is zero if `x + ν` is not dominant, unless `ν = -α_i` with `⟨x, α_i^∨⟩ = 0`; then
  it is the negative of the alternant of `x + ρ`.
* `QuantumGroup.CartanDatum.IsFiniteType.weylCharacter_eq_sum_single`: if `γ` is the only nonzero
  dominant weight of `S`, and `S` contains `0` when it contains the negative of one simple root, and
  of no other, then the Weyl character of `γ` is the sum of the `e^ν` over `S`.
* `QuantumGroup.CartanDatum.IsFiniteType.tensorMultiplicity_eq_of_small`: the multiplicities in the
  product of this character with the Weyl character of a dominant weight `x`: every dominant weight
  `x + ν` occurs once, and the weight `x` does not occur when `⟨x, α_i^∨⟩ = 0` for the simple root
  `α_i` with `-α_i` in `S`.
-/

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

open scoped Classical in
/-- The alternants of the weights `x + ν + ρ` for a dominant weight `x` and a small weight `ν`. -/
theorem weylAlternant_add_of_small {x ν : I → ℤ} (hx : C.IsDominant x)
    (hν : ∀ i, -1 ≤ ν i ∨ ν = -C.simpleRoot i) :
    C.weylAlternant (x + C.rho + ν) =
      (if C.IsDominant (x + ν) then C.weylAlternant (x + ν + C.rho) else 0) -
        if ∃ i, ν = -C.simpleRoot i ∧ x i = 0 then C.weylAlternant (x + C.rho) else 0 := by
  have hneg : ∀ i j, ν = -C.simpleRoot i → ν j < 0 → i = j ∧ ν j = -2 := fun i j h hj => by
    have hval : ν j = -C.cartan j i := by rw [h]; rfl
    by_cases hij : i = j
    · subst hij
      exact ⟨rfl, by rw [hval, C.cartan_diag]⟩
    · have := C.cartan_nonpos j i (Ne.symm hij)
      omega
  by_cases hd : C.IsDominant (x + ν)
  · rw [if_pos hd, if_neg, sub_zero, add_right_comm]
    rintro ⟨i, hi, hxi⟩
    have h1 := hd i
    have h2 : ν i = -C.cartan i i := by rw [hi]; rfl
    rw [C.cartan_diag] at h2
    rw [Pi.add_apply, hxi, h2] at h1
    omega
  · rw [if_neg hd, zero_sub]
    obtain ⟨i, hi⟩ := not_forall.1 hd
    rw [Pi.add_apply, not_le] at hi
    have hxi := hx i
    by_cases hex : ∃ i, ν = -C.simpleRoot i ∧ x i = 0
    · rw [if_pos hex]
      obtain ⟨j, hj, hxj⟩ := hex
      rw [← weylAlternant_simpleReflection_apply C j]
      congr 1
      rw [simpleReflection, hj, Pi.add_apply, hxj, show C.rho j = 1 from rfl, zero_add, one_smul,
        ← sub_eq_add_neg]
    · rw [if_neg hex, neg_zero]
      refine C.weylAlternant_eq_zero_of_apply_eq_zero (i := i) ?_
      rw [Pi.add_apply, Pi.add_apply, show C.rho i = 1 from rfl]
      rcases hν i with h | h
      · omega
      · have h1 := (hneg i i h (by omega)).2
        have h2 : x i ≠ 0 := fun h0 => hex ⟨i, h, h0⟩
        omega

variable {S : Finset (I → ℤ)}

open scoped Classical in
/-- The character of a small representation: the sum of the `e^ν` over a finite set of small weights
that is stable under the simple reflections, with `γ` as its only nonzero dominant weight. -/
theorem IsFiniteType.weylCharacter_eq_sum_single (hC : C.IsFiniteType)
    (hS : ∀ i, ∀ ν ∈ S, C.simpleReflection i ν ∈ S)
    (hsmall : ∀ ν ∈ S, ∀ i, -1 ≤ ν i ∨ ν = -C.simpleRoot i) {γ : I → ℤ} (hγS : γ ∈ S)
    (hγ0 : γ ≠ 0) (hγ : C.IsDominant γ) (hdom : ∀ ν ∈ S, C.IsDominant ν → ν = γ ∨ ν = 0)
    (hcard : (S.filter fun ν => ∃ i, ν = -C.simpleRoot i).card = if (0 : I → ℤ) ∈ S then 1 else 0) :
    C.weylCharacter γ = ∑ ν ∈ S, AddMonoidAlgebra.single ν (1 : ℤ) := by
  refine C.weylCharacter_eq_of_weylAlternant_mul_eq hC.weylAlternant_rho_ne_zero ?_
  rw [hC.weylAlternant_mul_sum_single hS]
  have h0 : C.IsDominant 0 := fun _ => le_rfl
  have hterm : ∀ ν ∈ S, C.weylAlternant (C.rho + ν) =
      (if ν = γ then C.weylAlternant (γ + C.rho) else 0) +
        (if ν = 0 then C.weylAlternant C.rho else 0) -
          if ∃ i, ν = -C.simpleRoot i then C.weylAlternant C.rho else 0 := by
    intro ν hν
    have h := weylAlternant_add_of_small h0 (hsmall ν hν)
    simp only [zero_add, Pi.zero_apply, and_true] at h
    rw [h]
    congr 1
    by_cases hd : C.IsDominant ν
    · rw [if_pos hd]
      rcases hdom ν hν hd with rfl | rfl
      · rw [if_pos rfl, if_neg hγ0, add_zero]
      · rw [if_neg (Ne.symm hγ0), if_pos rfl, zero_add, zero_add]
    · rw [if_neg hd, if_neg fun h : ν = γ => hd (h ▸ hγ),
        if_neg fun h : ν = 0 => hd (h ▸ h0), add_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    Finset.sum_ite_eq' S γ, if_pos hγS, Finset.sum_ite_eq' S 0, ← Finset.sum_filter,
    Finset.sum_const, hcard]
  split_ifs <;> simp

open scoped Classical in
/-- **The product with a small character.**  Let `γ` be a dominant weight whose Weyl character is
the sum of the `e^ν` over a finite set `S` of small weights that is stable under the simple
reflections, and `x` a dominant weight.  A dominant weight `z` occurs in the product of the
characters of `γ` and `x` once if `z - x` is in `S` and not otherwise, except that the multiplicity
of `x` itself is diminished by the number of the simple roots `α_i` with `⟨x, α_i^∨⟩ = 0` and `-α_i`
in `S`. -/
theorem IsFiniteType.tensorMultiplicity_eq_of_small (hC : C.IsFiniteType)
    (hS : ∀ i, ∀ ν ∈ S, C.simpleReflection i ν ∈ S)
    (hsmall : ∀ ν ∈ S, ∀ i, -1 ≤ ν i ∨ ν = -C.simpleRoot i) {γ x z : I → ℤ} (hγ : C.IsDominant γ)
    (hchar : C.weylCharacter γ = ∑ ν ∈ S, AddMonoidAlgebra.single ν (1 : ℤ))
    (hx : C.IsDominant x) (hz : C.IsDominant z) :
    C.tensorMultiplicity γ x z = (if z - x ∈ S then 1 else 0) -
      if z = x then ((S.filter fun ν => ∃ i, ν = -C.simpleRoot i ∧ x i = 0).card : ℤ) else 0 := by
  have hpos : ∀ {y : I → ℤ}, C.IsDominant y → ∀ i, 0 < (y + C.rho) i := fun hy i => by
    have := hy i
    simp only [Pi.add_apply, rho]
    omega
  rw [← C.weylMultiplicity_weylCharacter_mul hC hγ hx, weylMultiplicity, if_pos hz, mul_assoc,
    mul_comm (C.weylCharacter x), hC.weylAlternant_rho_mul_weylCharacter_of_isDominant hx, hchar,
    mul_comm, hC.weylAlternant_mul_sum_single hS, AddMonoidAlgebra.coeff_sum,
    Finsupp.finsetSum_apply]
  have hterm : ∀ ν ∈ S, (C.weylAlternant (x + C.rho + ν)).coeff (z + C.rho) =
      (if ν = z - x then 1 else 0) -
        if ∃ i, ν = -C.simpleRoot i ∧ x i = 0 then (if z = x then 1 else 0) else 0 := by
    intro ν hν
    rw [weylAlternant_add_of_small hx (hsmall ν hν), AddMonoidAlgebra.coeff_sub, Finsupp.sub_apply]
    congr 1
    · by_cases hd : C.IsDominant (x + ν)
      · rw [if_pos hd, hC.coeff_weylAlternant_of_pos (hpos hd) (hpos hz)]
        exact if_congr (by rw [add_left_inj, eq_sub_iff_add_eq']) rfl rfl
      · rw [if_neg hd, if_neg fun h => hd (by rw [h, add_sub_cancel]; exact hz)]
        rfl
    · split_ifs with h1 h2
      · rw [hC.coeff_weylAlternant_of_pos (hpos hx) (hpos hz), if_pos (by rw [h2])]
      · rw [hC.coeff_weylAlternant_of_pos (hpos hx) (hpos hz),
          if_neg fun h => h2 (add_right_cancel h).symm]
      · rfl
  rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib, Finset.sum_ite_eq' S (z - x),
    ← Finset.sum_filter, Finset.sum_const]
  congr 1
  split_ifs <;> simp

end QuantumGroup.CartanDatum
