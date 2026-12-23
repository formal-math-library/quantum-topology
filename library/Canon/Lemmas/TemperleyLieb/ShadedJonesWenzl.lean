/-
Two-coloured Jones–Wenzl projectors: uniqueness, idempotency, the projectors on at most three
strands, and the comparison with the Jones–Wenzl idempotents for one loop value.
-/
import Canon.TemperleyLieb.ShadedJonesWenzl
import Canon.TemperleyLieb.JonesWenzl
import Canon.Lemmas.TemperleyLieb.ShadedAlgebra
import Canon.Lemmas.TemperleyLieb.WenzlRecursion
import Canon.Lemmas.TemperleyLieb.Clasp
import Canon.Lemmas.TemperleyLieb.JonesWenzl

/-!
# Two-coloured Jones–Wenzl projectors

* `ShadedTL.IsJonesWenzl.mul_eq`, `ShadedTL.IsJonesWenzl.eq_mul`: a projector absorbs products;
* `ShadedTL.IsJonesWenzl.eq`, `ShadedTL.IsJonesWenzl.mul_self`: it is unique and idempotent;
* `ShadedTL.isJonesWenzl_one`, `ShadedTL.isJonesWenzl_two`, `ShadedTL.isJonesWenzl_three`: the
  projectors on at most three strands;
* `ShadedTL.isJonesWenzl_iff_isJonesWenzlIdempotent`: for one loop value the projectors are the
  Jones–Wenzl idempotents of the Temperley–Lieb algebra.
-/

namespace TemperleyLiebB

namespace ShadedTL

universe u

variable {k : Type u} [CommRing k] {δ₁ δ₂ : k} {n : ℕ}

/-- Every basis diagram other than the identity is a generator times a basis diagram. -/
theorem exists_gen_mul_basis_eq {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    ∃ (i : ℕ) (hi : i + 1 < n) (d : Diagram n n),
      basis k δ₁ δ₂ n D = gen k δ₁ δ₂ i hi * basis k δ₁ δ₂ n d := by
  induction D using Diagram.induction_cupCap with
  | hid => exact absurd rfl hD
  | hstep d i hi _ hloop =>
    exact ⟨i, hi, d, (basis_mul_basis_of_loops_eq_zero hloop).symm⟩

/-- Every basis diagram other than the identity is a basis diagram times a generator. -/
theorem exists_basis_mul_gen_eq {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    ∃ (i : ℕ) (hi : i + 1 < n) (d : Diagram n n),
      basis k δ₁ δ₂ n D = basis k δ₁ δ₂ n d * gen k δ₁ δ₂ i hi := by
  have key : ∀ E : Diagram n n, E ≠ Diagram.id n → ∃ (i : ℕ) (hi : i + 1 < n) (d : Diagram n n),
      (Diagram.cupCap i hi).loops d = 0 ∧ (Diagram.cupCap i hi).comp d = E.flip := by
    intro E hE
    induction E using Diagram.induction_cupCap with
    | hid => exact absurd rfl hE
    | hstep d i hi _ hloop =>
      refine ⟨i, hi, d.flip, ?_, ?_⟩
      · rw [← Diagram.flip_cupCap i hi, Diagram.loops_flip, hloop]
      · rw [Diagram.flip_comp, Diagram.flip_cupCap]
  have hD' : D.flip ≠ Diagram.id n := fun h =>
    hD (by rw [← Diagram.flip_flip D, h, Diagram.flip_id])
  obtain ⟨i, hi, d, hl, hc⟩ := key D.flip hD'
  refine ⟨i, hi, d, ?_⟩
  rw [gen, basis_mul_basis_of_loops_eq_zero hl, hc, Diagram.flip_flip]

/-- The coefficient of the identity diagram in a basis diagram. -/
theorem repr_basis_id (D : Diagram n n) :
    (basis k δ₁ δ₂ n).repr (basis k δ₁ δ₂ n D) (Diagram.id n) = if D =
      Diagram.id n then 1 else 0 := by
  rw [Module.Basis.repr_self, Finsupp.single_apply]

/-- The coefficient of the identity diagram in the unit is one. -/
theorem repr_one_id : (basis k δ₁ δ₂ n).repr (1 : ShadedTL k δ₁ δ₂ n) (Diagram.id n) = 1 := by
  rw [← basis_id, repr_basis_id, if_pos rfl]

/-- The coefficient of the identity diagram in a generator is zero. -/
theorem repr_gen_id (i : ℕ) (hi : i + 1 < n) :
    (basis k δ₁ δ₂ n).repr (gen k δ₁ δ₂ i hi) (Diagram.id n) = 0 := by
  rw [gen, repr_basis_id, if_neg (Diagram.cupCap_ne_id i hi)]

/-- The coefficient of the identity diagram in a product of two generators is zero. -/
theorem repr_gen_mul_gen_id (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n) :
    (basis k δ₁ δ₂ n).repr (gen k δ₁ δ₂ i hi * gen k δ₁ δ₂ j hj) (Diagram.id n) = 0 := by
  rw [gen, gen, basis_mul_basis, map_smul, Finsupp.smul_apply, repr_basis_id, if_neg, smul_zero]
  exact fun h => Diagram.cupCap_ne_id i hi (Diagram.eq_id_of_comp_eq_id h).2

namespace IsJonesWenzl

variable {p q : ShadedTL k δ₁ δ₂ n}

/-- A projector is annihilated on the right by every basis diagram other than the identity. -/
theorem mul_basis (hp : IsJonesWenzl p) {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    p * basis k δ₁ δ₂ n D = 0 := by
  obtain ⟨i, hi, d, h⟩ := exists_gen_mul_basis_eq (k := k) (δ₁ := δ₁) (δ₂ := δ₂) hD
  rw [h, ← mul_assoc, (hp.2 i hi).2, zero_mul]

/-- A projector is annihilated on the left by every basis diagram other than the identity. -/
theorem basis_mul (hp : IsJonesWenzl p) {D : Diagram n n} (hD : D ≠ Diagram.id n) :
    basis k δ₁ δ₂ n D * p = 0 := by
  obtain ⟨i, hi, d, h⟩ := exists_basis_mul_gen_eq (k := k) (δ₁ := δ₁) (δ₂ := δ₂) hD
  rw [h, mul_assoc, (hp.2 i hi).1, mul_zero]

/-- A projector absorbs multiplication on the right: the product is the projector times the
coefficient of the identity diagram in the other factor. -/
theorem mul_eq (hp : IsJonesWenzl p) (x : ShadedTL k δ₁ δ₂ n) :
    p * x = (basis k δ₁ δ₂ n).repr x (Diagram.id n) • p :=
  Absorbing.mul_eq_coord_smul (basis k δ₁ δ₂ n) (Diagram.id n) basis_id p
    (fun _ hD => hp.mul_basis hD) x

/-- A projector absorbs multiplication on the left. -/
theorem eq_mul (hp : IsJonesWenzl p) (x : ShadedTL k δ₁ δ₂ n) :
    x * p = (basis k δ₁ δ₂ n).repr x (Diagram.id n) • p :=
  Absorbing.mul_eq_coord_smul_left (basis k δ₁ δ₂ n) (Diagram.id n) basis_id p
    (fun _ hD => hp.basis_mul hD) x

/-- The two-coloured Jones–Wenzl projector on `n` strands is unique. -/
theorem eq (hp : IsJonesWenzl p) (hq : IsJonesWenzl q) : p = q := by
  have h1 := hp.mul_eq q
  have h2 := hq.eq_mul p
  rw [hq.1, one_smul] at h1
  rw [hp.1, one_smul] at h2
  rw [← h1, h2]

/-- A two-coloured Jones–Wenzl projector is idempotent. -/
theorem mul_self (hp : IsJonesWenzl p) : p * p = p := by
  rw [hp.mul_eq p, hp.1, one_smul]

end IsJonesWenzl

/-- On at most one strand the projector is the unit. -/
theorem isJonesWenzl_one (hn : n ≤ 1) : IsJonesWenzl (1 : ShadedTL k δ₁ δ₂ n) :=
  ⟨repr_one_id, fun i h => absurd h (by omega)⟩

/-- The unit is a projector only on at most one strand, unless the ring of scalars is trivial. -/
theorem not_isJonesWenzl_one [Nontrivial k] (hn : 2 ≤ n) :
    ¬ IsJonesWenzl (1 : ShadedTL k δ₁ δ₂ n) := by
  intro h
  have h1 := (h.2 0 (by omega)).1
  rw [mul_one, gen] at h1
  exact (basis k δ₁ δ₂ n).ne_zero _ h1

/-- Zero is not a projector, unless the ring of scalars is trivial. -/
theorem not_isJonesWenzl_zero [Nontrivial k] : ¬ IsJonesWenzl (0 : ShadedTL k δ₁ δ₂ n) := by
  intro h
  have h1 := h.1
  rw [map_zero, Finsupp.zero_apply] at h1
  exact zero_ne_one h1

/-- The projector on two strands: the unit minus the generator divided by the first loop
value. -/
theorem isJonesWenzl_two (u : k) (hu : u * δ₁ = 1) :
    IsJonesWenzl (1 - u • gen k δ₁ δ₂ 0 (Nat.lt_succ_self 1) : ShadedTL k δ₁ δ₂ 2) := by
  have hsq := gen_mul_self (k := k) (δ₁ := δ₁) (δ₂ := δ₂) 0 (Nat.lt_succ_self 1)
  rw [if_pos (by decide : Even 0)] at hsq
  refine ⟨?_, fun i h => ?_⟩
  · rw [map_sub, map_smul, Finsupp.sub_apply, Finsupp.smul_apply, repr_one_id, repr_gen_id,
      smul_zero, sub_zero]
  · have hi : i = 0 := by omega
    subst hi
    constructor
    · rw [mul_sub, mul_one, mul_smul_comm, hsq, smul_smul, hu, one_smul, sub_self]
    · rw [sub_mul, one_mul, smul_mul_assoc, hsq, smul_smul, hu, one_smul, sub_self]

/-- On two strands a projector exists only if the first loop value is a unit. -/
theorem isUnit_of_isJonesWenzl_two {p : ShadedTL k δ₁ δ₂ 2} (hp : IsJonesWenzl p) : IsUnit δ₁ := by
  have hsq := gen_mul_self (k := k) (δ₁ := δ₁) (δ₂ := δ₂) 0 (Nat.lt_succ_self 1)
  rw [if_pos (by decide : Even 0)] at hsq
  have hD : ∀ D : Diagram 2 2, D = Diagram.id 2 ∨ D = Diagram.cupCap 0 (Nat.lt_succ_self 1) := by
    decide
  have h1 := hp.eq_mul (gen k δ₁ δ₂ 0 (Nat.lt_succ_self 1))
  rw [repr_gen_id, zero_smul] at h1
  -- expand `p` in the basis
  have hexp : p = 1 + (basis k δ₁ δ₂ 2).repr p (Diagram.cupCap 0 (Nat.lt_succ_self 1)) •
      gen k δ₁ δ₂ 0 (Nat.lt_succ_self 1) := by
    apply (basis k δ₁ δ₂ 2).repr.injective
    ext D
    rcases hD D with rfl | rfl
    · rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, repr_one_id, repr_gen_id,
        smul_zero, add_zero, hp.1]
    · rw [map_add, map_smul, Finsupp.add_apply, Finsupp.smul_apply, ← basis_id, gen,
        Module.Basis.repr_self, Module.Basis.repr_self, Finsupp.single_apply, Finsupp.single_apply,
        if_neg (Diagram.cupCap_ne_id 0 _).symm, if_pos rfl, zero_add, smul_eq_mul, mul_one]
  rw [hexp, mul_add, mul_one, mul_smul_comm, hsq, smul_smul] at h1
  have h2 := congrArg (fun x => (basis k δ₁ δ₂ 2).repr x (Diagram.cupCap 0 (Nat.lt_succ_self 1))) h1
  simp only [gen, map_add, map_smul, Module.Basis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
    Finsupp.single_eq_same, smul_eq_mul, mul_one, map_zero, Finsupp.zero_apply] at h2
  exact IsUnit.of_mul_eq_one (-(basis k δ₁ δ₂ 2).repr p (Diagram.cupCap 0 (Nat.lt_succ_self 1)))
    (by linear_combination -h2)

/-- Two elements `e`, `f` of an algebra with `e e = a e`, `f f = b f`, `e f e = e` and
`f e f = f` annihilate, on both sides, the element `1 - b u e - a u f + u (e f + f e)`, where
`u` is the inverse of `a b - 1`. -/
theorem mul_eq_zero_of_relations {A : Type*} [Ring A] [Algebra k A] {e f : A} {a b u : k}
    (hee : e * e = a • e) (hff : f * f = b • f) (hefe : e * f * e = e) (hfef : f * e * f = f)
    (hu : u * (a * b - 1) = 1) :
    (e * (1 - (b * u) • e - (a * u) • f + u • (e * f + f * e)) = 0 ∧
      (1 - (b * u) • e - (a * u) • f + u • (e * f + f * e)) * e = 0) ∧
    (f * (1 - (b * u) • e - (a * u) • f + u • (e * f + f * e)) = 0 ∧
      (1 - (b * u) • e - (a * u) • f + u • (e * f + f * e)) * f = 0) := by
  have hfee : f * e * e = a • (f * e) := by rw [mul_assoc, hee, mul_smul_comm]
  have heff : e * f * f = b • (e * f) := by rw [mul_assoc, hff, mul_smul_comm]
  have h1 : e * (1 - (b * u) • e - (a * u) • f + u • (e * f + f * e)) =
      (1 - u * (a * b - 1)) • e := by
    simp only [mul_add, mul_sub, mul_one, mul_smul_comm, ← mul_assoc, hee, hefe, smul_mul_assoc]
    module
  have h2 : (1 - (b * u) • e - (a * u) • f + u • (e * f + f * e)) * e =
      (1 - u * (a * b - 1)) • e := by
    simp only [add_mul, sub_mul, one_mul, smul_mul_assoc, hee, hefe, hfee]
    module
  have h3 : f * (1 - (b * u) • e - (a * u) • f + u • (e * f + f * e)) =
      (1 - u * (a * b - 1)) • f := by
    simp only [mul_add, mul_sub, mul_one, mul_smul_comm, ← mul_assoc, hff, hfef, smul_mul_assoc]
    module
  have h4 : (1 - (b * u) • e - (a * u) • f + u • (e * f + f * e)) * f =
      (1 - u * (a * b - 1)) • f := by
    simp only [add_mul, sub_mul, one_mul, smul_mul_assoc, hff, hfef, heff]
    module
  rw [h1, h2, h3, h4, hu, sub_self, zero_smul, zero_smul]
  exact ⟨⟨rfl, rfl⟩, rfl, rfl⟩

/-- The projector on three strands: with `u` the inverse of `δ₁ * δ₂ - 1`, it is
`1 - δ₂ u e - δ₁ u f + u (e f + f e)` for the two generators `e`, `f`. -/
theorem isJonesWenzl_three (u : k) (hu : u * (δ₁ * δ₂ - 1) = 1) :
    IsJonesWenzl (1 - (δ₂ * u) • gen k δ₁ δ₂ 0 (by decide : 0 + 1 < 3) -
      (δ₁ * u) • gen k δ₁ δ₂ 1 (Nat.lt_succ_self 2) +
      u • (gen k δ₁ δ₂ 0 (by decide : 0 + 1 < 3) * gen k δ₁ δ₂ 1 (Nat.lt_succ_self 2) +
        gen k δ₁ δ₂ 1 (Nat.lt_succ_self 2) * gen k δ₁ δ₂ 0 (by decide : 0 + 1 < 3)) :
      ShadedTL k δ₁ δ₂ 3) := by
  have hee := gen_mul_self (k := k) (δ₁ := δ₁) (δ₂ := δ₂) 0 (by decide : 0 + 1 < 3)
  have hff := gen_mul_self (k := k) (δ₁ := δ₁) (δ₂ := δ₂) 1 (Nat.lt_succ_self 2)
  rw [if_pos (by decide : Even 0)] at hee
  rw [if_neg (by decide : ¬ Even 1)] at hff
  have hefe := gen_mul_gen_mul_gen (k := k) (δ₁ := δ₁) (δ₂ := δ₂) 0 1 (by decide : 0 + 1 < 3)
    (Nat.lt_succ_self 2) (Or.inl rfl)
  have hfef := gen_mul_gen_mul_gen (k := k) (δ₁ := δ₁) (δ₂ := δ₂) 1 0 (Nat.lt_succ_self 2)
    (by decide : 0 + 1 < 3) (Or.inr rfl)
  obtain ⟨h0, h1⟩ := mul_eq_zero_of_relations hee hff hefe hfef hu
  refine ⟨?_, fun i h => ?_⟩
  · simp only [map_add, map_sub, map_smul, Finsupp.add_apply, Finsupp.sub_apply,
      Finsupp.smul_apply, repr_one_id, repr_gen_id, repr_gen_mul_gen_id, smul_zero, sub_zero,
      add_zero]
  · have hi : i = 0 ∨ i = 1 := by omega
    rcases hi with rfl | rfl
    · exact h0
    · exact h1

/-- For one loop value, the coefficient of the identity diagram is the same in the two
algebras. -/
theorem eps_equivTL (δ : k) (p : ShadedTL k δ δ n) :
    TL.eps k δ n (equivTL k n δ p) = (basis k δ δ n).repr p (Diagram.id n) :=
  rfl

/-- For one loop value, the two-coloured Jones–Wenzl projectors are the Jones–Wenzl idempotents
of the Temperley–Lieb algebra. -/
theorem isJonesWenzl_iff_isJonesWenzlIdempotent {δ : k} (p : ShadedTL k δ δ n) :
    IsJonesWenzl p ↔ IsJonesWenzlIdempotent (equivTL k n δ p) := by
  constructor
  · intro hp
    have he : TL.eps k δ n (equivTL k n δ p) = 1 := by rw [eps_equivTL, hp.1]
    refine ⟨?_, TL.clasp_sub_one_mem_span he, fun i hi => ⟨?_, ?_⟩⟩
    · rw [← map_mul, hp.mul_self]
    · rw [← equivTL_gen, ← map_mul, (hp.2 i hi).1, map_zero]
    · rw [← equivTL_gen, ← map_mul, (hp.2 i hi).2, map_zero]
  · rintro ⟨-, h2, h3⟩
    refine ⟨?_, fun i hi => ⟨?_, ?_⟩⟩
    · have h := TL.eps_eq_zero_of_mem_span h2
      rwa [map_sub, TL.eps_one, sub_eq_zero, eps_equivTL] at h
    · apply (equivTL k n δ).injective
      rw [map_mul, equivTL_gen, map_zero]
      exact (h3 i hi).1
    · apply (equivTL k n δ).injective
      rw [map_mul, equivTL_gen, map_zero]
      exact (h3 i hi).2

/-- For one loop value at which the Chebyshev polynomials of degree less than `n` take
invertible values, the element given by Wenzl's recursion is the projector on `n` strands. -/
theorem isJonesWenzl_symm_jonesWenzl {δ : k}
    (hΔ : ∀ j : ℕ, j < n → IsUnit ((Polynomial.Chebyshev.S k j).eval δ)) :
    IsJonesWenzl ((equivTL k n δ).symm (jonesWenzl k δ n)) := by
  rw [isJonesWenzl_iff_isJonesWenzlIdempotent, AlgEquiv.apply_symm_apply]
  exact isJonesWenzlIdempotent_jonesWenzl hΔ

end ShadedTL

end TemperleyLiebB
