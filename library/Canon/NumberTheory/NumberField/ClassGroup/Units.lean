import Canon.Computability.Encoding.NumberField
import Canon.NumberTheory.ClassFieldTheory.Modulus
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.Units.Regulator

open scoped NumberField

namespace NumberField

namespace Units

variable {K : Type*} [Field K] [NumberField K]

/-- A family `u_1, …, u_t` of units of `𝓞 K`, with `t = r + s − 1` the unit rank, is a
*fundamental system of units* of `U_K` modulo torsion: every unit `x` is
uniquely `x = ζ · u_1^{m_1} ⋯ u_t^{m_t}` with `ζ ∈ μ(K)` and `m_i ∈ ℤ`. By Dirichlet's unit
theorem such families exist (Mathlib's `fundSystem K` is one). For `t = 0` the empty family is
fundamental, since then every unit is a root of unity.
Original citation: Milne, Algebraic Number Theory (course notes), p. 85.
See more: Stevenhagen, Number Rings, §5, prose after Theorem 5.13.
Catalogue: nt-def-fundamental-system-of-units. -/
def IsFundamentalSystem (u : Fin (rank K) → (𝓞 K)ˣ) : Prop :=
  ∀ x : (𝓞 K)ˣ, ∃! ζm : torsion K × (Fin (rank K) → ℤ), x = ζm.1 * ∏ i, u i ^ ζm.2 i

end Units

namespace Modulus

variable {K : Type*} [Field K] [NumberField K]

open scoped Classical in
/-- The *regulator* `reg(m)` of a modulus `m` of `K`: the volume of a fundamental parallelepiped
for the lattice `ℓ(U_{m,1})`, where `U_{m,1} = U_K ∩ K_{m,1}` is the group of units of `𝓞 K` that
are `≡ 1 mod m` and `ℓ` is the logarithmic embedding. With `ℓ` normalised as for `Reg(K)` (one
infinite place deleted), `reg(1) = Reg(K)` and `reg(m) = [ℓ(U) : ℓ(U_{m,1})] · Reg(K) > 0`.
Original citation: Milne (2020), Class Field Theory, p. 188.
See more: Stevenhagen, Number Rings, Definition 5.15.
Catalogue: nt-def-regulator-of-a-number-field. -/
noncomputable def regulator (m : Modulus K) : ℝ :=
  ZLattice.covolume ((Subgroup.toAddSubgroup (m.unitsCongrOne.comap
    (Units.map (algebraMap (𝓞 K) K : 𝓞 K →* K)))).toIntSubmodule.map
      (Units.logEmbedding K).toIntLinearMap)

end Modulus

namespace RingOfIntegers

variable {K : Type*} [Field K]

/-- Two elements `α, β` of `𝓞 K` generating the same principal ideal, `(α) = (β)`, differ by a
unit: `α/β ∈ U_K`. The unit is the quotient
`α/β` computed in `K`; `β ≠ 0` is required (then also `α ≠ 0`).
Original citation: Milne, Algebraic Number Theory (course notes), p. 93-94.
See more: Stacks Project, Tag 034O.
Catalogue: nt-con-strategy-for-finding-a-system-of-fundamental-units-by-compar. -/
noncomputable def unitOfSpanEq {α β : 𝓞 K} (hβ : β ≠ 0)
    (h : Ideal.span {α} = Ideal.span {β}) : (𝓞 K)ˣ :=
  have hβ' : (β : K) ≠ 0 := coe_ne_zero_iff.mpr hβ
  have hα' : (α : K) ≠ 0 := coe_ne_zero_iff.mpr fun hα => hβ <| by
    rwa [hα, Ideal.span_singleton_eq_bot.mpr rfl, eq_comm, Ideal.span_singleton_eq_bot] at h
  { val := ⟨(α : K) / β, by
      obtain ⟨v, hv⟩ := Ideal.span_singleton_eq_span_singleton.mp h.symm
      rw [← hv, coe_eq_algebraMap, map_mul, mul_div_cancel_left₀ _ hβ']
      exact (v : 𝓞 K).2⟩
    inv := ⟨(β : K) / α, by
      obtain ⟨w, hw⟩ := Ideal.span_singleton_eq_span_singleton.mp h
      rw [← hw, coe_eq_algebraMap, map_mul, mul_div_cancel_left₀ _ hα']
      exact (w : 𝓞 K).2⟩
    val_inv := RingOfIntegers.ext <| by
      change (α : K) / β * (β / α) = 1
      field_simp
    inv_val := RingOfIntegers.ext <| by
      change (β : K) / α * (α / β) = 1
      field_simp }

/-- The unit `unitOfSpanEq hβ h` is `α/β` in `K`.
Original citation: Milne, Algebraic Number Theory (course notes), p. 93-94.
See more: Stacks Project, Tag 034O.
Catalogue: nt-con-strategy-for-finding-a-system-of-fundamental-units-by-compar. -/
@[simp]
theorem coe_unitOfSpanEq {α β : 𝓞 K} (hβ : β ≠ 0) (h : Ideal.span {α} = Ideal.span {β}) :
    ((unitOfSpanEq hβ h : 𝓞 K) : K) = α / β :=
  rfl

end RingOfIntegers

end NumberField

namespace Computability.NumberFieldCode

open NumberField NumberField.Units

/-- The output `(d, R, us)` of the algorithm computing the class group, the regulator and a
fundamental system of units is *correct* for the number field `K` presented by the code `c`, at
precision `k`: for some `ℚ`-basis `b` of `K` with the structure constants of `c`,
`Cl(K) ≅ ⊕_i ℤ/d_iℤ`, `|R − Reg(K)| < 2^{-k}`, and `us` lists the coordinates on `b` of a
fundamental system of units `u_1, …, u_t`. The standard algorithm produces such outputs for
every number field, and its proof of correctness assumes the generalized Riemann hypothesis.
Original citation: Milne, Algebraic Number Theory (course notes), p. 94.
See more: Cohen and Stevenhagen, Computational class field theory, arXiv:0802.3843.
Catalogue: nt-con-algorithm-computing-the-class-group-regulator-and-fundamenta. -/
def IsClassGroupUnitsOutput (c : NumberFieldCode) (K : Type*) [Field K] [NumberField K]
    (k : ℕ) (d : List ℕ) (R : ℚ) (us : List (Fin c.n → ℚ)) : Prop :=
  ∃ b : Module.Basis (Fin c.n) ℚ K, (∀ i j l, b.structureConstants i j l = c.table i j l) ∧
    Nonempty (Additive (ClassGroup (𝓞 K)) ≃+ ((i : Fin d.length) → ZMod d[i])) ∧
    |(R : ℝ) - regulator K| < (2 : ℝ)⁻¹ ^ k ∧
    ∃ u : Fin (rank K) → (𝓞 K)ˣ, IsFundamentalSystem u ∧
      us = List.ofFn fun i => b.equivFun ((u i : 𝓞 K) : K)

end Computability.NumberFieldCode
