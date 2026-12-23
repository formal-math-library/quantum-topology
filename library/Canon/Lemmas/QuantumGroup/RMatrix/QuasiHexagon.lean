/-
The coproduct of the factor `R̃` of the universal R-matrix of the h-adic quantum group.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiParts
import Canon.Lemmas.QuantumGroup.RMatrix.HexagonGlue
import Canon.Lemmas.QuantumGroup.UhCartanFactor
import Canon.Lemmas.Hadic.MiddleLeg

/-!
# The coproduct of the factor `R̃` of the universal R-matrix of `U_h(𝔤)`

Let `w` be a longest word, `k` a field of characteristic zero, `t` a power series with nonzero
constant coefficient, `R̃` the factor `UhB.rMatrix.quasi k C t w` of the universal R-matrix of
`UhB k C t` and `R̊` its Cartan factor `UhB.rMatrix.cartan k C t (-t)`.  The main result is

`(Δ ⊗̂ id) R̃ · R̊₁₃ = R̃₁₃ · R̊₁₃ · R̃₂₃`  and  `(id ⊗̂ Δ) R̃ · R̊₁₃ = R̃₁₃ · R̊₁₃ · R̃₁₂`,

the hexagon identities twisted by `R̊` of `Hadic.IsTwistedBicharacter`
(`UhB.rMatrix.isTwistedBicharacter_quasi`).

Both identities are proved part by part.  Over the field of fractions of `k⟦X⟧` the parts of `R̃`
are the images of the parts `Θ⁽ᵐ⁾` of the quasi-R-matrix of `U_q(𝔤)`
(`UhB.fracTensor_ofUq_quasiLevel`), whose coproduct formulas are `Uq.quasiLevel_comul_fst` and
`Uq.quasiLevel_comul_snd`: every algebra map out of the tensor square of `U_q(𝔤)` is determined
on `Θ⁽ᵐ⁾` by its values on the `E_i ⊗ 1` and the `1 ⊗ F_i`, and these values are computed in
the triple completed tensor products, where the conjugation by `R̊₁₃` moves `K_i` and `K_i⁻¹`
between the legs.  The triple completed tensor products have no `h`-torsion, so the identities
descend from the field of fractions, and the parts are summed with
`Hadic.HasSum.map_mul_unit_eq_of_antidiagonal`.

All intermediate statements live in a triple completed tensor product and are private: only
the main result, stated through `Hadic.IsTwistedBicharacter`, is exported.
-/

namespace QuantumGroup

namespace Uq

open TensorProduct

variable {I : Type*} [Fintype I] [DecidableEq I] {C : CartanDatum I} {k : Type*} [Field k]
  {q : kˣ} {T : Type*} [Ring T] [Algebra k T]

/-- The part of degree `n` of the quasi-R-matrix of `U_q(𝔤)` in the tensor square: the part
`Words.quasiLevel` of the families `E_i ⊗ 1` and `1 ⊗ F_i`. -/
private noncomputable abbrev quasiLevelSq (k : Type*) [Field k] (q : kˣ) {I : Type*} [Fintype I]
    [DecidableEq I] (C : CartanDatum I) (n : ℕ) :
    Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) :=
  Words.quasiLevel q C
    (fun i => E k q (RootDatum.rootLattice C) i ⊗ₜ[k] (1 : Uq k q (RootDatum.rootLattice C)))
    (fun i => (1 : Uq k q (RootDatum.rootLattice C)) ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) n

/-- Conjugation `x ↦ u x v` by an element `u` with two-sided inverse `v`, as an algebra map. -/
private noncomputable def conjHom (k : Type*) [CommSemiring k] {T : Type*} [Semiring T]
    [Algebra k T]
    {u v : T} (huv : u * v = 1) (hvu : v * u = 1) : T →ₐ[k] T where
  toFun x := u * x * v
  map_one' := by rw [mul_one, huv]
  map_mul' x y := by
    have h : ∀ z, v * (u * z) = z := fun z => by rw [← mul_assoc, hvu, one_mul]
    simp only [mul_assoc, h]
  map_zero' := by rw [mul_zero, zero_mul]
  map_add' x y := by rw [mul_add, add_mul]
  commutes' r := by rw [← Algebra.commutes, mul_assoc, huv, mul_one]

/-- The coproduct formula in the first leg for three algebra maps out of the tensor square.
Let `ψ₁`, `ψ₂`, `ψ₃` be algebra maps from `U_q(𝔤)` to `T` with commuting images and `g`, `g₁₃`,
`g₂₃` algebra maps from the tensor square to `T` whose values on the `E_i ⊗ 1` and the `1 ⊗ F_i`
are those of `Δ ⊗ id`, of the legs `1`, `3` and of the legs `2`, `3` twisted by `K_i` in the
leg `1`.  Then `g(Θ⁽ᵐ⁾) = ∑_{p + r = m} g₁₃(Θ⁽ᵖ⁾) g₂₃(Θ⁽ʳ⁾)`. -/
private theorem map_quasiLevel_comul_fst (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ : Uq k q (RootDatum.rootLattice C) →ₐ[k] T)
    (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y))
    (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y))
    (g g₁₃ g₂₃ : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] T)
    (hgE : ∀ i, g (E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1) =
      ψ₁ (E k q (RootDatum.rootLattice C) i) +
        ψ₁ (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) *
          ψ₂ (E k q (RootDatum.rootLattice C) i))
    (hgF : ∀ i, g (1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) =
      ψ₃ (F k q (RootDatum.rootLattice C) i))
    (h₁₃E : ∀ i, g₁₃ (E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1) =
      ψ₁ (E k q (RootDatum.rootLattice C) i))
    (h₁₃F : ∀ i, g₁₃ (1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) =
      ψ₃ (F k q (RootDatum.rootLattice C) i))
    {u v : T} (huv : u * v = 1) (hvu : v * u = 1)
    (h₂₃E : ∀ i, u * g₂₃ (E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1) =
      ψ₂ (E k q (RootDatum.rootLattice C) i) * u)
    (h₂₃F : ∀ i, u * g₂₃ (1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) =
      ψ₁ (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) *
        ψ₃ (F k q (RootDatum.rootLattice C) i) * u) (m : ℕ) :
    g (quasiLevelSq k q C m) = ∑ p ∈ Finset.antidiagonal m,
      g₁₃ (quasiLevelSq k q C p.1) * (u * g₂₃ (quasiLevelSq k q C p.2) * v) := by
  have hc : ∀ x, (conjHom k huv hvu).comp g₂₃ x = u * g₂₃ x * v := fun x => rfl
  have h₂₃E' : ∀ i, (conjHom k huv hvu).comp g₂₃ (E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1) =
      ψ₂ (E k q (RootDatum.rootLattice C) i) := fun i => by
    rw [hc, h₂₃E, mul_assoc, huv, mul_one]
  have h₂₃F' : ∀ i, (conjHom k huv hvu).comp g₂₃ (1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) =
      ψ₁ (K k q (RootDatum.rootLattice C) ((RootDatum.rootLattice C).root i)) *
        ψ₃ (F k q (RootDatum.rootLattice C) i) := fun i => by
    rw [hc, h₂₃F, mul_assoc, huv, mul_one]
  simp only [← hc]
  simp only [Words.map_quasiLevel, hgE, hgF, h₁₃E, h₁₃F, h₂₃E', h₂₃F']
  rw [quasiLevel_comul_fst hC hq ψ₁ ψ₂ ψ₃ h₁₂ h₁₃ h₂₃ m]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  exact Words.quasiLevel_mul_left_eq_mul_right
    (g := fun μ => ψ₁ (K k q (RootDatum.rootLattice C) μ))
    (by rw [K_zero, map_one]) (fun μ ν => by rw [← K_mul_K, map_mul])
    (fun μ j => h₁₂ _ _) (fun μ j => h₁₃ _ _) (RootDatum.rootLattice C).root p.2

/-- The coproduct formula in the second leg for three algebra maps out of the tensor square.
Let `ψ₁`, `ψ₂`, `ψ₃` be algebra maps from `U_q(𝔤)` to `T` with commuting images and `g`, `g₁₃`,
`g₁₂` algebra maps from the tensor square to `T` whose values on the `E_i ⊗ 1` and the `1 ⊗ F_i`
are those of `id ⊗ Δ`, of the legs `1`, `3` and of the legs `1`, `2` twisted by `K_i⁻¹` in the
leg `3`.  Then `g(Θ⁽ᵐ⁾) = ∑_{p + r = m} g₁₃(Θ⁽ᵖ⁾) g₁₂(Θ⁽ʳ⁾)`. -/
private theorem map_quasiLevel_comul_snd (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (ψ₁ ψ₂ ψ₃ : Uq k q (RootDatum.rootLattice C) →ₐ[k] T)
    (h₁₂ : ∀ x y, Commute (ψ₁ x) (ψ₂ y)) (h₁₃ : ∀ x y, Commute (ψ₁ x) (ψ₃ y))
    (h₂₃ : ∀ x y, Commute (ψ₂ x) (ψ₃ y))
    (g g₁₃ g₁₂ : Uq k q (RootDatum.rootLattice C) ⊗[k] Uq k q (RootDatum.rootLattice C) →ₐ[k] T)
    (hgE : ∀ i, g (E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1) =
      ψ₁ (E k q (RootDatum.rootLattice C) i))
    (hgF : ∀ i, g (1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) =
      ψ₂ (F k q (RootDatum.rootLattice C) i) *
          ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) +
        ψ₃ (F k q (RootDatum.rootLattice C) i))
    (h₁₃E : ∀ i, g₁₃ (E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1) =
      ψ₁ (E k q (RootDatum.rootLattice C) i))
    (h₁₃F : ∀ i, g₁₃ (1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) =
      ψ₃ (F k q (RootDatum.rootLattice C) i))
    {u v : T} (huv : u * v = 1) (hvu : v * u = 1)
    (h₁₂E : ∀ i, u * g₁₂ (E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1) =
      ψ₁ (E k q (RootDatum.rootLattice C) i) *
        ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) * u)
    (h₁₂F : ∀ i, u * g₁₂ (1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) =
      ψ₂ (F k q (RootDatum.rootLattice C) i) * u) (m : ℕ) :
    g (quasiLevelSq k q C m) = ∑ p ∈ Finset.antidiagonal m,
      g₁₃ (quasiLevelSq k q C p.1) * (u * g₁₂ (quasiLevelSq k q C p.2) * v) := by
  have hc : ∀ x, (conjHom k huv hvu).comp g₁₂ x = u * g₁₂ x * v := fun x => rfl
  have h₁₂E' : ∀ i, (conjHom k huv hvu).comp g₁₂ (E k q (RootDatum.rootLattice C) i ⊗ₜ[k] 1) =
      ψ₁ (E k q (RootDatum.rootLattice C) i) *
        ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) := fun i => by
    rw [hc, h₁₂E, mul_assoc, huv, mul_one]
  have h₁₂F' : ∀ i, (conjHom k huv hvu).comp g₁₂ (1 ⊗ₜ[k] F k q (RootDatum.rootLattice C) i) =
      ψ₂ (F k q (RootDatum.rootLattice C) i) := fun i => by
    rw [hc, h₁₂F, mul_assoc, huv, mul_one]
  simp only [← hc]
  simp only [Words.map_quasiLevel, hgE, hgF, h₁₃E, h₁₃F, h₁₂E', h₁₂F']
  rw [quasiLevel_comul_snd hC hq ψ₁ ψ₂ ψ₃ h₁₂ h₁₃ h₂₃ m]
  refine Finset.sum_congr rfl fun p _ => ?_
  congr 1
  have h := Words.quasiLevel_mul_left_eq_mul_right (q := q) (C := C)
    (g := fun μ => ψ₃ (K k q (RootDatum.rootLattice C) μ))
    (a := fun i => ψ₁ (E k q (RootDatum.rootLattice C) i))
    (a' := fun i => ψ₂ (F k q (RootDatum.rootLattice C) i))
    (by rw [K_zero, map_one]) (fun μ ν => by rw [← K_mul_K, map_mul])
    (fun μ j => (h₁₃ _ _).symm) (fun μ j => (h₂₃ _ _).symm)
    (fun i => -(RootDatum.rootLattice C).root i) p.2
  have e₁ : (fun i => ψ₁ (E k q (RootDatum.rootLattice C) i) *
      ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))) =
      fun i => ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) *
        ψ₁ (E k q (RootDatum.rootLattice C) i) := funext fun i => (h₁₃ _ _).eq
  have e₂ : (fun i => ψ₂ (F k q (RootDatum.rootLattice C) i) *
      ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i))) =
      fun i => ψ₃ (K k q (RootDatum.rootLattice C) (-(RootDatum.rootLattice C).root i)) *
        ψ₂ (F k q (RootDatum.rootLattice C) i) := funext fun i => (h₂₃ _ _).eq
  rw [e₁, e₂]
  exact h.symm

end Uq

end QuantumGroup

open PowerSeries TensorProduct

namespace Hadic

section Legs

variable (k : Type*) [Field k] {A U D : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring U]
  [Algebra (FractionRing k⟦X⟧) U] [Ring D] [Algebra k⟦X⟧ D]
  (ι : U →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] A)

/-- The map from the tensor square of `U` to the extension of scalars of `D` induced by a map
from the completed tensor square of `A` to `D`. -/
private noncomputable def fracSq (G : completedTensor k A A →ₐ[k⟦X⟧] D) :
    U ⊗[FractionRing k⟦X⟧] U →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] D :=
  (fracMap k G).comp (fracTensor k ι ι)

/-- The value of `fracSq` on an element whose image in the completed tensor square is known. -/
private theorem fracSq_of_eq (G : completedTensor k A A →ₐ[k⟦X⟧] D)
    {T : U ⊗[FractionRing k⟦X⟧] U} {P : completedTensor k A A}
    (h : fracTensor k ι ι T = fracMk k _ P) : fracSq k ι G T = fracMk k D (G P) := by
  rw [fracSq, AlgHom.comp_apply, h, fracMap_fracMk]

/-- The value of `fracSq` on a pure tensor of elements whose images are known. -/
private theorem fracSq_tmul (G : completedTensor k A A →ₐ[k⟦X⟧] D) {x y : U} {a b : A}
    (hx : ι x = fracMk k A a) (hy : ι y = fracMk k A b) :
    fracSq k ι G (x ⊗ₜ[FractionRing k⟦X⟧] y) = fracMk k D (G (tmul k a b)) :=
  fracSq_of_eq k ι G (fracTensor_tmul_of_eq k ι ι hx hy)

/-- The map from `U` to the extension of scalars of `D` induced by a map from `A` to `D`. -/
private noncomputable def fracLeg (j : A →ₐ[k⟦X⟧] D) :
    U →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] D :=
  (fracMap k j).comp ι

/-- The value of `fracLeg` on an element whose image is known. -/
private theorem fracLeg_of_eq (j : A →ₐ[k⟦X⟧] D) {x : U} {a : A} (h : ι x = fracMk k A a) :
    fracLeg k ι j x = fracMk k D (j a) := by
  rw [fracLeg, AlgHom.comp_apply, h, fracMap_fracMk]

/-- Maps with commuting images induce maps with commuting images. -/
private theorem commute_fracLeg {j j' : A →ₐ[k⟦X⟧] D} (h : ∀ a b, Commute (j a) (j' b))
    (x y : U) : Commute (fracLeg k ι j x) (fracLeg k ι j' y) := by
  rw [fracLeg, fracLeg, AlgHom.comp_apply, AlgHom.comp_apply]
  generalize ι x = s
  generalize ι y = s'
  induction s using TensorProduct.induction_on with
  | zero => rw [map_zero]; exact Commute.zero_left _
  | tmul c a =>
    induction s' using TensorProduct.induction_on with
    | zero => rw [map_zero]; exact Commute.zero_right _
    | tmul c' b =>
      rw [fracMap_tmul, fracMap_tmul]
      show _ * _ = _ * _
      rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, mul_comm c c',
        (h a b).eq]
    | add y y' hy hy' => rw [map_add]; exact hy.add_right hy'
  | add y y' hy hy' => rw [map_add]; exact hy.add_left hy'

/-- A value of `fracSq` on a pure tensor that is a value of `fracLeg`. -/
private theorem fracSq_tmul_eq_leg (G : completedTensor k A A →ₐ[k⟦X⟧] D) {x y x₁ : U}
    {a b a₁ : A} (hx : ι x = fracMk k A a) (hy : ι y = fracMk k A b) {j₁ : A →ₐ[k⟦X⟧] D}
    (h₁ : ι x₁ = fracMk k A a₁) (hG : G (tmul k a b) = j₁ a₁) :
    fracSq k ι G (x ⊗ₜ[FractionRing k⟦X⟧] y) = fracLeg k ι j₁ x₁ := by
  rw [fracSq_tmul k ι G hx hy, hG, fracLeg_of_eq k ι j₁ h₁]

/-- A value of `fracSq` on a pure tensor that is a sum of products of values of `fracLeg`. -/
private theorem fracSq_tmul_eq_leg_add (G : completedTensor k A A →ₐ[k⟦X⟧] D) {x y x₁ x₂ x₃ : U}
    {a b a₁ a₂ a₃ : A} (hx : ι x = fracMk k A a) (hy : ι y = fracMk k A b)
    {j₁ j₂ j₃ : A →ₐ[k⟦X⟧] D} (h₁ : ι x₁ = fracMk k A a₁) (h₂ : ι x₂ = fracMk k A a₂)
    (h₃ : ι x₃ = fracMk k A a₃) (hG : G (tmul k a b) = j₁ a₁ + j₂ a₂ * j₃ a₃) :
    fracSq k ι G (x ⊗ₜ[FractionRing k⟦X⟧] y) =
      fracLeg k ι j₁ x₁ + fracLeg k ι j₂ x₂ * fracLeg k ι j₃ x₃ := by
  rw [fracSq_tmul k ι G hx hy, hG, map_add, map_mul, fracLeg_of_eq k ι j₁ h₁,
    fracLeg_of_eq k ι j₂ h₂, fracLeg_of_eq k ι j₃ h₃]

/-- A twisted value of `fracSq` on a pure tensor that is a value of `fracLeg`. -/
private theorem mul_fracSq_tmul_eq_leg_mul (G : completedTensor k A A →ₐ[k⟦X⟧] D) {x y x₁ : U}
    {a b a₁ : A} (hx : ι x = fracMk k A a) (hy : ι y = fracMk k A b) {j₁ : A →ₐ[k⟦X⟧] D}
    (h₁ : ι x₁ = fracMk k A a₁) {u : D} (hG : u * G (tmul k a b) = j₁ a₁ * u) :
    fracMk k D u * fracSq k ι G (x ⊗ₜ[FractionRing k⟦X⟧] y) =
      fracLeg k ι j₁ x₁ * fracMk k D u := by
  rw [fracSq_tmul k ι G hx hy, ← map_mul, hG, map_mul, fracLeg_of_eq k ι j₁ h₁]

/-- A twisted value of `fracSq` on a pure tensor that is a product of values of `fracLeg`. -/
private theorem mul_fracSq_tmul_eq_leg_mul_leg_mul (G : completedTensor k A A →ₐ[k⟦X⟧] D)
    {x y x₁ x₂ : U} {a b a₁ a₂ : A} (hx : ι x = fracMk k A a) (hy : ι y = fracMk k A b)
    {j₁ j₂ : A →ₐ[k⟦X⟧] D} (h₁ : ι x₁ = fracMk k A a₁) (h₂ : ι x₂ = fracMk k A a₂) {u : D}
    (hG : u * G (tmul k a b) = j₁ a₁ * j₂ a₂ * u) :
    fracMk k D u * fracSq k ι G (x ⊗ₜ[FractionRing k⟦X⟧] y) =
      fracLeg k ι j₁ x₁ * fracLeg k ι j₂ x₂ * fracMk k D u := by
  rw [fracSq_tmul k ι G hx hy, ← map_mul, hG, map_mul, map_mul, fracLeg_of_eq k ι j₁ h₁,
    fracLeg_of_eq k ι j₂ h₂]

/-- A value of `fracSq` on a pure tensor that is a product plus a value of `fracLeg`. -/
private theorem fracSq_tmul_eq_mul_add_leg (G : completedTensor k A A →ₐ[k⟦X⟧] D)
    {x y x₁ x₂ x₃ : U} {a b a₁ a₂ a₃ : A} (hx : ι x = fracMk k A a) (hy : ι y = fracMk k A b)
    {j₁ j₂ j₃ : A →ₐ[k⟦X⟧] D} (h₁ : ι x₁ = fracMk k A a₁) (h₂ : ι x₂ = fracMk k A a₂)
    (h₃ : ι x₃ = fracMk k A a₃) (hG : G (tmul k a b) = j₁ a₁ * j₂ a₂ + j₃ a₃) :
    fracSq k ι G (x ⊗ₜ[FractionRing k⟦X⟧] y) =
      fracLeg k ι j₁ x₁ * fracLeg k ι j₂ x₂ + fracLeg k ι j₃ x₃ := by
  rw [fracSq_tmul k ι G hx hy, hG, map_add, map_mul, fracLeg_of_eq k ι j₁ h₁,
    fracLeg_of_eq k ι j₂ h₂, fracLeg_of_eq k ι j₃ h₃]

/-- The images of a two-sided inverse pair are a two-sided inverse pair. -/
private theorem fracMk_mul_eq_one {u v : D} (h : u * v = 1) :
    fracMk k D u * fracMk k D v = 1 := by
  rw [← map_mul, h, map_one]

/-- An identity between values of `fracSq` descends along an injective `fracMk`. -/
private theorem eq_sum_of_fracSq_eq {G G₁ G₂ : completedTensor k A A →ₐ[k⟦X⟧] D} {u v : D}
    (hinj : Function.Injective (fracMk k D)) {T : ℕ → U ⊗[FractionRing k⟦X⟧] U}
    {P : ℕ → completedTensor k A A} (hP : ∀ n, fracTensor k ι ι (T n) = fracMk k _ (P n))
    (m : ℕ)
    (h : fracSq k ι G (T m) = ∑ p ∈ Finset.antidiagonal m,
      fracSq k ι G₁ (T p.1) * (fracMk k D u * fracSq k ι G₂ (T p.2) * fracMk k D v)) :
    G (P m) = ∑ p ∈ Finset.antidiagonal m, G₁ (P p.1) * (u * G₂ (P p.2) * v) := by
  apply hinj
  rw [fracSq_of_eq k ι G (hP m)] at h
  rw [h, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [fracSq_of_eq k ι G₁ (hP p.1), fracSq_of_eq k ι G₂ (hP p.2), map_mul, map_mul, map_mul]

end Legs

section Generic

variable (k : Type*) [Field k] {A D : Type*} [Ring A] [Algebra k⟦X⟧ A] [Ring D] [Algebra k⟦X⟧ D]
  {I : Type*} [Fintype I] [DecidableEq I] {C : QuantumGroup.CartanDatum I}
  {q : (FractionRing k⟦X⟧)ˣ}
  (ι : QuantumGroup.Uq (FractionRing k⟦X⟧) q (QuantumGroup.RootDatum.rootLattice C)
    →ₐ[FractionRing k⟦X⟧] FractionRing k⟦X⟧ ⊗[k⟦X⟧] A)

/-- Transfer of the coproduct formula in the first leg.  Let `A` be a `k⟦X⟧`-algebra with
elements `e i`, `f i`, `g i` whose images in the extension of scalars are those of the `E_i`,
`F_i`, `K_i` of `U_q(𝔤)` under `ι`, and let `P n` be elements of `A ⊗̂ A` whose images are those
of the parts of the quasi-R-matrix.  Let `j₁`, `j₂`, `j₃` be maps from `A` to a torsion-free
algebra `D` with commuting images, and `G`, `G₁₃`, `G₂₃` maps from `A ⊗̂ A` to `D` whose values
on the `e i ⊗̂ 1` and `1 ⊗̂ f i` are those of `Δ ⊗̂ id`, of the legs `1`, `3` and, up to
conjugation by `u`, of the legs `2`, `3` twisted by `g i` in the leg `1`.  Then
`G (P m) = ∑_{p + r = m} G₁₃ (P p) · u G₂₃ (P r) u⁻¹`. -/
private theorem fst_part_of_legs (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {e f g : I → A}
    (hιE : ∀ i, ι (QuantumGroup.Uq.E (FractionRing k⟦X⟧) q
      (QuantumGroup.RootDatum.rootLattice C) i) = fracMk k A (e i))
    (hιF : ∀ i, ι (QuantumGroup.Uq.F (FractionRing k⟦X⟧) q
      (QuantumGroup.RootDatum.rootLattice C) i) = fracMk k A (f i))
    (hιK : ∀ i, ι (QuantumGroup.Uq.K (FractionRing k⟦X⟧) q
      (QuantumGroup.RootDatum.rootLattice C)
        ((QuantumGroup.RootDatum.rootLattice C).root i)) = fracMk k A (g i))
    {j₁ j₂ j₃ : A →ₐ[k⟦X⟧] D} (h₁₂ : ∀ a b, Commute (j₁ a) (j₂ b))
    (h₁₃ : ∀ a b, Commute (j₁ a) (j₃ b)) (h₂₃ : ∀ a b, Commute (j₂ a) (j₃ b))
    {G G₁₃ G₂₃ : completedTensor k A A →ₐ[k⟦X⟧] D} {u v : D} (huv : u * v = 1)
    (hvu : v * u = 1)
    (hGE : ∀ i, G (tmul k (e i) 1) = j₁ (e i) + j₁ (g i) * j₂ (e i))
    (hGF : ∀ i, G (tmul k 1 (f i)) = j₃ (f i))
    (hG₁₃E : ∀ i, G₁₃ (tmul k (e i) 1) = j₁ (e i))
    (hG₁₃F : ∀ i, G₁₃ (tmul k 1 (f i)) = j₃ (f i))
    (hG₂₃E : ∀ i, u * G₂₃ (tmul k (e i) 1) = j₂ (e i) * u)
    (hG₂₃F : ∀ i, u * G₂₃ (tmul k 1 (f i)) = j₁ (g i) * j₃ (f i) * u)
    (hinj : Function.Injective (fracMk k D)) {P : ℕ → completedTensor k A A}
    (hP : ∀ n, fracTensor k ι ι (QuantumGroup.Uq.quasiLevelSq (FractionRing k⟦X⟧) q C n) =
      fracMk k _ (P n)) (m : ℕ) :
    G (P m) = ∑ p ∈ Finset.antidiagonal m, G₁₃ (P p.1) * (u * G₂₃ (P p.2) * v) := by
  have hι1 : ι 1 = fracMk k A 1 := by rw [map_one, map_one]
  exact eq_sum_of_fracSq_eq k ι hinj hP m
    (QuantumGroup.Uq.map_quasiLevel_comul_fst hC hq (fracLeg k ι j₁) (fracLeg k ι j₂)
      (fracLeg k ι j₃) (commute_fracLeg k ι h₁₂) (commute_fracLeg k ι h₁₃)
      (commute_fracLeg k ι h₂₃) (fracSq k ι G) (fracSq k ι G₁₃) (fracSq k ι G₂₃)
      (fun i => fracSq_tmul_eq_leg_add k ι G (hιE i) hι1 (hιE i) (hιK i) (hιE i) (hGE i))
      (fun i => fracSq_tmul_eq_leg k ι G hι1 (hιF i) (hιF i) (hGF i))
      (fun i => fracSq_tmul_eq_leg k ι G₁₃ (hιE i) hι1 (hιE i) (hG₁₃E i))
      (fun i => fracSq_tmul_eq_leg k ι G₁₃ hι1 (hιF i) (hιF i) (hG₁₃F i))
      (fracMk_mul_eq_one k huv) (fracMk_mul_eq_one k hvu)
      (fun i => mul_fracSq_tmul_eq_leg_mul k ι G₂₃ (hιE i) hι1 (hιE i) (hG₂₃E i))
      (fun i => mul_fracSq_tmul_eq_leg_mul_leg_mul k ι G₂₃ hι1 (hιF i) (hιK i) (hιF i)
        (hG₂₃F i))
      m)

/-- Transfer of the coproduct formula in the second leg.  In the setting of
`Hadic.fst_part_of_legs`, with `g i` now the image of `K_i⁻¹`, let `G`, `G₁₃`, `G₁₂` be maps from
`A ⊗̂ A` to `D` whose values on the `e i ⊗̂ 1` and `1 ⊗̂ f i` are those of `id ⊗̂ Δ`, of the legs
`1`, `3` and, up to conjugation by `u`, of the legs `1`, `2` twisted by `g i` in the leg `3`.
Then `G (P m) = ∑_{p + r = m} G₁₃ (P p) · u G₁₂ (P r) u⁻¹`. -/
private theorem snd_part_of_legs (hC : C.IsFiniteType) (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    {e f g : I → A}
    (hιE : ∀ i, ι (QuantumGroup.Uq.E (FractionRing k⟦X⟧) q
      (QuantumGroup.RootDatum.rootLattice C) i) = fracMk k A (e i))
    (hιF : ∀ i, ι (QuantumGroup.Uq.F (FractionRing k⟦X⟧) q
      (QuantumGroup.RootDatum.rootLattice C) i) = fracMk k A (f i))
    (hιK : ∀ i, ι (QuantumGroup.Uq.K (FractionRing k⟦X⟧) q
      (QuantumGroup.RootDatum.rootLattice C)
        (-(QuantumGroup.RootDatum.rootLattice C).root i)) = fracMk k A (g i))
    {j₁ j₂ j₃ : A →ₐ[k⟦X⟧] D} (h₁₂ : ∀ a b, Commute (j₁ a) (j₂ b))
    (h₁₃ : ∀ a b, Commute (j₁ a) (j₃ b)) (h₂₃ : ∀ a b, Commute (j₂ a) (j₃ b))
    {G G₁₃ G₁₂ : completedTensor k A A →ₐ[k⟦X⟧] D} {u v : D} (huv : u * v = 1)
    (hvu : v * u = 1)
    (hGE : ∀ i, G (tmul k (e i) 1) = j₁ (e i))
    (hGF : ∀ i, G (tmul k 1 (f i)) = j₂ (f i) * j₃ (g i) + j₃ (f i))
    (hG₁₃E : ∀ i, G₁₃ (tmul k (e i) 1) = j₁ (e i))
    (hG₁₃F : ∀ i, G₁₃ (tmul k 1 (f i)) = j₃ (f i))
    (hG₁₂E : ∀ i, u * G₁₂ (tmul k (e i) 1) = j₁ (e i) * j₃ (g i) * u)
    (hG₁₂F : ∀ i, u * G₁₂ (tmul k 1 (f i)) = j₂ (f i) * u)
    (hinj : Function.Injective (fracMk k D)) {P : ℕ → completedTensor k A A}
    (hP : ∀ n, fracTensor k ι ι (QuantumGroup.Uq.quasiLevelSq (FractionRing k⟦X⟧) q C n) =
      fracMk k _ (P n)) (m : ℕ) :
    G (P m) = ∑ p ∈ Finset.antidiagonal m, G₁₃ (P p.1) * (u * G₁₂ (P p.2) * v) := by
  have hι1 : ι 1 = fracMk k A 1 := by rw [map_one, map_one]
  exact eq_sum_of_fracSq_eq k ι hinj hP m
    (QuantumGroup.Uq.map_quasiLevel_comul_snd hC hq (fracLeg k ι j₁) (fracLeg k ι j₂)
      (fracLeg k ι j₃) (commute_fracLeg k ι h₁₂) (commute_fracLeg k ι h₁₃)
      (commute_fracLeg k ι h₂₃) (fracSq k ι G) (fracSq k ι G₁₃) (fracSq k ι G₁₂)
      (fun i => fracSq_tmul_eq_leg k ι G (hιE i) hι1 (hιE i) (hGE i))
      (fun i => fracSq_tmul_eq_mul_add_leg k ι G hι1 (hιF i) (hιF i) (hιK i) (hιF i) (hGF i))
      (fun i => fracSq_tmul_eq_leg k ι G₁₃ (hιE i) hι1 (hιE i) (hG₁₃E i))
      (fun i => fracSq_tmul_eq_leg k ι G₁₃ hι1 (hιF i) (hιF i) (hG₁₃F i))
      (fracMk_mul_eq_one k huv) (fracMk_mul_eq_one k hvu)
      (fun i => mul_fracSq_tmul_eq_leg_mul_leg_mul k ι G₁₂ (hιE i) hι1 (hιE i) (hιK i)
        (hG₁₂E i))
      (fun i => mul_fracSq_tmul_eq_leg_mul k ι G₁₂ hι1 (hιF i) (hιF i) (hG₁₂F i))
      m)

end Generic

section Cube

variable (k : Type*) [Field k] {A : Type*} [Ring A] [Algebra k⟦X⟧ A]

/-- `(Δ ⊗̂ id)(e ⊗̂ 1)` for `Δ e = e ⊗̂ 1 + g ⊗̂ e`. -/
private theorem fst_comul_tmul_one (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) {e g : A}
    (hΔ : Δ e = tmul k e 1 + tmul k g e) :
    completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (tmul k e 1) =
      (inl k (completedTensor k A A) A).comp (inl k A A) e +
        (inl k (completedTensor k A A) A).comp (inl k A A) g *
          (inl k (completedTensor k A A) A).comp (inr k A A) e := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, hΔ, AlgHom.comp_apply, inl_apply,
    inr_apply, add_tmul, tmul_mul_tmul, mul_one, one_mul]

/-- `(Δ ⊗̂ id)(1 ⊗̂ f) = 1 ⊗̂ f`. -/
private theorem fst_comul_one_tmul (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (f : A) :
    completedTensorMap k Δ (AlgHom.id k⟦X⟧ A) (tmul k 1 f) =
      inr k (completedTensor k A A) A f := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, map_one, inr_apply]

/-- `(inl ⊗̂ id)(e ⊗̂ 1)`. -/
private theorem fst_inl_tmul_one (e : A) :
    completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (tmul k e 1) =
      (inl k (completedTensor k A A) A).comp (inl k A A) e := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, AlgHom.comp_apply, inl_apply]

/-- `(inl ⊗̂ id)(1 ⊗̂ f)`. -/
private theorem fst_inl_one_tmul (f : A) :
    completedTensorMap k (inl k A A) (AlgHom.id k⟦X⟧ A) (tmul k 1 f) =
      inr k (completedTensor k A A) A f := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, map_one, inr_apply]

/-- `u (inr ⊗̂ id)(e ⊗̂ 1) = (1 ⊗̂ e ⊗̂ 1) u`. -/
private theorem fst_inr_tmul_one {u : completedTensor k (completedTensor k A A) A} {e : A}
    (huE : u * tmul k (tmul k (1 : A) e) (1 : A) = tmul k (tmul k (1 : A) e) (1 : A) * u) :
    u * completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (tmul k e 1) =
      (inl k (completedTensor k A A) A).comp (inr k A A) e * u := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, AlgHom.comp_apply, inl_apply, inr_apply,
    huE]

/-- `u (inr ⊗̂ id)(1 ⊗̂ f) = (g ⊗̂ 1 ⊗̂ f) u`. -/
private theorem fst_inr_one_tmul {u : completedTensor k (completedTensor k A A) A} {f g : A}
    (huF : u * tmul k (tmul k (1 : A) (1 : A)) f = tmul k (tmul k g (1 : A)) f * u) :
    u * completedTensorMap k (inr k A A) (AlgHom.id k⟦X⟧ A) (tmul k 1 f) =
      (inl k (completedTensor k A A) A).comp (inl k A A) g *
        inr k (completedTensor k A A) A f * u := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, AlgHom.comp_apply, inl_apply, inr_apply,
    huF, tmul_mul_tmul, mul_one, one_mul]

/-- `(id ⊗̂ Δ)(e ⊗̂ 1) = e ⊗̂ 1`. -/
private theorem snd_comul_tmul_one (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) (e : A) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (tmul k e 1) =
      inl k A (completedTensor k A A) e := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, map_one, inl_apply]

/-- `(id ⊗̂ Δ)(1 ⊗̂ f)` for `Δ f = f ⊗̂ g + 1 ⊗̂ f`. -/
private theorem snd_comul_one_tmul (Δ : A →ₐ[k⟦X⟧] completedTensor k A A) {f g : A}
    (hΔ : Δ f = tmul k f g + tmul k 1 f) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) Δ (tmul k 1 f) =
      (inr k A (completedTensor k A A)).comp (inl k A A) f *
          (inr k A (completedTensor k A A)).comp (inr k A A) g +
        (inr k A (completedTensor k A A)).comp (inr k A A) f := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, hΔ, AlgHom.comp_apply, inl_apply,
    inr_apply, tmul_add, tmul_mul_tmul, mul_one, one_mul]

/-- `(id ⊗̂ inr)(e ⊗̂ 1)`. -/
private theorem snd_inr_tmul_one (e : A) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (tmul k e 1) =
      inl k A (completedTensor k A A) e := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, map_one, inl_apply]

/-- `(id ⊗̂ inr)(1 ⊗̂ f)`. -/
private theorem snd_inr_one_tmul (f : A) :
    completedTensorMap k (AlgHom.id k⟦X⟧ A) (inr k A A) (tmul k 1 f) =
      (inr k A (completedTensor k A A)).comp (inr k A A) f := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, AlgHom.comp_apply, inr_apply]

/-- `u (id ⊗̂ inl)(e ⊗̂ 1) = (e ⊗̂ 1 ⊗̂ g) u`. -/
private theorem snd_inl_tmul_one {u : completedTensor k A (completedTensor k A A)} {e g : A}
    (huE : u * tmul k e (tmul k (1 : A) (1 : A)) = tmul k e (tmul k (1 : A) g) * u) :
    u * completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (tmul k e 1) =
      inl k A (completedTensor k A A) e *
        (inr k A (completedTensor k A A)).comp (inr k A A) g * u := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, AlgHom.comp_apply, inl_apply, inr_apply,
    huE, tmul_mul_tmul, mul_one, one_mul]

/-- `u (id ⊗̂ inl)(1 ⊗̂ f) = (1 ⊗̂ f ⊗̂ 1) u`. -/
private theorem snd_inl_one_tmul {u : completedTensor k A (completedTensor k A A)} {f : A}
    (huF : u * tmul k (1 : A) (tmul k f (1 : A)) = tmul k (1 : A) (tmul k f (1 : A)) * u) :
    u * completedTensorMap k (AlgHom.id k⟦X⟧ A) (inl k A A) (tmul k 1 f) =
      (inr k A (completedTensor k A A)).comp (inl k A A) f * u := by
  simp only [completedTensorMap_tmul, AlgHom.id_apply, AlgHom.comp_apply, inl_apply, inr_apply,
    huF]

/-- In `(A ⊗̂ A) ⊗̂ A` the legs `1` and `2` commute. -/
private theorem fst_commute_leg_one_two (a b : A) :
    Commute ((inl k (completedTensor k A A) A).comp (inl k A A) a)
      ((inl k (completedTensor k A A) A).comp (inr k A A) b) :=
  (show Commute (inl k A A a) (inr k A A b) from
    (inl_mul_inr k a b).trans (inr_mul_inl k a b).symm).map (inl k (completedTensor k A A) A)

/-- In `(A ⊗̂ A) ⊗̂ A` the legs `1`, `2` commute with the leg `3`. -/
private theorem fst_commute_leg_three (z : completedTensor k A A) (b : A) :
    Commute (inl k (completedTensor k A A) A z) (inr k (completedTensor k A A) A b) :=
  (inl_mul_inr k z b).trans (inr_mul_inl k z b).symm

/-- In `A ⊗̂ (A ⊗̂ A)` the leg `1` commutes with the legs `2`, `3`. -/
private theorem snd_commute_leg_one (a : A) (z : completedTensor k A A) :
    Commute (inl k A (completedTensor k A A) a) (inr k A (completedTensor k A A) z) :=
  (inl_mul_inr k a z).trans (inr_mul_inl k a z).symm

/-- In `A ⊗̂ (A ⊗̂ A)` the legs `2` and `3` commute. -/
private theorem snd_commute_leg_two_three (a b : A) :
    Commute ((inr k A (completedTensor k A A)).comp (inl k A A) a)
      ((inr k A (completedTensor k A A)).comp (inr k A A) b) :=
  (show Commute (inl k A A a) (inr k A A b) from
    (inl_mul_inr k a b).trans (inr_mul_inl k a b).symm).map (inr k A (completedTensor k A A))

end Cube

end Hadic

namespace QuantumGroup

namespace UhB

/-- The coproduct in the first leg of the parts of `R̃`: for a unit `u` of
`(U_h ⊗̂ U_h) ⊗̂ U_h` commuting with the `1 ⊗̂ E_l ⊗̂ 1` and such that
`u (1 ⊗̂ 1 ⊗̂ F_l) = (K_l ⊗̂ 1 ⊗̂ F_l) u`,
`(Δ ⊗̂ id) R̃⁽ᵐ⁾ = ∑_{p + r = m} R̃₁₃⁽ᵖ⁾ · u R̃₂₃⁽ʳ⁾ u⁻¹`. -/
private theorem rMatrix.comul_fst_quasiPart {I : Type*} [Fintype I] [DecidableEq I] (k : Type*)
    [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧) (ht : constantCoeff t ≠ 0)
    {w : List I} (hw : C.IsLongestWord w)
    (u : (Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t))
      (UhB k C t))ˣ)
    (huE : ∀ l, (u : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t))
        (UhB k C t)) * Hadic.tmul k (Hadic.tmul k (1 : UhB k C t) (E k C t l)) (1 : UhB k C t) =
      Hadic.tmul k (Hadic.tmul k (1 : UhB k C t) (E k C t l)) (1 : UhB k C t) *
        (u : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t))
          (UhB k C t)))
    (huF : ∀ l, (u : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t))
        (UhB k C t)) * Hadic.tmul k (Hadic.tmul k (1 : UhB k C t) (1 : UhB k C t)) (F k C t l) =
      Hadic.tmul k (Hadic.tmul k (K k C t l : UhB k C t) (1 : UhB k C t)) (F k C t l) *
        (u : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t))
          (UhB k C t)))
    (m : ℕ) :
    Hadic.completedTensorMap k (comul k C t) (AlgHom.id k⟦X⟧ (UhB k C t))
        (rMatrix.quasiPart k C t hw.1 m) =
      ∑ p ∈ Finset.antidiagonal m,
        Hadic.completedTensorMap k (Hadic.inl k (UhB k C t) (UhB k C t))
            (AlgHom.id k⟦X⟧ (UhB k C t)) (rMatrix.quasiPart k C t hw.1 p.1) *
          ((u : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t))
              (UhB k C t)) * Hadic.completedTensorMap k (Hadic.inr k (UhB k C t) (UhB k C t))
            (AlgHom.id k⟦X⟧ (UhB k C t)) (rMatrix.quasiPart k C t hw.1 p.2) *
              ((u⁻¹ : (Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t))
                (UhB k C t))ˣ) : Hadic.completedTensor k
                  (Hadic.completedTensor k (UhB k C t) (UhB k C t)) (UhB k C t))) := by
  have hb := isTopologicalBasis_pbwFamily_of_isLongestWord k C t ht hw
  have hK : ∀ i, ofUq k C t ht (Uq.K _ _ (RootDatum.rootLattice C)
      ((RootDatum.rootLattice C).root i)) =
      Hadic.fracMk k (UhB k C t) (K k C t i : UhB k C t) := fun i => by
    rw [LatticeDatum.rootLattice_root]
    exact ofUq_K_single ht i
  exact Hadic.fst_part_of_legs k (ofUq k C t ht)
    (CartanDatum.IsLongestWord.isFiniteType C hw) (qFrac_pow_ne_one k t ht)
    (fun i => ofUq_E ht i) (fun i => ofUq_F ht i) hK
    (Hadic.fst_commute_leg_one_two k) (fun a b => Hadic.fst_commute_leg_three k _ b)
    (fun a b => Hadic.fst_commute_leg_three k _ b) u.mul_inv u.inv_mul
    (fun i => Hadic.fst_comul_tmul_one k (comul k C t) (comul_E k C t i))
    (fun i => Hadic.fst_comul_one_tmul k (comul k C t) (F k C t i))
    (fun i => Hadic.fst_inl_tmul_one k (E k C t i))
    (fun i => Hadic.fst_inl_one_tmul k (F k C t i))
    (fun i => Hadic.fst_inr_tmul_one k (huE i)) (fun i => Hadic.fst_inr_one_tmul k (huF i))
    ((hb.tmul hb).tmul hb).fracMk_injective
    (fun n => fracTensor_ofUq_quasiLevel k C t ht hw n) m

/-- **The coproduct of `R̃` in the first leg.**  For a unit `D₁₃` of `(U_h ⊗̂ U_h) ⊗̂ U_h` that
commutes with the `1 ⊗̂ E_l ⊗̂ 1` and satisfies `D₁₃ (1 ⊗̂ 1 ⊗̂ F_l) = (K_l ⊗̂ 1 ⊗̂ F_l) D₁₃`,
`(Δ ⊗̂ id) R̃ · D₁₃ = R̃₁₃ · D₁₃ · R̃₂₃`. -/
private theorem rMatrix.comul_fst_quasi_mul {I : Type*} [Fintype I] [DecidableEq I] (k : Type*)
    [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧) (ht : constantCoeff t ≠ 0)
    {w : List I} (hw : C.IsLongestWord w)
    {D₁₃ : Hadic.completedTensor k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) (UhB k C t)}
    (hD : IsUnit D₁₃)
    (hDE : ∀ l, D₁₃ * Hadic.tmul k (Hadic.tmul k (1 : UhB k C t) (E k C t l)) (1 : UhB k C t) =
      Hadic.tmul k (Hadic.tmul k (1 : UhB k C t) (E k C t l)) (1 : UhB k C t) * D₁₃)
    (hDF : ∀ l, D₁₃ * Hadic.tmul k (Hadic.tmul k (1 : UhB k C t) (1 : UhB k C t)) (F k C t l) =
      Hadic.tmul k (Hadic.tmul k (K k C t l : UhB k C t) (1 : UhB k C t)) (F k C t l) * D₁₃) :
    Hadic.completedTensorMap k (comul k C t) (AlgHom.id k⟦X⟧ (UhB k C t))
        (rMatrix.quasi k C t w) * D₁₃ =
      Hadic.completedTensorMap k (Hadic.inl k (UhB k C t) (UhB k C t))
          (AlgHom.id k⟦X⟧ (UhB k C t)) (rMatrix.quasi k C t w) * D₁₃ *
        Hadic.completedTensorMap k (Hadic.inr k (UhB k C t) (UhB k C t))
          (AlgHom.id k⟦X⟧ (UhB k C t)) (rMatrix.quasi k C t w) :=
  Hadic.HasSum.map_mul_unit_eq_of_antidiagonal k (rMatrix.hasSum_quasiPart k C t hw.1)
    (Hadic.completedTensorMap k (comul k C t) (AlgHom.id k⟦X⟧ (UhB k C t)))
    (Hadic.completedTensorMap k (Hadic.inl k (UhB k C t) (UhB k C t)) (AlgHom.id k⟦X⟧ (UhB k C t)))
    (Hadic.completedTensorMap k (Hadic.inr k (UhB k C t) (UhB k C t)) (AlgHom.id k⟦X⟧ (UhB k C t)))
    hD.unit (rMatrix.comul_fst_quasiPart k C t ht hw hD.unit hDE hDF)

/-- The coproduct in the second leg of the parts of `R̃`: for a unit `u` of
`U_h ⊗̂ (U_h ⊗̂ U_h)` commuting with the `1 ⊗̂ F_l ⊗̂ 1` and such that
`u (E_l ⊗̂ 1 ⊗̂ 1) = (E_l ⊗̂ 1 ⊗̂ K_l⁻¹) u`,
`(id ⊗̂ Δ) R̃⁽ᵐ⁾ = ∑_{p + r = m} R̃₁₃⁽ᵖ⁾ · u R̃₁₂⁽ʳ⁾ u⁻¹`. -/
private theorem rMatrix.comul_snd_quasiPart {I : Type*} [Fintype I] [DecidableEq I] (k : Type*)
    [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧) (ht : constantCoeff t ≠ 0)
    {w : List I} (hw : C.IsLongestWord w)
    (u : (Hadic.completedTensor k (UhB k C t)
      (Hadic.completedTensor k (UhB k C t) (UhB k C t)))ˣ)
    (huE : ∀ l, (u : Hadic.completedTensor k (UhB k C t)
        (Hadic.completedTensor k (UhB k C t) (UhB k C t))) *
          Hadic.tmul k (E k C t l) (Hadic.tmul k (1 : UhB k C t) (1 : UhB k C t)) =
      Hadic.tmul k (E k C t l)
          (Hadic.tmul k (1 : UhB k C t) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) *
        (u : Hadic.completedTensor k (UhB k C t)
          (Hadic.completedTensor k (UhB k C t) (UhB k C t))))
    (huF : ∀ l, (u : Hadic.completedTensor k (UhB k C t)
        (Hadic.completedTensor k (UhB k C t) (UhB k C t))) *
          Hadic.tmul k (1 : UhB k C t) (Hadic.tmul k (F k C t l) (1 : UhB k C t)) =
      Hadic.tmul k (1 : UhB k C t) (Hadic.tmul k (F k C t l) (1 : UhB k C t)) *
        (u : Hadic.completedTensor k (UhB k C t)
          (Hadic.completedTensor k (UhB k C t) (UhB k C t))))
    (m : ℕ) :
    Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (comul k C t)
        (rMatrix.quasiPart k C t hw.1 m) =
      ∑ p ∈ Finset.antidiagonal m,
        Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t))
            (Hadic.inr k (UhB k C t) (UhB k C t)) (rMatrix.quasiPart k C t hw.1 p.1) *
          ((u : Hadic.completedTensor k (UhB k C t)
              (Hadic.completedTensor k (UhB k C t) (UhB k C t))) *
            Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t))
            (Hadic.inl k (UhB k C t) (UhB k C t)) (rMatrix.quasiPart k C t hw.1 p.2) *
              ((u⁻¹ : (Hadic.completedTensor k (UhB k C t)
                (Hadic.completedTensor k (UhB k C t) (UhB k C t)))ˣ) :
                  Hadic.completedTensor k (UhB k C t)
                    (Hadic.completedTensor k (UhB k C t) (UhB k C t)))) := by
  have hb := isTopologicalBasis_pbwFamily_of_isLongestWord k C t ht hw
  have hK : ∀ i, ofUq k C t ht (Uq.K _ _ (RootDatum.rootLattice C)
      (-(RootDatum.rootLattice C).root i)) =
      Hadic.fracMk k (UhB k C t) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) := fun i => by
    rw [LatticeDatum.rootLattice_root, ← Finsupp.single_neg]
    exact ofUq_K_single_neg ht i
  exact Hadic.snd_part_of_legs k (ofUq k C t ht)
    (CartanDatum.IsLongestWord.isFiniteType C hw) (qFrac_pow_ne_one k t ht)
    (fun i => ofUq_E ht i) (fun i => ofUq_F ht i) hK
    (fun a b => Hadic.snd_commute_leg_one k a _) (fun a b => Hadic.snd_commute_leg_one k a _)
    (Hadic.snd_commute_leg_two_three k) u.mul_inv u.inv_mul
    (fun i => Hadic.snd_comul_tmul_one k (comul k C t) (E k C t i))
    (fun i => Hadic.snd_comul_one_tmul k (comul k C t) (comul_F k C t i))
    (fun i => Hadic.snd_inr_tmul_one k (E k C t i))
    (fun i => Hadic.snd_inr_one_tmul k (F k C t i))
    (fun i => Hadic.snd_inl_tmul_one k (huE i)) (fun i => Hadic.snd_inl_one_tmul k (huF i))
    (hb.tmul (hb.tmul hb)).fracMk_injective
    (fun n => fracTensor_ofUq_quasiLevel k C t ht hw n) m

/-- **The coproduct of `R̃` in the second leg.**  For a unit `D₁₃` of `U_h ⊗̂ (U_h ⊗̂ U_h)` that
commutes with the `1 ⊗̂ F_l ⊗̂ 1` and satisfies `D₁₃ (E_l ⊗̂ 1 ⊗̂ 1) = (E_l ⊗̂ 1 ⊗̂ K_l⁻¹) D₁₃`,
`(id ⊗̂ Δ) R̃ · D₁₃ = R̃₁₃ · D₁₃ · R̃₁₂`. -/
private theorem rMatrix.comul_snd_quasi_mul {I : Type*} [Fintype I] [DecidableEq I] (k : Type*)
    [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧) (ht : constantCoeff t ≠ 0)
    {w : List I} (hw : C.IsLongestWord w)
    {D₁₃ : Hadic.completedTensor k (UhB k C t) (Hadic.completedTensor k (UhB k C t) (UhB k C t))}
    (hD : IsUnit D₁₃)
    (hDE : ∀ l, D₁₃ * Hadic.tmul k (E k C t l)
        (Hadic.tmul k (1 : UhB k C t) (1 : UhB k C t)) =
      Hadic.tmul k (E k C t l)
        (Hadic.tmul k (1 : UhB k C t) (((K k C t l)⁻¹ : (UhB k C t)ˣ) : UhB k C t)) * D₁₃)
    (hDF : ∀ l, D₁₃ * Hadic.tmul k (1 : UhB k C t)
        (Hadic.tmul k (F k C t l) (1 : UhB k C t)) =
      Hadic.tmul k (1 : UhB k C t) (Hadic.tmul k (F k C t l) (1 : UhB k C t)) * D₁₃) :
    Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (comul k C t)
        (rMatrix.quasi k C t w) * D₁₃ =
      Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t))
          (Hadic.inr k (UhB k C t) (UhB k C t)) (rMatrix.quasi k C t w) * D₁₃ *
        Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t))
          (Hadic.inl k (UhB k C t) (UhB k C t)) (rMatrix.quasi k C t w) :=
  Hadic.HasSum.map_mul_unit_eq_of_antidiagonal k (rMatrix.hasSum_quasiPart k C t hw.1)
    (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (comul k C t))
    (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (Hadic.inr k (UhB k C t) (UhB k C t)))
    (Hadic.completedTensorMap k (AlgHom.id k⟦X⟧ (UhB k C t)) (Hadic.inl k (UhB k C t) (UhB k C t)))
    hD.unit (rMatrix.comul_snd_quasiPart k C t ht hw hD.unit hDE hDF)

/-- **The coproduct of `R̃`.**  For a longest word `w`, the factor `R̃ = UhB.rMatrix.quasi k C t w`
of the universal R-matrix satisfies the hexagon identities twisted by the Cartan factor
`R̊ = UhB.rMatrix.cartan k C t (-t)`: `(Δ ⊗̂ id) R̃ · R̊₁₃ = R̃₁₃ R̊₁₃ R̃₂₃` and
`(id ⊗̂ Δ) R̃ · R̊₁₃ = R̃₁₃ R̊₁₃ R̃₁₂`. -/
theorem rMatrix.isTwistedBicharacter_quasi {I : Type*} [Fintype I] [DecidableEq I] (k : Type*)
    [Field k] [Algebra ℚ k] (C : CartanDatum I) (t : k⟦X⟧) (ht : constantCoeff t ≠ 0)
    {w : List I} (hw : C.IsLongestWord w) :
    Hadic.IsTwistedBicharacter k (comul k C t) (rMatrix.cartan k C t (-t))
      (rMatrix.quasi k C t w) :=
  have hC := (CartanDatum.IsLongestWord.isFiniteType C hw).isUnit_det_pairing
  ⟨rMatrix.comul_fst_quasi_mul k C t ht hw ((isUnit_cartan k C t (-t)).map _)
      (fun l => (Hadic.commute_completedTensorMap_inl_id k _ (E k C t l)).eq)
      (fun l => Hadic.completedTensorMap_inl_id_mul_tmul k (cartan_mul_tmul_one_F k t hC l)),
    rMatrix.comul_snd_quasi_mul k C t ht hw ((isUnit_cartan k C t (-t)).map _)
      (fun l => Hadic.completedTensorMap_id_inr_mul_tmul k (cartan_mul_tmul_E_one k t hC l))
      (fun l => (Hadic.commute_completedTensorMap_id_inr k _ (F k C t l)).eq)⟩

end UhB

end QuantumGroup
