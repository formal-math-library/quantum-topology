/-
The parts of the factor `R̃` of the universal R-matrix of the h-adic quantum group, and their
relations with the generators.
-/
import Canon.Lemmas.QuantumGroup.RMatrix.Coproduct
import Canon.Lemmas.QuantumGroup.RMatrix.ProductFormula
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiTransfer

/-!
# The parts of the factor `R̃` of the universal R-matrix of `U_h(𝔤)`

Let `w` be a longest word of a Cartan datum, `k` a field of characteristic zero and `t` a power
series with nonzero constant coefficient.  The factor `R̃` of the universal R-matrix of
`UhB k C t` along `w` is the sum, in the `h`-adic topology, of its parts
`UhB.rMatrix.quasiPart k C t hw n` of height `n`: the finite sums of the terms of its expansion
whose exponents have a weight of height `n`.

Over the field of fractions of `k⟦X⟧` the part of height `n` is the image of the part of degree
`n` of the quasi-R-matrix of `U_q(𝔤)` (`UhB.fracTensor_ofUq_quasiLevel`): this is the product
formula for the quasi-R-matrix.  Since the completed tensor square of `U_h(𝔤)` has no
`h`-torsion, the commutation relations of the quasi-R-matrix with the generators descend to
the parts of `R̃` (`UhB.rMatrix.one_tmul_E_mul_quasiPart_succ`,
`UhB.rMatrix.quasiPart_succ_mul_F_tmul_one`), and their sum over all heights gives the two
relations `R̃ (E_i ⊗̂ K_i⁻¹ + 1 ⊗̂ E_i) = (E_i ⊗̂ K_i + 1 ⊗̂ E_i) R̃` and
`R̃ (F_i ⊗̂ 1 + K_i ⊗̂ F_i) = (F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i) R̃`.
-/

open PowerSeries TensorProduct

namespace QuantumGroup

namespace UhB

section Parts

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [CommRing k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- The part of height `n` of the factor `R̃` of the universal R-matrix along a reduced word:
the sum of the terms of its expansion over the families of exponents whose weight has
height `n`. -/
noncomputable def rMatrix.quasiPart {w : List I} (hw : C.IsReducedWord w) (n : ℕ) :
    Hadic.completedTensor k (UhB k C t) (UhB k C t) :=
  ∑ m ∈ (finite_setOf_pbwDeg_eq C hw n).toFinset, rMatrix.quasiTerm k C t w m

/-- The factor `R̃` is the sum of its parts. -/
theorem rMatrix.hasSum_quasiPart {w : List I} (hw : C.IsReducedWord w) :
    Hadic.HasSum k (rMatrix.quasiPart k C t hw) (rMatrix.quasi k C t w) :=
  rMatrix.hasSum_quasiTerm_pbwDeg k C t hw

end Parts

section Transfer

variable {I : Type*} [Fintype I] [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k]
  (C : CartanDatum I) (t : k⟦X⟧)

/-- **The product formula in `U_h(𝔤)`.**  The image in the field of fractions of the part of
degree `n` of the quasi-R-matrix of `U_q(𝔤)` is the part of height `n` of the factor `R̃` along a
longest word. -/
theorem fracTensor_ofUq_quasiLevel (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) (n : ℕ) :
    Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht)
        (Words.quasiLevel (qFrac k t) C
          (fun i => Uq.E (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i
            ⊗ₜ[FractionRing k⟦X⟧]
              (1 : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)))
          (fun i => (1 : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
            ⊗ₜ[FractionRing k⟦X⟧]
              Uq.F (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C) i) n) =
      Hadic.fracMk k _ (rMatrix.quasiPart k C t hw.1 n) := by
  rw [Uq.quasiLevel_eq_sum_quasiTermField (qFrac_pow_ne_one k t ht) hw n
    (finite_setOf_pbwDeg_eq C hw.1 n).toFinset
    (fun m => by rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq]),
    map_sum, rMatrix.quasiPart, map_sum]
  exact Finset.sum_congr rfl fun m _ => fracTensor_ofUq_quasiTerm ht w m

omit [Fintype I] [DecidableEq I] in
/-- The comparison map sends `1` to the image of `1`. -/
theorem ofUq_one (ht : constantCoeff t ≠ 0) :
    ofUq k C t ht 1 = Hadic.fracMk k (UhB k C t) 1 := by
  rw [map_one, map_one]

omit [Fintype I] [DecidableEq I] in
/-- The comparison map of the tensor squares on a pure tensor of two elements whose images are
known. -/
theorem fracTensor_ofUq_tmul (ht : constantCoeff t ≠ 0)
    {x y : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)} {a b : UhB k C t}
    (hx : ofUq k C t ht x = Hadic.fracMk k (UhB k C t) a)
    (hy : ofUq k C t ht y = Hadic.fracMk k (UhB k C t) b) :
    Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) (x ⊗ₜ[FractionRing k⟦X⟧] y) =
      Hadic.fracMk k (Hadic.completedTensor k (UhB k C t) (UhB k C t)) (Hadic.tmul k a b) :=
  Hadic.fracTensor_tmul_of_eq k _ _ hx hy

/-- The part of height zero of the factor `R̃` is `1`. -/
theorem rMatrix.quasiPart_zero (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) : rMatrix.quasiPart k C t hw.1 0 = 1 := by
  apply fracMk_injective_tensor ht hw
  rw [← fracTensor_ofUq_quasiLevel k C t ht hw 0, Words.quasiLevel_zero, map_one, map_one]

/-- The commutation of `1 ⊗̂ E_i` with the parts of the factor `R̃`:
`(1 ⊗̂ E_i) R̃⁽ⁿ⁺¹⁾ - R̃⁽ⁿ⁺¹⁾ (1 ⊗̂ E_i) = R̃⁽ⁿ⁾ (E_i ⊗̂ K_i⁻¹) - (E_i ⊗̂ K_i) R̃⁽ⁿ⁾`. -/
theorem rMatrix.one_tmul_E_mul_quasiPart_succ (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) (i : I) (n : ℕ) :
    Hadic.tmul k (1 : UhB k C t) (E k C t i) * rMatrix.quasiPart k C t hw.1 (n + 1) -
        rMatrix.quasiPart k C t hw.1 (n + 1) * Hadic.tmul k (1 : UhB k C t) (E k C t i) =
      rMatrix.quasiPart k C t hw.1 n *
          Hadic.tmul k (E k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) -
        Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) * rMatrix.quasiPart k C t hw.1 n := by
  have key : ∀ (T₁ T₀ a' c' d' : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
        ⊗[FractionRing k⟦X⟧] Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
      (P₁ P₀ a c d : Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) T₁ = Hadic.fracMk k _ P₁ →
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) T₀ = Hadic.fracMk k _ P₀ →
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) a' = Hadic.fracMk k _ a →
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) c' = Hadic.fracMk k _ c →
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) d' = Hadic.fracMk k _ d →
      a' * T₁ - T₁ * a' = T₀ * c' - d' * T₀ → a * P₁ - P₁ * a = P₀ * c - d * P₀ := by
    intro T₁ T₀ a' c' d' P₁ P₀ a c d h₁ h₀ ha hc hd h
    apply fracMk_injective_tensor ht hw
    have h' := congrArg (Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht)) h
    simp only [map_sub, map_mul, h₁, h₀, ha, hc, hd] at h'
    simp only [map_sub, map_mul]
    exact h'
  have h := Uq.one_tmul_E_mul_quasiLevel_succ (CartanDatum.IsLongestWord.isFiniteType C hw)
    (qFrac_pow_ne_one k t ht) i n
  rw [LatticeDatum.rootLattice_root, ← Finsupp.single_neg] at h
  exact key _ _ _ _ _ _ _ _ _ _ (fracTensor_ofUq_quasiLevel k C t ht hw (n + 1))
    (fracTensor_ofUq_quasiLevel k C t ht hw n)
    (fracTensor_ofUq_tmul k C t ht (ofUq_one k C t ht) (ofUq_E ht i))
    (fracTensor_ofUq_tmul k C t ht (ofUq_E ht i) (ofUq_K_single_neg ht i))
    (fracTensor_ofUq_tmul k C t ht (ofUq_E ht i) (ofUq_K_single ht i)) h

/-- The commutation of `F_i ⊗̂ 1` with the parts of the factor `R̃`:
`R̃⁽ⁿ⁺¹⁾ (F_i ⊗̂ 1) - (F_i ⊗̂ 1) R̃⁽ⁿ⁺¹⁾ = (K_i⁻¹ ⊗̂ F_i) R̃⁽ⁿ⁾ - R̃⁽ⁿ⁾ (K_i ⊗̂ F_i)`. -/
theorem rMatrix.quasiPart_succ_mul_F_tmul_one (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) (i : I) (n : ℕ) :
    rMatrix.quasiPart k C t hw.1 (n + 1) * Hadic.tmul k (F k C t i) (1 : UhB k C t) -
        Hadic.tmul k (F k C t i) (1 : UhB k C t) * rMatrix.quasiPart k C t hw.1 (n + 1) =
      Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i) *
          rMatrix.quasiPart k C t hw.1 n -
        rMatrix.quasiPart k C t hw.1 n * Hadic.tmul k (K k C t i : UhB k C t) (F k C t i) := by
  have key : ∀ (T₁ T₀ a' c' d' : Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C)
        ⊗[FractionRing k⟦X⟧] Uq (FractionRing k⟦X⟧) (qFrac k t) (RootDatum.rootLattice C))
      (P₁ P₀ a c d : Hadic.completedTensor k (UhB k C t) (UhB k C t)),
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) T₁ = Hadic.fracMk k _ P₁ →
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) T₀ = Hadic.fracMk k _ P₀ →
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) a' = Hadic.fracMk k _ a →
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) c' = Hadic.fracMk k _ c →
      Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht) d' = Hadic.fracMk k _ d →
      T₁ * a' - a' * T₁ = d' * T₀ - T₀ * c' → P₁ * a - a * P₁ = d * P₀ - P₀ * c := by
    intro T₁ T₀ a' c' d' P₁ P₀ a c d h₁ h₀ ha hc hd h
    apply fracMk_injective_tensor ht hw
    have h' := congrArg (Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht)) h
    simp only [map_sub, map_mul, h₁, h₀, ha, hc, hd] at h'
    simp only [map_sub, map_mul]
    exact h'
  have h := Uq.quasiLevel_succ_mul_F_tmul_one (CartanDatum.IsLongestWord.isFiniteType C hw)
    (qFrac_pow_ne_one k t ht) i n
  rw [LatticeDatum.rootLattice_root, ← Finsupp.single_neg] at h
  exact key _ _ _ _ _ _ _ _ _ _ (fracTensor_ofUq_quasiLevel k C t ht hw (n + 1))
    (fracTensor_ofUq_quasiLevel k C t ht hw n)
    (fracTensor_ofUq_tmul k C t ht (ofUq_F ht i) (ofUq_one k C t ht))
    (fracTensor_ofUq_tmul k C t ht (ofUq_K_single ht i) (ofUq_F ht i))
    (fracTensor_ofUq_tmul k C t ht (ofUq_K_single_neg ht i) (ofUq_F ht i)) h

/-- **The factor `R̃` and the generators `E_i`.**  Along a longest word,
`R̃ (E_i ⊗̂ K_i⁻¹ + 1 ⊗̂ E_i) = (E_i ⊗̂ K_i + 1 ⊗̂ E_i) R̃`. -/
theorem rMatrix.quasi_mul_E (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsLongestWord w)
    (i : I) :
    rMatrix.quasi k C t w *
        (Hadic.tmul k (E k C t i) (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) +
          Hadic.tmul k (1 : UhB k C t) (E k C t i)) =
      (Hadic.tmul k (E k C t i) (K k C t i : UhB k C t) +
        Hadic.tmul k (1 : UhB k C t) (E k C t i)) * rMatrix.quasi k C t w :=
  (rMatrix.hasSum_quasiPart k C t hw.1).mul_add_eq_add_mul_of_succ k
    (by rw [rMatrix.quasiPart_zero k C t ht hw, mul_one, one_mul])
    (rMatrix.one_tmul_E_mul_quasiPart_succ k C t ht hw i)

/-- **The factor `R̃` and the generators `F_i`.**  Along a longest word,
`R̃ (F_i ⊗̂ 1 + K_i ⊗̂ F_i) = (F_i ⊗̂ 1 + K_i⁻¹ ⊗̂ F_i) R̃`. -/
theorem rMatrix.quasi_mul_F (ht : constantCoeff t ≠ 0) {w : List I} (hw : C.IsLongestWord w)
    (i : I) :
    rMatrix.quasi k C t w *
        (Hadic.tmul k (F k C t i) (1 : UhB k C t) +
          Hadic.tmul k (K k C t i : UhB k C t) (F k C t i)) =
      (Hadic.tmul k (F k C t i) (1 : UhB k C t) +
        Hadic.tmul k (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t) (F k C t i)) *
          rMatrix.quasi k C t w := by
  rw [add_comm (Hadic.tmul k (F k C t i) (1 : UhB k C t)),
    add_comm (Hadic.tmul k (F k C t i) (1 : UhB k C t))]
  refine (rMatrix.hasSum_quasiPart k C t hw.1).mul_add_eq_add_mul_of_succ k
    (by rw [rMatrix.quasiPart_zero k C t ht hw, mul_one, one_mul]) fun n => ?_
  have h := rMatrix.quasiPart_succ_mul_F_tmul_one k C t ht hw i n
  rw [← neg_sub, h, neg_sub]

end Transfer

end UhB

end QuantumGroup
