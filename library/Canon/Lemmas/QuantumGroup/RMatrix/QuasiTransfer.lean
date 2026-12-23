/-
The terms of the factor `R̃` of the universal R-matrix of the h-adic quantum group as images of
elements of the quantum group over the field of fractions.
-/
import Canon.Lemmas.Hadic.TensorBasis
import Canon.Lemmas.QuantumGroup.HadicPBW.LongestWord
import Canon.Lemmas.QuantumGroup.RMatrix.QuasiExpansion
import Canon.Lemmas.QuantumGroup.RMatrix.Transfer

/-!
# Transfer of the terms of the universal R-matrix

Let `k` be a field of characteristic zero, `K` the field of fractions of `k⟦X⟧` and `q` the
image in `K` of `e^{t h}`, where the constant coefficient of `t` is not zero.  The comparison
map `UhB.ofUq : U_q(𝔤) → K ⊗ U_h(𝔤)` and its tensor square `Hadic.fracTensor` carry the term

`∏_r ((p_r - p_r⁻¹) ^ m r / (m r)_{p_r⁻²}!) • (∏_r E_r ^ m r) ⊗ (∏_r F_r ^ m r)`,  `p = q⁻¹`,

of `U_q(𝔤) ⊗ U_q(𝔤)` to the term `UhB.rMatrix.quasiTerm k C t w m` of the factor `R̃` of the
universal R-matrix of `U_h(𝔤)` (`UhB.fracTensor_ofUq_quasiTerm`).  For a Cartan datum with a
longest word, the completed tensor square of `U_h(𝔤)` embeds into its extension of scalars to
`K` (`UhB.fracMk_injective_tensor`), so that identities between such terms can be checked in the
tensor powers of `U_q(𝔤)`; the completed tensor cubes embed for the same reason
(`Hadic.IsTopologicalBasis.tmul` and `Hadic.IsTopologicalBasis.fracMk_injective`).
-/

open PowerSeries TensorProduct

namespace QuantumGroup

namespace UhB

variable {I : Type*} [DecidableEq I] (k : Type*) [Field k] [Algebra ℚ k] (C : CartanDatum I)
  (t : k⟦X⟧)

section Injective

variable {k C t}

/-- For a Cartan datum with a longest word, the completed tensor square of `U_h(𝔤)` embeds into
its extension of scalars to the field of fractions of `k⟦X⟧`. -/
theorem fracMk_injective_tensor (ht : constantCoeff t ≠ 0) {w : List I}
    (hw : C.IsLongestWord w) :
    Function.Injective
      (Hadic.fracMk k (Hadic.completedTensor k (UhB k C t) (UhB k C t))) := by
  have hb := isTopologicalBasis_pbwFamily_of_isLongestWord k C t ht hw
  have h2 := hb.tmul hb
  have h3 := h2.fracMk_injective
  exact h3

end Injective

section Terms

/-- The products `∏_{j < m} (1 + u + ⋯ + u ^ j)` at a power series `u` with constant
coefficient `1` are units of `k⟦X⟧`: their constant coefficients are the factorials. -/
theorem isUnit_prod_sum_pow {u : k⟦X⟧} (hu : constantCoeff u = 1) (m : ℕ) :
    IsUnit (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), u ^ l) := by
  have : CharZero k := algebraRat.charZero k
  rw [PowerSeries.isUnit_iff_constantCoeff, map_prod]
  refine (Finset.prod_ne_zero_iff.mpr fun j _ => ?_).isUnit
  rw [map_sum]
  simp only [map_pow, hu, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  exact_mod_cast Nat.succ_ne_zero j

/-- The image in the field of fractions of the inverse of `∏_{j < m} (1 + u + ⋯ + u ^ j)`, at
a unit `u` of `k⟦X⟧` with constant coefficient `1`. -/
theorem algebraMap_inverse_prod_sum_pow (u : (k⟦X⟧)ˣ) (hu : constantCoeff (u : k⟦X⟧) = 1)
    (m : ℕ) :
    algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
        (Ring.inverse (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (u : k⟦X⟧) ^ l)) =
      (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
        ((Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom u :
          (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) ^ l)⁻¹ := by
  have h1 := Ring.mul_inverse_cancel _ (isUnit_prod_sum_pow k hu m)
  have h2 := congrArg (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)) h1
  rw [map_mul, map_one] at h2
  have h3 : algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
      (∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1), (u : k⟦X⟧) ^ l) =
      ∏ j ∈ Finset.range m, ∑ l ∈ Finset.range (j + 1),
        ((Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom u :
          (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) ^ l := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [map_pow]
    rfl
  rw [← h3]
  exact eq_inv_of_mul_eq_one_right h2

variable {k C t}

/-- The tensor square of the comparison map at `q` carries the term of exponents `m` of the
product of `q`-exponentials along a word `w`, formed in the quantum group over the field of
fractions with the root vectors at `q⁻¹` and the `K_i⁻¹` in the place of the `K_i`, to the
term `rMatrix.quasiTerm k C t w m` of the factor `R̃` of the universal R-matrix of `U_h(𝔤)`. -/
theorem fracTensor_ofUq_quasiTerm (ht : constantCoeff t ≠ 0) (w : List I)
    (m : Fin w.length → ℕ) :
    Hadic.fracTensor k (ofUq k C t ht) (ofUq k C t ht)
      ((∏ r, (((((qFrac k t)⁻¹ ^ C.d (w.get r) : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) -
            (((qFrac k t)⁻¹ ^ C.d (w.get r))⁻¹ : (FractionRing k⟦X⟧)ˣ)) ^ m r *
          (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1),
            (((((qFrac k t)⁻¹ ^ C.d (w.get r)) ^ (-2 : ℤ) : (FractionRing k⟦X⟧)ˣ) :
              FractionRing k⟦X⟧)) ^ l)⁻¹)) •
        ((List.ofFn fun r : Fin w.length =>
            rootVectorE (qFrac k t)⁻¹ C (Uq.E _ _ (RootDatum.rootLattice C))
              (Uq.F _ _ (RootDatum.rootLattice C))
              (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1)))
              (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1)) w r ^ m r).prod
          ⊗ₜ[FractionRing k⟦X⟧]
          (List.ofFn fun r : Fin w.length =>
            rootVectorF (qFrac k t)⁻¹ C (Uq.E _ _ (RootDatum.rootLattice C))
              (Uq.F _ _ (RootDatum.rootLattice C))
              (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1)))
              (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1)) w r ^
                m r).prod)) =
      Hadic.fracMk k _ (rMatrix.quasiTerm k C t w m) := by
  have hE : ofUq k C t ht (List.ofFn fun r : Fin w.length =>
      rootVectorE (qFrac k t)⁻¹ C (Uq.E _ _ (RootDatum.rootLattice C))
        (Uq.F _ _ (RootDatum.rootLattice C))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1)))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1)) w r ^ m r).prod =
      Hadic.fracMk k (UhB k C t) (List.ofFn fun r : Fin w.length =>
        rootVectorE (q k (-t)) C (E k C t) (F k C t)
          (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
          (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) w r ^ m r).prod := by
    rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 2
    funext r
    simp only [Function.comp_apply, map_pow, ofUq_rootVectorE_inv]
  have hF : ofUq k C t ht (List.ofFn fun r : Fin w.length =>
      rootVectorF (qFrac k t)⁻¹ C (Uq.E _ _ (RootDatum.rootLattice C))
        (Uq.F _ _ (RootDatum.rootLattice C))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i (-1)))
        (fun i => Uq.K _ _ (RootDatum.rootLattice C) (Finsupp.single i 1)) w r ^ m r).prod =
      Hadic.fracMk k (UhB k C t) (List.ofFn fun r : Fin w.length =>
        rootVectorF (q k (-t)) C (E k C t) (F k C t)
          (fun i => (((K k C t i)⁻¹ : (UhB k C t)ˣ) : UhB k C t))
          (fun i => ((K k C t i : (UhB k C t)ˣ) : UhB k C t)) w r ^ m r).prod := by
    rw [map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 2
    funext r
    simp only [Function.comp_apply, map_pow, ofUq_rootVectorF_inv]
  have hp : ∀ d : ℕ, Units.map (algebraMap k⟦X⟧ (FractionRing k⟦X⟧)).toMonoidHom
      (q k (-t) ^ d) = (qFrac k t)⁻¹ ^ d := fun d => by
    rw [map_pow, ← qFrac_neg]
    rfl
  have hc : algebraMap k⟦X⟧ (FractionRing k⟦X⟧)
      (∏ r : Fin w.length,
        Ring.inverse (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1),
          (((q k (-t) ^ C.d (w.get r)) ^ (-2 : ℤ) : k⟦X⟧ˣ) : k⟦X⟧) ^ l) *
        (((q k (-t) ^ C.d (w.get r) : k⟦X⟧ˣ) : k⟦X⟧) -
          (((q k (-t) ^ C.d (w.get r))⁻¹ : k⟦X⟧ˣ) : k⟦X⟧)) ^ m r) =
      ∏ r, (((((qFrac k t)⁻¹ ^ C.d (w.get r) : (FractionRing k⟦X⟧)ˣ) : FractionRing k⟦X⟧) -
            (((qFrac k t)⁻¹ ^ C.d (w.get r))⁻¹ : (FractionRing k⟦X⟧)ˣ)) ^ m r *
          (∏ j ∈ Finset.range (m r), ∑ l ∈ Finset.range (j + 1),
            (((((qFrac k t)⁻¹ ^ C.d (w.get r)) ^ (-2 : ℤ) : (FractionRing k⟦X⟧)ˣ) :
              FractionRing k⟦X⟧)) ^ l)⁻¹) := by
    rw [map_prod]
    refine Finset.prod_congr rfl fun r _ => ?_
    rw [map_mul, map_pow, map_sub, mul_comm,
      algebraMap_inverse_prod_sum_pow k _ (by
        rw [← zpow_natCast, ← zpow_mul]
        exact constantCoeff_q_zpow k (-t) _), map_zpow, hp, ← hp]
    rfl
  rw [map_smul, Hadic.fracTensor_tmul_of_eq k _ _ hE hF, rMatrix.quasiTerm_eq,
    ← Hadic.algebraMap_smul_fracMk, hc]

end Terms

end UhB

end QuantumGroup
