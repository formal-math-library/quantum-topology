/-
The canonical basis with positive structure constants, from decomposition data.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Embedding
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Existence
import Canon.Lemmas.QuantumGroup.LusztigCanonicalBasis.Uniqueness
import Mathlib.LinearAlgebra.TensorProduct.Basis

/-!
# A positive canonical basis from decomposition data

For summand data on `P` the embedding of `f` in `ℚ(q)^(P)` is bijective and the preimages
of the basis vectors are the elements of the global basis with suitable signs.  This basis
contains `1` and the divided powers, and its structure constants for product and `r` lie in
`ℕ[q, q⁻¹]` (`QuantumGroup.PositivityRoute.DecompositionData.exists_positive_basis`).
-/

open TensorProduct
open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

open Crystal (regularAtZero evalZero)

universe v u

variable {I : Type u} {C : CartanDatum I}

/-- `-1` is not in `ℕ[q, q⁻¹]`: the Laurent series of the elements of `ℕ[q, q⁻¹]` have no
negative coefficient. -/
theorem neg_one_notMem_natLaurent : (-1 : RatFunc ℚ) ∉ natLaurent := by
  intro hneg
  have hcoeff : ∀ y : RatFunc ℚ, y ∈ natLaurent →
      ∀ t, 0 ≤ (algebraMap (RatFunc ℚ) (LaurentSeries ℚ) y).coeff t := by
    intro y hy
    induction hy using Subsemiring.closure_induction with
    | mem z hz =>
      intro t
      rcases hz with rfl | rfl
      · rw [RatFunc.coe_X, HahnSeries.coeff_single]
        split_ifs <;> norm_num
      · rw [map_inv₀, RatFunc.coe_X, HahnSeries.inv_single, inv_one, HahnSeries.coeff_single]
        split_ifs <;> norm_num
    | zero => simp
    | one =>
      intro t
      rw [map_one, HahnSeries.coeff_one]
      split_ifs <;> norm_num
    | add y z _ _ hy hz =>
      intro t
      rw [map_add, HahnSeries.coeff_add]
      exact add_nonneg (hy t) (hz t)
    | mul y z _ _ hy hz =>
      intro t
      rw [map_mul, HahnSeries.coeff_mul]
      exact Finset.sum_nonneg fun ij _ => mul_nonneg (hy _) (hz _)
  have h0 := hcoeff _ hneg 0
  rw [map_neg, map_one, HahnSeries.coeff_neg, HahnSeries.coeff_one, if_pos rfl] at h0
  norm_num at h0

/-- For a basis indexed through a bijection, the coordinates of a vector give the unique
finitely supported combination equal to it. -/
theorem exists_unique_combination {M ι κ : Type*} [AddCommGroup M] [Module (RatFunc ℚ) M]
    (b : Module.Basis ι (RatFunc ℚ) M) (e : ι ≃ κ) (g : κ → M) (hg : ∀ i, g (e i) = b i)
    (S : Subsemiring (RatFunc ℚ)) (x : M) (hx : ∀ i, b.repr x i ∈ S) :
    ∃ c : κ →₀ RatFunc ℚ, (x = c.sum (fun k a => a • g k) ∧
      ∀ c' : κ →₀ RatFunc ℚ, x = c'.sum (fun k a => a • g k) → c' = c) ∧ ∀ k, c k ∈ S := by
  have hg' : g = b.reindex e := funext fun k => by
    rw [Module.Basis.reindex_apply, ← hg, Equiv.apply_symm_apply]
  subst hg'
  refine ⟨(b.reindex e).repr x, ⟨?_, fun c' hc' => ?_⟩, fun k => ?_⟩
  · exact ((b.reindex e).linearCombination_repr x).symm
  · rw [hc']
    exact ((b.reindex e).repr_linearCombination c').symm
  · rw [Module.Basis.repr_reindex_apply]
    exact hx _

namespace SummandData

variable {P : Type v} (D : SummandData C P)

/-- A symmetric element of the integral form with square length `1` at `q = 0` maps to plus or
minus a basis vector. -/
theorem exists_toVector_eq_single {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.integralForm C) (hbar : LusztigAlgebraB.bar C x = x)
    (hreg : LusztigAlgebraB.form C x x ∈ regularAtZero)
    (hone : evalZero (LusztigAlgebraB.form C x x) = 1) :
    ∃ a, D.toVector x = Finsupp.single a 1 ∨ D.toVector x = Finsupp.single a (-1) :=
  exists_eq_single_of_norm_one D.constantCoeff_eq_zero D.one_le_constantCoeff
    (D.toVector_apply_mem_laurentSubalgebra hx)
    (fun a => by rw [← D.toVector_bar_apply, hbar]) hreg hone (D.gram_toVector x x)

/-- An element of the global basis maps to plus or minus a basis vector. -/
theorem exists_toVector_eq_single_of_mem_globalBasis {g : LusztigAlgebraB C}
    (hg : g ∈ LusztigAlgebraB.globalBasis C) :
    ∃ a, D.toVector g = Finsupp.single a 1 ∨ D.toVector g = Finsupp.single a (-1) := by
  classical
  obtain ⟨-, hspan, hbar, hort⟩ := LusztigAlgebraB.isCanonicalBasisUpToSign_globalBasis C
  have hint : g ∈ LusztigAlgebraB.integralForm C := by
    have h := Submodule.subset_span (R := laurentSubalgebra ℤ ℚ) hg
    rw [hspan] at h
    exact h
  obtain ⟨h1, h2⟩ := hort.mem_regularAtZero_and_evalZero hg hg
  rw [if_pos rfl] at h2
  exact D.exists_toVector_eq_single hint (hbar g hg) h1 h2

/-- Every basis vector is plus or minus the image of an element of the global basis. -/
theorem exists_mem_globalBasis_toVector (a : P) :
    ∃ g ∈ LusztigAlgebraB.globalBasis C,
      D.toVector g = Finsupp.single a 1 ∨ D.toVector g = Finsupp.single a (-1) := by
  classical
  by_contra hno
  obtain ⟨-, hspan, -, -⟩ := LusztigAlgebraB.isCanonicalBasisUpToSign_globalBasis C
  have hzero : ∀ x ∈ Submodule.span (RatFunc ℚ) (LusztigAlgebraB.globalBasis C),
      D.toVector x a = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem g hg =>
      obtain ⟨b, hb⟩ := D.exists_toVector_eq_single_of_mem_globalBasis hg
      have hba : a ≠ b := fun h => hno ⟨g, hg, h ▸ hb⟩
      rcases hb with hb | hb <;> rw [hb, Finsupp.single_eq_of_ne hba]
    | zero => simp
    | add x y _ _ hx hy => simp [hx, hy]
    | smul c x _ hx => simp [hx]
  obtain ⟨w, hw⟩ := D.exists_mult_ne_zero a
  refine hw ?_
  rw [← D.freeVector_word, ← D.toVector_mk]
  refine hzero _ ?_
  have h1 : LusztigAlgebraB.mk C (LusztigFree.word w) ∈
      Submodule.span (laurentSubalgebra ℤ ℚ) (LusztigAlgebraB.globalBasis C) := by
    rw [hspan]
    exact LusztigAlgebraB.mk_word_mem_integralForm C _ w
  exact Submodule.span_le_restrictScalars (laurentSubalgebra ℤ ℚ) (RatFunc ℚ) _ h1

/-- The endomorphisms of degree `0` of a summand are one-dimensional. -/
theorem constantCoeff_pairing_self (a : P) : PowerSeries.constantCoeff (D.pairing a a) = 1 := by
  classical
  obtain ⟨g, hg, hga⟩ := D.exists_mem_globalBasis_toVector a
  obtain ⟨-, -, -, hort⟩ := LusztigAlgebraB.isCanonicalBasisUpToSign_globalBasis C
  obtain ⟨h1, h2⟩ := hort.mem_regularAtZero_and_evalZero hg hg
  rw [if_pos rfl] at h2
  have h := D.gram_toVector g g
  have hgram : ∀ r : RatFunc ℚ, r * r = 1 →
      D.gram (Finsupp.single a r) (Finsupp.single a r) =
        HahnSeries.ofPowerSeries ℤ ℚ (D.pairing a a) := fun r hr => by
    rw [gram, bilinExtend_single, hr, one_smul]
  rw [show D.gram (D.toVector g) (D.toVector g) =
      HahnSeries.ofPowerSeries ℤ ℚ (D.pairing a a) by
    rcases hga with h' | h' <;> rw [h'] <;> exact hgram _ (by norm_num)] at h
  have h3 := coeff_zero_of_mem_regularAtZero h1
  rw [← h, h2] at h3
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply,
    ← HahnSeries.ofPowerSeries_apply_coeff (Γ := ℤ) (D.pairing a a) 0, Nat.cast_zero]
  exact h3

/-- The map from `f` is bijective. -/
theorem toVector_bijective : Function.Bijective D.toVector := by
  refine ⟨D.toVector_injective, LinearMap.range_eq_top.mp (eq_top_iff.mpr ?_)⟩
  intro v _
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add x y hx hy => exact add_mem (hx trivial) (hy trivial)
  | single a r =>
    obtain ⟨g, -, hg | hg⟩ := D.exists_mem_globalBasis_toVector a
    · exact ⟨r • g, by rw [map_smul, hg, Finsupp.smul_single, smul_eq_mul, mul_one]⟩
    · exact ⟨(-r) • g, by rw [map_smul, hg, Finsupp.smul_single, smul_eq_mul, neg_mul_neg,
        mul_one]⟩

/-- The basis of `f` given by the summands. -/
noncomputable def basis : Module.Basis P (RatFunc ℚ) (LusztigAlgebraB C) :=
  Module.Basis.ofRepr (LinearEquiv.ofBijective D.toVector D.toVector_bijective)

/-- The coordinates in the basis of the summands. -/
@[simp] theorem basis_repr_apply (x : LusztigAlgebraB C) : D.basis.repr x = D.toVector x := rfl

/-- The members of the basis of the summands map to basis vectors. -/
@[simp] theorem toVector_basis (a : P) : D.toVector (D.basis a) = Finsupp.single a 1 := by
  rw [← D.basis_repr_apply, Module.Basis.repr_self]

/-- A member of the basis of the summands is plus or minus an element of the global basis. -/
theorem exists_mem_globalBasis_eq_basis (a : P) :
    ∃ g ∈ LusztigAlgebraB.globalBasis C, D.basis a = g ∨ D.basis a = -g := by
  obtain ⟨g, hg, h | h⟩ := D.exists_mem_globalBasis_toVector a
  · exact ⟨g, hg, Or.inl (D.toVector_injective (by rw [toVector_basis, h]))⟩
  · exact ⟨g, hg, Or.inr (D.toVector_injective (by
      rw [toVector_basis, map_neg, h, ← Finsupp.single_neg, neg_neg]))⟩

/-- An element of the global basis is plus or minus a member of the basis of the summands. -/
theorem exists_basis_eq_of_mem_globalBasis {g : LusztigAlgebraB C}
    (hg : g ∈ LusztigAlgebraB.globalBasis C) : ∃ a, g = D.basis a ∨ g = -D.basis a := by
  obtain ⟨a, h | h⟩ := D.exists_toVector_eq_single_of_mem_globalBasis hg
  · exact ⟨a, Or.inl (D.toVector_injective (by rw [toVector_basis, h]))⟩
  · exact ⟨a, Or.inr (D.toVector_injective (by
      rw [map_neg, toVector_basis, h, Finsupp.single_neg]))⟩

/-- The basis of the summands is a canonical basis up to signs. -/
theorem isCanonicalBasisUpToSign_range_basis :
    LusztigAlgebraB.IsCanonicalBasisUpToSign C (Set.range D.basis) := by
  classical
  obtain ⟨-, hspan, hbar, hort⟩ := LusztigAlgebraB.isCanonicalBasisUpToSign_globalBasis C
  refine ⟨(LinearIndepOn.linearIndependent (LinearIndependent.linearIndepOn_id
      D.basis.linearIndependent)).restrict_scalars' (laurentSubalgebra ℤ ℚ),
    ?_, ?_, ?_⟩
  · rw [← hspan]
    refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_le.mpr ?_)
    · rintro _ ⟨a, rfl⟩
      obtain ⟨g, hg, h | h⟩ := D.exists_mem_globalBasis_eq_basis a
      · rw [h]
        exact Submodule.subset_span hg
      · rw [h]
        exact neg_mem (Submodule.subset_span hg)
    · intro g hg
      obtain ⟨a, h | h⟩ := D.exists_basis_eq_of_mem_globalBasis hg
      · rw [h]
        exact Submodule.subset_span ⟨a, rfl⟩
      · rw [h]
        exact neg_mem (Submodule.subset_span ⟨a, rfl⟩)
  · rintro _ ⟨a, rfl⟩
    obtain ⟨g, hg, h | h⟩ := D.exists_mem_globalBasis_eq_basis a
    · rw [h, hbar g hg]
    · rw [h, map_neg, hbar g hg]
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    obtain ⟨g, hg, hga⟩ := D.exists_mem_globalBasis_eq_basis a
    obtain ⟨g', hg', hgb⟩ := D.exists_mem_globalBasis_eq_basis b
    by_cases hab : a = b
    · subst hab
      obtain ⟨p, hp⟩ := hort g hg g hg
      refine ⟨p, ?_⟩
      rw [if_pos rfl] at hp ⊢
      rcases hga with h | h <;> simpa [h] using hp
    · have hne : g ≠ g' := by
        intro heq
        have hu : D.basis a = D.basis b ∨ D.basis a = -D.basis b := by
          rcases hga with h | h <;> rcases hgb with h' | h' <;> simp [h, h', heq]
        rcases hu with h | h
        · exact hab (D.basis.injective h)
        · have h2 := congrArg (fun x => D.toVector x a) h
          simp [Finsupp.single_eq_of_ne hab] at h2
      obtain ⟨p, hp⟩ := hort g hg g' hg'
      rw [if_neg hne, zero_add] at hp
      rw [if_neg fun h => hab (D.basis.injective h)]
      rcases hga with h | h <;> rcases hgb with h' | h'
      · exact ⟨p, by simp [h, h', hp]⟩
      · exact ⟨-p, by simp [h, h', hp]⟩
      · exact ⟨-p, by simp [h, h', hp]⟩
      · exact ⟨p, by simp [h, h', hp]⟩

/-- A symmetric element of the integral form with square length `1` at `q = 0` and coordinates in
`ℕ[q, q⁻¹]` is a member of the basis of the summands. -/
theorem mem_range_basis {x : LusztigAlgebraB C}
    (hx : x ∈ LusztigAlgebraB.integralForm C) (hbar : LusztigAlgebraB.bar C x = x)
    (hone : IsOnePlusExpansion (LusztigAlgebraB.form C x x))
    (hpos : ∀ a, D.toVector x a ∈ natLaurent) : x ∈ Set.range D.basis := by
  classical
  obtain ⟨p, hp⟩ := hone
  obtain ⟨h1, h2⟩ := mem_regularAtZero_and_evalZero_of_expansion True (p := p)
    (by rw [if_pos trivial]; exact hp)
  rw [if_pos trivial] at h2
  obtain ⟨a, h | h⟩ := D.exists_toVector_eq_single hx hbar h1 h2
  · exact ⟨a, D.toVector_injective (by rw [toVector_basis, h])⟩
  · exfalso
    have hneg := hpos a
    rw [h, Finsupp.single_eq_same] at hneg
    exact neg_one_notMem_natLaurent hneg

end SummandData

namespace DecompositionData

open SummandData

variable {P : Type v} (D : DecompositionData C P)

include D in
/-- Decomposition data give a canonical basis up to signs that contains `1` and the divided
powers and has structure constants in `ℕ[q, q⁻¹]` for the product and for `r`. -/
theorem exists_positive_basis :
    ∃ B : Set (LusztigAlgebraB C), LusztigAlgebraB.IsCanonicalBasisUpToSign C B ∧
      ((1 : LusztigAlgebraB C) ∈ B ∧ ∀ (i : I) (n : ℕ),
        dividedPowerB (Units.mk0 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero ^ C.d i)
          (LusztigAlgebraB.theta C i) n ∈ B) ∧
      (∀ b ∈ B, ∀ b' ∈ B, ∃ c : B →₀ RatFunc ℚ,
        (b * b' = c.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) ∧
          ∀ c' : B →₀ RatFunc ℚ,
            b * b' = c'.sum (fun b'' a => a • (b'' : LusztigAlgebraB C)) → c' = c) ∧
        ∀ b'', c b'' ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) ∧
      (∀ b ∈ B, ∃ d : B × B →₀ RatFunc ℚ,
        (LusztigAlgebraB.comul C b = d.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) ∧
          ∀ d' : B × B →₀ RatFunc ℚ, LusztigAlgebraB.comul C b = d'.sum (fun p a =>
            a • TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C)
              (p.2 : LusztigAlgebraB C)) →
            d' = d) ∧
        ∀ p, d p ∈ Subsemiring.closure {(RatFunc.X : RatFunc ℚ), RatFunc.X⁻¹}) := by
  classical
  refine ⟨Set.range D.basis, D.isCanonicalBasisUpToSign_range_basis,
    ⟨D.mem_range_basis (one_mem _) (map_one _) (by
      rw [LusztigAlgebraB.form_one_one]
      exact isOnePlusExpansion_one) D.toVector_one_apply_mem,
    fun i n => D.mem_range_basis (LusztigAlgebraB.dividedPower_theta_mem_integralForm C _ i n)
      (LusztigAlgebraB.bar_dividedPower_theta C i n)
      (LusztigAlgebraB.isOnePlusExpansion_form_dividedPower_theta C i n)
      (D.toVector_dividedPower_apply_mem i n)⟩, ?_, ?_⟩
  · rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩
    refine exists_unique_combination D.basis (Equiv.ofInjective D.basis D.basis.injective)
      (fun x => (x : LusztigAlgebraB C)) (fun _ => rfl) natLaurent _ fun c => ?_
    rw [basis_repr_apply, toVector_mul, toVector_basis, toVector_basis, bilinExtend_single,
      one_mul, one_smul]
    exact D.product_mem a b c
  · rintro _ ⟨a, rfl⟩
    refine exists_unique_combination (D.basis.tensorProduct D.basis)
      ((Equiv.ofInjective D.basis D.basis.injective).prodCongr
        (Equiv.ofInjective D.basis D.basis.injective))
      (fun p => TensorProduct.tmul (RatFunc ℚ) (p.1 : LusztigAlgebraB C) (p.2 : LusztigAlgebraB C))
      (fun p => (Module.Basis.tensorProduct_apply' D.basis D.basis p).symm) natLaurent _ fun p => ?_
    have hrepr : ∀ t, (D.basis.tensorProduct D.basis).repr t p =
        finsuppTensorFinsupp' (RatFunc ℚ) P P (TensorProduct.map D.toVector D.toVector t) p := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => simp
      | tmul x y => obtain ⟨p, r⟩ := p; simp [mul_comm]
      | add x y hx hy => simp only [map_add, Finsupp.add_apply, hx, hy]
    rw [hrepr, D.toVector_comul, toVector_basis, Finsupp.linearCombination_single, one_smul]
    exact D.restriction_mem a p

end DecompositionData

end PositivityRoute

end QuantumGroup
