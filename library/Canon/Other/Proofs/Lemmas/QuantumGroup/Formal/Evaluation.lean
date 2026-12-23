import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.Series
import Canon.Other.Proofs.Lemmas.QuantumGroup.QBinomial
import Canon.Other.Proofs.Lemmas.QuantumGroup.QuasiRMatrix
import Canon.Other.Proofs.QuantumGroup.FormalQuantumGroup.RMatrix

/-!
# Evaluation of root vectors over series in a representation over a field

An action `φ` of the symbols of `U_ℏ` by series in an algebra `B` and a representation `π` of the
quantum group over a field `L` correspond along a map `ι` of `B⟦ℏ⟧` into an `L`-algebra when they
agree on the generators, with `K_γ` as the exponential of the Cartan values. The correspondence
passes to the symmetries `T_i`, so `φ` takes the series root vectors to the values of `π` at the
root vectors of the quantum group.

## Main definitions

* `Canon.FormalQuantumGroup.cartanExponent`: the exponent of `K_γ` at given values of the `H_i`.
* `Canon.FormalQuantumGroup.Evaluates`: the correspondence.

## Main results

* `Evaluates.braidWord`: it passes to the symmetry of a word.
* `Evaluates.map_rootVectorE`, `Evaluates.map_rootVectorF`: the values at the root vectors.
-/

noncomputable section

namespace Canon.FormalQuantumGroup

open Finsupp (single)

variable {I : Type*} {k : Type*} [CommRing k] [Algebra ℚ k] {L : Type*} [Field L]
  {B : Type*} [Ring B] [Algebra k B] {A : Type*} [Ring A] [Algebra L A]

variable (d : I → kˣ) in
/-- The exponent `∑ γ_i (d_i / 2) h_i` of `K_γ` at values `h i` of the `H i`. -/
def cartanExponent (h : I → B) : (I →₀ ℤ) →+ B :=
  Finsupp.liftAddHom fun i ↦ zmultiplesHom B (half d i • h i)

/-- The exponent at a multiple of a simple root. -/
theorem cartanExponent_single (d : I → kˣ) (h : I → B) (i : I) (z : ℤ) :
    cartanExponent d h (single i z) = z • (half d i • h i) := by
  simp [cartanExponent]

/-- The exponents commute when the values of the `H i` do. -/
theorem commute_cartanExponent {d : I → kˣ} {h : I → B} (hh : ∀ i j, Commute (h i) (h j))
    (γ δ : I →₀ ℤ) : Commute (cartanExponent d h γ) (cartanExponent d h δ) := by
  simp only [cartanExponent, Finsupp.liftAddHom_apply, zmultiplesHom_apply, Finsupp.sum]
  exact Commute.sum_left _ _ _ fun i _ ↦ Commute.sum_right _ _ _ fun j _ ↦
    ((((hh i j).smul_left _).smul_right _).smul_left _).smul_right _

section

variable (D : CartanDatum I) (d : I → kˣ) (q : Lˣ) (σ : PowerSeries k →+* L)
  (ι : PowerSeries B →+* A)

/-- The action `φ` of the symbols by series and the representation `π` of the quantum group over
`L` agree on the generators along `ι`, and the parameters correspond along `σ`. -/
structure Evaluates (φ : Free I k →ₐ[k] PowerSeries B)
    (π : QuantumGroup D.rootLattice q →ₐ[L] A) (h : I → B) : Prop where
  /-- The map is semilinear. -/
  map_scalar : ∀ (s : PowerSeries k) (u : PowerSeries B), ι (scalarSeries s * u) = σ s • ι u
  /-- The parameters correspond. -/
  map_q : ∀ i, σ (FormalQuantumGroup.q d i) = ((q ^ D.d i : Lˣ) : L)
  /-- The scalings symmetrise the Cartan matrix. -/
  symm : ∀ i j, half d i * (D.a i j : k) = half d j * (D.a j i : k)
  /-- The `H i` act by constants. -/
  action_H : ∀ i, φ (freeH i) = PowerSeries.C (h i)
  /-- The constants commute. -/
  commute_H : ∀ i j, Commute (h i) (h j)
  /-- The values at `E i`. -/
  map_E : ∀ i, ι (φ (freeE i)) = π (QuantumGroup.E i)
  /-- The values at `F i`. -/
  map_F : ∀ i, ι (φ (freeF i)) = π (QuantumGroup.F i)
  /-- The values at `K i`. -/
  map_Ki : ∀ i, ι (expSeries (k := k) (half d i • h i)) = π (QuantumGroup.Ki i)

end

/-- The values of the symmetry `T_i` on the generators. -/
theorem braidSymmetry_generators [DecidableEq I] (a : I → I → ℤ) (d : I → kˣ)
    (i j : I) :
    braidSymmetry a d i (freeH j) =
        PowerSeries.C (freeH j - (a j i : k) • freeH i) ∧
      braidSymmetry a d i (freeE j) =
        (if j = i then -(PowerSeries.C (freeF i) * kSeries d i (freeH i)) else
          ∑ s ∈ Finset.range ((-a i j).toNat + 1),
            scalarSeries ((-1) ^ s *
                ((FormalQuantumGroup.q d i ^ (-(s : ℤ)) : (PowerSeries k)ˣ) : PowerSeries k) *
                (invFactorial d i ((-a i j).toNat - s) * invFactorial d i s)) *
              PowerSeries.C (freeE i ^ ((-a i j).toNat - s) * freeE j * freeE i ^ s)) ∧
      braidSymmetry a d i (freeF j) =
        if j = i then -(kSeries d i (-freeH i) * PowerSeries.C (freeE i)) else
          ∑ s ∈ Finset.range ((-a i j).toNat + 1),
            scalarSeries ((-1) ^ s *
                ((FormalQuantumGroup.q d i ^ (s : ℤ) : (PowerSeries k)ˣ) : PowerSeries k) *
                (invFactorial d i s * invFactorial d i ((-a i j).toNat - s))) *
              PowerSeries.C (freeF i ^ s * freeF j * freeF i ^ ((-a i j).toNat - s)) :=
  ⟨FreeAlgebra.lift_ι_apply _ _, FreeAlgebra.lift_ι_apply _ _, FreeAlgebra.lift_ι_apply _ _⟩


namespace Evaluates

variable {D : CartanDatum I} {d : I → kˣ} {q : Lˣ} {σ : PowerSeries k →+* L}
  {ι : PowerSeries B →+* A} {φ : Free I k →ₐ[k] PowerSeries B}
  {π : QuantumGroup D.rootLattice q →ₐ[L] A} {h : I → B} (hev : Evaluates D d q σ ι φ π h)

include hev

/-- The values at `K γ`. -/
theorem map_K (γ : I →₀ ℤ) :
    ι (expSeries (k := k) (cartanExponent d h γ)) = π (QuantumGroup.K γ) := by
  have hadd : ∀ γ δ, ι (expSeries (k := k) (cartanExponent d h γ)) = π (QuantumGroup.K γ) →
      ι (expSeries (k := k) (cartanExponent d h δ)) = π (QuantumGroup.K δ) →
      ι (expSeries (k := k) (cartanExponent d h (γ + δ))) = π (QuantumGroup.K (γ + δ)) :=
    fun γ δ h1 h2 ↦ by
      rw [map_add, expSeries_add_of_commute (commute_cartanExponent hev.commute_H γ δ), map_mul,
        h1, h2, ← map_mul, QuantumGroup.K_mul_K]
  induction γ using Finsupp.induction_linear with
  | zero => rw [map_zero, expSeries_zero_eq_one, map_one, QuantumGroup.K_zero, map_one]
  | add γ δ h1 h2 => exact hadd γ δ h1 h2
  | single i z =>
    have hp : ι (expSeries (k := k) (cartanExponent d h (single i 1))) =
        π (QuantumGroup.K (single i 1)) := by
      rw [cartanExponent_single, one_zsmul, hev.map_Ki]
      rfl
    have hm : ι (expSeries (k := k) (cartanExponent d h (single i (-1)))) =
        π (QuantumGroup.K (single i (-1))) := by
      have e1 : ι (expSeries (k := k) (cartanExponent d h (single i (-1)))) *
          π (QuantumGroup.K (single i 1)) = 1 := by
        rw [← hp, ← map_mul,
          ← expSeries_add_of_commute (commute_cartanExponent hev.commute_H _ _), ← map_add,
          ← Finsupp.single_add, neg_add_cancel, Finsupp.single_zero, map_zero,
          expSeries_zero_eq_one, map_one]
      have e2 : π (QuantumGroup.K (single i 1)) * π (QuantumGroup.K (single i (-1))) = 1 := by
        rw [← map_mul, QuantumGroup.K_mul_K, ← Finsupp.single_add, add_neg_cancel,
          Finsupp.single_zero, QuantumGroup.K_zero, map_one]
      exact left_inv_eq_right_inv e1 e2
    induction z using Int.induction_on with
    | zero =>
      rw [Finsupp.single_zero, map_zero, expSeries_zero_eq_one, map_one, QuantumGroup.K_zero,
        map_one]
    | succ n ih => rw [Finsupp.single_add]; exact hadd _ _ ih hp
    | pred n ih => rw [sub_eq_add_neg, Finsupp.single_add]; exact hadd _ _ ih hm

/-- The values at the series `exp (± ℏ d_i H_i / 2)`. -/
theorem map_kSeries (i : I) :
    ι (HAdic.extend φ (kSeries d i (freeH i))) = π (QuantumGroup.Ki i) ∧
      ι (HAdic.extend φ (kSeries d i (-freeH i))) =
        π (QuantumGroup.K (-D.rootLattice.root i)) := by
  have hs : ∀ c : k, φ (c • freeH i) = PowerSeries.C (c • h i) := fun c ↦ by
    rw [map_smul, hev.action_H]
    exact (map_smul (constSeries k B) c (h i)).symm
  refine ⟨?_, ?_⟩
  · rw [kSeries, extend_expSeries_of_apply φ (hs _), hev.map_Ki]
  · rw [kSeries, smul_neg, ← neg_smul, extend_expSeries_of_apply φ (hs _), ← hev.map_K]
    simp [show D.rootLattice.root i = single i 1 from rfl, cartanExponent_single]

/-- The values of the scalar series that are powers of `q_i`. -/
theorem map_q_zpow (i : I) (z : ℤ) :
    σ ((FormalQuantumGroup.q d i ^ z : (PowerSeries k)ˣ) : PowerSeries k) =
      (((q ^ D.d i) ^ z : Lˣ) : L) := by
  have e : Units.map σ.toMonoidHom (FormalQuantumGroup.q d i) = q ^ D.d i :=
    Units.ext (hev.map_q i)
  rw [← e, ← map_zpow]
  rfl

/-- The values of the inverse factorials at `q_i`. -/
theorem map_invFactorial (i : I) (n : ℕ) :
    σ (invFactorial d i n) = (qFactorial (q ^ D.d i) n)⁻¹ := by
  have hu : IsUnit (qFactorial (FormalQuantumGroup.q d i) n) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, map_qFactorial]
    have e : Units.map ((PowerSeries.constantCoeff : PowerSeries k →+* k) :
        PowerSeries k →* k) (FormalQuantumGroup.q d i) = 1 := by
      refine Units.ext ?_
      simp [FormalQuantumGroup.q, QuantumGroup.formalExp,
        ← PowerSeries.coeff_zero_eq_constantCoeff_apply, PowerSeries.coeff_rescale]
    rw [e, qFactorial]
    refine IsUnit.prod_iff.2 fun j _ ↦ ?_
    have : qInt (1 : kˣ) (j + 1 : ℕ) = algebraMap ℚ k (j + 1) := by
      rw [qInt_natCast]
      simp [qNat]
    rw [this]
    exact (IsUnit.mk0 _ (Nat.cast_add_one_ne_zero j)).map _
  refine eq_inv_of_mul_eq_one_left ?_
  have e : Units.map (σ : PowerSeries k →* L) (FormalQuantumGroup.q d i) = q ^ D.d i :=
    Units.ext (hev.map_q i)
  rw [← e, ← map_qFactorial, invFactorial, ← map_mul, Ring.inverse_mul_cancel _ hu, map_one]

variable [DecidableEq I]

omit [DecidableEq I] in
/-- The value on a summand of the symmetry on `E j` or `F j`. -/
theorem map_summand (s : PowerSeries k) (x y : Free I k) (a b : ℕ) :
    ι (HAdic.extend φ (scalarSeries s * PowerSeries.C (x ^ a * y * x ^ b))) =
      σ s • (ι (φ x) ^ a * ι (φ y) * ι (φ x) ^ b) := by
  rw [map_mul, HAdic.extend_scalarSeries, HAdic.extend_apply_C, hev.map_scalar]
  simp only [map_mul, map_pow]

/-- The correspondence passes to the symmetry `T_i`. -/
theorem braid (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (i : I) :
    Evaluates D d q σ ι ((HAdic.extend φ).comp (braidSymmetry D.a d i))
      (π.comp (QuantumGroup.braidEquiv D hq i).toAlgHom)
      (fun j ↦ h j - (D.a j i : k) • h i) := by
  refine ⟨hev.map_scalar, hev.map_q, hev.symm, fun j ↦ ?_, fun j l ↦ ?_, fun j ↦ ?_, fun j ↦ ?_,
    fun j ↦ ?_⟩
  · rw [AlgHom.comp_apply, (braidSymmetry_generators D.a d i j).1, HAdic.extend_apply_C, map_sub,
      map_smul, hev.action_H, hev.action_H, map_sub]
    exact congrArg _ (map_smul (constSeries k B) _ (h i)).symm
  · exact (((hev.commute_H j l).sub_left ((hev.commute_H i l).smul_left _))).sub_right
      ((((hev.commute_H j i).sub_left ((hev.commute_H i i).smul_left _))).smul_right _)
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, QuantumGroup.braidEquiv_E,
      (braidSymmetry_generators D.a d i j).2.1]
    rcases eq_or_ne j i with rfl | hji
    · rw [if_pos rfl, QuantumGroup.braidE_self, map_neg, map_neg, map_neg, map_mul, map_mul,
        map_mul, HAdic.extend_apply_C, hev.map_F, (hev.map_kSeries _).1]
      rfl
    · rw [if_neg hji]
      simp only [map_sum, hev.map_summand, hev.map_E]
      simp only [QuantumGroup.braidE, RootDatum.braidLift, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, if_neg hji, map_sum, map_smul, map_mul, map_pow]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      rw [hev.map_invFactorial, hev.map_invFactorial, map_neg, map_one, hev.map_q_zpow,
        div_eq_mul_inv, mul_inv]
  · rw [AlgHom.comp_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, QuantumGroup.braidEquiv_F,
      (braidSymmetry_generators D.a d i j).2.2]
    rcases eq_or_ne j i with rfl | hji
    · rw [if_pos rfl, QuantumGroup.braidF_self, map_neg, map_neg, map_neg, map_mul, map_mul,
        map_mul, HAdic.extend_apply_C, hev.map_E, (hev.map_kSeries _).2]
      rfl
    · rw [if_neg hji]
      simp only [map_sum, hev.map_summand, hev.map_F]
      simp only [QuantumGroup.braidF, RootDatum.braidLift, FreeAlgebra.lift_ι_apply,
        Sum.elim_inl, Sum.elim_inr, if_neg hji, map_sum, map_smul, map_mul, map_pow]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      congr 1
      rw [hev.map_invFactorial, hev.map_invFactorial, map_neg, map_one, hev.map_q_zpow,
        div_eq_mul_inv, mul_inv]
  · rw [AlgHom.comp_apply, QuantumGroup.Ki_eq, AlgEquiv.coe_toAlgHom, QuantumGroup.braidEquiv_K,
      ← hev.map_K]
    congr 2
    rw [RootDatum.reflection_apply, RootDatum.coroot_root,
      show D.rootLattice.root j = single j 1 from rfl,
      show D.rootLattice.root i = single i 1 from rfl, map_sub, map_zsmul, cartanExponent_single,
      cartanExponent_single, one_zsmul, one_zsmul, smul_sub, smul_smul, ← Int.cast_smul_eq_zsmul k,
      smul_smul, mul_comm (D.a i j : k), hev.symm i j]

/-- The correspondence passes to the symmetry of a word. -/
theorem braidWord (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (u : List I) :
    ∃ h', Evaluates D d q σ ι ((HAdic.extend φ).comp (braidWord D.a d u))
      (π.comp (QuantumGroup.braidWordEquiv D hq u).toAlgHom) h' := by
  induction u generalizing φ π h with
  | nil =>
    refine ⟨h, ?_⟩
    convert hev using 1
    · exact AlgHom.ext fun x ↦ HAdic.extend_apply_C φ x
    · exact AlgHom.ext fun x ↦ rfl
  | cons i u ih =>
    obtain ⟨h', h1⟩ := ih (hev.braid hq i)
    refine ⟨h', ?_⟩
    convert h1 using 1
    · exact AlgHom.ext fun x ↦ (HAdic.extend_extend φ (braidSymmetry D.a d i) _).symm
    · exact AlgHom.ext fun x ↦ rfl

variable (hq : ∀ n : ℕ, 0 < n → q ^ n ≠ 1) (w : List I) (r : Fin w.length)

include hq

/-- The value at the series of a root vector `E_r`. -/
theorem map_rootVectorE :
    ι (HAdic.extend φ (FormalQuantumGroup.braidWord D.a d (w.take r) (freeE (w.get r)))) =
      π (QuantumGroup.rootVectorE D.rootLattice q w r) := by
  obtain ⟨h', h1⟩ := hev.braidWord hq (w.take r)
  rw [QuantumGroup.rootVectorE_eq_braidWordEquiv w hq r]
  exact h1.map_E (w.get r)

/-- The value at the series of a root vector `F_r`. -/
theorem map_rootVectorF :
    ι (HAdic.extend φ (FormalQuantumGroup.braidWord D.a d (w.take r) (freeF (w.get r)))) =
      π (QuantumGroup.rootVectorF D.rootLattice q w r) := by
  obtain ⟨h', h1⟩ := hev.braidWord hq (w.take r)
  rw [QuantumGroup.rootVectorF_eq_braidWordEquiv w hq r]
  exact h1.map_F (w.get r)

end Evaluates

end Canon.FormalQuantumGroup

end
