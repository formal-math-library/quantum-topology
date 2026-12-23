/-
The theorem of Etingof and Gelaki: a semisimple and cosemisimple Hopf algebra is involutory.
-/
import Canon.Lemmas.Hopf.LarsonRadford
import Canon.Lemmas.Hopf.IntegralField
import Canon.Lemmas.Hopf.DualIntegral
import Canon.Lemmas.StandardForms.FrobeniusSchur.Contraction
import Canon.Lemmas.StandardForms.FrobeniusSchur.Lift
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Perfect
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.HopfAlgebra.TensorProduct
import Mathlib.RingTheory.SimpleModule.IsAlgClosed
import Mathlib.RingTheory.WittVector.Complete
import Mathlib.RingTheory.WittVector.DiscreteValuationRing

/-!
# Semisimple cosemisimple Hopf algebras are involutory

* `exists_charZero_lift`: over an algebraically closed field of positive characteristic such a
  Hopf algebra lifts to the Witt vectors, a theorem of Etingof and Gelaki.
* `isInvolutory_of_cosemisimple`: so it is involutory, by the theorem of Larson and Radford over an
  algebraically closed field of characteristic zero.
* `exists_integralOn_of_isSemisimpleRing_dual`: semisimplicity of the dual algebra gives the
  normalised integral on `H`.
-/

open Coalgebra HopfAlgebra
open scoped TensorProduct

universe u v

namespace StandardForms.FrobeniusSchur

variable {k : Type u} {H : Type v} [Field k] [Ring H] [HopfAlgebra k H] [FiniteDimensional k H]

/-- A semisimple dual algebra gives a left integral on `H` with value `1` at `1`. -/
theorem exists_integralOn_of_isSemisimpleRing_dual [IsSemisimpleRing (Hopf.Dual k H)] :
    ∃ φ : H →ₗ[k] k, Hopf.IsLeftIntegralOn k φ ∧ φ 1 = 1 := by
  obtain ⟨f, hl, -, h1⟩ :=
    Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k (Hopf.Dual k H))
  refine ⟨f.ofConv, (Hopf.Dual.isLeftIntegral_toConv_iff f.ofConv).1 hl, ?_⟩
  exact h1

variable [IsSemisimpleRing H] {φ : H →ₗ[k] k} (hφ : Hopf.IsLeftIntegralOn k φ) (hφ1 : φ 1 = 1)

include hφ hφ1 in
omit [IsSemisimpleRing H] in
/-- A left integral with value `1` at `1` is also a right integral. -/
theorem isRightIntegralOn_of_apply_one : Hopf.IsRightIntegralOn k φ := by
  have hρ := Hopf.rightIntegralOn_comp_antipode hφ
  have heq : φ ∘ₗ antipode k = φ := LinearMap.ext fun x => by
    have h := Hopf.left_integralOn_mul_right_integralOn hφ hρ x
    simp only [LinearMap.comp_apply, antipode_one, hφ1, mul_one] at h
    exact h.symm
  rwa [heq] at hρ

include hφ hφ1 in
/-- The fourth power of the antipode of a semisimple cosemisimple Hopf algebra is the identity. -/
theorem antipode_four_of_cosemisimple (x : H) :
    antipode k (antipode k (antipode k (antipode k x))) = x := by
  obtain ⟨Λ, hl, hr, hε⟩ :=
    Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  have hΛ0 : Λ ≠ 0 := by
    rintro rfl
    simp at hε
  have hφ0 : φ ≠ 0 := by
    rintro rfl
    simp at hφ1
  have h := Hopf.mul_eq_mul_antipode_four hφ0 hφ IsGroupLikeElem.one
    (fun y => isRightIntegralOn_of_apply_one hφ hφ1 y) hΛ0 hl hr x
  rw [mul_one, one_mul] at h
  exact h.symm

include hφ hφ1 in
/-- On a semisimple cosemisimple Hopf algebra the third coalgebra cohomology relevant to lifting
vanishes: a derivation `H → H ⊗ (H ⊗ H)` with vanishing coboundary is a coboundary. -/
theorem exists_coboundaryTwo_eq (D : H →ₗ[k] H ⊗[k] (H ⊗[k] H))
    (hder : ∀ x y, D (x * y) = D x * comul.lTensor H (comul (R := k) y) +
      comul.lTensor H (comul (R := k) x) * D y)
    (hD : coboundaryThree comul D = 0) :
    ∃ E : H →ₗ[k] H ⊗[k] H,
      (∀ x y, E (x * y) = E x * comul (R := k) y + comul (R := k) x * E y) ∧
        D = coboundaryTwo comul E := by
  have h4 := antipode_four_of_cosemisimple hφ hφ1
  set σ : H →ₗ[k] H := antipode k ∘ₗ antipode k ∘ₗ antipode k with hσ
  have hσS : ∀ x, σ (antipode k x) = x := fun x => h4 x
  have hσm : ∀ a b, σ (a * b) = σ b * σ a := fun a b => by
    simp [hσ, antipode_mul_antidistrib]
  have hσ1 : σ 1 = 1 := by simp [hσ]
  have hσb : ∀ a, ∑ i ∈ (ℛ k a).index, σ ((ℛ k a).right i) * (ℛ k a).left i =
      counit (R := k) a • (1 : H) := fun a => by
    calc _ = σ (∑ i ∈ (ℛ k a).index, antipode k ((ℛ k a).left i) * (ℛ k a).right i) := by
          simp only [map_sum, hσm, hσS]
      _ = _ := by rw [sum_antipode_mul_eq_smul, map_smul, hσ1]
  have hσa : ∀ a, ∑ i ∈ (ℛ k a).index, (ℛ k a).right i * σ ((ℛ k a).left i) =
      counit (R := k) a • (1 : H) := fun a => by
    calc _ = σ (∑ i ∈ (ℛ k a).index, (ℛ k a).left i * antipode k ((ℛ k a).right i)) := by
          simp only [map_sum, hσm, hσS]
      _ = _ := by rw [sum_mul_antipode_eq_smul, map_smul, hσ1]
  have hσΔ : ∀ a, comul (R := k) (σ a) =
      ∑ i ∈ (ℛ k a).index, σ ((ℛ k a).right i) ⊗ₜ[k] σ ((ℛ k a).left i) := fun a =>
    Hopf.comul_antipode_eq_sum _ (fun i => antipode k (antipode k ((ℛ k a).left i)))
      (fun i => antipode k (antipode k ((ℛ k a).right i)))
      (Hopf.comul_antipode_eq_sum _ (fun i => antipode k ((ℛ k a).right i))
        (fun i => antipode k ((ℛ k a).left i))
        (Hopf.comul_antipode_eq_sum _ _ _ (ℛ k a).eq.symm))
  have hu : Hopf.IsUnimodular k H := fun Λ =>
    Hopf.left_integral_iff_right_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H) Λ
  have hinv : ∀ a y, ∑ i ∈ (ℛ k a).index, φ ((ℛ k a).right i * (y * σ ((ℛ k a).left i))) =
      counit (R := k) a * φ y := fun a y => by
    calc _ = φ (y * antipode k (antipode k
          (∑ i ∈ (ℛ k a).index, antipode k ((ℛ k a).left i) * (ℛ k a).right i))) := by
          simp only [map_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [hφ.mul_comm hu, mul_assoc]
          simp [hσ, antipode_mul_antidistrib]
      _ = _ := by simp [sum_antipode_mul_eq_smul]
  refine ⟨contract φ σ D, fun x y => ?_, ?_⟩
  · exact contract_derivation hσm hσa hinv (Bialgebra.comulAlgHom k H) D hder x y
  · exact eq_coboundary_of_cocycle hφ1 (isRightIntegralOn_of_apply_one hφ hφ1) hσΔ hσa hσb D hD

section Generic

variable {W : Type*} [CommRing W] [Algebra W k] [Algebra W H] [IsScalarTower W k H]
  {A : Type*} [Ring A]

omit [FiniteDimensional k H] [IsSemisimpleRing H] in
/-- The trace of a lifted endomorphism reduces to the trace. -/
theorem trace_reduce [Algebra W A] {ι : Type*} [Fintype ι] (b : Module.Basis ι W A)
    (c : Module.Basis ι k H) (r : A →ₐ[W] H) (hbc : ∀ j, r (b j) = c j)
    (f : A →ₗ[W] A) (g : H →ₗ[k] H) (hfg : ∀ x, r (f x) = g (r x)) :
    algebraMap W k (LinearMap.trace W A f) = LinearMap.trace k H g := by
  classical
  have hrepr : ∀ x j, c.repr (r x) j = algebraMap W k (b.repr x j) := by
    intro x j
    conv_lhs => rw [← b.sum_repr x]
    rw [map_sum, map_sum, Finsupp.finsetSum_apply,
      Finset.sum_eq_single j (fun i _ hi => ?_) (fun hj => absurd (Finset.mem_univ j) hj)]
    · rw [map_smul, hbc, ← IsScalarTower.algebraMap_smul k, map_smul, c.repr_self]
      simp [Algebra.smul_def]
    · rw [map_smul, hbc, ← IsScalarTower.algebraMap_smul k, map_smul, c.repr_self]
      simp [Finsupp.single_eq_of_ne hi.symm]
  rw [LinearMap.trace_eq_matrix_trace W b, LinearMap.trace_eq_matrix_trace k c, Matrix.trace,
    Matrix.trace, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.diag, Matrix.diag, LinearMap.toMatrix_apply, LinearMap.toMatrix_apply, ← hbc,
    ← hfg, hrepr]

/-- The antipode of a Hopf algebra after an extension of the ring of scalars. -/
theorem antipode_baseChange (K : Type*) [CommRing K] [Algebra W K] [HopfAlgebra W A] :
    antipode K (A := K ⊗[W] A) = (antipode W (A := A)).baseChange K := by
  refine TensorProduct.AlgebraTensorModule.curry_injective (LinearMap.ext fun a =>
    LinearMap.ext fun x => ?_)
  simp [TensorProduct.antipode_def, CommSemiring.antipode_eq_id]

/-- A domain embeds into the algebraic closure of its field of fractions. -/
theorem algebraMap_algebraicClosure_injective (W : Type*) [CommRing W] [IsDomain W] :
    Function.Injective (algebraMap W (AlgebraicClosure (FractionRing W))) := by
  rw [IsScalarTower.algebraMap_eq W (FractionRing W) (AlgebraicClosure (FractionRing W)),
    RingHom.coe_comp]
  exact (algebraMap (FractionRing W) (AlgebraicClosure (FractionRing W))).injective.comp
    (IsFractionRing.injective W (FractionRing W))

include hφ hφ1 in
/-- A Hopf algebra over a domain of characteristic zero that reduces to `H`, by a map carrying a
basis to a basis, becomes semisimple over the algebraic closure of the field of fractions. -/
theorem isSemisimpleRing_of_lift [IsDomain W] [CharZero W] [HopfAlgebra W A] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι W A) (c : Module.Basis ι k H) (r : A →ₐ[W] H)
    (hbc : ∀ j, r (b j) = c j) (hTr : ∀ x, r (antipode W x) = antipode k (r x)) :
    IsSemisimpleRing (AlgebraicClosure (FractionRing W) ⊗[W] A) := by
  have htr : LinearMap.trace k H (antipode k ∘ₗ antipode k) ≠ 0 :=
    Hopf.trace_antipode_sq_ne_zero_iff.2 ⟨inferInstance, φ, hφ, hφ1⟩
  let K := AlgebraicClosure (FractionRing W)
  have hWK : Function.Injective (algebraMap W K) := algebraMap_algebraicClosure_injective W
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have htrK : LinearMap.trace K (K ⊗[W] A) (antipode K ∘ₗ antipode K) ≠ 0 := by
    rw [antipode_baseChange, ← LinearMap.baseChange_comp, LinearMap.trace_baseChange,
      map_ne_zero_iff _ hWK]
    intro h0
    apply htr
    rw [← trace_reduce b c r hbc (antipode W ∘ₗ antipode W) _ fun x => ?_, h0, map_zero]
    exact (hTr (antipode W x)).trans (congrArg (antipode k) (hTr x))
  have : CharZero K := charZero_of_injective_algebraMap hWK
  exact Hopf.isSemisimpleRing_of_trace_antipode_sq_ne_zero htrK

include hφ hφ1 in
/-- A Hopf algebra over a domain of characteristic zero that reduces to `H`, by a map carrying a
basis to a basis, makes `H` involutory. -/
theorem isInvolutory_of_lift [IsDomain W] [CharZero W] [HopfAlgebra W A] {ι : Type*} [Fintype ι]
    (b : Module.Basis ι W A) (c : Module.Basis ι k H) (r : A →ₐ[W] H)
    (hbc : ∀ j, r (b j) = c j) (hsur : Function.Surjective r)
    (hTr : ∀ x, r (antipode W x) = antipode k (r x)) : Hopf.IsInvolutory k H := by
  let K := AlgebraicClosure (FractionRing W)
  have hWK : Function.Injective (algebraMap W K) := algebraMap_algebraicClosure_injective W
  have : CharZero K := charZero_of_injective_algebraMap hWK
  have := Module.Free.of_basis b
  have := Module.Finite.of_basis b
  have : IsSemisimpleRing (K ⊗[W] A) := isSemisimpleRing_of_lift hφ hφ1 b c r hbc hTr
  have hinj : Function.Injective (fun x : A => (1 : K) ⊗ₜ[W] x) :=
    Algebra.TensorProduct.includeRight_injective (B := A) hWK
  have hAinv : ∀ x : A, antipode W (antipode W x) = x := by
    intro x
    refine hinj ?_
    have h1 := Hopf.isInvolutory_of_isSemisimpleRing K (K ⊗[W] A) ((1 : K) ⊗ₜ[W] x)
    rw [antipode_baseChange] at h1
    simpa using h1
  intro y
  obtain ⟨x, rfl⟩ := hsur y
  rw [← hTr, ← hTr]
  exact congrArg r (hAinv x)

end Generic

section Witt

variable [IsAlgClosed k]

include hφ hφ1 in
/-- **Etingof–Gelaki.** Over an algebraically closed field of positive characteristic a semisimple
cosemisimple Hopf algebra lifts to characteristic zero: it is the reduction, by a map that carries
a basis to a basis, of a Hopf algebra over a domain `W` of characteristic zero that maps to `k`. -/
theorem exists_charZero_lift (p : ℕ) [Fact p.Prime] [CharP k p] :
    ∃ (W : Type u) (_ : CommRing W) (_ : IsDomain W) (_ : CharZero W) (_ : Algebra W k)
      (_ : Algebra W H) (_ : IsScalarTower W k H) (A : Type u) (_ : Ring A) (_ : HopfAlgebra W A)
      (ι : Type) (_ : Fintype ι) (b : Module.Basis ι W A) (c : Module.Basis ι k H) (r : A →ₐ[W] H),
      (∀ j, r (b j) = c j) ∧ Function.Surjective r ∧
        (∀ x, reduceTwo r (comul (R := W) x) = comul (R := k) (r x)) ∧
        (∀ x, algebraMap W k (counit x) = counit (R := k) (r x)) ∧
        ∀ x, r (antipode W x) = antipode k (r x) := by
  classical
  let W := WittVector p k
  let : Algebra W k := (WittVector.constantCoeff (p := p) (R := k)).toAlgebra
  let : Algebra W H := Algebra.compHom H (algebraMap W k)
  have : IsScalarTower W k H := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hres : IsResidueField ((p : W)) k := by
    refine ⟨WittVector.constantCoeff_surjective p, fun w => ?_⟩
    rw [← Ideal.mem_span_singleton, ← WittVector.ker_constantCoeff, RingHom.mem_ker]
    rfl
  have hp0 : (p : W) ≠ 0 := WittVector.p_nonzero p k
  have : CharZero W := by
    obtain ⟨q, hq⟩ := CharP.exists W
    rcases CharP.char_is_prime_or_zero W q with hqp | rfl
    · exfalso
      have h1 : (q : k) = 0 := by
        rw [← map_natCast (algebraMap W k), CharP.cast_eq_zero W q, map_zero]
      have h2 : p ∣ q := (CharP.cast_eq_zero_iff k p q).1 h1
      rcases (Nat.dvd_prime hqp).1 h2 with h3 | h3
      · exact (Fact.out : p.Prime).ne_one h3
      · exact hp0 ((congrArg (Nat.cast : ℕ → W) h3).trans (CharP.cast_eq_zero W q))
    · exact CharP.charP_to_charZero W
  obtain ⟨n, d, -, ⟨e⟩⟩ := IsSemisimpleRing.exists_algEquiv_pi_matrix_of_isAlgClosed k H
  let A := Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) W
  let red : A →ₐ[W] Π i : Fin n, Matrix (Fin (d i)) (Fin (d i)) k :=
    AlgHom.pi fun i => (Algebra.ofId W k).mapMatrix.comp (Pi.evalAlgHom W _ i)
  let r : A →ₐ[W] H := (e.symm.toAlgHom.restrictScalars W).comp red
  let b : Module.Basis _ W A := Pi.basis fun i => Matrix.stdBasis W (Fin (d i)) (Fin (d i))
  let c : Module.Basis _ k H :=
    (Pi.basis fun i => Matrix.stdBasis k (Fin (d i)) (Fin (d i))).map e.symm.toLinearEquiv
  have hbc : ∀ j, r (b j) = c j := by
    intro j
    obtain ⟨i, a, a'⟩ := j
    refine congrArg e.symm (funext fun i' => ?_)
    rcases eq_or_ne i' i with rfl | hne
    · ext s t
      change algebraMap W k (b ⟨i', (a, a')⟩ i' s t) =
        ((Pi.basis fun i => Matrix.stdBasis k (Fin (d i)) (Fin (d i))) ⟨i', (a, a')⟩) i' s t
      rw [show b = Pi.basis fun i => Matrix.stdBasis W (Fin (d i)) (Fin (d i)) from rfl]
      erw [Pi.basis_apply, Pi.basis_apply]
      simp [Matrix.stdBasis_eq_single, Matrix.single_apply, apply_ite (algebraMap W k)]
    · ext s t
      change algebraMap W k (b ⟨i, (a, a')⟩ i' s t) =
        ((Pi.basis fun i => Matrix.stdBasis k (Fin (d i)) (Fin (d i))) ⟨i, (a, a')⟩) i' s t
      rw [show b = Pi.basis fun i => Matrix.stdBasis W (Fin (d i)) (Fin (d i)) from rfl]
      erw [Pi.basis_apply, Pi.basis_apply]
      simp [Pi.single_eq_of_ne hne]
  obtain ⟨Λ, hl, -, hε⟩ :=
    Hopf.exists_integral_of_isSemisimpleRing (Bialgebra.counitAlgHom k H)
  have hε' : counit (R := k) Λ = 1 := hε
  have he1 : LinearMap.mul' k H ((antipode k).lTensor H (comul Λ)) = 1 := by
    rw [Hopf.mul'_lTensor_antipode_comul, hε', one_smul]
  obtain ⟨Δ, u, hB₁, hB₂, hB₃, hΔ, hu, T, hTr, hT₁, hT₂⟩ :=
    exists_hopfAlgebra_lift (A := A) hres hp0 b c hbc _ he1
      (Hopf.tmul_one_mul_lTensor_antipode_comul hl) (exists_coboundaryTwo_eq hφ hφ1)
  let : Bialgebra W A := Bialgebra.ofAlgHom Δ u hB₁ hB₂ hB₃
  let hA : HopfAlgebra W A :=
    { antipode := T
      mul_antipode_rTensor_comul := hT₁
      mul_antipode_lTensor_comul := hT₂ }
  exact ⟨W, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, A, inferInstance, hA, _, inferInstance, b, c, r, hbc,
    (isReduction_of_basis hres b c r.toLinearMap hbc).1, hΔ, hu, hTr⟩

include hφ hφ1 in
/-- **Etingof–Gelaki.** Over an algebraically closed field of positive characteristic the antipode
of a semisimple cosemisimple Hopf algebra is an involution. -/
theorem isInvolutory_of_cosemisimple (p : ℕ) [Fact p.Prime] [CharP k p] :
    Hopf.IsInvolutory k H := by
  obtain ⟨W, _, _, _, _, _, _, A, _, _, ι, _, b, c, r, hbc, hsur, -, -, hTr⟩ :=
    exists_charZero_lift hφ hφ1 p
  exact isInvolutory_of_lift hφ hφ1 b c r hbc hsur hTr

end Witt

end StandardForms.FrobeniusSchur
