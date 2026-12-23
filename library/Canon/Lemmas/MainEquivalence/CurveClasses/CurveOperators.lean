import Canon.Lemmas.LanglandsTheory.PushAmplitude.AwayDimension
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.TransferHom
import Mathlib.CategoryTheory.Abelian.Projective.Dimension

/-!
# Functions on an affine curve over the differential operators

Over a field of characteristic zero let `S` be the functions on a smooth affine curve.  The
differential operators that kill the constants are combinations of derivations.  Generically they
are multiples of one derivation, so they are a projective left ideal, and the functions have
projective dimension at most one over the operators.

## Main results

* `SatakeTheory.MainEquivalence.mem_of_apply_one_eq_zero`: operators that kill the constants.
* `SatakeTheory.MainEquivalence.hasProjectiveDimensionLT_of_ringKrullDim_eq_one`: the dimension.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.SmoothCrystals
open SatakeTheory.CoarseFunctor.Spencer

namespace SatakeTheory.MainEquivalence

variable {k S : Type u} [Field k] [CharZero k] [CommRing S] [Algebra k S]

/-- **Operators that kill the constants** are combinations of derivations. -/
theorem mem_of_apply_one_eq_zero [Algebra.Smooth k S]
    {I : Submodule (differentialOperators k S) (differentialOperators k S)}
    (hI : ∀ δ, relativeOperator k k S δ ∈ I) {P : differentialOperators k S} (hP : P.1 1 = 0) :
    P ∈ I := by
  let : Algebra ℚ k := DivisionRing.toRatAlgebra
  let L : Subalgebra k (Module.End k S) :=
    { carrier := {P | ∃ h : P ∈ differentialOperators k S,
        ∀ r : S, ⟨P, h⟩ * mulOperator r - mulOperator (P r) ∈ I}
      mul_mem' := fun {P P'} ⟨h, hr⟩ ⟨h', hr'⟩ => ⟨mul_mem h h', fun r => by
        convert add_mem (I.smul_mem ⟨P, h⟩ (hr' r)) (hr (P' r)) using 1
        exact Subtype.ext (LinearMap.ext fun s => by simp)⟩
      add_mem' := fun {P P'} ⟨h, hr⟩ ⟨h', hr'⟩ => ⟨add_mem h h', fun r => by
        convert add_mem (hr r) (hr' r) using 1
        refine Subtype.ext (LinearMap.ext fun s => ?_)
        simp
        ring⟩
      algebraMap_mem' := fun a => ⟨algebraMap_mem _ a, fun r => by
        convert zero_mem I using 1
        exact Subtype.ext (LinearMap.ext fun s => by simp)⟩ }
  obtain ⟨_, h⟩ : P.1 ∈ L :=
    (adjoin_derivations_eq_of_smooth.symm.le.trans (Algebra.adjoin_le (by
      rintro _ (⟨a, rfl⟩ | ⟨δ, rfl⟩)
      · refine ⟨(mulOperator a).2, fun r => ?_⟩
        convert zero_mem I using 1
        exact Subtype.ext (LinearMap.ext fun s => by simp)
      · refine ⟨(relativeOperator k k S δ).2, fun r => ?_⟩
        convert I.smul_mem (mulOperator r) (hI δ) using 1
        refine Subtype.ext (LinearMap.ext fun s => ?_)
        change δ (r * s) - δ r * s = r * δ s
        rw [δ.leibniz, smul_eq_mul, smul_eq_mul, mul_comm s, add_sub_cancel_right])) :
      differentialOperators k S ≤ L) P.2
  convert h 1 using 1
  exact Subtype.ext (LinearMap.ext fun s => by simp [hP])

section Coordinate

variable {C : Type u} [CommRing C] [Algebra k C] [Algebra S C] [IsScalarTower k S C]
  (c : CoordinateSystem k C (Fin 1))

omit [CharZero k] in
/-- Derivations of the functions are multiples of the coordinate derivation. -/
theorem exists_mul_deriv [Algebra.FormallySmooth S C] (δ : Derivation k S S) :
    ∃ a : C, ∀ b : S, algebraMap S C (δ b) = a * c.deriv 0 (algebraMap S C b) := by
  obtain ⟨δ', hδ⟩ := exists_derivation_algebraMap (B := C) δ
  have h : δ' = δ' (c.coord 0) • c.deriv 0 := c.derivation_ext fun i => by
    rw [Subsingleton.elim i 0, Derivation.smul_apply, c.deriv_coord, if_pos rfl, smul_eq_mul,
      mul_one]
  exact ⟨δ' (c.coord 0), fun b => (hδ b).symm.trans (Derivation.congr_fun h _)⟩

variable [Algebra.Smooth k S] [Algebra.FormallyEtale S C]

/-- Operators that kill the constants are multiples of the coordinate derivation. -/
theorem exists_mul_derivOperator {P : differentialOperators k S} (hP : P.1 1 = 0) :
    ∃ Q : differentialOperators k C, extendOperator k S C P = Q * c.derivOperator 0 ∧
      ∀ b : S, ∃ R, extendOperator k S C R = Q * mulOperator (c.deriv 0 (algebraMap S C b)) := by
  let I : Submodule (differentialOperators k S) (differentialOperators k S) :=
    { carrier := {P | ∃ Q : differentialOperators k C,
        extendOperator k S C P = Q * c.derivOperator 0 ∧ ∀ b : S, ∃ R,
          extendOperator k S C R = Q * mulOperator (c.deriv 0 (algebraMap S C b))}
      zero_mem' := ⟨0, by rw [map_zero, zero_mul], fun b => ⟨0, by rw [map_zero, zero_mul]⟩⟩
      add_mem' := fun {P P'} ⟨Q, hQ, h⟩ ⟨Q', hQ', h'⟩ =>
        ⟨Q + Q', by rw [map_add, hQ, hQ', add_mul], fun b => by
          obtain ⟨R, hR⟩ := h b
          obtain ⟨R', hR'⟩ := h' b
          exact ⟨R + R', by rw [map_add, hR, hR', add_mul]⟩⟩
      smul_mem' := fun T {P} ⟨Q, hQ, h⟩ => ⟨extendOperator k S C T * Q, by
        rw [smul_eq_mul, map_mul, hQ, mul_assoc], fun b => by
          obtain ⟨R, hR⟩ := h b
          exact ⟨T * R, by rw [map_mul, hR, mul_assoc]⟩⟩ }
  refine mem_of_apply_one_eq_zero (I := I) (fun δ => ?_) hP
  obtain ⟨a, ha⟩ := exists_mul_deriv c δ
  exact ⟨mulOperator a, extendOperator_eq fun s => (ha s).symm, fun b =>
    ⟨mulOperator (δ b), extendOperator_eq fun s => by simp [ha, mul_assoc]⟩⟩

variable [IsDomain C]

omit [Algebra.Smooth k S] [Algebra.FormallyEtale S C] [Algebra S C] [IsScalarTower k S C] in
/-- Operators are determined by their products with the coordinate derivation. -/
theorem mul_derivOperator_injective :
    Function.Injective fun Q : differentialOperators k C => Q * c.derivOperator 0 := by
  refine fun P Q h => Subtype.ext ?_
  obtain ⟨p, hp⟩ := c.mem_differentialOperators_iff.1 P.2
  obtain ⟨q, hq⟩ := c.mem_differentialOperators_iff.1 Q.2
  have e : c.operator (p * MvPolynomial.X 0) = c.operator (q * MvPolynomial.X 0) := by
    rw [c.operator_mul_X, c.operator_mul_X, hp, hq]
    exact congrArg Subtype.val h
  rw [← hp, ← hq, mul_right_cancel₀ (MvPolynomial.X_ne_zero _) (c.operator_injective e)]

variable [FaithfulSMul S C]

include c in
/-- The operators that kill the constants are a projective module. -/
theorem projective_of_apply_one_eq_zero
    {N : Submodule (differentialOperators k S) (differentialOperators k S)}
    (hN : ∀ P, P ∈ N ↔ P.1 1 = 0) : Module.Projective (differentialOperators k S) N := by
  obtain ⟨m, a, δ, h⟩ := exists_derivation_frame (k := k) (R := S)
  choose Q hQ R hR using fun P : N => exists_mul_derivOperator c ((hN P.1).1 P.2)
  have hι : Function.Injective (extendOperator k S C) := fun P P' e =>
    Subtype.ext (LinearMap.ext fun s => FaithfulSMul.algebraMap_injective S C (by
      rw [← extendOperator_algebraMap, ← extendOperator_algebraMap, e]))
  let i : N →ₗ[differentialOperators k S] Fin m → differentialOperators k S :=
    { toFun := fun P j => R P (a j)
      map_add' := fun P P' => funext fun j => hι <| by
        have e : Q (P + P') = Q P + Q P' := mul_derivOperator_injective c <| by
          change _ * _ = (_ + _) * _
          rw [← hQ, add_mul, ← hQ, ← hQ, ← map_add]
          rfl
        change _ = extendOperator k S C (_ + _)
        rw [map_add, hR, hR, hR, e, add_mul]
      map_smul' := fun T P => funext fun j => hι <| by
        have e : Q ⟨T * P.1, N.smul_mem T P.2⟩ = extendOperator k S C T * Q P :=
          mul_derivOperator_injective c <| by
            change _ * _ = (_ * _) * _
            rw [← hQ, mul_assoc, ← hQ, ← map_mul]
        change extendOperator k S C (R ⟨T * P.1, N.smul_mem T P.2⟩ (a j)) =
          extendOperator k S C (T * _)
        rw [map_mul, hR, hR, e, mul_assoc] }
  let s : (Fin m → differentialOperators k S) →ₗ[differentialOperators k S] N :=
    Fintype.linearCombination _ fun j =>
      ⟨relativeOperator k k S (δ j), (hN _).2 (δ j).map_one_eq_zero⟩
  refine .of_split i s (LinearMap.ext fun P => Subtype.ext (Subtype.ext (LinearMap.ext fun b =>
    FaithfulSMul.algebraMap_injective S C ?_)))
  have e : (s (i P)).1.1 b = ∑ j, (R P (a j)).1 (δ j b) := by
    simp [s, i, Fintype.linearCombination_apply]
    rfl
  have hb : c.deriv 0 (algebraMap S C b) =
      ∑ j, c.deriv 0 (algebraMap S C (a j)) * algebraMap S C (δ j b) :=
    (derivation_eq_sum_frame h ((c.deriv 0).compAlgebraMap S) b).trans
      (Finset.sum_congr rfl fun j _ => (Algebra.smul_def _ _).trans (mul_comm _ _))
  calc algebraMap S C ((s (i P)).1.1 b)
      = ∑ j, (extendOperator k S C (R P (a j))).1 (algebraMap S C (δ j b)) := by
        rw [e, map_sum]
        exact Finset.sum_congr rfl fun j _ => (extendOperator_algebraMap _ _).symm
    _ = (Q P).1 (c.deriv 0 (algebraMap S C b)) := by
        rw [hb, map_sum]
        exact Finset.sum_congr rfl fun j _ => by rw [hR]; rfl
    _ = algebraMap S C (P.1.1 b) := by
        rw [← extendOperator_algebraMap, hQ]
        rfl

include c in
/-- The functions have projective dimension at most one if there is one coordinate generically. -/
theorem hasProjectiveDimensionLT_transferOperators : HasProjectiveDimensionLT
    (ModuleCat.of (differentialOperators k S) (transferOperators k k S)) 2 := by
  let g : ModuleCat.of (differentialOperators k S) (differentialOperators k S) ⟶
      ModuleCat.of (differentialOperators k S) (transferOperators k k S) :=
    ModuleCat.ofHom (LinearMap.toSpanSingleton _ _ (transferUnit k k S))
  have hg : Function.Surjective g.hom := exists_smul_transferUnit
  have hN (P) : P ∈ LinearMap.ker g.hom ↔ P.1 1 = 0 := by
    refine ⟨fun hP => ?_, fun hP => Subtype.ext (LinearMap.ext fun s => ?_)⟩
    · exact (congrArg P.1 (map_one (algebraMap k S))).symm.trans
        (LinearMap.congr_fun (congrArg Subtype.val hP) (1 : k))
    · exact (congrArg P.1 (Algebra.algebraMap_eq_smul_one s)).trans
        ((P.1.map_smul s 1).trans ((congrArg (s • ·) hP).trans (smul_zero s)))
  have := projective_of_apply_one_eq_zero c hN
  exact (LinearMap.shortExact_shortComplexKer hg).hasProjectiveDimensionLT_X₃ 1
    inferInstance inferInstance

end Coordinate

/-- **The functions on an affine curve** have projective dimension one over the operators. -/
theorem hasProjectiveDimensionLT_of_ringKrullDim_eq_one [IsDomain S] [Algebra.Smooth k S]
    (hS : ringKrullDim S = 1) : HasProjectiveDimensionLT
      (ModuleCat.of (differentialOperators k S) (transferOperators k k S)) 2 := by
  obtain ⟨f, hf, H⟩ := exists_coordinateSystem_away (k := k) (⊥ : Ideal S)
  have hle : Submonoid.powers f ≤ nonZeroDivisors S :=
    powers_le_nonZeroDivisors_of_noZeroDivisors hf
  have : IsDomain (Localization.Away f) := IsLocalization.isDomain_localization hle
  have : FaithfulSMul S (Localization.Away f) :=
    (faithfulSMul_iff_algebraMap_injective _ _).2 (IsLocalization.injective _ hle)
  have : Algebra.FiniteType k (Localization.Away f) :=
    (inferInstance : Algebra.FiniteType k S).trans inferInstance
  have : Algebra.FormallyEtale S (Localization.Away f) := .of_isLocalization (Submonoid.powers f)
  obtain ⟨r, ⟨c⟩⟩ := H (Localization.Away f)
  obtain rfl : r = 1 := by
    have h := c.ringKrullDim_eq
    rw [LanglandsTheory.ringKrullDim_away (k := k) S hf, hS] at h
    exact_mod_cast h.symm
  exact hasProjectiveDimensionLT_transferOperators c

end SatakeTheory.MainEquivalence

end
