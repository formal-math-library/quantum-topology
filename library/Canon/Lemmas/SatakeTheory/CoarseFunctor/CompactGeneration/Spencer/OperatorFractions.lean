import Canon.Lemmas.Algebra.Homology.TwoSidedFractions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Spencer.OperatorExtension

/-!
# Differential operators of a localisation as fractions

The differential operators of a localisation of a smooth algebra at a function are fractions of
operators with powers of the function as denominators, on both sides.  The inverse image of a module
is its module of fractions.

## Main results

* `DerivedGeometry.commutator_induction`: induction on commutators with a function.
* `DerivedGeometry.isFractionsAt_extendOperator`: operators are fractions.
* `DerivedGeometry.exists_isFractionsAt`: inverse images are modules of fractions.
-/

noncomputable section

open DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor.Spencer

universe u

namespace DerivedGeometry

/-- **Induction on commutators**: a property of differential operators that passes from the
commutator with a function to the operator holds for all of them. -/
theorem commutator_induction {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    {p : differentialOperators k A → Prop} (a : A) (h₀ : p 0)
    (h : ∀ P, p (P * mulOperator a - mulOperator a * P) → p P) (P : differentialOperators k A) :
    p P := by
  obtain ⟨P, n, hP⟩ := P
  induction n generalizing P with
  | zero =>
    refine h _ ?_
    convert h₀
    exact Subtype.ext (LinearMap.ext fun x => sub_eq_zero.2 (hP a x))
  | succ n ih => exact h _ (ih _ (hP a))

variable {k C B : Type u} [CommRing k] [CommRing C] [Algebra k C]
  [∀ n, Module.Finite C (PrincipalParts k C n)] [∀ n, Module.Projective C (PrincipalParts k C n)]
  [CommRing B] [Algebra k B] [Algebra C B] [IsScalarTower k C B] (g : C) [IsLocalization.Away g B]
  [Algebra.FormallyEtale C B]

omit [∀ n, Module.Finite C (PrincipalParts k C n)]
  [∀ n, Module.Projective C (PrincipalParts k C n)] [IsLocalization.Away g B] in
/-- The extension of a multiplication. -/
theorem extendOperator_mulOperator_pow (n : ℕ) :
    extendOperator k C B (mulOperator g ^ n) = mulOperator (algebraMap C B (g ^ n)) := by
  rw [← map_pow]
  exact extendOperator_eq fun r => (map_mul (algebraMap C B) (g ^ n) r).symm

/-- **The operators of a localisation are fractions of operators**, on both sides. -/
theorem isFractionsAt_extendOperator :
    RingHom.IsFractionsAt (D := differentialOperators k C) (E := differentialOperators k B)
      (extendOperator k C B) (mulOperator g) := by
  have hloc : IsLocalizedModule (Submonoid.powers g) (TensorProduct.mk C B (operators k C C) 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) B _).2
      (TensorProduct.isBaseChange C (operators k C C) B)
  have he : extendOperator k C B (mulOperator g) = mulOperator (algebraMap C B g) := by
    simpa using extendOperator_mulOperator_pow (k := k) (B := B) g 1
  refine .of_left (D := differentialOperators k C) (E := differentialOperators k B) ?_
    (fun Q => ?_) (fun P hP => ?_) (fun p => commutator_induction g) fun p h₀ h =>
      commutator_induction (algebraMap C B g) h₀ fun Q hQ => h Q (by rwa [he])
  · rw [he]
    exact (IsLocalization.Away.algebraMap_isUnit g).map (mulOperator (k := k) (A := B))
  · obtain ⟨t, ht⟩ := (contract_bijective k C B).2.ge
      (comp_algebraMap_mem_operators ((mem_operators k B B).2 Q.2))
    obtain ⟨⟨P, ⟨_, n, rfl⟩⟩, hP⟩ := hloc.surj t
    refine ⟨n, toDifferentialOperator k C P, (extendOperator_eq fun r => ?_).symm⟩
    have h1 := LinearMap.congr_fun (congrArg (contract k C B) hP) r
    rw [Submonoid.smul_def, map_smul, ht] at h1
    refine Eq.trans ?_ (h1.trans (Algebra.algebraMap_eq_smul_one _).symm)
    rw [extendOperator_mulOperator_pow]
    exact (Algebra.smul_def (g ^ n) (Q.1 (algebraMap C B r))).symm
  · have h1 : TensorProduct.mk C B (operators k C C) 1 ⟨P.1, (mem_operators k C C).2 P.2⟩ = 0 := by
      refine (contract_bijective k C B).1 (LinearMap.ext fun r => ?_)
      rw [map_zero]
      refine (Algebra.algebraMap_eq_smul_one _).symm.trans
        ((extendOperator_algebraMap P r).symm.trans ?_)
      rw [hP]
      rfl
    obtain ⟨⟨_, n, rfl⟩, hn⟩ := hloc.exists_of_eq (h1.trans (map_zero _).symm)
    refine ⟨n, Subtype.ext (LinearMap.ext fun r => ?_)⟩
    have h2 := LinearMap.congr_fun (congrArg Subtype.val (hn.trans (smul_zero _))) r
    rw [← map_pow]
    exact h2

attribute [local instance] functionsModule

/-- **Inverse images are modules of fractions.** -/
theorem exists_isFractionsAt (M : ModuleCat.{u} (differentialOperators k C)) :
    ∃ v : M →ₛₗ[extendOperator k C B] (inverseImage k C B).obj M,
      LinearMap.IsFractionsAt (D := differentialOperators k C) (E := differentialOperators k B) v
        (mulOperator g) := by
  have hloc : IsLocalizedModule (Submonoid.powers g) (TensorProduct.mk C B M 1) :=
    (isLocalizedModule_iff_isBaseChange (Submonoid.powers g) B _).2
      (TensorProduct.isBaseChange C M B)
  refine ⟨{ toInverseImage B M with map_smul' := toInverseImage_smul M }, fun m hm => ?_,
    fun y => ?_⟩
  · obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
      hloc.exists_of_eq (hm.trans (map_zero (TensorProduct.mk C B M 1)).symm)
    refine ⟨n, ?_⟩
    rw [← map_pow]
    exact hn.trans (smul_zero _)
  · obtain ⟨⟨m, ⟨_, n, rfl⟩⟩, hm⟩ := hloc.surj (toTensor M y)
    refine ⟨n, m, ?_⟩
    rw [extendOperator_mulOperator_pow]
    refine (inducedAction_mulOperator M (mulOperator_smul M) _ (toTensor M y)).trans ?_
    exact (algebraMap_smul B (g ^ n) (toTensor M y)).trans hm

end DerivedGeometry

end
