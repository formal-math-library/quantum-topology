import Canon.Lemmas.MainEquivalence.ProjectiveLine.ExtendedOperators
import Canon.Lemmas.MainEquivalence.ProjectiveLine.HorizontalGenerator
import Canon.Lemmas.MainEquivalence.ProjectiveLine.InverseImageSections

/-!
# Pullbacks of sections

Let a functor between two categories with functors to modules over differential operators act on
their values by inverse images along a homomorphism, as pullback of crystals does. Along a
localisation it localises sections. Along a projection it sends a free generator to a horizontal
generator.

## Main definitions

* `DerivedGeometry.pullbackSection`: the pullback of sections.
* `DerivedGeometry.localizedSections`: localisations.

## Main results

* `DerivedGeometry.isHorizontal_pullbackSection`: projections.
* `DerivedGeometry.exists_extendAlong_eq`: the operators of a localisation.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry.SmoothCrystals SatakeTheory.CoarseFunctor.Spencer

namespace DerivedGeometry

variable {k A B : Type u} [Field k] [CommRing A] [Algebra k A] [CommRing B] [Algebra k B]
  [Algebra A B] [IsScalarTower k A B] [∀ n, Module.Finite A (PrincipalParts k A n)]
  [∀ n, Module.Projective A (PrincipalParts k A n)]

/-- **Operators of a localisation** come from the algebra after multiplication with powers. -/
theorem exists_extendAlong_eq (hf : (IsScalarTower.toAlgHom k A B).toRingHom.FormallyEtale) (s : A)
    [IsLocalization.Away s B] (Q : differentialOperators k B) :
    ∃ (N : ℕ) (P : differentialOperators k A), extendAlong (IsScalarTower.toAlgHom k A B) hf P =
      extendAlong (IsScalarTower.toAlgHom k A B) hf (mulOperator s) ^ N * Q := by
  let M := ModuleCat.of (differentialOperators k A) (differentialOperators k A)
  let ψ := extendAlong (IsScalarTower.toAlgHom k A B) hf
  have hM : Function.Bijective fun P : differentialOperators k A => P • (1 : M) := by
    convert Function.bijective_id (α := differentialOperators k A) using 1
    exact funext fun P => mul_one P
  obtain ⟨N, P, hP⟩ := exists_toInverseImage (M := M) s (Q • toInverseImage B M 1)
  have h1 : ψ P • toInverseImage B M 1 = toInverseImage B M P :=
    (smul_toInverseImage M (extendAlong_apply _ hf P) 1).trans (congrArg _ (mul_one P))
  refine ⟨N, P, extendAlong_eq hf fun a => ?_⟩
  have h2 : ψ P • toInverseImage B M 1 =
      (ψ (mulOperator s) ^ N * Q) • toInverseImage B M 1 := by
    rw [h1, hP, mul_smul, extendAlong_mulOperator]
    rfl
  rw [← sub_eq_zero, ← sub_smul, smul_toInverseImage_eq_zero_iff hM] at h2
  exact (sub_eq_zero.1 (h2 a)).symm.trans (extendAlong_apply _ hf P a)

variable {C C' : Type*} [Category* C] [Category* C'] {S : C ⥤ C'}
  {H : C ⥤ ModuleCat.{u} (differentialOperators k A)}
  {H' : C' ⥤ ModuleCat.{u} (differentialOperators k B)} (ε : H ⋙ inverseImage k A B ≅ S ⋙ H')

/-- **The pullback of sections.** -/
def pullbackSection (Y : C) : H.obj Y →+ H'.obj (S.obj Y) :=
  (ε.hom.app Y).hom.toAddMonoidHom.comp (toInverseImage B (H.obj Y))

theorem map_pullbackSection {Y Z : C} (f : Y ⟶ Z) (y : H.obj Y) :
    (H'.map (S.map f)).hom (pullbackSection ε Y y) = pullbackSection ε Z ((H.map f).hom y) :=
  (DFunLike.congr_fun (congrArg ModuleCat.Hom.hom (ε.hom.naturality f))
    (toInverseImage B (H.obj Y) y)).symm

theorem smul_pullbackSection {P : differentialOperators k A} {Q : differentialOperators k B}
    (h : ∀ a, Q.1 (algebraMap A B a) = algebraMap A B (P.1 a)) {Y : C} (y : H.obj Y) :
    Q • pullbackSection ε Y y = pullbackSection ε Y (P • y) :=
  ((ε.hom.app Y).hom.map_smul _ _).symm.trans (congrArg _ (smul_toInverseImage _ h y))

theorem bijective_hom_app (Y : C) : Function.Bijective (ε.hom.app Y).hom :=
  (ConcreteCategory.isIso_iff_bijective (ε.hom.app Y)).1 inferInstance

/-- **Pullback to a basic open** localises sections. -/
def localizedSections (hf : (IsScalarTower.toAlgHom k A B).toRingHom.FormallyEtale) (s : A)
    [IsLocalization.Away s B] : LocalizedSections S H H'
      (extendAlong (IsScalarTower.toAlgHom k A B) hf) (mulOperator s) where
  res := pullbackSection ε
  map_res := map_pullbackSection ε
  res_smul Q y := (smul_pullbackSection ε (extendAlong_apply _ hf Q) y).symm
  exists_res {Y} y := by
    obtain ⟨x, rfl⟩ := (bijective_hom_app ε Y).2 y
    obtain ⟨N, z, hz⟩ := exists_toInverseImage s x
    refine ⟨N, z, ?_⟩
    rw [extendAlong_mulOperator]
    exact (congrArg (ε.hom.app Y).hom hz).trans ((ε.hom.app Y).hom.map_smul _ _)
  exists_pow_smul {Y} y hy := exists_pow_smul_eq_zero (S := B) s
    ((bijective_hom_app ε Y).1 (hy.trans (map_zero _).symm))

variable [HasShift C ℤ] [HasShift C' ℤ] [Preadditive C] [Linear k C] [Preadditive C'] [Linear k C']
  [S.Additive] [S.Linear k] [S.CommShift ℤ] [H.Additive] [H.Linear k] {V : C} {e : H.obj V}
  (h : IsFreeGenerator H e)

/-- **Pullback along a projection** sends a free generator to a horizontal one. -/
theorem isHorizontal_pullbackSection
    {φ : differentialOperators k A →ₐ[k] differentialOperators k B}
    (hφ : ∀ P a, (φ P).1 (algebraMap A B a) = algebraMap A B (P.1 a))
    {d : differentialOperators k B}
    (hd : ∀ P : differentialOperators k B, (∀ a, P.1 (algebraMap A B a) = 0) ↔ ∃ Q, P = Q * d) :
    IsFreeGenerator.IsHorizontal (H := H') φ
      (S.mapRight (D := differentialOperators k A) (h.action (k := k))) d
      (pullbackSection ε V e) where
  exists_smul y := by
    obtain ⟨x, rfl⟩ := (bijective_hom_app ε V).2 y
    obtain ⟨Q, hQ⟩ := exists_smul_toInverseImage h.bijective.2 (fun P => ⟨φ P, hφ P⟩) x
    exact ⟨Q, ((ε.hom.app V).hom.map_smul _ _).symm.trans (congrArg _ hQ)⟩
  smul_eq_zero_iff P := by
    rw [← hd, ← smul_toInverseImage_eq_zero_iff h.bijective]
    refine ⟨fun h => (bijective_hom_app ε V).1 ?_, fun h => ?_⟩
    · exact ((ε.hom.app V).hom.map_smul _ _).trans (h.trans (map_zero _).symm)
    · exact ((ε.hom.app V).hom.map_smul _ _).symm.trans ((congrArg _ h).trans (map_zero _))
  map_smul Q := (map_pullbackSection ε _ _).trans
    ((congrArg _ (h.map_action (k := k) Q)).trans (smul_pullbackSection ε (hφ Q) e).symm)
  subsingleton n hn := by
    have h1 : Subsingleton ((H ⋙ inverseImage k A B).obj (V⟦n⟧)) :=
      ModuleCat.isZero_iff_subsingleton.1 ((inverseImage k A B).map_isZero
        (ModuleCat.isZero_iff_subsingleton.2 (h.subsingleton n hn)))
    have h2 : Subsingleton (H'.obj ((shiftFunctor C n ⋙ S).obj V)) :=
      (ε.app (V⟦n⟧)).toLinearEquiv.symm.toEquiv.subsingleton
    exact (H'.mapIso ((S.commShiftIso n).app V)).toLinearEquiv.symm.toEquiv.subsingleton

end DerivedGeometry

end
