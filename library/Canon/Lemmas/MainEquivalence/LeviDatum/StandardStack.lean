import Canon.Lemmas.InfinityCat.LeftFibrationLocality
import Canon.Lemmas.LanglandsStatement.LocalSystems.NilpTorusSupport
import Canon.Lemmas.MainEquivalence.LeviDatum.StandardForm
import Canon.MainEquivalence.ParabolicComodules
import Canon.MainEquivalence.ParabolicStack

/-!
# Classifying stacks of parabolic subgroups in standard form

A parabolic subgroup given by a Levi datum is isomorphic to an attractor. So its classifying stack
is one of the attractor, with the same maps to the classifying stacks of the group and of the Levi
subgroup.

## Main results

* `MainEquivalence.IsLeviDatum.exists_standard`
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack SSet
open PositiveGradedBialgebra SatakeTheory.Parabolic

noncomputable section

namespace MainEquivalence

variable {k H A B Λ : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup Λ]
  [CommRing A] [HopfAlgebra k A] [CommRing B] [HopfAlgebra k B] {BG BM : Prestack k}
  {η : classifyingPoints k H ⟶ BG.obj} {ηM : classifyingPoints k B ⟶ BM.obj}

/-- **Every parabolic subgroup may be taken to be the attractor** of its one-parameter group. -/
theorem IsLeviDatum.exists_standard {φ : H →ₐc[k] AddMonoidAlgebra k Λ} {l : Λ →+ ℤ}
    {π : H →ₐc[k] A} {ι : A →ₐc[k] B} {ρ : B →ₐc[k] A} {ζ : B →ₐc[k] AddMonoidAlgebra k ℤ}
    (hD : IsLeviDatum φ l π ι ρ ζ) (D : ParabolicStack π ι ρ η ηM) :
    ∃ (ι' : ParabolicFunctions φ l →ₐc[k] B) (ρ' : B →ₐc[k] ParabolicFunctions φ l)
      (η' : classifyingPoints k (ParabolicFunctions φ l) ⟶ D.stack.obj),
      IsLeviDatum φ l (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l))
        ι' ρ' ζ ∧ IsClassifyingStack k _ η' ∧ IsInducedClassifyingMap
          (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)) η' η
            D.toWhole ∧ IsInducedClassifyingMap ι' ηM η' D.ofLevi ∧
              IsInducedClassifyingMap ρ' η' ηM D.toLevi := by
  obtain ⟨e, -, he, -, -⟩ := hD.exists_bialgEquiv
  let p := Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)
  let f : ParabolicFunctions φ l →ₐc[k] A := e
  let g : A →ₐc[k] ParabolicFunctions φ l := e.symm
  have hf : f.comp p = π := BialgHom.ext he
  have hfg : f.comp g = .id k A := BialgHom.ext e.apply_symm_apply
  have hgf : g.comp f = .id k _ := BialgHom.ext e.symm_apply_apply
  have hg : g.comp π = p := by rw [← hf, ← BialgHom.comp_assoc, hgf, BialgHom.id_comp]
  refine ⟨ι.comp f, g.comp ρ, classifyingPointsMap g ≫ D.toStack, ?_, ?_, ?_, ?_, ?_⟩
  · have h : (ι.comp f).comp p = ι.comp π := by rw [BialgHom.comp_assoc, hf]
    refine ⟨Ideal.Quotient.mk_surjective, Ideal.mk_ker, ?_, ?_, ?_⟩
    · exact h ▸ hD.ker_comp_eq
    · rw [BialgHom.comp_assoc, ← f.comp_assoc, hfg, BialgHom.id_comp, hD.comp_eq]
    · exact h ▸ hD.comp_comp_eq
  · have : IsIso (classifyingPointsMap g) :=
      ⟨classifyingPointsMap f, by rw [← classifyingPointsMap_comp, hgf, classifyingPointsMap_id],
        by rw [← classifyingPointsMap_comp, hfg, classifyingPointsMap_id]⟩
    exact ⟨D.isClassifyingStack.1, D.isClassifyingStack.2.1, fun W hW hP =>
      (isLocalAlong_of_isIso hW _).comp (D.isClassifyingStack.2.2 W hW hP)⟩
  · have h := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left
      (classifyingPointsMap g).left D.isInduced_toWhole
    show IsInducedClassifyingMap p _ _ _
    rw [← hg, IsInducedClassifyingMap, classifyingPointsMap_comp]
    simpa using h
  · have h : classifyingPointsMap (ι.comp f) ≫ classifyingPointsMap g ≫ D.toStack =
        classifyingPointsMap ι ≫ D.toStack := by
      rw [← Category.assoc, ← classifyingPointsMap_comp, BialgHom.comp_assoc, hfg,
        BialgHom.comp_id]
    rw [IsInducedClassifyingMap, ← Over.comp_left _ _ _ (classifyingPointsMap _), h]
    exact D.isInduced_ofLevi
  · have h := InfinityCat.CatTransfer.areNaturallyEquivalentOver_comp_left
      (classifyingPointsMap g).left D.isInduced_toLevi
    rw [IsInducedClassifyingMap, classifyingPointsMap_comp]
    simpa using h

end MainEquivalence

end
