/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.DerivedGeometry.PrestackProduct
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.DerivedGeometry.MappingPrestack.MappingStackOfEquivalence
import Canon.Lemmas.InfinityCat.LocalAlongInjective
import Canon.Lemmas.LanglandsSpectral.TORI.EquivalentOverCalculus
import Canon.Lemmas.LanglandsSpectral.TORI.PairsOfPoints
import Canon.Lemmas.LanglandsStatement.CentralActionHomotopy
import Canon.Lemmas.SatakeTheory.AnimatedEquivalence.Equivalence
import Canon.Lemmas.SatakeTheory.Centre.Ideal

/-!
# The centre acts on the classifying stack

The centre of an affine group scheme over a field exists, so does its classifying stack, and
stackification commutes with products, so multiplication by the centre extends from trivial
torsors to an action `pt/G × pt/Z ⟶ pt/G`, in one way up to equivalence.

See more: Gaitsgory and Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.3.

## Main results

* `SatakeTheory.exists_isCentreInclusion`: the centre.
* `SatakeTheory.exists_isCentralAction`: its action on the classifying stack.
* `SatakeTheory.areNaturallyEquivalentOver_of_isCentralAction`: two such actions are equivalent.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet
  InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsStatement

namespace SatakeTheory

variable (k H : Type u) [Field k] [CommRing H] [HopfAlgebra k H]

/-- **The centre exists**: a surjection of Hopf algebras that is the inclusion of the centre. -/
theorem exists_isCentreInclusion :
    ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : H →ₐc[k] Hz),
      IsCentreInclusion i := by
  obtain ⟨I, hI, hc⟩ := exists_isCenterPair_center k H
  have := hI
  refine ⟨H ⧸ I, inferInstance, inferInstance, Bialgebra.Quotient.mkBialgHom I,
    Ideal.Quotient.mk_surjective, ?_⟩
  have e : RingHom.ker ((Bialgebra.Quotient.mkBialgHom I : H →ₐc[k] H ⧸ I) : H →ₐ[k] H ⧸ I) = I :=
    Ideal.mk_ker
  rw [e]
  exact ⟨hI, hc⟩

variable {k H} [CharZero k] {Hz : Type u} [CommRing Hz] [HopfAlgebra k Hz] {i : H →ₐc[k] Hz}
  {BG BZ : Prestack k} {η : classifyingPoints k H ⟶ BG.obj}
  {ηZ : classifyingPoints k Hz ⟶ BZ.obj}

/-- Maps to `pt/G` out of `pt/G × pt/Z` are determined by their values on pairs of trivial
torsors. -/
theorem exists_isLocalAlong_classifyingPair (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ) :
    ∃ κ : (classifying (groupProd (affineGroupFunctor k H)
        (affineGroupFunctor k Hz))).animatedPoints ⟶ (Prestack.prod BG BZ).obj,
      κ.left = classifyingPair η ηZ ∧ IsLocalAlong κ BG.obj := by
  let G := affineGroupFunctor k H
  let Z := affineGroupFunctor k Hz
  let κ : (classifying (LanglandsSpectral.groupProd G Z)).animatedPoints ⟶
      (Prestack.prod BG BZ).obj := baseProd.lift
    (animatedPointsMap (classifyingHom (LanglandsSpectral.groupProdFst G Z)) ≫ η)
    (animatedPointsMap (classifyingHom (LanglandsSpectral.groupProdSnd G Z)) ≫ ηZ)
  refine ⟨κ, pullback.hom_ext ?_ ?_, (classifying G).isLocalAlong_pairs_of_isUniversalMapTo
    (AnimatedEquivalence.isEquivalence_toAnimated k) (fun _ => inferInstance)
    (LanglandsSpectral.isPullback_classifyingProd G Z) hη hηZ hη.1
    (fun Y hY => isDerivedStack_mappingFibration_of_isEquivalence
      (AnimatedEquivalence.isEquivalence_toAnimated k) hY hη.2.1) κ (pullback.lift_fst _ _ _)
    (pullback.lift_snd _ _ _)⟩
  · exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
  · exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm

/-- **Multiplication by the centre is an action on the classifying stack.** -/
theorem exists_isCentralAction (hi : IsCentreInclusion i) (hη : IsClassifyingStack k H η)
    (hηZ : IsClassifyingStack k Hz ηZ) :
    ∃ m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj,
      IsCentralAction η ηZ hi m := by
  have := animatedAlgebras.quasicategory k
  obtain ⟨κ, e, hκ⟩ := exists_isLocalAlong_classifyingPair hη hηZ
  obtain ⟨z, -, h, h₀, h₁, hh, -⟩ := hκ.exists_comp_areNaturallyEquivalentOver hη.1
    (animatedPointsMap (classifyingMap (centreMultiplication hi)) ≫ η)
  exact ⟨Over.homMk z.left ((Over.w z).trans pullback.condition.symm),
    isCentralAction_of_homotopy hη hηZ h (hh.trans (congrArg (fst _ _ ≫ ·) (Over.w (κ ≫ z))))
      (h₀.trans (congrArg (· ≫ z.left) e)) h₁⟩

/-- **Two actions of the centre on the classifying stack are equivalent.** -/
theorem areNaturallyEquivalentOver_of_isCentralAction {hi : IsCentreInclusion i}
    {m m' : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj}
    (hm : IsCentralAction η ηZ hi m) (hm' : IsCentralAction η ηZ hi m') :
    AreNaturallyEquivalentOver BG.proj m.left m'.left := by
  have := animatedAlgebras.quasicategory k
  have hBG : leftFibrations BG.proj := BG.property
  have := hBG.innerFibration
  have : Quasicategory BG.points := quasicategory_of_innerFibration BG.proj
  obtain ⟨κ, e, hκ⟩ := exists_isLocalAlong_classifyingPair hm.1 hm.2.1
  let z (m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj) :
      (Prestack.prod BG BZ).obj ⟶ BG.obj :=
    Over.homMk m.left ((Over.w m).trans pullback.condition)
  refine hκ.areNaturallyEquivalentOver (f := z m) (f' := z m') hm.1.1 ?_
  change AreNaturallyEquivalentOver BG.proj (κ.left ≫ m.left) (κ.left ≫ m'.left)
  rw [e]
  exact LanglandsSpectral.areNaturallyEquivalentOver_trans hm.2.2
    (LanglandsSpectral.areNaturallyEquivalentOver_symm hm'.2.2)

/-- **The centre, its classifying stack and its action exist.** -/
theorem exists_centre_classifyingStack_action (hη : IsClassifyingStack k H η) :
    ∃ (Hz : Type u) (_ : CommRing Hz) (_ : HopfAlgebra k Hz) (i : H →ₐc[k] Hz)
      (hi : IsCentreInclusion i) (BZ : Prestack k) (ηZ : classifyingPoints k Hz ⟶ BZ.obj)
      (_ : IsClassifyingStack k Hz ηZ)
      (m : Over.mk (pullback.fst BG.proj BZ.proj ≫ BG.proj) ⟶ BG.obj),
      IsCentralAction η ηZ hi m := by
  obtain ⟨Hz, _, _, i, hi⟩ := exists_isCentreInclusion k H
  obtain ⟨BZ, ηZ, -, hηZ, -⟩ :=
    exists_classifyingStack_point k Hz (AnimatedEquivalence.isEquivalence_toAnimated k)
  obtain ⟨m, hm⟩ := exists_isCentralAction hi hη hηZ
  exact ⟨Hz, _, _, i, hi, BZ, ηZ, hηZ, m, hm⟩

end SatakeTheory

end
