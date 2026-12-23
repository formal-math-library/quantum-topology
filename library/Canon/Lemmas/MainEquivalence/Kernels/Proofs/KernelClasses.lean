import Canon.Lemmas.ClassicalLanglands.KFlatFamily.OpenImmersion
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.ActionKernels

/-!
# Classes of kernels of colours of sheaves

A map from the family of representations to that of half-twisted crystals takes sheaves on the
spread classifying stack to Hecke colours, which act by their kernels.  The class of the kernel
depends on the class of the sheaf alone.

## Main definitions

* `MainEquivalence.IsActionKernelClass`: the class of the kernel.

## Main results

* `MainEquivalence.exists_isActionKernelClass`, `MainEquivalence.IsActionKernelClass.unique`: it
  exists and is unique.
* `MainEquivalence.IsActionKernel.isActionKernelClass`: it is the class of the values of the functor from
  sheaves to kernels.
-/

universe u

open CategoryTheory Simplicial SSet DerivedGeometry InfinityCat ClassicalLanglands
  LanglandsStatement LanglandsSpectral LanglandsTheory LanglandsStatement.HeckeActionOperad
  SatakeTheory SatakeTheory.MainEquivalence AlgebraicGeometry
open AlgebraicGeometry.Scheme (nonempty_hoObj_iso_map)
open DerivedGeometry.Prestack (isStableCategory_qcoh SheafClasses sheafClass)
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace MainEquivalence

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

section Sections

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

include hL

/-- Half-twisted crystals over a tuple are given by sections. -/
theorem isEquivalence_halfTwistedSections (Y : FactorisationOperad.{u + 1}) :
    IsEquivalence (toFullFibre (LocalHecke.halfTwistedObjects k H X) (ComposableArrows.mk₀ Y)) := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_moduleBase k
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have : InnerFibration (correspondenceFamily.proj (LanglandsTheory.Hecke.localOperations k H X)
      (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) :=
    innerFibration_proj_of_leftFibration _ _ (leftFibrations_localOperations hL) hp
      (hasPartitionExtensions_moduleFamilyProj k)
  exact isEquivalence_toFullFibre isClosedUnderEquivalences_isHalfTwisted _ hp

/-- Isomorphic half-twisted crystals are given by isomorphic sections. -/
theorem nonempty_section_iso {Y : FactorisationOperad.{u + 1}}
    {c c' : (sectionsInto (LocalHecke.halfTwistedObjects k H X) (ComposableArrows.mk₀ Y) :
      SSet.{u + 1}) _⦋0⦌}
    {x x' : (fibre (automorphicFamily.proj k H X) (ComposableArrows.mk₀ Y) : SSet.{u + 1}) _⦋0⦌}
    (hx : (toFullFibre _ _).app _ c = x) (hx' : (toFullFibre _ _).app _ c' = x')
    (i : hoObj x ≅ hoObj x') : Nonempty (hoObj c ≅ hoObj c') := by
  subst hx hx'
  let F := (hoFunctor.map (toFullFibre (LocalHecke.halfTwistedObjects k H X)
    (ComposableArrows.mk₀ Y))).toFunctor
  have : F.IsEquivalence := isEquivalence_hoFunctor_map (isEquivalence_halfTwistedSections hL Y)
  exact ⟨F.preimageIso i⟩

end Sections

variable {BG : Prestack k} {L : StackLine (bunStack X (hopfGroup k H))}
  {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  (S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1}))
  (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))) {n s : ℕ} (e : Fin (n + 1) → Fin s)

/-- **The class of the kernel** by which the colours of the sheaves of a class act. -/
def IsActionKernelClass (a : SheafClasses (spreadPrestack X BG (Labels.{u} n)))
    (f : SheafClasses (labelsActionFibre L e).deRham) : Prop :=
  ∃ (A : (Prestack.QCoh (spreadPrestack X BG (Labels.{u} n)) : SSet.{u + 1}) _⦋0⦌)
    (c : (sectionsInto (LocalHecke.halfTwistedObjects k H X)
      (ComposableArrows.mk₀ (heckeObject n).points) : SSet.{u + 1}) _⦋0⦌),
    sheafClass A = a ∧
    ((toFullFibre _ _).app _ c).1 = S.app _ ((fromSpreadSheaves X BG n).app _ A).1 ∧
    sheafClass ((chainSheaves hG e).app _ c) = f

variable {S} (hS : S ≫ automorphicFamily.proj k H X = representationFamily.proj X BG)
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

include hS in
/-- Every class has a class of kernels. -/
theorem exists_isActionKernelClass (a : SheafClasses (spreadPrestack X BG (Labels.{u} n))) :
    ∃ f, IsActionKernelClass S hG e a f := by
  obtain ⟨A, rfl⟩ := Prestack.exists_sheafClass_eq a
  obtain ⟨c, hc⟩ := SatakeTheory.Tori.exists_toFullFibre_eq
    ((fibreMap S hS _).app _ ((fromSpreadSheaves X BG n).app _ A))
  exact ⟨_, A, c, rfl, congrArg Subtype.val hc, rfl⟩

variable {hG e}

include hS hL in
/-- **The class of the kernel is unique.** -/
theorem IsActionKernelClass.unique {a : SheafClasses (spreadPrestack X BG (Labels.{u} n))}
    {f f' : SheafClasses (labelsActionFibre L e).deRham}
    (h : IsActionKernelClass S hG e a f) (h' : IsActionKernelClass S hG e a f') : f = f' := by
  obtain ⟨A, c, hA, hc, rfl⟩ := h
  obtain ⟨A', c', hA', hc', rfl⟩ := h'
  obtain ⟨i⟩ := Prestack.sheafClass_eq_iff.1 (hA.trans hA'.symm)
  obtain ⟨i⟩ := nonempty_hoObj_iso_map (fromSpreadSheaves X BG n) i
  obtain ⟨i⟩ := nonempty_hoObj_iso_map (fibreMap S hS _) i
  obtain ⟨i⟩ := nonempty_section_iso hL (c := c) (c' := c') (Subtype.ext hc) (Subtype.ext hc') i
  exact Prestack.sheafClass_eq_iff.2 (nonempty_hoObj_iso_map (chainSheaves hG e) i)

variable {hS}

include hL in
/-- **The functor from sheaves to kernels** takes a class to that of the kernel. -/
theorem IsActionKernel.isActionKernelClass {𝒦 : sheafColours (spreadPrestack X BG (Labels.{u} n)) ⥤
      StableHomotopy (isStableCategory_qcoh (labelsActionFibre L e).deRham)}
    (h : IsActionKernel hS hG e 𝒦) (M : sheafColours (spreadPrestack X BG (Labels.{u} n))) :
    IsActionKernelClass S hG e (toSkeleton M) (toSkeleton ((toSheafColours _).obj (𝒦.obj M))) := by
  have := quasicategory_dgAlgebra k
  have := Prestack.quasicategory_qcoh (spreadPrestack X BG (Labels.{u} n))
  have := (isEquivalence_halfTwistedSections hL (heckeObject n).points).2.1
  obtain ⟨C, hC, ⟨i⟩⟩ := h
  obtain ⟨A, hA⟩ := Prestack.exists_sheafClass_eq (toSkeleton M)
  obtain ⟨j⟩ := Prestack.toSkeleton_eq_toSkeleton_iff.1 hA
  obtain ⟨c, hc⟩ := SatakeTheory.Tori.exists_toFullFibre_eq
    ((fibreMap S hS _).app _ ((fromSpreadSheaves X BG n).app _ A))
  obtain ⟨t⟩ := hC.nonempty_iso_hoFunctor
  obtain ⟨l⟩ := nonempty_section_iso hL rfl hc (t.app (hoObj A))
  obtain ⟨l⟩ := nonempty_hoObj_iso_map (chainSheaves hG e) l
  exact ⟨A, c, hA, congrArg Subtype.val hc, Prestack.toSkeleton_eq_toSkeleton_iff.2
    ⟨(toSheafColours _).mapIso (l.symm ≪≫ (i.app (hoObj A)).symm ≪≫ 𝒦.mapIso j)⟩⟩

end MainEquivalence

end
