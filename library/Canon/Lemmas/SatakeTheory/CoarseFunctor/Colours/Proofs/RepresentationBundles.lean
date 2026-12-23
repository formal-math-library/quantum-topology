import Canon.Lemmas.LanglandsTheory.RepresentationObject.EquivalentValues
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.BundleClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DualRepresentations
import Canon.Lemmas.SatakeTheory.Existence.Representations.FreeValues

/-!
# Representations are vector bundles on the classifying stack

The module of a representation at the trivial torsor has homology in degree zero only.  So the sheaf
of the representation on the classifying stack is connective, and so is its dual, the sheaf of the
dual representation.

## Main results

* `SatakeTheory.CoarseFunctor.mem_connectiveClasses_of_isRepresentationClass`
* `SatakeTheory.CoarseFunctor.mem_bundleClasses_of_isRepresentationClass`
-/

universe u

open CategoryTheory Simplicial CartesianMonoidalCategory Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors DerivedGeometry.ComoduleTuple
  LanglandsSpectral SatakeTheory.Tori
open SSet.Truncated.HomotopyCategory (homMk)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}

/-- The module of a representation at a trivial torsor has homology in degree zero only. -/
theorem homologyVanishes_valueModule (V : FDComod.{u, u} k H) (a : TrivialTorsors k H) {n : ℤ}
    (hn : n ≠ 0) : (valueModule a (degreeZero V)).toDGModule.HomologyVanishes n := fun z hz => by
  refine (quasiIsomorphisms_valueProj a (degreeZero V) n).2 z hz ?_
  have h : (valueProj a (degreeZero V)).toLinearMap z ∈ (RepValue.repExtension V a.base).deg n :=
    (valueProj a (degreeZero V)).map_mem hz.1
  rw [RepValue.eq_zero_of_mem_deg_repExtension hn h]
  exact zero_mem _

variable (hη : IsClassifyingStack k H η) {V : FDComod.{u, u} k H} {c : SheafClasses Z}
  (hc : IsRepresentationClass η (degreeZero V) c)

include hη hc

/-- The sheaves of representations are connective. -/
theorem mem_connectiveClasses_of_isRepresentationClass : c ∈ connectiveClasses Z := by
  have := animatedAlgebras.quasicategory k
  have := Z.property.innerFibration
  have : Quasicategory Z.points := quasicategory_of_innerFibration Z.proj
  obtain ⟨s, x, hs, rfl, hx⟩ := hc
  let a : (nerve (TrivialTorsors k H) : SSet.{u + 1}) _⦋0⦌ :=
    nerveEquiv.symm ⟨CommAlgCat.of k k, PUnit.unit⟩
  obtain ⟨e, he⟩ := hs.areNaturallyEquivalent.exists_edge a
  obtain ⟨I⟩ := he.nonempty_invStruct
  have := isIso_homMk_of_invStruct I
  refine ⟨x, (mem_connectiveSheaves_iff_of_isClassifyingStack (isEquivalence_toAnimated k) hη x
    (s.app _ a) ⟨(asIso (homMk e.toTruncated)).symm⟩).2 ?_, rfl⟩
  have h : Z.sectionMap x ≫ moduleFamilyToNFin k = SSet.const (NFin.pt.{u + 1} 1) :=
    (congrArg (· ≫ snd _ _) (Prestack.sectionMap_proj x)).trans (lift_snd _ _)
  rw [← tupleOf_sectionMap]
  exact LanglandsTheory.RepresentationObject.forall_tupleOf_of_areNaturallyEquivalentOver hx a
    (ConcreteCategory.congr_hom (NatTrans.congr_app h (op ⦋0⦌)) (s.app _ a))
      (fun M => ∀ n : ℤ, n < 0 → M.HomologyVanishes n)
        (fun g h hg hN n hn => (hN n hn).of_maps g h hg)
          fun _ n hn => homologyVanishes_valueModule V _ hn.ne

/-- **Representations are vector bundles** on the classifying stack. -/
theorem mem_bundleClasses_of_isRepresentationClass : c ∈ bundleClasses Z := by
  obtain ⟨V', -, h⟩ := exists_exactPairing_of_isRepresentationClass (Z := Z) hη V
  obtain ⟨c', hc', -⟩ := exists_isRepresentationClass hη
  obtain ⟨o, rfl⟩ := c.exists_rep
  obtain ⟨o', ho'⟩ := (c' (degreeZero V')).exists_rep
  have ho := hc' (degreeZero V')
  rw [← ho'] at ho
  exact ⟨mem_connectiveClasses_of_isRepresentationClass hη hc, o, o', h hc ho, rfl,
    mem_connectiveClasses_of_isRepresentationClass hη ho⟩

end SatakeTheory.CoarseFunctor

end
