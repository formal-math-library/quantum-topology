import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Semisimple.CompleteReducibility
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.InvariantSections
import Canon.Lemmas.SatakeTheory.Unique.RegularComodule
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.SimpleComodules

/-!
# The regular representation as a sum of sheaves

The regular representation of a connected reductive group is a sum of irreducible ones.  So on the
classifying stack the pushforward of the structure sheaf from the trivial torsor is a sum of sheaves
of finite-dimensional representations.

## Main results

* `SatakeTheory.exists_isColimit_regularSheaf`: the sum.
-/

universe u

open CategoryTheory CategoryTheory.Limits Simplicial MonoidalCategory Opposite SSet InfinityCat
  InfinityCat.Operators InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks DerivedGeometry.TrivialTorsors LanglandsSpectral

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [HopfAlgebra k A]
  {W : Prestack k} {η : classifyingPoints k A ⟶ W.obj}

/-- **The sheaf of the regular representation** of a connected reductive group, the pushforward of
the structure sheaf from the trivial torsor, is a sum of sheaves of finite-dimensional
representations. -/
theorem exists_isColimit_regularSheaf [IsAlgClosed k] [Algebra.FiniteType k A]
    [ConnectedSpace (PrimeSpectrum A)] (hA : HopfAlgebra.IsReductive k A)
    (hη : IsClassifyingStack k A η)
    {S : sheafColours (pointSlice W (η.left.app _ (trivialTorsor k A))) ⥤ sheafColours W}
    (adj : colourPullback (pointSlice.toBase W (η.left.app _ (trivialTorsor k A))) ⊣ S)
    {E : (QCoh W : SSet.{u + 1}) _⦋0⦌} (hE : sheafClass E = toSkeleton (S.obj (𝟙_ _))) :
    ∃ (J : Type u) (V : J → FDComod.{u, u} k A) (F : J → (QCoh W : SSet.{u + 1}) _⦋0⦌)
      (c : Cofan fun j => hoObj (F j)),
      (∀ j, IsRepresentationClass η (degreeZero (V j)) (sheafClass (F j))) ∧
        Nonempty (IsColimit c) ∧ c.pt = hoObj E := by
  have := quasicategory_dgAlgebra k
  let hm := isCoCartesianFamily_moduleFamilyProj k
  let := HasDerivedCategory.standard (Comod.{u, u, u} k A)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨s, hs⟩ : ∃ s : nerve (TrivialTorsors k A) ⟶ (dgPoints W : SSet.{u + 1}),
      IsResolvedLift (nerveMap (toBase k A)) η.left s := exists_isResolvedLift (Over.w η)
  obtain ⟨G, hG, hGe, hGR⟩ := exists_sectionsInverse hη hs
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k A (isEquivalence_toAnimated (k := k)) η
  obtain ⟨i⟩ := exists_iso_pushforward_regular hm hπ hs.1 hs.areNaturallyEquivalent hG hGe hGR adj
  obtain ⟨j⟩ := CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 hE
  -- representations as sheaves keep sums
  obtain ⟨Φ, hΦ, ⟨φ⟩⟩ := exists_derived_sections_equivalence k A
  have hS := (isSymmetricMonoidal_sectionsProj k A).isCoCartesianFibration
  have hQ := (qcohMonoidal hm W).isSymmetricMonoidal.isCoCartesianFibration
  have := hS.1
  have := hQ.1
  have hg : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1) :=
    (hGe.isEquivalenceOver hS hQ hG.1).isEquivalence_underlyingMap
  let Ψ := representationClass k A (InfinityCat.underlyingMap G hG.1)
  let T := underlyingToColours (qcohMonoidal hm W)
  have := isEquivalence_underlyingToColours (qcohMonoidal hm W)
  have e (V : FDComod.{u, u} k A) : hoObj (complexSheaf hG.1 (degreeZero V)) ≅ Ψ.obj V.toComod :=
    T.preimageIso (nonempty_iso_representationSheaf (hm := hm) hG V).some.symm
  -- the regular representation
  obtain ⟨Λ, V, hsV, hV, hall⟩ := exists_simpleComodules k A
  obtain ⟨L⟩ := nonempty_isColimit_regular V hV hall hA.isActSemisimple
    FDComod.exists_mem_coeffSpan
  let J := Σ l, Fin (Module.finrank k (V l))
  have := preservesColimitsOfShape_representationClass φ hg J
  let L' := isColimitMapCoconeCofanMkEquiv Ψ _ _ (isColimitOfPreserves Ψ L)
  let t : Ψ.obj ((Comod.cofree k A).obj (ModuleCat.of k k)) ≅ hoObj E :=
    T.preimageIso (i ≪≫ j.symm)
  let F (j : J) : (QCoh W : SSet.{u + 1}) _⦋0⦌ := complexSheaf hG.1 (degreeZero (V j.1))
  let ε : Discrete.functor (fun j => hoObj (F j)) ≅
      Discrete.functor fun j => Ψ.obj (V j.1).toComod := Discrete.natIso fun j => e (V j.as.1)
  exact ⟨J, fun j => V j.1, F, _, fun j => isRepresentationClass_complexSheaf hs hG.1 hGR _,
    ⟨@IsColimit.extendIso _ _ _ _ _ _ _ t.hom t.isIso_hom
      ((IsColimit.precomposeHomEquiv ε _).symm L')⟩, rfl⟩

end SatakeTheory
