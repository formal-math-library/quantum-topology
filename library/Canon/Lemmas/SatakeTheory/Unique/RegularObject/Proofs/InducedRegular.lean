import Canon.Lemmas.SatakeTheory.Existence.Representations.Proofs.SpectralSums
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.PeterWeyl
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.OneLabelRegular
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Sums

/-!
# The regular object of the spaces of representations

The representations over one label induced from the structure sheaf on the tuples of points, along
the trivial bundles, are the regular representation of the group.  So the section induced from the
structure sheaves on the tuples is the regular object of the functor that takes representations to
sheaves over one label.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.1.

## Main results

* `SatakeTheory.nonempty_iso_inducedUnits`: the value at one label.
* `SatakeTheory.isValueSum_inducedUnits`: it is a sum of values at representations.
* `SatakeTheory.exists_isRegularCone_inducedUnits`: the regular object.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
  DerivedGeometry.TrivialTorsors DerivedGeometry.PerfectStacks InfinityCat.vertArrows
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)
open DerivedGeometry.Prestack (sheafPullback QCohTensor qcohProj dgPoints)

noncomputable section

namespace SatakeTheory

/-- Composites with equivalences preserve colimits. -/
theorem preservesColimitsOfShape_comp_equivalence {J A B C D : Type*} [Category* J] [Category* A]
    [Category* B] [Category* C] [Category* D] {Ψ : A ⥤ B} (hΨ : PreservesColimitsOfShape J Ψ)
    {v : B ⥤ C} (hv : PreservesColimitsOfShape J v) {E : C ⥤ D} (hE : E.IsEquivalence) :
    PreservesColimitsOfShape J (Ψ ⋙ v ⋙ E) :=
  inferInstance

/-- Functors with isomorphic beginnings. -/
def whiskerBeginning {A B C D E F : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
    [Category* E] [Category* F] {T : A ⥤ B} {Ψ : B ⥤ C} {N : A ⥤ D} {R : D ⥤ C}
    (i : T ⋙ Ψ ≅ N ⋙ R) (v : C ⥤ E) (c : E ⥤ F) : N ⋙ R ⋙ v ⋙ c ≅ T ⋙ Ψ ⋙ v ⋙ c :=
  (Functor.associator N R (v ⋙ c)).symm ≪≫ Functor.isoWhiskerRight i.symm (v ⋙ c) ≪≫
    Functor.associator T Ψ (v ⋙ c)

section Pieces

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H] {D : Type*}
  [Category* D] {T : FDComod.{u, u} k H ⥤ D} {Φ : Comod.{u, u, u} k H ⥤ D}

/-- The parts of an isomorphism with the beginning of a functor on all comodules. -/
private def pieces (e : T ≅ toComod k H ⋙ Φ) (V : FDComod.{u, u} k H) :
    T.obj V ≅ Φ.obj V.toComod :=
  e.app V

private theorem pieces_naturality (e : T ≅ toComod k H ⋙ Φ) {V W : FDComod.{u, u} k H}
    (f : V ⟶ W) : T.map f ≫ (pieces e W).hom = (pieces e V).hom ≫ Φ.map (toComodMap f) :=
  e.hom.naturality f

private theorem bijective_map_regular
    (h : ∀ V, Function.Bijective (Φ.map : (V ⟶ (Comod.cofree k H).obj (ModuleCat.of k k)) → _))
    (V : FDComod.{u, u} k H) :
    Function.Bijective (Φ.map : (V.toComod ⟶ regularComodule k H) → _) :=
  h V.toComod

private theorem nonempty_iso_regular {K : D}
    (h : Nonempty (Φ.obj ((Comod.cofree k H).obj (ModuleCat.of k k)) ≅ K)) :
    Nonempty (Φ.obj (regularComodule k H) ≅ K) :=
  h

end Pieces

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {W : Prestack k}
  {G : (sections k H : SSet.{u + 1}) ⟶ (QCohTensor W : SSet.{u + 1})}
  (hG : IsSymMonFunctor (sectionsProj k H) (qcohProj W) G)
  (hg : IsSymMonFunctor (ComoduleTuple.proj k H) (qcohProj W) (ComoduleTuple.toSections k H ≫ G))
  (hGe : InfinityCat.IsEquivalence (InfinityCat.underlyingMap G hG.1))
  {X : Over (Spec (CommRingCat.of k))}
  {i : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card} (hi : ∀ j, j = i)

/-- The objects over one label of representations, in two forms. -/
theorem nonempty_toFiber_iso_oneLabelObjects : Nonempty ((representationFunctor X hg).toFiber ≅
    toComod k H ⋙ oneLabelObjects hG (X := X) hi) := by
  obtain ⟨e⟩ := nonempty_toFiber_representationFunctor X hg hi
  exact ⟨e ≪≫ whiskerBeginning (repObjectsIso hG.1 hg.1) _ _⟩

include hGe in
/-- The objects over one label of representations keep coproducts. -/
theorem preservesColimitsOfShape_oneLabelObjects [Algebra.FiniteType k H] (J : Type u) :
    PreservesColimitsOfShape (Discrete J) (oneLabelObjects hG (X := X) hi) := by
  let := HasDerivedCategory.standard (Comod.{u, u, u} k H)
  let := HasDerivedCategory.standard (ModuleCat.{u} k)
  obtain ⟨Φ, hΦ, ⟨i⟩⟩ := exists_derived_sections_equivalence k H
  have := (isCoCartesianFibration_representationFamily X W).1
  exact preservesColimitsOfShape_comp_equivalence
    (preservesColimitsOfShape_representationClass i hGe J)
    (Prestack.preservesCoproducts_hoFunctor_underlyingPullback (valueAtPoint X W) J)
    (isEquivalence_colourFiber (leftFibrations_representationPoints X W) hi)

variable [IsAlgClosed k] [Algebra.FiniteType k H] {η : classifyingPoints k H ⟶ W.obj}
  (hη : IsClassifyingStack k H η) {π : Prestack.point k ⟶ W} (hπ : IsTrivialTorsorPoint k H η π)
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints W : SSet.{u + 1})}
  (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s)
  (hGR : AreNaturallyEquivalentOver (sectionsProj k H)
    (G ≫ coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) (𝟙 _))
  [IsSmoothProjectiveCurve X.hom] {f : spectralSpace X W ⟶ representationPoints X W}
  (hf : mappingFibration.pairsEnd (partι (operationIncidence X) (tightIncidences X))
    (spectralSpace X W) ≫ (mappingFibration.uncurry f).left ≫ pullback.fst _ _ = tightValue X W)
  {σ : tupleFamily X ⟶
    vertArrows (tupleFamily.proj X) (restrictToTuples (trivialBundles π f)) (𝟙 _)}
  (hσ₁ : σ ≫ π₁ _ _ _ = 𝟙 _) {E : tupleFamily X ⟶ representationFamily X W}
  (hσ₀ : σ ≫ π₀ _ _ _ = E) (hσ : ∀ y, IsFinalOver (π₁ _ _ _) (σ.app _ y))

include hη hπ hGR hGe hf hσ₁ hσ₀ hσ

/-- **The value at one label** of the section induced from the structure sheaves is the object of
the regular representation. -/
theorem nonempty_iso_inducedUnits (h : (indexFunctor (representationFamily.proj X W)).obj
    ((inducedUnits E).obj (steps 1)) = steps 1) :
    Nonempty ((oneLabelObjects hG hi).obj (regularComodule k H) ≅
      ⟨(inducedUnits E).obj (steps 1), h⟩) := by
  obtain ⟨⟨c, hc⟩, -⟩ := exists_isFinalFrom_regular hη hG hπ hs hGR hGe hf hi
  obtain ⟨c', hc'⟩ := exists_natTrans_inducedUnits (trivialBundles π f) hσ₁ hσ₀ hσ
  obtain ⟨e, he, -⟩ := hc.exists_iso (hc' (steps 1))
  have he' : (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 (steps 1)) e.inv :=
    inferInstance
  exact nonempty_iso_regular ⟨⟨⟨e.hom, he⟩, ⟨e.inv, he'⟩, Functor.Fiber.hom_ext e.hom_inv_id,
    Functor.Fiber.hom_ext e.inv_hom_id⟩⟩

variable [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
include hH

/-- **The value at one label** of the section is a sum of values at representations. -/
theorem isValueSum_inducedUnits : OneLabelFunctor.IsValueSum.{u + 1, u + 1, u + 1, u, u + 1, u}
    (representationFunctor X hg) ((inducedUnits E).obj (steps 1)) := by
  have hi (j : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card) : j = (0 : Fin 1) :=
    Subsingleton.elim (α := Fin 1) _ _
  have := preservesColimitsOfShape_oneLabelObjects hG hGe (X := X) hi
  obtain ⟨e⟩ := nonempty_toFiber_iso_oneLabelObjects hG hg (X := X) hi
  obtain ⟨j⟩ := nonempty_iso_inducedUnits hG hGe hi hη hπ hs hGR hf hσ₁ hσ₀ hσ
    (congrArg (fun T => T.obj (steps 1)) (inducedUnits_comp _ hσ₁ hσ₀))
  exact (representationFunctor X hg).isValueSum_regular (pieces e)
    (bijective_map_regular (exists_isFinalFrom_regular hη hG hπ hs hGR hGe hf hi).2)
    hH.isActSemisimple FDComod.exists_mem_coeffSpan j

/-- **The regular object of the spaces of representations**: the section induced from the structure
sheaves. -/
theorem exists_isRegularCone_inducedUnits
    (hE : IsExteriorSection (indexFunctor (representationFamily.proj X W)) (inducedUnits E)) :
    ∃ (m : ∀ {V W : FDComod.{u, u} k H}, (functionals k H).obj (op V) →
        (functionals k H).obj (op W) → (functionals k H).obj (op (V ⊗ W)))
      (κ : ∀ {V : FDComod.{u, u} k H}, (functionals k H).obj (op V) →
        ((representationFunctor X hg).toFunctor.obj V ⟶ (inducedUnits E).obj (steps 1)))
      (B : Type u) (V : B → FDComod.{u, u} k H) (ξ : ∀ b, (functionals k H).obj (op (V b))),
      (∃ o, Nonempty (V o ≅ 𝟙_ (FDComod.{u, u} k H))) ∧ IsGenerated ξ ∧
        KeepsSums (indexFunctor (representationFamily.proj X W)) (fun b => κ (ξ b)) ∧
          (representationFunctor X hg).IsRegularCone m (inducedUnits E) κ ∧
          (∀ {V : FDComod.{u, u} k H} (f : (representationFunctor X hg).toFunctor.obj V ⟶
              (inducedUnits E).obj (steps 1)),
            (indexFunctor (representationFamily.proj X W)).IsHomLift (𝟙 (steps 1)) f →
              ∃ ξ, κ ξ = f) ∧
          ∃ ψ : (inducedUnits E).obj (steps 2) ⟶ (inducedUnits E).obj (steps 1),
            IsSplitOver (indexFunctor (representationFamily.proj X W)) convolvePair ψ := by
  have hi (j : Fin (FactorisationOperad.toFinPtd.{u + 1}.obj (steps 1)).card) : j = (0 : Fin 1) :=
    Subsingleton.elim (α := Fin 1) _ _
  have := preservesFiniteCoproducts_representationFunctor X hG.1 hGe hg
  have := preservesColimitsOfShape_oneLabelObjects hG hGe (X := X) hi
  obtain ⟨e⟩ := nonempty_toFiber_iso_oneLabelObjects hG hg (X := X) hi
  obtain ⟨j⟩ := nonempty_iso_inducedUnits hG hGe hi hη hπ hs hGR hf hσ₁ hσ₀ hσ
    (congrArg (fun T => T.obj (steps 1)) (inducedUnits_comp _ hσ₁ hσ₀))
  exact (representationFunctor X hg).exists_isRegularCone (pieces e)
    (bijective_map_regular (exists_isFinalFrom_regular hη hG hπ hs hGR hGe hf hi).2)
    hH.isActSemisimple FDComod.exists_mem_coeffSpan (hasTuples_representationFamily X W) hE
    (pieces_naturality e) j fun κ hκ h => keepsSums_representationFamily X W hκ h

end SatakeTheory
