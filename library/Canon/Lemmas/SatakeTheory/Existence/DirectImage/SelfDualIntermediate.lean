import Canon.Lemmas.LanglandsSatake.Fibre.RetractionClass
import Canon.Lemmas.LanglandsSatake.Fibre.StructureModuleDual
import Canon.Lemmas.LanglandsSatake.Weight.SelfDual
import Canon.Lemmas.SatakeTheory.ConvolutionNotions.ClosedIntermediate
import Canon.Lemmas.SatakeTheory.Existence.DirectImage.IntermediateProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.OpenIntermediate
import Canon.Lemmas.SatakeCategory.SmoothPullbackIntermediate

/-!
# Intermediate extensions are self-dual

The functions of a smooth variety are their own dual, and so is their direct image along a closed
immersion. Near a point of an irreducible locally closed `Y` the intermediate extension of the
structure sheaf of `Y` is such a direct image. Its dual is simple as well and agrees with it there,
so it agrees with it everywhere.

## Main results

* `SatakeTheory.nonempty_duality_functions_iso`: the functions.
* `SatakeTheory.nonempty_duality_pushforwardDModule_iso`: closed direct images of the functions.
* `SatakeTheory.nonempty_duality_iso_of_isIntermediateExtension`: intermediate extensions.
-/

noncomputable section

universe w u

open CategoryTheory Limits AlgebraicGeometry TopologicalSpace DerivedCategory DerivedGeometry
  ClassicalLanglands ClassicalLanglands.ProperComparison LanglandsSatake Opposite

namespace SatakeTheory

attribute [local instance] sectionsAlgebra operatorsRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]

/-- The functions are their own dual. -/
theorem nonempty_duality_functions_iso (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [IsSeparated X.hom] [QuasiCompact X.hom] :
    Nonempty ((duality X).obj (op ((singleFunctor _ 0).obj (structureModule X))) ≅
      (singleFunctor _ 0).obj (structureModule X)) := by
  obtain ⟨X, rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X := ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  exact nonempty_duality_structureModule X

/-- **The direct image of the functions along a closed immersion is its own dual.** -/
theorem nonempty_duality_pushforwardDModule_iso {Z X : SmoothVariety k} (g : Z ⟶ X)
    [IsClosedImmersion (toSchemeHom g)] :
    Nonempty ((duality X.obj).obj (op ((singleFunctor _ 0).obj
        ((pushforwardDModule g.hom).obj (structureModule Z.obj)))) ≅
      (singleFunctor _ 0).obj ((pushforwardDModule g.hom).obj (structureModule Z.obj))) := by
  have : IsClosedImmersion g.hom.left := ‹_›
  obtain ⟨s⟩ := nonempty_directImage_single_iso g.hom
  obtain ⟨d⟩ := nonempty_duality_structureModule Z
  obtain ⟨c⟩ := LanglandsSatake.nonempty_duality_directImage_iso g
    ((singleFunctor _ 0).obj (structureModule Z.obj)) (holonomicComplexes_of_module
      (isIntegrableConnection_functions Z.obj).isHolonomicDModule)
  exact ⟨(duality X.obj).mapIso (s.app _).op ≪≫ c.symm ≪≫ (directImage g.hom).mapIso d ≪≫ s.app _⟩

variable {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
  {M : SheafOfModules.{u} (differentialOperatorSheaf X)} {Y : Set X.left}

/-- The intermediate extension of a closed irreducible subvariety is its own dual. -/
theorem nonempty_duality_iso_of_isClosed [IsSeparated X.hom] [QuasiCompact X.hom] (hY : IsClosed Y)
    (hirr : IsIrreducible Y) (hM : IsIntermediateExtensionOfStructure X Y M) :
    Nonempty ((duality X).obj (op ((singleFunctor _ 0).obj M)) ≅ (singleFunctor _ 0).obj M) := by
  obtain ⟨Z, g, _, _, _, rfl⟩ := exists_irreducible_smooth_immersion hY.isLocallyClosed hirr hM
  have : IsClosedImmersion g.left := .of_isPreimmersion _ hY
  have hZ : smoothSeparated k Z := ⟨‹_›, by
    rw [← Over.w g]
    infer_instance, by
    rw [← Over.w g]
    infer_instance⟩
  obtain ⟨X, rfl⟩ : ∃ X' : SmoothVariety k, X'.obj = X := ⟨⟨X, ‹_›, ‹_›, ‹_›⟩, rfl⟩
  obtain ⟨Z, rfl⟩ : ∃ Z' : SmoothVariety k, Z'.obj = Z := ⟨⟨Z, hZ⟩, rfl⟩
  obtain ⟨g, rfl⟩ : ∃ g' : Z ⟶ X, g'.hom = g := ⟨ObjectProperty.homMk g, rfl⟩
  have : IsClosedImmersion (toSchemeHom g) := ‹IsClosedImmersion g.hom.left›
  obtain ⟨a⟩ := hM.nonempty_iso_pushforwardDModule g.hom
  obtain ⟨b⟩ := nonempty_duality_pushforwardDModule_iso g
  exact ⟨(duality X.obj).mapIso ((singleFunctor _ 0).mapIso a.symm).op ≪≫ b ≪≫
    (singleFunctor _ 0).mapIso a.symm⟩

variable [CompactSpace X.left] (hY : IsLocallyClosed Y) (hirr : IsIrreducible Y)
  (hM : IsIntermediateExtensionOfStructure X Y M)

include hY hirr hM

/-- **Intermediate extensions of irreducible subvarieties are their own duals.** -/
theorem nonempty_duality_iso_of_isIntermediateExtension :
    Nonempty ((duality X).obj (op ((singleFunctor _ 0).obj M)) ≅ (singleFunctor _ 0).obj M) := by
  have h := isHolonomic_of_isIntermediateExtension hM
  obtain ⟨M', hM', ⟨e⟩⟩ := exists_isHolonomicDModule_iso_duality h
  obtain ⟨x, hx⟩ := hirr.nonempty
  obtain ⟨(V : X.left.Opens), hV, hxV, hVY⟩ := Opens.isBasis_iff_nbhd.1 X.left.isBasis_affineOpens
    (U := ⟨coborder Y, hY.isOpen_coborder⟩) (x := x) (subset_coborder hx)
  let j : Over.mk (V.ι ≫ X.hom) ⟶ X := Over.homMk V.ι rfl
  have : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion V.ι)
  have : Smooth (Over.mk (V.ι ≫ X.hom)).hom := inferInstanceAs (Smooth (V.ι ≫ X.hom))
  have := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : IsNoetherian X.left := { }
  have : QuasiCompact j.left := inferInstanceAs (QuasiCompact V.ι)
  have : IsAffine V.toScheme := hV
  have hj := hM.transferPullback j
  have hc : j.left ⁻¹' Y = j.left ⁻¹' closure Y := Set.ext fun y =>
    ⟨fun h => subset_closure h, fun h => (coborder_inter_closure (s := Y)).le ⟨hVY y.2, h⟩⟩
  have hi : IsIrreducible (j.left ⁻¹' Y) :=
    ⟨⟨⟨x, hxV⟩, hx⟩, hirr.isPreirreducible.preimage j.left.isOpenEmbedding⟩
  have : IsSeparated (Over.mk (V.ι ≫ X.hom)).hom := inferInstanceAs (IsSeparated (V.ι ≫ X.hom))
  have : QuasiCompact (Over.mk (V.ι ≫ X.hom)).hom := inferInstanceAs (QuasiCompact (V.ι ≫ X.hom))
  obtain ⟨a⟩ := nonempty_duality_iso_of_isClosed
    (hc ▸ isClosed_closure.preimage j.left.continuous) hi hj
  obtain ⟨b⟩ := nonempty_duality_transferPullback_iso j 0 h e
  let i : transferPullback j M ≅ transferPullback j M' :=
    (singleFunctor _ 0).preimageIso (a.symm ≪≫ b)
  have hD := (isIntermediateExtensionOfStructure_iff.1
    (hj.of_iso (i ≪≫ (sheafTensorTransferIso j).app M'))).2.2.2 ⟨x, hxV⟩ hx
  obtain ⟨W, hW, n, c, S, hxW, hS, hG⟩ := HasDeltaChart.of_restrictDModules j hD
  have hE : IsDeltaOn M hW c S :=
    nonempty_deltaEquiv_of_subset_coborder hW c hY hirr hM (subset_coborder_of_coord c hS) hS
  obtain ⟨v, hv, hvS⟩ := exists_section_of_isDeltaOn hY hirr hM hE hx hxW hS
  obtain ⟨m⟩ := nonempty_iso_of_smul_eq_zero
    (isSimpleDModule_of_iso_duality h (hM.isSimpleDModule hY hirr) hM' e)
    (hM.isSimpleDModule hY hirr) hG hv hvS
  exact ⟨e ≪≫ (singleFunctor _ 0).mapIso m⟩

end SatakeTheory

end
