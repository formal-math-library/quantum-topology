import Canon.Lemmas.LanglandsTheory.RepresentationExistence.Proofs.Unique
import Canon.Lemmas.MainEquivalence.AffineQuotient.Proofs.ComoduleModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.VectorColumns
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf

/-!
# Sheaves on a classifying stack from their modules at the trivial torsors

A sheaf on a classifying stack whose values at the trivial torsors have homology in degree zero
alone is determined by this homology.  So a sheaf with the modules of a representation is the sheaf
of the representation.

## Main results

* `MainEquivalence.sheafClass_eq_of_nerveModules`
* `MainEquivalence.isRepresentationClass_of_values`
-/

noncomputable section

universe u

open CategoryTheory Opposite Simplicial SSet MonoidalCategory InfinityCat DerivedGeometry
  DerivedGeometry.Prestack DerivedGeometry.TrivialTorsors LanglandsSpectral.LineBundleMaps
  SatakeTheory
open InfinityCat.MarkedPair (Descends baseAt)

namespace MainEquivalence

attribute [local instance] DivisionRing.toRatAlgebra

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H] {Z : Prestack k}
  {η : classifyingPoints k H ⟶ Z.obj}
  {s : nerve (TrivialTorsors k H) ⟶ (dgPoints Z : SSet.{u + 1})}

/-- Sheaves on a classifying stack descend along all lifts of the trivial torsors. -/
theorem descends_of_isResolvedLift (hη : IsClassifyingStack k H η)
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) :
    Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) s := by
  have := quasicategory_dgAlgebra k
  have hq := (isCoCartesianFamily_moduleFamilyProj k).1
  have : Quasicategory NFin.{u + 1} := inferInstanceAs (Quasicategory (nerve FinPtd.{u + 1}))
  let g := dgPoints.algebra Z ▷ NFin.{u + 1}
  obtain ⟨G, -, hG, hGR⟩ := exists_sectionsInverse hη hs
  have := hG.1
  have := hG.2.1
  have hR : InfinityCat.IsEquivalence
      (coCartesianSectionsRestrictTo (moduleFamilyProj k) s hs.restrict_eq) :=
    IsEquivalence.of_comp_left hG ((isEquivalence_of_isIso_map (𝟙 _)).of_areNaturallyEquivalent
      hGR.areNaturallyEquivalent.symm)
  have hres : InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k) g s) := by
    have key : ∀ {g₁ : nerve (TrivialTorsors k H) ⊗ NFin.{u + 1} ⟶ DGAlgebra k ⊗ NFin.{u + 1}}
        (h : s ▷ NFin.{u + 1} ≫ g = g₁),
        InfinityCat.IsEquivalence (coCartesianSectionsRestrictTo (moduleFamilyProj k) s h) →
          InfinityCat.IsEquivalence (coCartesianSectionsRestrict (moduleFamilyProj k) g s) := by
      rintro _ rfl h
      have e : coCartesianSectionsRestrictTo (moduleFamilyProj k) s rfl =
          coCartesianSectionsRestrict (moduleFamilyProj k) g s := by
        rw [← cancel_mono (coCartesianSections _ _).ι, coCartesianSectionsRestrictTo,
          Category.assoc, Subcomplex.homOfLE_ι]
      rwa [e] at h
    exact key hs.restrict_eq hR
  have hp := hq.isCoCartesianFibration_familiesProj (g := g)
  have hp' := hq.isCoCartesianFibration_familiesProj (g := s ▷ NFin.{u + 1} ≫ g)
  have := hp.1
  have := hp'.1
  exact (isEquivalence_fibreMap_restrict_iff_descends hq.1 g s (NFin.pt.{u + 1} 1)).1
    ((hres.isEquivalenceOver hp hp'
      (coCartesianSectionsRestrict_proj _ g s)).isEquivalence_fibreMap _)

/-- Isomorphisms of the modules of two sheaves at the trivial torsors are over the identities of
the algebras. -/
theorem ring_app_eq_of_heq {E N : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (hs : s ≫ dgPoints.algebra Z = nerveMap (toBase k H) ≫ resolvedPoints k)
    (β : nerveModules E s ≅ nerveModules N s) (a : TrivialTorsors k H)
    {r : ((nerveModules E s).obj a).ring} {r' : ((nerveModules N s).obj a).ring} (h : r ≍ r') :
    (β.hom.app a).ring.hom r = r' := by
  have e := CoarseFunctor.eq_hom_of_natural (M := nerveModules N s ⋙ RingModule.ringFunctor)
    (θ := fun a => (nerveModulesRing E hs a).hom ≫ (β.hom.app a).ring)
    (fun {a b} f => by
      refine (Category.assoc _ _ _).symm.trans
        ((congrArg (· ≫ _) (nerveModulesRing_naturality E hs f)).trans ?_)
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
      exact congrArg (_ ≫ ·) (congrArg RingModule.Hom.ring (β.hom.naturality f)))
    (α := fun a => nerveModulesRing N hs a) (fun f => nerveModulesRing_naturality N hs f) a
  have key : ∀ {A : CommAlgCat.{u} k} {R R' : {R : CommDGAlgCat.{u} k // IsSemifree R}}
      (hR : resolvedObj k A = R) (hR' : resolvedObj k A = R')
      (φ : CommAlgCat.of k R.1.zeroHomology ⟶ CommAlgCat.of k R'.1.zeroHomology),
      ((resolvedRing k A).hom ≫ eqToHom (congrArg
          (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
            hR)) ≫ φ =
        (resolvedRing k A).hom ≫ eqToHom (congrArg
          (fun R : {R : CommDGAlgCat.{u} k // IsSemifree R} => CommAlgCat.of k R.1.zeroHomology)
            hR') →
      ∀ {r : R.1.zeroHomology} {r' : R'.1.zeroHomology}, r ≍ r' → φ.hom r = r' := by
    rintro A R R' rfl rfl φ h r r' hr
    obtain rfl := eq_of_heq hr
    rw [eqToHom_refl, Category.comp_id] at h
    exact ConcreteCategory.congr_hom ((cancel_epi (resolvedRing k A).hom).1
      (h.trans (Category.comp_id _).symm)) r
  exact key (alg_sheafPair_of_resolved E hs a).symm (alg_sheafPair_of_resolved N hs a).symm _ e h

/-- **Sheaves on a classifying stack with isomorphic modules at the trivial torsors agree** if their
homology at the trivial torsor over the field is in degree zero. -/
theorem sheafClass_eq_of_nerveModules (hη : IsClassifyingStack k H η)
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) {E N : (QCoh Z : SSet.{u + 1}) _⦋0⦌}
    (β : nerveModules E s ≅ nerveModules N s)
    (h₀ : ∀ q : ℤ, q ≠ 0 →
      (sheafPair E (s.app _ (nerveEquiv.symm
        (origin k H)))).module.toDGModule.HomologyVanishes q ∧
      (sheafPair N (s.app _ (nerveEquiv.symm
        (origin k H)))).module.toDGModule.HomologyVanishes q) :
    sheafClass E = sheafClass N := by
  let L := nerveLiftHomsIso.{u + 1, u, u + 1} (TrivialTorsors k H)
  let d := L.inv ≫ s
  have hd : Descends (moduleFamilyProj k)
      (baseAt (dgPoints.algebra Z ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1)) d :=
    (descends_of_isResolvedLift hη hs).comp
      (MarkedPair.descends_of_isIso (isCoCartesianFamily_moduleFamilyProj k).1.1 L.inv)
  have hR : FlatRoots (d ≫ dgPoints.algebra Z)
      {a | a = ULiftHom.objUp.{u + 1} (TrivialTorsors.origin k H)} := by
    refine (?_ : d ≫ dgPoints.algebra Z = L.inv ≫ resolutionsMap k H) ▸
      LanglandsTheory.flatRoots_resolutions
    exact (Category.assoc _ _ _).trans (congrArg (L.inv ≫ ·) hs.1)
  let γ : ∀ a : TrivialTorsors k H,
      ((nerveModules E s).obj a).module ≃+ ((nerveModules N s).obj a).module := fun a =>
    AddEquiv.ofBijective (β.hom.app a).map (RingModule.bijective_map_of_isIso _)
  refine sheafClass_eq_of_sectionMap
    (LanglandsTheory.areNaturallyEquivalentOver_sectionMap_of_homologyEquiv hd hR ?_
      (fun a => γ a.objDown) (fun a x x' h c => ?_) fun {a b} θ c => ?_)
  · rintro a rfl q hq
    exact h₀ q hq
  · exact ((β.hom.app a.objDown).map_smul x c).trans
      (congrArg (· • γ a.objDown c) (ring_app_eq_of_heq hs.1 β a.objDown h))
  · let f : a.objDown ⟶ b.objDown := ULiftHom.down.map θ
    have he : (nerve.edgeMk θ).map d = (nerve.edgeMk f).map s :=
      SSet.Edge.ext (congrArg (s.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
        ((Category.id_comp _).trans (Category.comp_id _)).symm))
    have hE : ∀ (F : (QCoh Z : SSet.{u + 1}) _⦋0⦌) c,
        LanglandsTheory.pairPushClass (sheafEdge F ((nerve.edgeMk θ).map d)) c =
          ((nerveModules F s).map f).map c := fun F c =>
      (congrArg (fun e => (SemifreePair.ringHomologyMap (sheafEdge F e)).map c) he).trans
        (congrArg (fun φ => RingModule.Hom.map φ c) (nerveModules_map F f)).symm
    refine (congrArg (γ b.objDown) (hE E c)).trans (Eq.trans ?_ (hE N _).symm)
    exact congrArg (fun φ => RingModule.Hom.map φ c) (β.hom.naturality f)

open ComoduleTuple in
/-- **A sheaf with the modules of a representation at the trivial torsors is its sheaf.** -/
theorem isRepresentationClass_of_values (hη : IsClassifyingStack k H η)
    (hs : IsResolvedLift (nerveMap (toBase k H)) η.left s) {V : Comod.{u, u, u} k H}
    {N : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hN : HasComoduleValues V (nerveModules N s))
    (h₀ : ∀ q : ℤ, q ≠ 0 → (sheafPair N (s.app _
      (nerveEquiv.symm (origin k H)))).module.toDGModule.HomologyVanishes q) :
    IsRepresentationClass η (inDegreeZero V) (sheafClass N) := by
  obtain ⟨G, hG, hGs⟩ := exists_sectionsSheaf hη hs
  let σ := (InfinityCat.fibreMap (toSections k H) (toSections_proj k H)
    (NFin.pt.{u + 1} 1)).app (op ⦋0⦌) (objectVertex (inDegreeZero V))
  let E : (QCoh Z : SSet.{u + 1}) _⦋0⦌ :=
    (InfinityCat.fibreMap G hG.1 (NFin.pt.{u + 1} 1)).app (op ⦋0⦌) σ
  have hE : AreNaturallyEquivalentOver (moduleFamilyProj k) (s ≫ sectionMap Z E)
      (torsorModules (single (inDegreeZero V))) :=
    vertexModules_toSections (inDegreeZero V) ▸ hGs σ
  obtain ⟨β⟩ := (hasComoduleValues_nerveModules hE).nonempty_iso hN
  exact ⟨s, E, hs, sheafClass_eq_of_nerveModules hη hs β fun q hq =>
    ⟨homologyVanishes_sheafPair_of_comodule hE (origin k H) hq, h₀ q hq⟩, hE⟩

end MainEquivalence

end
