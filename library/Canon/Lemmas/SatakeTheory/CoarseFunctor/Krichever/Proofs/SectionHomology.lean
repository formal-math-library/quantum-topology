import Canon.Lemmas.LanglandsTheory.RepresentationExistence.SingleClasses
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Krichever.Proofs.SheafValues
import Canon.Lemmas.SatakeTheory.CrystalMaps.ArrowHomotopies
import Canon.Lemmas.SatakeTheory.Unique.Proofs.RepresentationSheaf

/-!
# Homology of sections over the trivial torsors

A section of modules over the trivial torsors has homology in degree zero at every trivial torsor,
and isomorphic sections have naturally isomorphic homology.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.sectionModules`, `SatakeTheory.CoarseFunctor.singleSection`: the modules
  of all sections, and of one section.
* `SatakeTheory.CoarseFunctor.sectionHomology`: the homology of a section.
* `SatakeTheory.CoarseFunctor.exists_sectionHomologyIso`: the isomorphism of an invertible edge.
-/

universe u

open CategoryTheory Simplicial Opposite SSet InfinityCat InfinityCat.HomotopyAction MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.TrivialTorsors
open SSet.Truncated (HomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {H : Type u} [CommRing H] [HopfAlgebra k H]

variable (k H) in
/-- The modules of all sections over the trivial torsors. -/
def sectionModules : nerve (TrivialTorsors k H) ⊗ (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶
    (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift (MonoidalClosed.uncurry
    ((underlying (sectionsProj k H)).ι ≫ (sections k H).ι ≫ fst _ _)) (range_le_fibre _ _ _ (by
      have h : (sections k H).ι ≫ fst _ _ ≫ (ihom (nerve (TrivialTorsors k H))).map
          (moduleFamilyProj k) = sectionsProj k H ≫
            MonoidalClosed.curry (resolutionsMap k H ▷ NFin.{u + 1}) :=
        coCartesianSectionsFamily_comp _ _
      rw [← lift_snd (moduleFamilyToAlgebra k) (moduleFamilyToNFin k), ← Category.assoc,
        ← moduleFamilyProj, ← MonoidalClosed.uncurry_natural_right, Category.assoc, Category.assoc,
        h, ← Category.assoc, fibre_ι_comp, MonoidalClosed.uncurry_natural_left,
        MonoidalClosed.uncurry_curry, Category.assoc, whiskerRight_snd, whiskerLeft_snd]
      rfl))

theorem vertexModules_eq (c : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌) :
    vertexModules c = lift (𝟙 _) (SSet.const c) ≫ sectionModules k H ≫ (singleModules k).ι :=
  homVertexEquiv_symm_app_eq_lift_comp_uncurry
    ((underlying (sectionsProj k H)).ι ≫ (sections k H).ι ≫ fst _ _) c

/-- The modules of a section over the trivial torsors. -/
def singleSection (c : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌) :
    nerve (TrivialTorsors k H) ⟶ (singleModules k : SSet.{u + 1}) :=
  Subcomplex.lift (vertexModules c) (range_le_fibre _ _ _ (by
    rw [vertexModules_eq, Category.assoc, Category.assoc, fibre_ι_comp]
    rfl))

theorem singleSection_eq (c : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌) :
    singleSection c = lift (𝟙 _) (SSet.const c) ≫ sectionModules k H :=
  (cancel_mono (singleModules k).ι).1 ((vertexModules_eq c).trans (Category.assoc _ _ _).symm)

/-- The modules of sections at the trivial torsor over the field are their values. -/
theorem lift_comp_sectionModules : lift (SSet.const (originVertex k H)) (𝟙 _) ≫
    sectionModules k H = sectionsValueUnderlying k H ≫ toSingleModules _ := by
  refine (cancel_mono (singleModules k).ι).1 ?_
  have h : sectionsValueUnderlying k H ≫ (underlying (modProj _)).ι =
      (underlying (sectionsProj k H)).ι ≫ sectionsValue k H := rfl
  have h' : sectionsValue k H ≫ (DerivedGeometry.Mod _).ι = coCartesianSectionsEval
    (moduleFamilyProj k) (resolutionsMap k H ▷ NFin.{u + 1}) (originVertex k H) := rfl
  rw [Category.assoc, Category.assoc, toSingleModules, sectionModules, Subcomplex.lift_ι,
    Subcomplex.lift_ι, reassoc_of% h, h', MonoidalClosed.uncurry_natural_left,
    lift_whiskerLeft_assoc, coCartesianSectionsEval, comp_lift_assoc, SSet.comp_const,
    Category.id_comp, Category.comp_id]

/-- The homology in degree zero of a section at the trivial torsors. -/
abbrev sectionHomology (c : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌) :
    TrivialTorsors k H ⥤ RingModule k :=
  nerveToHo ⋙ toBaseHo (singleSection c) ⋙ singleHomologyIn k 0

/-- **Isomorphic sections** have naturally isomorphic homology; at the trivial torsor over the field
it is the homology of the value of the isomorphism. -/
theorem exists_sectionHomologyIso {c c' : (underlying (sectionsProj k H) : SSet.{u + 1}) _⦋0⦌}
    {ε : SSet.Edge c c'} (hε : IsInvertibleEdge ε) :
    ∃ σ : sectionHomology c ≅ sectionHomology c', Arrow.mk (σ.hom.app (origin k H)) =
      Arrow.mk ((singleHomologyIn k 0).map (HomotopyCategory.homMk
        (ε.map (sectionsValueUnderlying k H ≫ toSingleModules _)).toTruncated)) := by
  have := LanglandsTheory.quasicategory_singleModules (k := k)
  let Λ := lift (fst _ _) (constEdge (nerve (TrivialTorsors k H)) ε) ≫ sectionModules k H
  have h₀ : ι₀ ≫ Λ = singleSection c := by
    rw [singleSection_eq, comp_lift_assoc, ι₀_fst, ι₀_constEdge]
  have h₁ : ι₁ ≫ Λ = singleSection c' := by
    rw [singleSection_eq, comp_lift_assoc, ι₁_fst, ι₁_constEdge]
  have hΛ (x) : (MapEdge.component Λ h₀ h₁ x).edge =
      (ε.map (lift (SSet.const x) (𝟙 _) ≫ sectionModules k H)).edge := by
    have h : lift (SSet.const x) (𝟙 Δ[1]) ≫ Λ =
        SSet.yonedaEquiv.symm ε.edge ≫ lift (SSet.const x) (𝟙 _) ≫ sectionModules k H := by
      simp only [Λ, ← Category.assoc]
      refine congrArg (· ≫ _) (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) <;> simp [constEdge]
    exact (congrArg SSet.yonedaEquiv h).trans
      ((SSet.yonedaEquiv_comp _ _).trans (congrArg _ (Equiv.apply_symm_apply _ _)))
  let τ := homotopyNatTrans Λ h₀ h₁
  have : IsIso τ := by
    refine (NatTrans.isIso_iff_isIso_app τ).2 fun x => ?_
    obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective x
    exact (SSet.isInvertibleEdge_iff_isIso_homMk _).1 ((isInvertibleEdge_iff_edge _).1
      (isInvertibleEdge_of_edge_eq (hΛ x).symm (hε.map _)))
  have h : Arrow.mk (τ.app (HomotopyCategory.mk (originVertex k H))) =
      Arrow.mk (HomotopyCategory.homMk
        (ε.map (sectionsValueUnderlying k H ≫ toSingleModules _)).toTruncated) :=
    HomotopyCategory.congr_arrowMk_homMk (MapEdge.component Λ h₀ h₁ (originVertex k H)).toTruncated
      (ε.map (sectionsValueUnderlying k H ≫ toSingleModules _)).toTruncated
      ((hΛ _).trans (congrArg (fun φ : (underlying (sectionsProj k H) : SSet.{u + 1}) ⟶
        (singleModules k : SSet.{u + 1}) => φ.app _ ε.edge) lift_comp_sectionModules))
  have h' : Arrow.mk ((singleHomologyIn k 0).map
      (τ.app (HomotopyCategory.mk (originVertex k H)))) = _ := arrowMk_map_congr _ h
  exact ⟨Functor.isoWhiskerLeft nerveToHo (Functor.isoWhiskerRight (asIso τ) _), h'⟩

end SatakeTheory.CoarseFunctor

end
