import Canon.Lemmas.InfinityCat.NerveToHomotopy
import Canon.Lemmas.SatakeTheory.Existence.Scalars.Crystals.ScaledEdges
import Canon.Lemmas.SatakeTheory.Existence.Scalars.SectionScalars

/-!
# Endomorphisms that multiply sections of the family of modules

Sections of the family of modules are given by functors to semifree tuples.  An endomorphism of
the object of a section that gives the multiple by one scalar at each point gives the
multiplication of the section by this scalar.

## Main results

* `SatakeTheory.map_eq_sectionScalar_of_functor`: multiples of sections from functors.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory InfinityCat DerivedGeometry CoherentNerve SSet
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k] {A D : Type (u + 1)} [Category.{u} A] [Category.{u} D]
  {Γ : A × D ⥤ (moduleTuples k).Obj} {K : D} {φ : K ⟶ K} {c : k} {a : nerve A ⟶ DGAlgebra k}
  {m : nerve D ⟶ (underlying (coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})) :
    SSet.{u + 1})}

/-- **Multiples of sections from functors to semifree tuples.** -/
theorem map_eq_sectionScalar_of_functor
    (hφ : ∀ z, Γ.map ((𝟙 z, φ) : (z, K) ⟶ (z, K)) = scaleHom (Γ.obj (z, K)) fun _ => c)
    (hm : moduleFamilyOf (m ≫ (underlying _).ι) = familyOfFunctor Γ) :
    (nerveToHo ⋙ mapHomotopyCategory ((truncation 2).map m)).map φ = sectionScalar _ c := by
  let x := m.app (op ⦋0⦌) (nerveEquiv.symm K)
  let p := coCartesianSectionsProj (moduleFamilyProj k) (a ▷ NFin.{u + 1})
  have key : (nerve.edgeMk φ).map m = ((sectionScaling a).onFibre (NFin.pt 1)).scaleEdge
      (Edge.id x) (extendScalars fun _ : Fin ((indexFunctor ((underlying p).ι ≫ p)).obj
        (HomotopyCategory.mk x)).card => c) := by
    refine Edge.ext (Subtype.ext ?_)
    change (m ≫ (underlying p).ι).app (op ⦋1⦌) (ComposableArrows.mk₁ φ) =
      SSet.yonedaEquiv (scaledSections _ _ _)
    refine SSet.yonedaEquiv.symm_apply_eq.1 ?_
    have hι (t : Δ[1] ⟶ (nerve D : SSet.{u + 1})) :
        (t ≫ m ≫ (underlying p).ι) ≫ p = SSet.const (NFin.pt 1) := by
      rw [Category.assoc, Category.assoc, fibre_ι_comp, comp_const, comp_const]
    have h₁ := SSet.yonedaEquiv_symm_comp
      (show (nerve D : SSet.{u + 1}) _⦋1⦌ from ComposableArrows.mk₁ φ) (m ≫ (underlying p).ι)
    have h₀ := SSet.yonedaEquiv_symm_comp ((nerve D).σ 0 (nerveEquiv.symm K))
      (m ≫ (underlying p).ι)
    have e : (m ≫ (underlying p).ι).app (op ⦋1⦌) ((nerve D).σ 0 (nerveEquiv.symm K)) =
        (Edge.id x).edge.1 := congrArg Subtype.val (σ_naturality_apply m 0 (nerveEquiv.symm K))
    refine coCartesianSections_hom_ext ?_ ?_
    · refine (congrArg moduleFamilyOf h₁.symm).trans ((moduleFamilyOf_comp _ _).trans ?_)
      refine Eq.trans ?_ (moduleFamilyOf_scaledSections _ _ _).symm
      rw [hm]
      have hs : moduleFamilyOf (SSet.yonedaEquiv.symm (Edge.id x).edge.1) =
          nerve A ◁ SSet.yonedaEquiv.symm ((nerve D).σ 0 (nerveEquiv.symm K)) ≫
            familyOfFunctor Γ := by
        rw [← e, ← h₀, moduleFamilyOf_comp, hm]
      have hN := congrArg (fun X : ComposableArrows FinPtd.{u + 1} 1 => X.right.card)
        (σ_naturality_apply ((underlying p).ι ≫ p) 0 x)
      have h' := (moduleFamilyOf_toNFin (SSet.yonedaEquiv.symm (Edge.id x).edge.1) _
        (yonedaEquiv_symm_toNFin (edgeScalars_forget _ (extendScalars fun _ : Fin
          ((indexFunctor ((underlying p).ι ≫ p)).obj (HomotopyCategory.mk x)).card => c)))).trans
            (congrArg (· ≫ moduleFamilyToNFin k) hs)
      exact Eq.symm ((scaledMap_congr _ _ _ h' hs rfl).trans
        (scaledMap_nerve hφ (fun b => extendScalars_val (fun _ => c) (Fin.cast hN b)) h'))
    · refine (congrArg (· ≫ p) h₁.symm).trans (Eq.trans ?_ (scaledSections_proj _ _ _).symm)
      refine Eq.trans ?_ (congrArg (· ≫ p) (h₀.trans (congrArg SSet.yonedaEquiv.symm e)))
      exact (hι _).trans (hι _).symm
  exact congrArg (fun e : Edge x x => HomotopyCategory.homMk e.toTruncated) key

end SatakeTheory
