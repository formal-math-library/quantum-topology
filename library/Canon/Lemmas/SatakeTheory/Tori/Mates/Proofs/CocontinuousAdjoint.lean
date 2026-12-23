import Canon.Lemmas.FoundationalLemmas.SpacesBinaryCoproduct
import Canon.Lemmas.InfinityCat.ColimitSkeleta.Preservation
import Canon.Lemmas.InfinityCat.Proofs.StableCoverEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SumsAlong

/-!
# Right adjoints that preserve sums

A right adjoint between stable infinity-categories is exact.  So it preserves small colimits as soon
as it preserves the coproducts of the homotopy categories.

See more: Lurie, *Higher algebra*, Proposition 1.4.4.1.

## Main results

* `SatakeTheory.preservesSmallColimits_of_hoFunctor`
-/

universe w u

open CategoryTheory Limits Simplicial SSet MonoidalCategory CartesianMonoidalCategory Opposite
  InfinityCat InfinityFoundations
open SSet.Truncated (HomotopyCategory)

namespace SatakeTheory

/-- A functor preserves colimits of discrete diagrams if it preserves the coproducts of the homotopy
categories. -/
theorem preservesColimitsOfShape_sset_of_hoFunctor {C D : SSet.{u}} [Quasicategory C]
    [Quasicategory D] {G : D ⟶ C} {J : Type u}
    (hC : InfinityCat.HasColimitsOfShape (DiscreteDiagram.sset J) C)
    (hD : InfinityCat.HasColimitsOfShape (DiscreteDiagram.sset J) D)
    [PreservesColimitsOfShape (Discrete J) (hoFunctor.map G).toFunctor] :
    InfinityCat.PreservesColimitsOfShape (DiscreteDiagram.sset J) G := by
  intro h x hh
  have hx : ∀ j, (ι₁ ≫ h).app _ j = x := fun j => by rw [hh.1, SSet.const_app_vertex]
  have h₁ := (isColimitCocone_discrete_iff hD hh.1 (fun _ => rfl) hx).1 hh
  let m : ∀ j : J, HomotopyCategory.mk (V := (truncation 2).obj D) ((ι₀ ≫ h).app _ j) ⟶
    HomotopyCategory.mk (V := (truncation 2).obj D) x := fun j => HomotopyCategory.homMk
      (DiscreteDiagram.edgeAt h j rfl (hx j)).toTruncated
  have L := isColimitCofanMkObjOfIsColimit (hoFunctor.map G).toFunctor _ m
    (Cofan.IsColimit.mk _ (fun t => (h₁ t.inj).choose)
      (fun t => (h₁ t.inj).choose_spec.1) fun t => (h₁ t.inj).choose_spec.2)
  have h₂ : ι₁ ≫ h ≫ G = SSet.const (G.app _ x) := by rw [← Category.assoc, hh.1, const_comp]
  exact (isColimitCocone_discrete_iff hC h₂ (fun _ => rfl) fun j => congrArg (G.app _) (hx j)).2
    fun w φ => ⟨L.desc (Cofan.mk w φ), fun j => L.fac (Cofan.mk w φ) ⟨j⟩, fun ψ hψ =>
      L.hom_ext fun ⟨j⟩ => (hψ j).trans (L.fac (Cofan.mk w φ) ⟨j⟩).symm⟩

variable {C D : SSet.QCat.{u}} {F : C ⟶ D} {G : D ⟶ C}

/-- **A right adjoint of stable infinity-categories preserves small colimits** if it preserves the
coproducts of the homotopy categories. -/
theorem preservesSmallColimits_of_hoFunctor (adj : InfinityCat.Adjunction F G)
    (hC : IsStableCategory C.obj) (hD : IsStableCategory D.obj)
    (hCc : SSet.IsCocomplete.{w} C.obj) (hDc : SSet.IsCocomplete.{w} D.obj)
    (h : ∀ J : Type w, PreservesColimitsOfShape (Discrete J) (hoFunctor.map G.hom).toFunctor) :
    SSet.PreservesSmallColimits.{w} G.hom := by
  have := C.property
  have := D.property
  obtain ⟨z, hz⟩ := hD.exists_zero
  obtain ⟨z', hz'⟩ := hC.exists_zero
  have hspan : InfinityCat.HasColimitsOfShape (squareSpan.{u} : SSet.{u}) D.obj :=
    hasColimitsOfShape_of_isCocomplete hDc fun _ => inferInstance
  have hex := adj.isRightExact_of_pullback_iff_pushout hz hz'
    (isPullbackSquare_iff_isPushoutSquare_of_stable hC)
    (isPullbackSquare_iff_isPushoutSquare_of_stable hD) hspan
  have key {K K' : SSet.{u}} (e : K' ≅ K) (hK : InfinityCat.HasColimitsOfShape K D.obj)
      (hG : InfinityCat.PreservesColimitsOfShape K G.hom) (p : K' ⟶ D.obj) :
      HasPreservedColimit G.hom p := by
    obtain ⟨c, hc⟩ := hasColimitsOfShape_iff_altSlice.1 (hasColimitsOfShape_of_iso_shape e hK) p
    exact ⟨c, hc, (preservesColimitsOfShape_iff_postcomp _).1
      (preservesColimitsOfShape_of_iso_shape e hG) _ c hc⟩
  refine (preservesSmallColimits_iff _).2 fun K hK => preservesColimitsOfShape_of_small
    (fun J _ => ?_) (key squareSpanIsoPushout hspan
      ((isRightExact_iff_isColimitCocone G.hom).1 hex (squareSpan.{u} : SSet.{u}))) K hK
  obtain ⟨e⟩ := FoundationalLemmas.nonempty_sigmaPoint_iso_sset J
  have hJ := hasColimitsOfShape_of_isCocomplete (K := DiscreteDiagram.sset J) hDc
    fun _ => ‹Small.{w} J›
  have := h (Shrink.{w} J)
  have : PreservesColimitsOfShape (Discrete J) (hoFunctor.map G.hom).toFunctor :=
    preservesColimitsOfShape_of_equiv (Discrete.equivalence (equivShrink J).symm) _
  exact key e hJ (preservesColimitsOfShape_sset_of_hoFunctor
    (hasColimitsOfShape_of_isCocomplete hCc fun _ => ‹Small.{w} J›) hJ)

end SatakeTheory
