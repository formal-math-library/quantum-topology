import Canon.InfinityCat.FullSubcomplex
import Canon.Lemmas.InfinityCat.CoherentSubcategory
import Canon.Lemmas.InfinityCat.LeftFibrationPowers
import Canon.Lemmas.InfinityCat.LeftStraighten.FibrewiseEquivalence
import Canon.Lemmas.InfinityCat.LocalizationDeformation
import Canon.Models.FurtherTheory.CoherentPowers.Powers

/-!
# Left fibrations localise at fibrewise weak equivalences

Let `Q` be a property of left fibrations over `S` that is invariant under maps that are weak
homotopy equivalences on every fibre.  The nerve of the category of left fibrations with `Q` maps
to its coherent nerve as the localisation at these maps, and the coherent nerve is the full
simplicial subset of the coherent nerve of all left fibrations on the objects with `Q`.

See more: Lurie, *Higher algebra*, 1.3.4.7; *Higher topos theory*, 2.2.3.13.

## Main results

* `FurtherTheory.QCAffine.isLocalizationAt_ofNerve`
* `FurtherTheory.QCAffine.isIso_toFullSubcomplex`
-/

universe u

open CategoryTheory Simplicial Opposite SimplicialCategory InfinityCat

noncomputable section

namespace FurtherTheory.QCAffine

open SSet (LFib)
open SSet.LFib (fibrewiseWeakEquivalences)

variable {S : SSet.{u}} {Q : ObjectProperty (LFib S)}

/-- **Left fibrations localise at fibrewise weak equivalences**: for a property of left fibrations
invariant under these maps, the comparison from the nerve to the coherent nerve is the
localisation at them. -/
theorem isLocalizationAt_ofNerve
    (hQ : ∀ ⦃X Y : LFib S⦄ (f : X ⟶ Y), fibrewiseWeakEquivalences S f → (Q X ↔ Q Y)) :
    SSet.IsLocalizationAt
      (InfinityCat.nerveEdges ((fibrewiseWeakEquivalences S).inverseImage Q.ι))
      (CoherentNerve.ofNerve Q.FullSubcategory) := by
  have := LFib.quasicategory_nerve_fullSubcategory Q
  refine isLocalizationAt_ofNerve_of_powers
    (LFib.powers Q fun X m => LFib.power_mem hQ X m)
    ((fibrewiseWeakEquivalences S).inverseImage Q.ι) (fun X m t => ?_) fun X Y f hf => ?_
  · show fibrewiseWeakEquivalences S _
    rw [ObjectProperty.ι_map, LFib.powers_proj]
    exact LFib.fibrewiseWeakEquivalences_powerProj X.obj m t
  · obtain ⟨g, hg, ⟨Φ, hΦ₀, hΦ₁, hΦ⟩, Ψ, hΨ₀, hΨ₁, hΨ⟩ :=
      SSet.leftFibrations.exists_inverse_over X.obj.property Y.obj.property f.hom.hom.left
        (Over.w f.hom.hom) hf
    exact CobordismGeneral.Localisation.isInvertibleEdge_mk'
      (LFib.isInvertibleEdge_of_inverse_over f g hg Φ hΦ₀ hΦ₁ hΦ Ψ hΨ₀ hΨ₁ hΨ)

variable (Q)

/-- The inclusion of a full subcategory of left fibrations, as a simplicial functor. -/
def inclusion : EnrichedFunctor SSet.{u} Q.FullSubcategory (LFib S) where
  obj X := X.obj
  map _ _ := 𝟙 _
  map_id _ := Category.comp_id _
  map_comp _ _ _ := by
    ext n x
    rfl

/-- The vertices of the coherent nerve of left fibrations given by objects with `Q`. -/
def nerveVertices : Set ((LFib.nerve S) _⦋0⦌) := {v | Q (v.obj ⟨⟨0⟩⟩)}

theorem mapOfEnriched_inclusion_mem {m : SimplexCategoryᵒᵖ}
    (σ : (SimplicialNerve Q.FullSubcategory).obj m) :
    (CoherentNerve.mapOfEnriched (inclusion Q)).app m σ ∈
      (fullSubcomplex (LFib.nerve S) (nerveVertices Q)).obj m :=
  fun v => (((SimplicialNerve Q.FullSubcategory).map v.op σ).obj ⟨⟨0⟩⟩).property

/-- The coherent nerve of a full subcategory of left fibrations into the full simplicial subset on
its objects. -/
def toFullSubcomplex :
    SimplicialNerve Q.FullSubcategory ⟶ (fullSubcomplex (LFib.nerve S) (nerveVertices Q) : SSet) :=
  SSet.Subcomplex.lift (CoherentNerve.mapOfEnriched (inclusion Q))
    (by rintro m - ⟨σ, rfl⟩; exact mapOfEnriched_inclusion_mem Q σ)

/-- **The full subcategory has the full simplicial subset as its coherent nerve.** -/
instance isIso_toFullSubcomplex : IsIso (toFullSubcomplex Q) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro m
  refine (isIso_iff_bijective _).2 ⟨fun σ τ e => ?_, fun τ => ?_⟩
  · exact CoherentNerve.comp_injective (G := inclusion Q)
      (fun X Y h => ObjectProperty.FullSubcategory.ext h) (fun _ _ _ _ _ h => h)
      (congrArg Subtype.val e)
  · obtain ⟨σ, hσ⟩ := CoherentNerve.exists_comp_eq (G := inclusion Q) (fun _ _ _ _ _ h => h)
      τ.1 (fun a => ⟨τ.1.obj ⟨a⟩, τ.2 (SimplexCategory.const ⦋0⦌ m.unop a.down)⟩) (fun _ => rfl)
      fun _ _ _ p => ⟨_, rfl⟩
    exact ⟨σ, Subtype.ext hσ⟩

end FurtherTheory.QCAffine
