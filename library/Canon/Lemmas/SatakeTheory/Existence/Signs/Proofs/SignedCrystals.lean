import Canon.Lemmas.LanglandsTheory.HalfTwist.ClopenElements
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal
import Canon.Lemmas.SatakeTheory.Existence.Signs.DoubleCover

/-!
# Crystals on the base of a double cover

Crystals on a prestack in groupoids with an involution of its points are those on the elements of a
double cover with signs as further maps.

## Main results

* `SatakeTheory.isEquivalence_dmodPullback_elementsProj`: descent along sets that agree on clopen
  parts.
* `SatakeTheory.IsDoubleCover.isEquivalence_dmodPullback_signedElements`: crystals as crystals on the
  elements with signs.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack InfinityCat SSet
open MonoidalCategory CartesianMonoidalCategory
open LanglandsTheory (signedPoints dmodPullback_comp_eq)

noncomputable section

namespace SatakeTheory

/-- **Crystals descend along sets of points that agree on clopen parts.** -/
theorem isEquivalence_dmodPullback_elementsProj {k : Type u} [CommRing k] [Algebra ℚ k]
    {X : ClassicalPrestack k} (F : X.obj ⥤ Type u)
    (hne : ∀ a, IsReduced (X.p.obj a) → Nonempty (F.obj a))
    (hloc : ∀ a, IsReduced (X.p.obj a) → ∀ v w : F.obj a, ∃ (n : ℕ) (e : Fin n → X.p.obj a),
      CompleteOrthogonalIdempotents e ∧ ∀ (i : Fin n) (b : X.obj) (φ : a ⟶ b),
        IsReduced (X.p.obj b) → (X.p.map φ).hom (e i) = 1 → F.map φ v = F.map φ w) :
    InfinityCat.IsEquivalence (dmodPullback (elementsProj X F)) := by
  have hb : ∀ W : Prestack k,
      MarkedPair.baseAt (Prestack.dgPoints.algebra W ▷ NFin.{u + 1}) (NFin.pt.{u + 1} 1) =
        Prestack.dgPoints.algebra W ≫ lift (𝟙 _) (SSet.const (NFin.pt.{u + 1} 1)) := fun W => by
    rw [MarkedPair.baseAt, lift_whiskerRight, Category.id_comp, comp_lift, Category.comp_id,
      comp_const]
  exact (MarkedPair.Descends.iff_isEquivalence (isCoCartesianFamily_moduleFamilyProj k).1.1
    (hb (deRham X)) ((hb _).trans (by
      rw [← Category.assoc (Prestack.dgPointsMap _), Prestack.dgPointsMap_algebra]))
    (Prestack.whiskerLeft_underlyingPullback_family (deRhamMap (elementsProj X F)))).2
    (LanglandsTheory.descends_elementsProj_of_clopen F hne hloc)

variable {k : Type u} [Field k] [CharZero k] {Q : ClassicalPrestack k} {β : Q.baseCenter}
  (hβ : β * β = 1) {F : Q.obj ⥤ Type u}

variable (F) in
/-- The elements with signs, as a map to the points. -/
abbrev signedElements :
    (signedPoints (elementsPrestack Q F)).toBasedCategory ⥤ᵇ Q.toBasedCategory :=
  ((signedToClasses hβ F).comp (elementsProj _ _)).comp
    (restrictPointsι Q (hasElement F) hasElement_of_hom)

/-- **Crystals on the points are those on a double cover with signs.** -/
theorem IsDoubleCover.isEquivalence_dmodPullback_signedElements (hF : IsDoubleCover β F) :
    InfinityCat.IsEquivalence (dmodPullback (signedElements hβ F)) := by
  have h₁ : InfinityCat.IsEquivalence
      (dmodPullback (restrictPointsι Q (hasElement F) hasElement_of_hom)) :=
    OneLabel.isEquivalence_dmodPullback_restrictPointsι_of_isReduced hasElement_of_hom
      fun y hy p => hF.exists_smooth y p hy
  have h₂ := isEquivalence_dmodPullback_elementsProj (reachedClasses hβ F)
    (fun y _ => y.property.map (Quotient.mk _)) fun y hy v w => by
      obtain ⟨n, r, hr, h⟩ := hF.exists_idempotents_signClasses hβ (y := y.obj) hy v w
      exact ⟨n, r, hr, fun i z φ _ hi => h i φ.hom hi⟩
  have h₃ := isEquivalence_dmodPullback_of_clopen (signedToClasses hβ F)
    (fun a b _ hb => hF.bijective_map_signedToClasses hβ a b hb) fun _ _ =>
      ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ b _ _ _ =>
        exists_signedToClasses hβ F b⟩
  rw [signedElements, dmodPullback_comp_eq, dmodPullback_comp_eq]
  exact h₁.comp (h₂.comp h₃)

end SatakeTheory

end
