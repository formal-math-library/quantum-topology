import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SupportedCrystals

/-!
# Direct images of crystals as functors

Direct images are left adjoint to pullback.  So they are determined by it: they are compatible with
base change and with composition.

## Main results

* `SatakeTheory.Transforms.HasDirectImages.nonempty_iso`: base change.
* `SatakeTheory.Transforms.pushComp`: composition.
-/

noncomputable section

universe u

open CategoryTheory Limits SSet InfinityCat DerivedGeometry DerivedGeometry.ClassicalPrestack
  SatakeTheory.CoarseFunctor
open AlgebraicGeometry (Spec Scheme)

namespace CategoryTheory.Adjunction

variable {C D E F : Type*} [Category* C] [Category* D] [Category* E] [Category* F] {f : D ⥤ C}
  {L : C ⥤ D} (adj : L ⊣ f)

include adj

/-- Natural universal arrows are given by the left adjoint. -/
theorem nonempty_iso_of_isUniversalArrowTo {M : E ⥤ C} {V : E ⥤ D} {η : M ⟶ V ⋙ f}
    (h : ∀ x, f.IsUniversalArrowTo (η.app x)) : Nonempty (V ≅ M ⋙ L) :=
  let ζ : M ⟶ (M ⋙ L) ⋙ f := Functor.whiskerLeft M adj.unit
  let ⟨i, _⟩ := Functor.IsUniversalArrowTo.exists_natIso (Iso.refl M) h (η' := ζ)
    fun _ => adj.isUniversalArrowTo_unit _
  ⟨i⟩

/-- Left adjoints that keep universal arrows commute with the functors between their sources. -/
theorem nonempty_comp_iso_of_isUniversalArrowTo {t : C ⥤ E} {s : D ⥤ F} {a : F ⥤ E} {L' : E ⥤ F}
    (adj' : L' ⊣ a) (e : f ⋙ t ≅ s ⋙ a)
    (h : ∀ M, a.IsUniversalArrowTo (t.map (adj.unit.app M) ≫ e.hom.app (L.obj M))) :
    Nonempty (L ⋙ s ≅ t ⋙ L') :=
  let η : t ⟶ (L ⋙ s) ⋙ a := Functor.whiskerRight adj.unit t ≫ Functor.whiskerLeft L e.hom
  adj'.nonempty_iso_of_isUniversalArrowTo (η := η) h

end CategoryTheory.Adjunction

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k]

section BaseChange

variable {X Y P W : ClassicalPrestack k} {f : X.toBasedCategory ⥤ᵇ Y.toBasedCategory}
  {t : W.toBasedCategory ⥤ᵇ X.toBasedCategory} {a : W.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {s : P.toBasedCategory ⥤ᵇ Y.toBasedCategory} (hf : HasDirectImages f) (sq : IsCartesian t a f s)

include hf sq

/-- **Base change** of direct images. -/
theorem HasDirectImages.nonempty_iso {L : Crystals X ⥤ Crystals Y} (adj : L ⊣ Crystals.pull f)
    {L' : Crystals W ⥤ Crystals P} (adj' : L' ⊣ Crystals.pull a) :
    Nonempty (L ⋙ Crystals.pull s ≅ Crystals.pull t ⋙ L') := by
  obtain ⟨e, he⟩ := hf.exists_iso sq
  exact adj.nonempty_comp_iso_of_isUniversalArrowTo adj' e fun M =>
    he (adj.isUniversalArrowTo_unit M)

end BaseChange

/-- Direct images along the identity. -/
theorem nonempty_id_adjunction (A : Over (Spec (.of k))) :
    Nonempty (𝟭 _ ⊣ Crystals.pull (schemeMap (𝟙 A))) := by
  have h : deRhamMap (schemeMap (𝟙 A)) = 𝟙 _ :=
    (Scheme.schemePoints (.of k) ⋙ functorDeRham k).map_id A
  obtain ⟨i, _⟩ := LanglandsSpectral.exists_colourPullback_id
    ((congrArg₂ (· ≫ ·) h h).trans (Category.comp_id _))
  exact ⟨Adjunction.id.ofNatIsoRight (i.symm ≪≫ pullComp (𝟙 A) (𝟙 A) ≪≫
    eqToIso (by rw [Category.comp_id]))⟩

/-- Direct images along composites. -/
def pushComp {A B C : Over (Spec (.of k))} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (w : f ≫ g = h)
    {F : Crystals (schemePoints A) ⥤ Crystals (schemePoints B)}
    {G : Crystals (schemePoints B) ⥤ Crystals (schemePoints C)}
    {H : Crystals (schemePoints A) ⥤ Crystals (schemePoints C)}
    (a : F ⊣ Crystals.pull (schemeMap f)) (b : G ⊣ Crystals.pull (schemeMap g))
    (c : H ⊣ Crystals.pull (schemeMap h)) : F ⋙ G ≅ H :=
  ((a.comp b).ofNatIsoRight (pullComp f g ≪≫ eqToIso (by rw [w]))).leftAdjointUniq c

end SatakeTheory.Transforms
