import Canon.Lemmas.MainEquivalence.Families.DeckFunctors
import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions

/-!
# Actions that an identification makes trivial

A group acts on an object of a family over an operator, and a subgroup acts on an arrow from this
operator to another one, on which it is trivial.  The object is read over all translates of this
arrow.  If a map from the object over the arrow does not see the action of an element of the
subgroup and is read as an isomorphism, this element acts trivially on the reading of the object.

## Main result

* `SatakeTheory.MainEquivalence.Deck.exists_map_lift_move_eq`
-/

universe w

open CategoryTheory
open CategoryTheory.Functor (BaseChange)

noncomputable section

namespace SatakeTheory.MainEquivalence.Deck

variable {G₀ : Type} [Group G₀] {G : Subgroup G₀} {S S₀ O : Type w} [Category.{0} S]
  [Category.{0} S₀] [Category.{0} O] {F : S ⥤ O} {F₀ : S₀ ⥤ O} {h : Action G F} {h₀ : Action G₀ F₀}
  {𝒴 V : Type*} [Category* 𝒴] [Category* V] {Q : 𝒴 ⥤ O} {R : BaseChange (functor h) Q ⥤ V}
  {R₀ : BaseChange (functor h₀) Q ⥤ V} {x y : S} {x₀ : S₀}

/-- Isomorphisms reflect identifications. -/
theorem exists_eq_eqToHom_of_comp {a b a' b' : V} {m : a ⟶ a'} {f : a ⟶ b} [IsIso f]
    {f' : a' ⟶ b'} {t : b ⟶ b'} (h : m ≫ f' = f ≫ t) {ha : a' = a} {hb : b = b'}
    (hf : f' = eqToHom ha ≫ f ≫ eqToHom hb) (ht : ∃ e, t = eqToHom e) : ∃ e, m = eqToHom e := by
  subst ha hb hf
  obtain ⟨_, rfl⟩ := ht
  refine ⟨rfl, ?_⟩
  rw [← cancel_mono f]
  simpa using h

/-- **Elements that an identification forgets act trivially** on the reading of an object, where the
identification is read as an isomorphism. -/
theorem exists_map_lift_move_eq {σ : G}
    {hx : Prod.sectL (Deck.{w} G) x ⋙ functor h = inclusionAt G x₀ ⋙ functor h₀}
    (hR₀ : moveBase Q (Prod.sectL (Deck.{w} G) x) hx ⋙ R = moveBase Q (inclusionAt G x₀) rfl ⋙ R₀)
    (hR : moveBase Q ((translate σ).prod (𝟭 S)) rfl ⋙ R = R)
    {hy : Prod.sectL (Deck.{w} G) y ⋙ functor h = unitAt G y ⋙ functor h}
    (hR₁ : moveBase Q (Prod.sectL (Deck.{w} G) y) hy ⋙ R = moveBase Q (unitAt G y) rfl ⋙ R)
    (X : ActedOver Q fun σ => (h₀.act σ).app x₀)
    {hX : Q.obj X.obj = F.obj x} {c : 𝒴} {hc : Q.obj c = F.obj y}
    (f : (⟨(⟨1⟩, x), X.obj, hX⟩ : BaseChange (functor h) Q) ⟶ ⟨(⟨1⟩, y), c, hc⟩)
    [IsIso (R.map f)] (hm : (X.move σ.1).hom ≫ f.total = f.total) :
    ∃ e, R₀.map (X.lift.move σ.1).hom = eqToHom e := by
  let b (τ : Deck.{w} G) : BaseChange (inclusionAt G x₀ ⋙ functor h₀) Q := ⟨τ, X.obj, X.obj_eq⟩
  let m : b ⟨1⟩ ⟶ b ((translate σ).obj ⟨1⟩) :=
    ⟨((start.{w} (G := G) x).move σ).hom.1, (X.move σ.1).hom, (X.lift.move σ.1).hom.isHomLift⟩
  let b' (τ : Deck.{w} G) : BaseChange (unitAt G y ⋙ functor h) Q := ⟨τ, c, hc⟩
  let t : b' ⟨1⟩ ⟶ b' ((translate σ).obj ⟨1⟩) :=
    { base := ((start.{w} (G := G) y).move σ).hom.1
      total := 𝟙 c
      isHomLift := by
        have e : (functor h).map (𝟙 (⟨1⟩, y)) = 𝟙 _ := (functor h).map_id _
        have := IsHomLift.id hc
        exact e.symm ▸ this }
  let A := moveBase Q (Prod.sectL (Deck.{w} G) x) hx
  let B := moveBase Q (Prod.sectL (Deck.{w} G) y) hy
  let f' : A.obj (b ((translate σ).obj ⟨1⟩)) ⟶ B.obj (b' ((translate σ).obj ⟨1⟩)) :=
    (moveBase (κ' := functor h) Q ((translate σ).prod (𝟭 S)) rfl).map f
  let f₀ : A.obj (b ⟨1⟩) ⟶ B.obj (b' ⟨1⟩) := f
  have : IsIso (R.map f₀) := inferInstanceAs (IsIso (R.map f))
  have h₁ : A.map m ≫ f' = f₀ ≫ B.map t := by
    refine BaseChange.Hom.ext (Prod.ext (Subsingleton.elim _ _) ?_) ?_
    · exact (Category.id_comp f.base.2).trans (Category.comp_id f.base.2).symm
    · exact hm.trans (Category.comp_id f.total).symm
  have h₂ : ∃ e, (moveBase Q (unitAt G y) rfl ⋙ R).map t = eqToHom e := ⟨rfl, R.map_id _⟩
  rw [← hR₁] at h₂
  have h₃ : ∃ e, (moveBase Q (Prod.sectL (Deck.{w} G) x) hx ⋙ R).map m = eqToHom e :=
    exists_eq_eqToHom_of_comp ((R.map_comp (A.map m) f').symm.trans
      ((congrArg (fun g => R.map g) h₁).trans (R.map_comp _ _)))
        (show R.map f' = _ ≫ R.map f₀ ≫ _ from Functor.congr_hom hR f) h₂
  rw [hR₀] at h₃
  exact h₃

end SatakeTheory.MainEquivalence.Deck

end
