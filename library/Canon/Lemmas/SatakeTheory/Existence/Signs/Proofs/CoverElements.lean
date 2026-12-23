import Canon.Lemmas.LanglandsTheory.Kashiwara.SubPrestack
import Canon.Lemmas.SatakeTheory.Existence.Signs.Proofs.SeveralSigns
import Canon.Lemmas.SatakeTheory.Hecke.Proofs.AdjointableCompose

/-!
# Sign covers with an element of a functor

A functor of sets on the points of a prestack in groupoids pulls back along morphisms of prestacks.
So a morphism gives one of the points with elements.  This is fully faithful when the morphism is,
and it is a sign cover when the morphism is and the involutions do nothing on the elements.

## Main results

* `SatakeTheory.bijective_map_elementsPullback`: fully faithful morphisms.
* `SatakeTheory.IsSignCover.elementsPullback`: sign covers, with `SatakeTheory.IsSignCover.precomp`.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack LanglandsTheory

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [CommRing k] {Q C : ClassicalPrestack k}
  (κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory) (G : Q.obj ⥤ Type u)

/-- Elements at points under images come from elements at points. -/
theorem exists_elementsPullback_hom {c : C.obj} {y : (elementsPrestack Q G).obj}
    (m : κ.obj c ⟶ y.1) :
    ∃ (b : (elementsPrestack C (κ.toFunctor ⋙ G)).obj) (ψ : c ⟶ b.1)
      (n : (Hecke.elementsPullback κ G).obj b ⟶ y), κ.map ψ ≫ n.1 = m := by
  obtain ⟨b, ψ, n, hn, h⟩ := Kashiwara.CutOut.exists_hom_map_lift κ m
  have := Q.isStronglyCocartesian_of_isHomLift (𝟙 (Q.p.obj y.1)) n
  have : IsIso n := Functor.IsStronglyCocartesian.isIso_of_base_isIso Q.p (𝟙 (Q.p.obj y.1)) n
  exact ⟨⟨b, G.map (inv n) y.2⟩, ψ, CategoryOfElements.homMk _ _ n
    ((Functor.map_comp_apply G (inv n) n y.2).symm.trans
      ((congrArg (fun g => G.map g y.2) (IsIso.inv_hom_id n)).trans (G.map_id_apply _ _))), h⟩

/-- Maps between images with elements come from one map when those of the images do. -/
theorem existsUnique_elementsPullback {a b : (elementsPrestack C (κ.toFunctor ⋙ G)).obj}
    {φ : (Hecke.elementsPullback κ G).obj a ⟶ (Hecke.elementsPullback κ G).obj b}
    (h : ∃! ψ : a.1 ⟶ b.1, κ.map ψ = φ.1) :
    ∃! ψ : a ⟶ b, (Hecke.elementsPullback κ G).map ψ = φ := by
  obtain ⟨ψ, hψ, hu⟩ := h
  exact ⟨CategoryOfElements.homMk _ _ ψ ((congrArg (fun g => G.map g a.2) hψ).trans φ.2),
    CategoryOfElements.ext _ _ _ hψ, fun ψ' h' => CategoryOfElements.ext _ _ _
      (hu ψ'.1 (congrArg Subtype.val h'))⟩

/-- **Fully faithful morphisms** are so on the points with elements. -/
theorem bijective_map_elementsPullback {a b : (elementsPrestack C (κ.toFunctor ⋙ G)).obj}
    (h : Function.Bijective (κ.map : (a.1 ⟶ b.1) → _)) :
    Function.Bijective ((Hecke.elementsPullback κ G).map : (a ⟶ b) → _) :=
  (Function.bijective_iff_existsUnique _).2 fun _ =>
    existsUnique_elementsPullback κ G ((Function.bijective_iff_existsUnique _).1 h _)

end

variable {k : Type u} [Field k] {Q C : ClassicalPrestack k} {I : Type} {β : I → Q.baseCenter}
  {F : I → Q.obj ⥤ Type u} {κ : C.toBasedCategory ⥤ᵇ Q.toBasedCategory}
  {s : ∀ i c, (F i).obj (κ.obj c)} (G : Q.obj ⥤ Type u)

/-- **Sign covers** are so on the points with elements on which the involutions do nothing. -/
theorem IsSignCover.elementsPullback (hF : IsSignCover β F κ s)
    (h : ∀ i y (t : G.obj y), G.map ((β i).1.app y) t = t) :
    IsSignCover (fun i => elementsCentre (β i) G (h i)) (fun i => CategoryOfElements.π G ⋙ F i)
      (Hecke.elementsPullback κ G) fun i c => s i c.1 where
  mul_self i := Subtype.ext (NatTrans.ext (funext fun a => CategoryOfElements.ext _ _ _
    (congrArg (fun γ : Q.baseCenter => γ.1.app a.1) (hF.mul_self i))))
  isDoubleCover i := (hF.isDoubleCover i).elements G (h i)
  map_eq h y t := hF.map_eq h y.1 t
  map_section ψ i := hF.map_section ψ.1 i
  existsUnique_map φ h := existsUnique_elementsPullback κ G (hF.existsUnique_map φ.1 h)
  exists_map y t := by
    obtain ⟨c, m, hm⟩ := hF.exists_map y.1 t
    obtain ⟨b, ψ, n, hn⟩ := exists_elementsPullback_hom κ G m
    refine ⟨b, n, fun i => Eq.trans ?_ (hm i)⟩
    exact (congrArg ((F i).map n.1) (hF.map_section ψ i).symm).trans
      ((Functor.map_comp_apply (F i) (κ.map ψ) n.1 _).symm.trans
        (congrArg (fun g => (F i).map g (s i c)) hn))

/-- Sign covers with an equivalence before them are sign covers. -/
theorem IsSignCover.precomp {C' : ClassicalPrestack k} (hF : IsSignCover β F κ s)
    (E : C'.toBasedCategory ⥤ᵇ C.toBasedCategory)
    (hE : ∀ a b : C'.obj, Function.Bijective (E.map : (a ⟶ b) → _)) (hE' : ∀ c, ∃ a, E.obj a = c) :
    IsSignCover β F (E.comp κ) fun i a => s i (E.obj a) where
  mul_self := hF.mul_self
  isDoubleCover := hF.isDoubleCover
  map_eq := hF.map_eq
  map_section ψ := hF.map_section (E.map ψ)
  existsUnique_map {a b} φ h := (Function.bijective_iff_existsUnique (E.map : (a ⟶ b) → _)).1
    (hE a b) (hF.existsUnique_map φ h).choose |>.imp fun ψ hψ => by
      obtain ⟨h₁, h₂⟩ := (hF.existsUnique_map φ h).choose_spec
      exact ⟨(congrArg κ.map hψ.1).trans h₁, fun ψ' h' => hψ.2 ψ' (h₂ _ h')⟩
  exists_map y t := by
    obtain ⟨c, m, hm⟩ := hF.exists_map y t
    obtain ⟨a, rfl⟩ := hE' c
    exact ⟨a, m, hm⟩

end SatakeTheory

end
