import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ElementsPrestack
import Canon.Lemmas.InfinityCat.ElementsPairPullback
import Canon.Lemmas.LanglandsTheory.Tori.BunPicard.FibreEquivalence
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.JointPoints

/-!
# Points with elements whose morphisms are families

Morphisms of points with elements are families of morphisms of their images with elements when this
holds for the points and elements are given by their images.

## Main definitions and results

* `SatakeTheory.elementsTransport`: morphisms of prestacks on points with elements.
* `SatakeTheory.bijective_map_elementsTransport`, `SatakeTheory.exists_hom_elementsTransport`: fully
  faithful ones, and the points with elements that are reached.
* `SatakeTheory.IsJoint.elements`: morphisms of points with elements.
* `SatakeTheory.isJoint_of_subtype`: families indexed by all elements of a set.
* `SatakeTheory.IsJoint.comp`: fully faithful morphisms after a family.
-/

universe u v

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

variable {k : Type u} [CommRing k]

/-- **A morphism of prestacks on points with elements**, by a map of elements. -/
def elementsTransport {Q P : ClassicalPrestack k} (T : Q.toBasedCategory ⥤ᵇ P.toBasedCategory)
    {G : Q.obj ⥤ Type u} {K : P.obj ⥤ Type u} (θ : G ⟶ T.toFunctor ⋙ K) :
    (elementsPrestack Q G).toBasedCategory ⥤ᵇ (elementsPrestack P K).toBasedCategory where
  toFunctor := CategoryOfElements.map θ ⋙ InfinityCat.elementsBaseMap T.toFunctor K
  w := congrArg (CategoryOfElements.π G ⋙ ·) T.w

/-- The point under the image of a point with an element. -/
theorem obj_elementsTransport_fst {Q P : ClassicalPrestack k}
    (T : Q.toBasedCategory ⥤ᵇ P.toBasedCategory) {G : Q.obj ⥤ Type u} {K : P.obj ⥤ Type u}
    (θ : G ⟶ T.toFunctor ⋙ K) (b : (elementsPrestack Q G).obj) :
    ((elementsTransport T θ).obj b).1 = T.obj b.1 :=
  rfl

section Transport

variable {Q P : ClassicalPrestack k} {T : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {G : Q.obj ⥤ Type u} {K : P.obj ⥤ Type u} (θ : G ⟶ T.toFunctor ⋙ K)

/-- **Points with elements have the maps of their images** when points do and elements are given by
their images. -/
theorem bijective_map_elementsTransport (hT : ∀ a b, Function.Bijective (T.map : (a ⟶ b) → _))
    (hθ : ∀ a, Function.Injective (θ.app a)) (a b : (elementsPrestack Q G).obj) :
    Function.Bijective ((elementsTransport T θ).map : (a ⟶ b) → _) := by
  refine ⟨fun f g h => CategoryOfElements.ext _ _ _ ((hT _ _).1 (congrArg Subtype.val h)),
    fun g => ?_⟩
  obtain ⟨f, hf⟩ := (hT _ _).2 g.1
  refine ⟨CategoryOfElements.homMk a b f (hθ b.1 ?_), CategoryOfElements.ext _ _ _ hf⟩
  exact (NatTrans.naturality_apply θ f a.2).trans
    ((congrArg (fun m => K.map m (θ.app a.1 a.2)) hf).trans g.2)

/-- Elements of a point over one algebra with an image come from elements over it. -/
theorem exists_hom_elementsTransport (hθ : ∀ a, Function.Surjective (θ.app a)) {a : Q.obj}
    {y : (elementsPrestack P K).obj} {φ : T.obj a ⟶ y.1}
    (hφ : P.p.IsHomLift (𝟙 (P.p.obj y.1)) φ) :
    ∃ (s : G.obj a) (ψ : (elementsTransport T θ).obj ⟨a, s⟩ ⟶ y),
      (elementsPrestack P K).p.IsHomLift (𝟙 ((elementsPrestack P K).p.obj y)) ψ := by
  have := LanglandsTheory.BunPicard.isIso_of_isHomLift_id P φ (R := P.p.obj y.1)
  obtain ⟨s, hs⟩ := hθ a (K.map (inv φ) y.2)
  refine ⟨s, CategoryOfElements.homMk _ y φ ?_, ?_⟩
  · refine (congrArg (K.map φ) hs).trans ((Functor.map_comp_apply K _ _ _).symm.trans ?_)
    rw [IsIso.inv_hom_id, Functor.map_id_apply]
  · exact IsHomLift.of_fac' _ _ _ _ rfl (@IsHomLift.fac' _ _ _ _ P.p _ _ _ _ _ φ hφ)

end Transport

variable {ι : Type v} {Q : ClassicalPrestack k} {P : ι → ClassicalPrestack k}
  {T : ∀ i, Q.toBasedCategory ⥤ᵇ (P i).toBasedCategory} (hT : IsJoint T)

include hT

/-- **Morphisms of points with elements are families** when morphisms of the points are and elements
are given by their images. -/
theorem IsJoint.elements {G : Q.obj ⥤ Type u} {K : ∀ i, (P i).obj ⥤ Type u}
    (θ : ∀ i, G ⟶ (T i).toFunctor ⋙ K i)
    (hθ : ∀ a, Function.Injective fun (s : G.obj a) i => (θ i).app a s) :
    IsJoint fun i => elementsTransport (T i) (θ i) := fun a b φ g hg => by
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := hT (a := a.1) (b := b.1) φ (fun i => (g i).1) hg
  refine ⟨CategoryOfElements.homMk a b f (hθ b.1 (funext fun i => ?_)), ⟨hf, fun i =>
    CategoryOfElements.ext _ _ _ (hf' i)⟩, fun f' ⟨h, h'⟩ => CategoryOfElements.ext _ _ _
      (hu f'.1 ⟨h, fun i => congrArg Subtype.val (h' i)⟩)⟩
  refine (NatTrans.naturality_apply (θ i) f a.2).trans ?_
  exact (congrArg (fun m => (K i).map m ((θ i).app a.1 a.2)) (hf' i)).trans (g i).2

omit hT in
/-- Families indexed by all elements of a set. -/
theorem isJoint_of_subtype {S : Set ι} (hS : ∀ i, i ∈ S) (h : IsJoint fun i : S => T i.1) :
    IsJoint T := fun a b φ g hg => by
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := h φ (fun i => g i.1) fun i => hg i.1
  exact ⟨f, ⟨hf, fun i => hf' ⟨i, hS i⟩⟩, fun f' h' => hu f' ⟨h'.1, fun i => h'.2 i.1⟩⟩

/-- Fully faithful morphisms after a family whose morphisms are joint. -/
theorem IsJoint.comp {S : ι → ClassicalPrestack k}
    (F : ∀ i, (P i).toBasedCategory ⥤ᵇ (S i).toBasedCategory)
    (hF : ∀ i a b, Function.Bijective ((F i).map : (a ⟶ b) → _)) :
    IsJoint fun i => (T i).comp (F i) := fun a b φ g hg => by
  choose m hm using fun i => (hF i _ _).2 (g i)
  have h (i) : (P i).p.map (m i) = imageMap (T i) φ := by
    have := (map_p_map (F i) (m i)).symm.trans ((congrArg (S i).p.map (hm i)).trans (hg i))
    refine (cancel_epi (eqToHom ((F i).w_obj ((T i).obj a)))).1
      ((cancel_mono (eqToHom ((F i).w_obj ((T i).obj b)).symm)).1 ?_)
    simp only [imageMap, Category.assoc, eqToHom_trans, eqToHom_trans_assoc] at this ⊢
    exact this
  obtain ⟨f, ⟨hf, hf'⟩, hu⟩ := hT φ m h
  exact ⟨f, ⟨hf, fun i => (congrArg (F i).map (hf' i)).trans (hm i)⟩, fun f' ⟨h, h'⟩ =>
    hu f' ⟨h, fun i => (hF i _ _).1 ((h' i).trans (hm i).symm)⟩⟩

end SatakeTheory

end
