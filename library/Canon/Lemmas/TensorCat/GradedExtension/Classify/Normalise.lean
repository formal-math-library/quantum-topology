/-
Charts normalised at the identity.
-/
import Canon.Lemmas.CategoryTheory.MonoidalLineatorIso
import Canon.Lemmas.TensorCat.GradedExtension.Classify.FromData
import Canon.Lemmas.TensorCat.GradedExtension.Classify.ChartTransport

/-!
# Normalised charts

A chart over based data identifies the category of the identity, which is `C`, with the trivial
component compatibly with the tensor product; such an identification is isomorphic to the one of
the extension, so a chart can be carried to one that is the extension's own at the identity.

* `TensorCat.GradedExtension.exists_iso_unitMap`: an identification compatible with the tensor
  product is isomorphic to the one of the extension.
* `TensorCat.GradedExtension.Chart.exists_normalised`: normalised charts exist.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

open Loop

universe w t

namespace GradedExtension

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k}

section Unit

variable {G : Type t} [Group G] (E : GradedExtension C G)

/-- A fully faithful functor onto the trivial component compared with the tensor product as the
identification of `C` is, is isomorphic to it compatibly with the comparisons. -/
theorem exists_iso_unitMap (a : FinBimodCat.regular C ⟶ E.toBimod) [(intoTotal a).Full]
    [(intoTotal a).Faithful]
    (ha : ∀ x, E.grading.component 1 x ↔ (intoTotal a).essImage x)
    (κ : Comparison (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)) a a a)
    (h : Comparison.assocIso κ κ κ κ =
      BimodClass.leftUnitAssocIso (FinBimodCat.regular C)) :
    ∃ e : a ≅ E.unitMap, κ.transport e e e = E.unitComparison := by
  let Q : C.carrier ⥤ E.total.carrier := intoTotal a
  let κ' : ∀ x y : C.carrier, Q.obj (x ⊗ y) ≅ Q.obj x ⊗ Q.obj y := fun x y => κ.iso x y
  have natL : ∀ {x x' : C.carrier} (f : x ⟶ x') (y : C.carrier),
      Q.map (f ▷ y) ≫ (κ' x' y).hom = (κ' x y).hom ≫ Q.map f ▷ Q.obj y :=
    fun f y => κ.naturality_left f y
  have natR : ∀ (x : C.carrier) {y y' : C.carrier} (f : y ⟶ y'),
      Q.map (x ◁ f) ≫ (κ' x y').hom = (κ' x y).hom ≫ Q.obj x ◁ Q.map f :=
    fun x {_ _} f => κ.naturality_right x f
  have assoc : ∀ x y z : C.carrier,
      Q.map (α_ x y z).hom ≫ (κ' x (y ⊗ z)).hom ≫ Q.obj x ◁ (κ' y z).hom =
        (κ' (x ⊗ y) z).hom ≫ (κ' x y).hom ▷ Q.obj z ≫ (α_ _ _ _).hom := fun x y z => by
    have hm := Comparison.map_assocMap κ κ κ κ x y z
    rw [show Comparison.assocMap κ κ κ κ x y z = (α_ x y z :) from
      congrArg (fun α => α.iso x y z) h] at hm
    exact hm
  let l : ∀ c y : C.carrier, Q.obj (c ⊗ y) ≅ E.incl.obj c ⊗ Q.obj y := fun c y =>
    let y' : (FinBimodCat.regular C).carrier := y
    let i := asIso (leftLineator a c y')
    i
  obtain ⟨x₁, ⟨e₁⟩⟩ := (ha (𝟙_ E.total.carrier)).1
    (by
      have := E.grading.isClosedUnderIsomorphisms (1 : G)
      exact (E.grading.component 1).prop_of_iso (Functor.Monoidal.εIso E.incl).symm
        (E.ι.obj (𝟙_ C.carrier)).property)
  let x : C.carrier := x₁
  let j : 𝟙_ E.total.carrier ≅ Q.obj (𝟙_ C.carrier) :=
    e₁.symm ≪≫ Q.mapIso (λ_ x).symm ≪≫ κ' (𝟙_ _) x ≪≫ whiskerLeftIso _ e₁ ≪≫ ρ_ _
  obtain ⟨θ, hθ, hl⟩ := Functor.exists_iso_of_lineator E.incl Q κ' natL natR assoc l
    (fun f y => Functor.OplaxLeftLinear.δₗ_naturality_left a.toFunctor f y)
    (fun c {_ _} f => leftLineator_naturality a c f)
    (fun c c' y => Functor.OplaxLeftLinear.δₗ_associativity a.toFunctor c c' y)
    (fun d u v => κ.left d u v) j
  have hcancel : ∀ {X Y : E.total.carrier} (f g : X ⟶ Y),
      f ▷ Q.obj (𝟙_ C.carrier) = g ▷ Q.obj (𝟙_ C.carrier) → f = g := fun {X Y} f g hfg => by
    rw [← MonoidalCategory.whiskerRight_iff, ← cancel_mono (Y ◁ j.hom), ← whisker_exchange,
      ← whisker_exchange, hfg]
  have hr : ∀ u c : C.carrier,
      rightLineator a u c = (κ' u c).hom ≫ Q.obj u ◁ θ.hom.app c := fun u c => by
    have hb : Q.map (α_ u c (𝟙_ C.carrier)).hom ≫ (κ' u (c ⊗ 𝟙_ C.carrier)).hom ≫
        Q.obj u ◁ (l c (𝟙_ C.carrier)).hom =
      (κ' (u ⊗ c) (𝟙_ C.carrier)).hom ≫ rightLineator a u c ▷ Q.obj (𝟙_ C.carrier) ≫
        (α_ (Q.obj u) (E.incl.obj c) (Q.obj (𝟙_ C.carrier))).hom := κ.balancing u c (𝟙_ C.carrier)
    rw [hl, MonoidalCategory.whiskerLeft_comp, reassoc_of% assoc,
      ← associator_naturality_middle, cancel_epi, ← comp_whiskerRight_assoc] at hb
    exact (hcancel _ _ ((cancel_mono _).1 hb)).symm
  have hL : ∀ c y : C.carrier,
      (l c y).hom ≫ E.incl.obj c ◁ θ.hom.app y = θ.hom.app (c ⊗ y) ≫ δ E.incl c y := fun c y => by
    rw [← hθ c y, hl, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hR : ∀ y c : C.carrier, ((κ' y c).hom ≫ Q.obj y ◁ θ.hom.app c) ≫
      θ.hom.app y ▷ E.incl.obj c = θ.hom.app (y ⊗ c) ≫ δ E.incl y c := fun y c => by
    rw [← hθ y c, MonoidalCategory.tensorHom_def']
    simp only [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
  have hL' : ∀ c y : C.carrier,
      δ E.incl c y ≫ E.incl.obj c ◁ θ.inv.app y = θ.inv.app (c ⊗ y) ≫ (l c y).hom := fun c y => by
    rw [← cancel_epi (θ.hom.app (c ⊗ y)), Iso.hom_inv_id_app_assoc, ← Category.assoc, ← hL,
      Category.assoc, ← MonoidalCategory.whiskerLeft_comp, Iso.hom_inv_id_app,
      MonoidalCategory.whiskerLeft_id, Category.comp_id]
  have hR' : ∀ y c : C.carrier, δ E.incl y c ≫ θ.inv.app y ▷ E.incl.obj c =
      θ.inv.app (y ⊗ c) ≫ (κ' y c).hom ≫ Q.obj y ◁ θ.hom.app c := fun y c => by
    rw [← cancel_epi (θ.hom.app (y ⊗ c)), Iso.hom_inv_id_app_assoc, ← Category.assoc, ← hR,
      Category.assoc, ← comp_whiskerRight, Iso.hom_inv_id_app, id_whiskerRight, Category.comp_id]
  let e : a ≅ E.unitMap :=
    { hom := ⟨θ.hom,
        fun c y => (hL c y).trans (congrArg _ (E.leftLineator_unitMap c y).symm),
        fun y c => ((congrArg (fun t => t ≫ θ.hom.app y ▷ E.incl.obj c) (hr y c)).trans
          (hR y c)).trans (congrArg _ (E.rightLineator_unitMap y c).symm)⟩
      inv := ⟨θ.inv,
        fun c y => (congrArg (fun t => t ≫ E.incl.obj c ◁ θ.inv.app y)
          (E.leftLineator_unitMap c y)).trans (hL' c y),
        fun y c => ((congrArg (fun t => t ≫ θ.inv.app y ▷ E.incl.obj c)
          (E.rightLineator_unitMap y c)).trans (hR' y c)).trans
            (congrArg _ (hr y c).symm)⟩
      hom_inv_id := BimoduleFunctor.hom_ext θ.hom_inv_id
      inv_hom_id := BimoduleFunctor.hom_ext θ.inv_hom_id }
  have key : ∀ u v : C.carrier,
      θ.inv.app (u ⊗ v) ≫ (κ' u v).hom ≫ (θ.hom.app u ⊗ₘ θ.hom.app v) = δ E.incl u v :=
    fun u v => by
      rw [← cancel_mono (μ E.incl u v)]
      simp only [Category.assoc, hθ, Iso.inv_hom_id_app, Functor.Monoidal.δ_μ]
  exact ⟨e, Comparison.ext' key⟩

/-- An identification of a category equal to `C`, compared with the tensor product as that of
`C` is, is isomorphic to the identification of `C`. -/
theorem exists_iso_heq_unitMap {X : (brauerPicardClass k C).Obj}
    (hX : X = (brauerPicardClass k C).unit)
    {c : FinBimodCat.Composite ((brauerPicardClass k C).toBimod X)
      ((brauerPicardClass k C).toBimod X) ((brauerPicardClass k C).toBimod X)}
    (hc : HEq c (FinBimodCat.Composite.leftUnit (FinBimodCat.regular C)))
    (a : (brauerPicardClass k C).toBimod X ⟶ E.toBimod) [(intoTotal a).Full]
    [(intoTotal a).Faithful]
    (ha : ∀ x, E.grading.component 1 x ↔ (intoTotal a).essImage x) (κ : Comparison c a a a)
    (h : HEq (Comparison.assocIso κ κ κ κ)
      (BimodClass.leftUnitAssocIso (FinBimodCat.regular C))) :
    ∃ (a' : (brauerPicardClass k C).toBimod X ⟶ E.toBimod) (e : a ≅ a'),
      HEq a' E.unitMap ∧ HEq (κ.transport e e e) E.unitComparison := by
  subst hX
  obtain rfl := eq_of_heq hc
  obtain ⟨e, he⟩ := @exists_iso_unitMap _ _ _ _ _ E a ‹_› ‹_› ha κ (eq_of_heq h)
  exact ⟨E.unitMap, e, HEq.rfl, heq_of_eq he⟩

end Unit

namespace Chart

variable {G : Type w} [Group G] {E : GradedExtension C G}
  {D : (brauerPicardClass k C).NerveData (Loop G)}

/-- A chart over based data can be normalised at the identity. -/
theorem exists_normalised (hD : D.IsBasedAt (SingleObj.star _))
    (K : E.Chart Loop.degree D) :
    ∃ K' : E.Chart Loop.degree D,
      HEq (K'.map (𝟙 (SingleObj.star _))) E.unitMap ∧
        HEq (K'.cmp (Category.id_comp (𝟙 (SingleObj.star _)))) E.unitComparison := by
  classical
  let o : Loop G := SingleObj.star _
  let i : o ⟶ o := 𝟙 o
  obtain ⟨a', e, ha', he⟩ := E.exists_iso_heq_unitMap hD.obj_id hD.comp_id (K.map i)
    (fun x => by rw [show (1 : G) = degree i from rfl]; exact K.essImage i x)
    (K.cmp (Category.id_comp i))
    ((heq_of_eq (K.assoc_eq (Category.id_comp i) (Category.id_comp i) (Category.id_comp i)
      (Category.id_comp i))).trans hD.assoc_id)
  let P : (o ⟶ o) → Type _ := fun f =>
    Σ a : (brauerPicardClass k C).toBimod (D.obj f) ⟶ E.toBimod, K.map f ≅ a
  let W : ∀ f, P f := fun f => if h : f = i then h.symm ▸ ⟨a', e⟩ else ⟨K.map f, Iso.refl _⟩
  have hW : W i = ⟨a', e⟩ := dif_pos rfl
  refine ⟨K.transport (fun {_ _} f => (W f).1) (fun {_ _} f => (W f).2), ?_⟩
  change HEq (W i).1 _ ∧ HEq ((K.cmp (Category.id_comp i)).transport (W i).2 (W i).2 (W i).2) _
  exact hW ▸ ⟨ha', he⟩

end Chart

end GradedExtension

end TensorCat

end
