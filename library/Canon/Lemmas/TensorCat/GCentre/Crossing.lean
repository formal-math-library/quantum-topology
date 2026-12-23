import Canon.Lemmas.TensorCat.GCentre.Anchor
import Canon.Lemmas.TensorCat.GCentre.Hom

/-!
# Crossings of objects of the `G`-centre

A crossing of degree `g` of an object `A` of the `G`-centre is an object `B` of the centre with
isomorphisms `e_W : W ⊗ A ≅ B ⊗ W`, natural in `W` of degree `g`, that absorb the half-braidings
of `A` and of `B` when `W` is tensored with objects of degree `1`.

* `Grading.Crossing.IsOver c c' f h`: the morphism `h` of the crossings lies over `f`.
* `Grading.Crossing.lift`: with an anchor of degree `g`, exactly one morphism lies over each
  morphism.
-/

universe w w' v u

noncomputable section

namespace TensorCat.Grading

open CategoryTheory MonoidalCategory

variable {G : Type w'} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {γ : Grading G C}

/-- A crossing of degree `g` of an object `A` of the `G`-centre. -/
structure Crossing (γ : Grading G C) (g : G) (A : γ.GCentre) where
  /-- The crossed object. -/
  pt : γ.GCentre
  /-- The isomorphisms `W ⊗ A ≅ B ⊗ W` for `W` of degree `g`. -/
  e (W : C) (hW : γ.component g W) : W ⊗ A.1 ≅ pt.1 ⊗ W
  /-- The isomorphisms are natural. -/
  natural {W W' : C} (hW : γ.component g W) (hW' : γ.component g W') (f : W ⟶ W') :
    f ▷ A.1 ≫ (e W' hW').hom = (e W hW).hom ≫ pt.1 ◁ f
  /-- The isomorphism at `W ⊗ Y`, for `Y` of degree `1`. -/
  tensor_right (W Y : C) (hW : γ.component g W) (hY : γ.component 1 Y)
    (h : γ.component g (W ⊗ Y)) :
    (e (W ⊗ Y) h).hom = (α_ W Y A.1).hom ≫ W ◁ (A.2.β Y hY).inv ≫ (α_ W A.1 Y).inv ≫
      (e W hW).hom ▷ Y ≫ (α_ pt.1 W Y).hom
  /-- The isomorphism at `X ⊗ W`, for `X` of degree `1`. -/
  tensor_left (X W : C) (hX : γ.component 1 X) (hW : γ.component g W)
    (h : γ.component g (X ⊗ W)) :
    (e (X ⊗ W) h).hom = (α_ X W A.1).hom ≫ X ◁ (e W hW).hom ≫ (α_ X pt.1 W).inv ≫
      (pt.2.β X hX).inv ▷ W ≫ (α_ pt.1 X W).hom

namespace Crossing

variable {g : G} {A B E : γ.GCentre}

/-- The inverse isomorphisms are natural. -/
@[reassoc]
theorem inv_natural (c : Crossing γ g A) {W W' : C} (hW : γ.component g W)
    (hW' : γ.component g W') (f : W ⟶ W') :
    c.pt.1 ◁ f ≫ (c.e W' hW').inv = (c.e W hW).inv ≫ f ▷ A.1 := by
  rw [Iso.comp_inv_eq, Category.assoc, c.natural hW hW' f, Iso.inv_hom_id_assoc]

/-- A morphism `h` of the crossings lies over `f` when it carries the isomorphisms of the one
to those of the other. -/
def IsOver (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) (h : c.pt ⟶ c'.pt) : Prop :=
  ∀ W (hW : γ.component g W), (c.e W hW).hom ≫ h.f ▷ W = W ◁ f.f ≫ (c'.e W hW).hom

/-- The identity lies over the identity. -/
theorem isOver_id (c : Crossing γ g A) : c.IsOver c (𝟙 A) (𝟙 c.pt) := fun W hW => by simp

/-- A composite lies over the composite. -/
theorem IsOver.comp {c : Crossing γ g A} {c' : Crossing γ g B} {c'' : Crossing γ g E}
    {f : A ⟶ B} {f' : B ⟶ E} {h : c.pt ⟶ c'.pt} {h' : c'.pt ⟶ c''.pt} (H : c.IsOver c' f h)
    (H' : c'.IsOver c'' f' h') : c.IsOver c'' (f ≫ f') (h ≫ h') := fun W hW => by
  rw [GCentre.comp_f, comp_whiskerRight, reassoc_of% H W hW, H' W hW, GCentre.comp_f,
    MonoidalCategory.whiskerLeft_comp, Category.assoc]

/-- The inverse of an isomorphism over an isomorphism lies over the inverse. -/
theorem IsOver.inv {c : Crossing γ g A} {c' : Crossing γ g B} {f : A ≅ B} {h : c.pt ≅ c'.pt}
    (H : c.IsOver c' f.hom h.hom) : c'.IsOver c f.inv h.inv := fun W hW => by
  have : IsIso f.hom.f := ⟨⟨f.inv.f, GCentre.iso_hom_inv_f f, GCentre.iso_inv_hom_f f⟩⟩
  rw [← cancel_epi (W ◁ f.hom.f), ← reassoc_of% H W hW, ← comp_whiskerRight,
    GCentre.iso_hom_inv_f, id_whiskerRight, Category.comp_id,
    ← MonoidalCategory.whiskerLeft_comp_assoc, GCentre.iso_hom_inv_f,
    MonoidalCategory.whiskerLeft_id, Category.id_comp]

section Linear

variable [MonoidalPreadditive C] {k : Type w} [Field k] [Linear k C] [MonoidalLinear k C]

/-- A sum lies over the sum. -/
theorem IsOver.add {c : Crossing γ g A} {c' : Crossing γ g B} {f f' : A ⟶ B}
    {h h' : c.pt ⟶ c'.pt} (H : c.IsOver c' f h) (H' : c.IsOver c' f' h') :
    c.IsOver c' (f + f') (h + h') := fun W hW => by
  simp [H W hW, H' W hW]

/-- A scalar multiple lies over the scalar multiple. -/
theorem IsOver.smul {c : Crossing γ g A} {c' : Crossing γ g B} {f : A ⟶ B}
    {h : c.pt ⟶ c'.pt} (r : k) (H : c.IsOver c' f h) : c.IsOver c' (r • f) (r • h) :=
  fun W hW => by simp [H W hW]

variable (a : Anchor k γ g)

include a in
/-- A morphism out of a crossed object is determined by its composite with the isomorphism at
the anchor. -/
theorem hom_ext (c : Crossing γ g A) {Q : C} {h h' : c.pt.1 ⟶ Q}
    (H : (c.e a.V a.mem).hom ≫ h ▷ a.V = (c.e a.V a.mem).hom ≫ h' ▷ a.V) : h = h' :=
  a.eq_of_whiskerRight ((cancel_epi _).1 H)

include a in
/-- At most one morphism lies over a morphism. -/
theorem IsOver.unique {c : Crossing γ g A} {c' : Crossing γ g B} {f : A ⟶ B}
    {h h' : c.pt ⟶ c'.pt} (H : c.IsOver c' f h) (H' : c.IsOver c' f h') : h = h' :=
  GCentre.hom_ext (hom_ext a c ((H _ _).trans (H' _ _).symm))

/-- The underlying morphism of `lift`. -/
def liftHom (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) : c.pt.1 ⟶ c'.pt.1 :=
  a.restrict fun W hW => (c.e W hW).inv ≫ W ◁ f.f ≫ (c'.e W hW).hom

/-- The underlying morphism of `lift` carries the isomorphisms of the one crossing to those of
the other. -/
theorem e_liftHom (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) (W : C)
    (hW : γ.component g W) :
    (c.e W hW).hom ≫ liftHom a c c' f ▷ W = W ◁ f.f ≫ (c'.e W hW).hom := by
  rw [liftHom, ← a.eq_whiskerRight _ ?_ ?_ W hW]
  · simp
  · intro W W' hW hW' m
    rw [c.inv_natural_assoc hW hW' m, ← whisker_exchange_assoc, c'.natural hW hW' m]
    simp
  · intro W Y hW hY h
    have hf : Y ◁ f.f ≫ (B.2.β Y hY).inv = (A.2.β Y hY).inv ≫ f.f ▷ Y :=
      RelativeCenter.inv_comm (D := γ.component 1) f Y hY
    rw [Iso.inv_comp_eq, c.tensor_right W Y hW hY h, c'.tensor_right W Y hW hY h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, comp_whiskerRight, hom_inv_whiskerRight_assoc]
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, hf,
      MonoidalCategory.whiskerLeft_comp_assoc, associator_inv_naturality_middle_assoc]

/-- The morphism of crossings that lies over a morphism. -/
def lift (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) : c.pt ⟶ c'.pt :=
  ⟨liftHom a c c' f, fun X hX => by
    rw [← cancel_epi (c.pt.2.β X hX).inv, Iso.inv_hom_id_assoc]
    refine a.eq_of_whiskerRight ?_
    have hXW : γ.component g (X ⊗ a.V) := by simpa using γ.tensor_mem hX a.mem
    have h1 := e_liftHom a c c' f (X ⊗ a.V) hXW
    have h2 := e_liftHom a c c' f a.V a.mem
    rw [c.tensor_left X a.V hX a.mem hXW, c'.tensor_left X a.V hX a.mem hXW] at h1
    simp only [Category.assoc] at h1
    rw [associator_naturality_right_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ← h2,
      MonoidalCategory.whiskerLeft_comp_assoc, cancel_epi, cancel_epi] at h1
    rw [associator_inv_naturality_middle_assoc, cancel_epi,
      ← associator_naturality_left, ← cancel_mono (α_ c'.pt.1 X a.V).inv] at h1
    simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id] at h1
    simp only [comp_whiskerRight]
    rw [reassoc_of% h1, inv_hom_whiskerRight, Category.comp_id]⟩

/-- The morphism `lift` lies over its morphism. -/
theorem isOver_lift (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ⟶ B) :
    c.IsOver c' f (lift a c c' f) :=
  e_liftHom a c c' f

/-- A morphism over `f` is `lift f`. -/
theorem IsOver.eq_lift {c : Crossing γ g A} {c' : Crossing γ g B} {f : A ⟶ B}
    {h : c.pt ⟶ c'.pt} (H : c.IsOver c' f h) : h = lift a c c' f :=
  H.unique a (isOver_lift a c c' f)

/-- Crossings of isomorphic objects are isomorphic. -/
@[simps]
def liftIso (c : Crossing γ g A) (c' : Crossing γ g B) (f : A ≅ B) : c.pt ≅ c'.pt where
  hom := lift a c c' f.hom
  inv := lift a c' c f.inv
  hom_inv_id := ((isOver_lift a c c' f.hom).comp (isOver_lift a c' c f.inv)).unique a
    (by rw [f.hom_inv_id]; exact isOver_id c)
  inv_hom_id := ((isOver_lift a c' c f.inv).comp (isOver_lift a c c' f.hom)).unique a
    (by rw [f.inv_hom_id]; exact isOver_id c')

end Linear

end Crossing

end TensorCat.Grading
