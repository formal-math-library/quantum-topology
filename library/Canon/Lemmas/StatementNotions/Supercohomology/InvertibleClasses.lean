import Canon.Lemmas.StatementNotions.Supercohomology.InvertibleContexts

/-!
# Classes of invertible objects

The invertible objects of a linear Gray category, up to equivalence, are the morphisms of a groupoid
whose objects are the vertices.

## Main definitions

* `StatementNotions.InvertibleClasses D`: this groupoid.
* `StatementNotions.InvertibleClasses.map`: the functor of a strict functor.
-/

universe w u

open CategoryTheory Bicategory HigherFusion

namespace StatementNotions

open FurtherProofs CoherentSections
open FurtherProofs.MultifusionClassification (IsInvertible)

variable {k : Type w} [Field k] {ι : Type} {D D' D'' : LinearGrayCat.{w, u} k ι} {i j l : ι}

theorem isInvertible_unit (i : ι) : IsInvertible (D.unit i) :=
  ⟨D.unit i, eqToHom (D.unit_tensor _), eqToHom (D.unit_tensor _).symm, isEquivalence_eqToHom _,
    isEquivalence_eqToHom _⟩

theorem isInvertible_tensor {x : D.hom i j} {y : D.hom j l} (hx : IsInvertible x)
    (hy : IsInvertible y) : IsInvertible (D.tensor x y) := by
  obtain ⟨x', ev, coev, h₁, h₂⟩ := hx
  obtain ⟨y', ev', coev', h₃, h₄⟩ := hy
  refine ⟨D.tensor y' x', eqToHom (by simp only [D.tensor_assoc]) ≫
    ((D.left y').map _ _).obj (((D.right y).map _ _).obj ev) ≫
      eqToHom (by rw [D.unit_tensor]) ≫ ev', coev ≫ eqToHom (by rw [D.unit_tensor]) ≫
    ((D.left x).map _ _).obj (((D.right x').map _ _).obj coev') ≫
      eqToHom (by simp only [D.tensor_assoc]), ?_, ?_⟩
  · exact (isEquivalence_eqToHom _).comp
      ((isEquivalence_map (D.left y') (isEquivalence_map (D.right y) h₁)).comp
        ((isEquivalence_eqToHom _).comp h₃))
  · exact h₂.comp ((isEquivalence_eqToHom _).comp
      ((isEquivalence_map (D.left x) (isEquivalence_map (D.right x') h₄)).comp
        (isEquivalence_eqToHom _)))

variable (D) in
/-- Invertible objects up to equivalence. -/
def invertibleSetoid (i j : ι) : Setoid {x : D.hom i j // IsInvertible x} where
  r x y := ∃ f : x.1 ⟶ y.1, Bicategory.IsEquivalence f
  iseqv :=
    { refl _ := ⟨𝟙 _, .id _⟩
      symm := fun ⟨f, g, ⟨e₁⟩, ⟨e₂⟩⟩ => ⟨g, f, ⟨e₂.symm⟩, ⟨e₁.symm⟩⟩
      trans := fun ⟨_, h⟩ ⟨_, h'⟩ => ⟨_, h.comp h'⟩ }

/-- The vertices of a linear Gray category as the objects of a groupoid. -/
def InvertibleClasses (_ : LinearGrayCat.{w, u} k ι) : Type := ι

namespace InvertibleClasses

instance : Category (InvertibleClasses D) where
  Hom i j := Quotient (invertibleSetoid D i j)
  id i := ⟦⟨D.unit i, isInvertible_unit i⟩⟧
  comp := Quotient.map₂ (fun x y => ⟨D.tensor x.1 y.1, isInvertible_tensor x.2 y.2⟩)
    fun x x' hx y y' hy => by
      obtain ⟨f, hf⟩ := hx
      obtain ⟨g, hg⟩ := hy
      exact ⟨((D.right y.1).map _ _).obj f ≫ ((D.left x'.1).map _ _).obj g,
        (isEquivalence_map _ hf).comp (isEquivalence_map _ hg)⟩
  id_comp := Quotient.ind fun x => congrArg _ (Subtype.ext (D.unit_tensor x.1))
  comp_id := Quotient.ind fun x => congrArg _ (Subtype.ext (D.tensor_unit x.1))
  assoc := Quotient.ind fun x => Quotient.ind fun y => Quotient.ind fun z =>
    congrArg _ (Subtype.ext (D.tensor_assoc x.1 y.1 z.1))

/-- The class of an invertible object. -/
def mk {x : D.hom i j} (hx : IsInvertible x) : @Quiver.Hom (InvertibleClasses D) _ i j :=
  Quotient.mk (invertibleSetoid D i j) ⟨x, hx⟩

theorem mk_eq_mk_iff {x y : D.hom i j} {hx : IsInvertible x} {hy : IsInvertible y} :
    mk hx = mk hy ↔ ∃ f : x ⟶ y, Bicategory.IsEquivalence f :=
  Quotient.eq (r := invertibleSetoid D i j)

instance {i j : InvertibleClasses D} (f : i ⟶ j) : IsIso f := by
  obtain ⟨x, y, ev, coev, hev, hcoev⟩ := f
  obtain ⟨s, ⟨e₁⟩, ⟨e₂⟩⟩ := id hev
  obtain ⟨r, ⟨e₃⟩, ⟨e₄⟩⟩ := id hcoev
  have hr : Bicategory.IsEquivalence r := ⟨coev, ⟨e₄.symm⟩, ⟨e₃.symm⟩⟩
  exact ⟨mk ⟨x, r, s, hr, ⟨ev, ⟨e₂.symm⟩, ⟨e₁.symm⟩⟩⟩, mk_eq_mk_iff.2 ⟨r, hr⟩,
    mk_eq_mk_iff.2 ⟨ev, hev⟩⟩

/-- The functor of a strict functor. -/
def map (Φ : D ⟶ D') : InvertibleClasses D ⥤ InvertibleClasses D' where
  obj i := i
  map {i j} := Quotient.map (fun x => ⟨Φ.obj i j x.1, x.2.map Φ⟩) fun x y h => by
    obtain ⟨f, hf⟩ := h
    exact ⟨((Φ.fn i j).map _ _).obj f, isEquivalence_map _ hf⟩
  map_id i := congrArg _ (Subtype.ext (Φ.obj_unit i))
  map_comp := Quotient.ind fun x => Quotient.ind fun y =>
    congrArg _ (Subtype.ext (Φ.obj_tensor x.1 y.1))

/-- Endomorphisms `κ i` of all vertices *are signs* if each of them is the only one which is not the
identity. -/
def AreSigns (κ : ∀ i : InvertibleClasses D, i ⟶ i) : Prop :=
  ∀ i, κ i ≠ 𝟙 i ∧ ∀ f : i ⟶ i, f = 𝟙 i ∨ f = κ i

/-- The powers of an endomorphism of order two. -/
def power {i : InvertibleClasses D} (κ : i ⟶ i) (s : ZMod 2) : i ⟶ i :=
  if s = 0 then 𝟙 i else κ

namespace AreSigns

variable {κ : ∀ i : InvertibleClasses D, i ⟶ i} (h : AreSigns κ) {i j : InvertibleClasses D}

include h

theorem comp_self (i : InvertibleClasses D) : κ i ≫ κ i = 𝟙 i := by
  refine ((h i).2 _).resolve_right fun e => (h i).1 ?_
  rw [← cancel_epi (κ i), e, Category.comp_id]

theorem comm (f : i ⟶ j) : κ i ≫ f = f ≫ κ j := by
  have e : inv f ≫ κ i ≫ f = κ j := by
    refine ((h j).2 _).resolve_left fun e => (h i).1 ?_
    rw [IsIso.inv_comp_eq, Category.comp_id] at e
    rw [← cancel_mono f, e, Category.id_comp]
  rwa [IsIso.inv_comp_eq] at e

theorem power_add (s t : ZMod 2) : power (κ i) (s + t) = power (κ i) s ≫ power (κ i) t := by
  have e := h.comp_self i
  fin_cases s <;> fin_cases t
  exacts [(Category.comp_id _).symm, (Category.id_comp _).symm, (Category.comp_id _).symm, e.symm]

theorem power_comm (s : ZMod 2) (f : i ⟶ j) : power (κ i) s ≫ f = f ≫ power (κ j) s := by
  unfold power
  split
  exacts [(Category.id_comp f).trans (Category.comp_id f).symm, h.comm f]

theorem power_injective (i : InvertibleClasses D) : (power (κ i)).Injective := by
  have e := (h i).1
  intro s t hst
  fin_cases s <;> fin_cases t
  exacts [rfl, (e hst.symm).elim, (e hst).elim, rfl]

theorem existsUnique_power (f g : i ⟶ j) : ∃! s, f ≫ power (κ j) s = g := by
  have e : ∃ s, power (κ j) s = inv f ≫ g :=
    ((h j).2 (inv f ≫ g)).elim (fun e => ⟨0, e.symm⟩) fun e => ⟨1, e.symm⟩
  obtain ⟨s, hs⟩ := e
  refine ⟨s, (IsIso.eq_inv_comp f).1 hs, fun t ht => h.power_injective j ?_⟩
  exact ((IsIso.eq_inv_comp f).2 ht).trans hs.symm

end AreSigns

end InvertibleClasses

/-- *Coherent classes* of invertible objects: one for each pair of vertices, respected by the tensor
product. -/
@[ext]
structure ObjectClasses (D : LinearGrayCat.{w, u} k ι) where
  /-- The classes. -/
  cls (i j : InvertibleClasses D) : i ⟶ j
  cls_comp (i j l : InvertibleClasses D) : cls i j ≫ cls j l = cls i l

namespace ObjectClasses

open InvertibleClasses

/-- The coherent classes with given ones at one vertex. -/
noncomputable def ofVertex (o : InvertibleClasses D) (f : ∀ i, o ⟶ i) : ObjectClasses D where
  cls i j := inv (f i) ≫ f j
  cls_comp i j l := by simp

theorem nonempty_of_invertible (h : ∀ i j, ∃ x : D.hom i j, IsInvertible x) :
    Nonempty (ObjectClasses D) := by
  by_cases hι : Nonempty ι
  · obtain ⟨o⟩ := hι
    choose x hx using h o
    exact ⟨ofVertex o fun i => InvertibleClasses.mk (hx i)⟩
  · exact ⟨⟨fun i => (hι ⟨i⟩).elim, fun i => (hι ⟨i⟩).elim⟩⟩

/-- The images under a strict functor. -/
def map (Φ : D ⟶ D') (c : ObjectClasses D) : ObjectClasses D' where
  cls i j := (InvertibleClasses.map Φ).map (c.cls i j)
  cls_comp i j l := ((InvertibleClasses.map Φ).map_comp _ _).symm.trans
    (congrArg (InvertibleClasses.map Φ).map (c.cls_comp i j l))

section

variable {κ : ∀ i : InvertibleClasses D, i ⟶ i} (h : AreSigns κ)

include h in
theorem cls_comp_power (c : ObjectClasses D) (i j l : InvertibleClasses D) (s t : ZMod 2) :
    (c.cls i j ≫ power (κ j) s) ≫ c.cls j l ≫ power (κ l) t = c.cls i l ≫ power (κ l) (s + t) := by
  rw [Category.assoc, ← Category.assoc (power _ _), h.power_comm, Category.assoc, ← h.power_add,
    ← Category.assoc, c.cls_comp]

/-- The classes multiplied by signs. -/
def shift (z : ι → ι → ZMod 2) (hz : ∀ i j l, z i j + z j l = z i l) (c : ObjectClasses D) :
    ObjectClasses D where
  cls i j := c.cls i j ≫ power (κ j) (z i j)
  cls_comp i j l :=
    (cls_comp_power h c i j l _ _).trans (congrArg (fun s => _ ≫ power _ s) (hz i j l))

theorem exists_shift (c c' : ObjectClasses D) : ∃ z, ∃ hz, shift h z hz c = c' := by
  choose z hz using fun i j => (h.existsUnique_power (c.cls i j) (c'.cls i j)).exists
  refine ⟨z, fun (i j l : InvertibleClasses D) => ?_,
    ObjectClasses.ext (funext fun i => funext (hz i))⟩
  refine (h.existsUnique_power (c.cls i l) (c'.cls i l)).unique ?_ (hz i l)
  rw [← c'.cls_comp i j l, ← hz, ← hz]
  exact (cls_comp_power h c i j l _ _).symm

end

end ObjectClasses

end StatementNotions
