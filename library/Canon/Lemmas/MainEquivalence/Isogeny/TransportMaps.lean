import Canon.Lemmas.LanglandsTheory.Hecke.TransportAlong

/-!
# Maps out of images along maps of operations

In a category cofibred in groupoids over operations and algebras, a map of operations moves the
objects over its source by chosen images.  A morphism out of an image is determined by its composite
with the map to the image, and every morphism over the map of operations is such a composite.

## Main results

* `MainEquivalence.transportObj_hom_ext`, `MainEquivalence.exists_transportHom_comp_eq`
* `MainEquivalence.operationTransport_map_comp_eq`: compatible morphisms out of images.
-/

universe u v

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke

noncomputable section

namespace MainEquivalence

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{v} B] {C : Type (u + 1)}
  [Category.{u} C] {p : C ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  {ρ σ : B} {f : ρ ⟶ σ}

section

variable {a : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber ρ}
  {b : (p ⋙ CategoryTheory.Prod.fst _ _).Fiber σ}

include hfac

/-- Morphisms out of an image are determined on the object. -/
theorem transportObj_hom_ext {m m' : transportObj p hlift f a ⟶ b}
    (h : transportHom p hlift f a ≫ m.1 = transportHom p hlift f a ≫ m'.1) : m = m' := by
  refine Subtype.ext (hom_ext_of_comp hfac (transportHom p hlift f a) (Prod.ext
    ((fiber_map_fst p m).trans (fiber_map_fst p m').symm) ?_) h)
  have e := congrArg (fun x => (p.map x).2) h
  simp only [p.map_comp, map_transportHom] at e
  exact (cancel_epi _).1 e

omit hfac in
/-- Composites with a morphism out of an image are over the map of operations. -/
theorem fst_map_transportHom_comp (m : transportObj p hlift f a ⟶ b) :
    (p.map (transportHom p hlift f a ≫ m.1)).1 = eqToHom a.2 ≫ f ≫ eqToHom b.2.symm := by
  rw [p.map_comp, map_transportHom]
  refine (congrArg (_ ≫ ·) (fiber_map_fst p m)).trans ?_
  simp

omit hfac in
/-- Composites with an isomorphism out of an image are over isomorphisms of algebras. -/
theorem isIso_snd_map_transportHom_comp (m : transportObj p hlift f a ≅ b) :
    IsIso (p.map (transportHom p hlift f a ≫ m.hom.1)).2 := by
  have : IsIso (p.map m.hom.1).2 := inferInstanceAs (IsIso ((Functor.Fiber.fiberInclusion ⋙ p ⋙
    CategoryTheory.Prod.snd _ _).map m.hom))
  rw [p.map_comp, map_transportHom]
  exact inferInstanceAs (IsIso (eqToHom (transportObj_snd p hlift f a) ≫ (p.map m.hom.1).2))

omit hfac in
variable {hlift} in
/-- A morphism out of an image is over an isomorphism of algebras with its composite. -/
theorem isIso_map_of_transportHom_comp {m : transportObj p hlift f a ⟶ b} {n : a.1 ⟶ b.1}
    (h : transportHom p hlift f a ≫ m.1 = n) [IsIso (p.map n).2] : IsIso (p.map m.1).2 := by
  have e : eqToHom (transportObj_snd p hlift f a) ≫ (p.map m.1).2 = (p.map n).2 := by
    rw [← h, p.map_comp, map_transportHom]
    rfl
  have : IsIso (eqToHom (transportObj_snd p hlift f a) ≫ (p.map m.1).2) := e ▸ inferInstance
  exact IsIso.of_isIso_comp_left (eqToHom (transportObj_snd p hlift f a)) _

/-- **Morphisms over a map of operations factor through the image.** -/
theorem exists_transportHom_comp_eq (n : a.1 ⟶ b.1)
    (hn : (p.map n).1 = eqToHom a.2 ≫ f ≫ eqToHom b.2.symm) :
    ∃ m : transportObj p hlift f a ⟶ b, transportHom p hlift f a ≫ m.1 = n := by
  obtain ⟨χ, ⟨hχ, h⟩, -⟩ := hfac (transportHom p hlift f a) n
    (Prod.mkHom (eqToHom ((transportObj p hlift f a).2.trans b.2.symm))
      (eqToHom (transportObj_snd p hlift f a).symm ≫ (p.map n).2)) (by
      rw [map_transportHom]
      refine Prod.ext ?_ ?_
      · simp [hn]
      · simp)
  exact ⟨⟨χ, IsHomLift.of_fac' _ _ _ (transportObj p hlift f a).2 b.2
    ((congrArg Prod.fst hχ).trans (by simp))⟩, h⟩

end

variable {hlift hfac} in
/-- A morphism over an operation that relates morphisms over isomorphisms of algebras is an
isomorphism. -/
theorem isIso_of_comp_eq {a b : (operationFibre p hlift hfac ρ).obj} (w : a ⟶ b) {d : C}
    {m : b.1 ⟶ d} {n : a.1 ⟶ d} (h : w.1 ≫ m = n) (hm : IsIso (p.map m).2)
    (hn : IsIso (p.map n).2) : IsIso w.1 := by
  let D := operationFibre p hlift hfac ρ
  have : IsIso (D.p.map w) := by
    have e : (p.map w.1).2 ≫ (p.map m).2 = (p.map n).2 := by
      rw [← h, p.map_comp]
      rfl
    have : IsIso ((p.map w.1).2 ≫ (p.map m).2) := e ▸ hn
    exact IsIso.of_isIso_comp_right (p.map w.1).2 (p.map m).2
  have := D.isStronglyCocartesian w
  have := Functor.IsStronglyCocartesian.isIso_of_base_isIso D.p (D.p.map w) w
  exact ⟨(inv w).1, congrArg Subtype.val (IsIso.hom_inv_id w),
    congrArg Subtype.val (IsIso.inv_hom_id w)⟩

variable {hlift hfac} {a a' : (operationFibre p hlift hfac ρ).obj}
  {b b' : (operationFibre p hlift hfac σ).obj} {l : a ⟶ a'}
  {t : (operationTransport p hlift hfac f).obj a ⟶ b}
  {t' : (operationTransport p hlift hfac f).obj a' ⟶ b'} {n : a.1 ⟶ b.1} {n' : a'.1 ⟶ b'.1}
  (ht : transportHom p hlift f a ≫ t.1 = n) (ht' : transportHom p hlift f a' ≫ t'.1 = n')

include ht'

/-- The composite of a morphism of images with a morphism out of its target. -/
theorem transportHom_comp_map_comp :
    transportHom p hlift f a ≫ ((operationTransport p hlift hfac f).map l ≫ t').1 = l.1 ≫ n' :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ t'.1)
    (existsUnique_transportMap p hlift hfac f l).choose_spec.1.2).trans
      ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) ht')))

/-- The composites with compatible morphisms out of images are compatible. -/
theorem comp_transportHom_comp_eq {z : b ⟶ b'}
    (h : (operationTransport p hlift hfac f).map l ≫ t' = t ≫ z) :
    l.1 ≫ n' = (transportHom p hlift f a ≫ t.1) ≫ z.1 :=
  (transportHom_comp_map_comp ht').symm.trans ((congrArg (fun x : transportObj p hlift f a ⟶ b' =>
    transportHom p hlift f a ≫ x.1) h).trans (Category.assoc _ _ _).symm)

include ht

/-- Morphisms out of images commute with those of the objects. -/
theorem operationTransport_map_comp_eq {z : b ⟶ b'} (h : l.1 ≫ n' = n ≫ z.1) :
    (operationTransport p hlift hfac f).map l ≫ t' = t ≫ z :=
  transportObj_hom_ext hlift hfac ((transportHom_comp_map_comp ht').trans
    (h.trans ((congrArg (· ≫ z.1) ht.symm).trans (Category.assoc _ _ _))))

end MainEquivalence
