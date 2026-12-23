import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.TransportCalculus
import Canon.Lemmas.MainEquivalence.Isogeny.Proofs.PulledGlobalValues
import Canon.Lemmas.MainEquivalence.Isogeny.TransportMaps

/-!
# Images along composites of maps of operations

In a category cofibred in groupoids over operations and algebras, images along composites of maps of
operations are images of images.  Functors over operations and algebras are compatible with this.

## Main definitions and results

* `MainEquivalence.PointArrows.transportComp`: images of images.
* `MainEquivalence.PointArrows.transportAlong_comp`: functors over operations.
-/

universe u

open CategoryTheory DerivedGeometry LanglandsSpectral LanglandsTheory.Hecke

noncomputable section

namespace MainEquivalence.PointArrows

/-- Two ways around squares. -/
private theorem comp_eq_of_images {D : Type*} [Category* D] {x y z w u v u' v' : D} {t : x ⟶ y}
    {i : y ⟶ z} {j : z ⟶ w} {a : y ⟶ v} {s : x ⟶ u} {s' : u ⟶ v} {n : v ⟶ v'} {m : u ⟶ u'}
    {s'' : u' ⟶ v'} {l : v' ⟶ w} {r : x ⟶ z} {r' : x ⟶ u'} {r'' : u' ⟶ w} (h₁ : t ≫ i = r)
    (h₂ : r ≫ j = r' ≫ r'') (h₃ : t ≫ a = s ≫ s') (h₄ : s' ≫ n = m ≫ s'') (h₅ : s ≫ m = r')
    (h₆ : s'' ≫ l = r'') : t ≫ i ≫ j = t ≫ a ≫ n ≫ l := by
  rw [← Category.assoc, h₁, h₂, ← h₅, ← h₆, ← Category.assoc t a, h₃, Category.assoc,
    Category.assoc, ← Category.assoc s' n, h₄, Category.assoc]

variable {k : Type u} [CommRing k] {B : Type (u + 1)} [Category.{0} B] {C C' : Type (u + 1)}
  [Category.{u} C] [Category.{u} C'] {p : C ⥤ B × CommAlgCat.{u} k}
  {p' : C' ⥤ B × CommAlgCat.{u} k}
  (hlift : ∀ (a : C) {d : B × CommAlgCat.{u} k} (f : p.obj a ⟶ d),
    ∃ (b : C) (φ : a ⟶ b), p.IsHomLift f φ)
  (hfac : ∀ {a b c : C} (φ : a ⟶ b) (g : a ⟶ c) (w : p.obj b ⟶ p.obj c),
    p.map φ ≫ w = p.map g → ∃! χ : b ⟶ c, p.map χ = w ∧ φ ≫ χ = g)
  (hlift' : ∀ (a : C') {d : B × CommAlgCat.{u} k} (f : p'.obj a ⟶ d),
    ∃ (b : C') (φ : a ⟶ b), p'.IsHomLift f φ)
  (hfac' : ∀ {a b c : C'} (φ : a ⟶ b) (g : a ⟶ c) (w : p'.obj b ⟶ p'.obj c),
    p'.map φ ≫ w = p'.map g → ∃! χ : b ⟶ c, p'.map χ = w ∧ φ ≫ χ = g)
  {ρ σ τ : B} (f : ρ ⟶ σ) (g : σ ⟶ τ)

/-- **Images of images** are images along the composite, over the algebras. -/
def transportComp : (operationTransport p hlift hfac f).comp (operationTransport p hlift hfac g) ≅
    operationTransport p hlift hfac (f ≫ g) :=
  BasedNatIso.mkNatIso (transportCompIso p hlift hfac f g) fun a => IsHomLift.of_fac' _ _ _
    (BasedFunctor.w_obj ((operationTransport p hlift hfac f).comp
      (operationTransport p hlift hfac g)) a)
    (BasedFunctor.w_obj (operationTransport p hlift hfac (f ≫ g)) a)
    ((map_transportCompIso_hom p hlift hfac f g a).trans (by simp))

/-- The map to the image along a composite is the map to the image of the image. -/
theorem transportHom_comp_transportComp (a : (operationFibre p hlift hfac ρ).obj) :
    transportHom p hlift (f ≫ g) a ≫ ((transportComp hlift hfac f g).inv.app a).1 =
      transportHom p hlift f a ≫ transportHom p hlift g (transportObj p hlift f a) := by
  let i := transportCompIso p hlift hfac f g
  have h : (transportHom p hlift f a ≫ transportHom p hlift g (transportObj p hlift f a)) ≫
      (i.hom.app a).1 = transportHom p hlift (f ≫ g) a := by
    unfold i transportCompIso
    exact (existsUnique_transportCompMap p hlift hfac f g a).choose_spec.1.2
  exact (congrArg (· ≫ (i.inv.app a).1) h.symm).trans ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (congrArg Subtype.val (i.hom_inv_id_app a))).trans (Category.comp_id _)))

/-- **Functors over operations are compatible with images of images.** -/
theorem transportAlong_comp (R : C ⥤ C') (hR : R ⋙ p' = p)
    (a : (operationFibre p hlift hfac ρ).obj) :
    (transportAlong hlift hfac hlift' hfac' R hR (f ≫ g)).inv.app a ≫
        (fibreFunctor R (𝟭 _) hR hlift hfac hlift' hfac' τ).map
          ((transportComp hlift hfac f g).inv.app a) =
      (transportComp hlift' hfac' f g).inv.app (fibreObj R (𝟭 _) hR a) ≫
        (operationTransport p' hlift' hfac' g).map
          ((transportAlong hlift hfac hlift' hfac' R hR f).inv.app a) ≫
            (transportAlong hlift hfac hlift' hfac' R hR g).inv.app (transportObj p hlift f a) :=
  transportObj_hom_ext hlift' hfac' (f := f ≫ g) (a := fibreObj R (𝟭 _) hR a) (comp_eq_of_images
    (transportHom_comp_transportAlong hlift hfac hlift' hfac' R hR (f ≫ g) a)
    ((R.map_comp _ _).symm.trans ((congrArg R.map (transportHom_comp_transportComp hlift hfac f g
      a)).trans (R.map_comp _ _)))
    (transportHom_comp_transportComp hlift' hfac' f g (fibreObj R (𝟭 _) hR a))
    (existsUnique_transportMap p' hlift' hfac' g
      ((transportAlong hlift hfac hlift' hfac' R hR f).inv.app a)).choose_spec.1.2
    (transportHom_comp_transportAlong hlift hfac hlift' hfac' R hR f a)
    (transportHom_comp_transportAlong hlift hfac hlift' hfac' R hR g (transportObj p hlift f a)))

end MainEquivalence.PointArrows
