/-
Fibre squares of categories over a base, in terms of the fibres.
-/
import Canon.FurtherNotions.LocalFields.FiberProduct
import Canon.ClassicalLanglands.AlgebraicStack

/-!
# Fibre squares in terms of the fibres

A square of categories over `𝒮` is a fibre square when the functor to the fibre product is an
equivalence.  For a square of categories fibred in groupoids this is unfolded here: a map is
determined by its two images, compatible maps come from a map, and two objects over the same object
`S` of the base, with an isomorphism between their images, come from an object over `S`.

## Main definitions and results

* `FurtherNotions.isoMk`: isomorphisms of a fibre product from their components.
* `FurtherNotions.mapFiberIso` and `FurtherNotions.squareIso`: the isomorphisms of a square on a fibre.
* `FurtherNotions.hom_ext_of_faithful`, `FurtherNotions.exists_map_eq_of_full` and
  `FurtherNotions.exists_fiber_iso`: the three parts of being a fibre square.
-/

universe v' u' v u

open CategoryTheory
open BasedFunctor.IsRepresentable (FiberProduct)

namespace FurtherNotions

variable {𝒮 : Type u} [Category.{v} 𝒮] {𝒵 𝒳 𝒴 ℬ : BasedCategory.{v', u'} 𝒮} {f : 𝒳 ⟶ ℬ}
  {g : 𝒴 ⟶ ℬ} {p : 𝒵 ⟶ 𝒳} {q : 𝒵 ⟶ 𝒴}

/-- Isomorphisms between the two components of two objects of a fibre product that correspond under
the isomorphisms of the objects give an isomorphism of the objects. -/
def isoMk {X Y : FiberProduct f g} (a : X.fst ≅ Y.fst) (b : X.snd ≅ Y.snd)
    (h : f.map a.hom ≫ Y.iso.hom = X.iso.hom ≫ g.map b.hom) : X ≅ Y where
  hom := ⟨(a.hom, b.hom), h⟩
  inv := ⟨(a.inv, b.inv), by
    rw [← cancel_epi (f.map a.hom), ← cancel_mono (g.map b.hom)]
    simp only [Category.assoc]
    rw [← Functor.map_comp, ← Functor.map_comp_assoc]
    simp [h]⟩
  hom_inv_id := Subtype.ext (Prod.ext a.hom_inv_id b.hom_inv_id)
  inv_hom_id := Subtype.ext (Prod.ext a.inv_hom_id b.inv_hom_id)

/-- An isomorphism over an identity is an isomorphism of the fibre. -/
def fiberIso {S : 𝒮} {a b : 𝒳.p.Fiber S} (k : a.1 ≅ b.1) (h : 𝒳.p.IsHomLift (𝟙 S) k.hom) :
    a ≅ b where
  hom := ⟨k.hom, h⟩
  inv := ⟨k.inv, IsHomLift.lift_id_inv 𝒳.p S k⟩
  hom_inv_id := Subtype.ext k.hom_inv_id
  inv_hom_id := Subtype.ext k.inv_hom_id

/-- An isomorphism of functors over the base, at an object over `S`. -/
def mapFiberIso {F G : 𝒳 ⟶ 𝒴} (α : F ≅ G) {S : 𝒮} (a : 𝒳.p.Fiber S) :
    (mapFiber F S).obj a ≅ (mapFiber G S).obj a where
  hom := ⟨α.hom.toNatTrans.app a.1, α.hom.isHomLift a.2⟩
  inv := ⟨α.inv.toNatTrans.app a.1, α.inv.isHomLift a.2⟩
  hom_inv_id := Subtype.ext (congrArg (fun β => β.toNatTrans.app a.1) α.hom_inv_id)
  inv_hom_id := Subtype.ext (congrArg (fun β => β.toNatTrans.app a.1) α.inv_hom_id)

variable (α : p ≫ f ≅ q ≫ g)

/-- The isomorphism of a square of categories over the base, at an object over `S`. -/
def squareIso {S : 𝒮} (c : 𝒵.p.Fiber S) :
    (mapFiber f S).obj ((mapFiber p S).obj c) ≅ (mapFiber g S).obj ((mapFiber q S).obj c) :=
  mapFiberIso α c

/-- In a fibre square, two maps with the same two images are equal. -/
theorem hom_ext_of_faithful [(toFiberProduct α).Faithful] {a b : 𝒵.obj} {φ ψ : a ⟶ b}
    (h₁ : p.map φ = p.map ψ) (h₂ : q.map φ = q.map ψ) : φ = ψ :=
  (toFiberProduct α).map_injective (Subtype.ext (Prod.ext h₁ h₂))

/-- In a fibre square, two maps with the same image in the base of the square are the images of a
map. -/
theorem exists_map_eq_of_full [(toFiberProduct α).Full] {a b : 𝒵.obj} (φ : p.obj a ⟶ p.obj b)
    (ψ : q.obj a ⟶ q.obj b)
    (h : f.map φ ≫ α.hom.toNatTrans.app b = α.hom.toNatTrans.app a ≫ g.map ψ) :
    ∃ χ : a ⟶ b, p.map χ = φ ∧ q.map χ = ψ := by
  obtain ⟨χ, hχ⟩ := (toFiberProduct α).map_surjective
    (⟨(φ, ψ), h⟩ : (toFiberProduct α).obj a ⟶ (toFiberProduct α).obj b)
  exact ⟨χ, congrArg (fun k : FiberProduct.Hom _ _ => k.fst) hχ,
    congrArg (fun k : FiberProduct.Hom _ _ => k.snd) hχ⟩

/-- In a fibre square, two objects over `S` with an isomorphism `φ` between their images are the
images of an object over `S`, and `φ` is then the isomorphism of the square. -/
theorem exists_fiber_iso [𝒵.p.IsFiberedInGroupoids] [(toFiberProduct α).EssSurj] {S : 𝒮}
    (a : 𝒳.p.Fiber S) (b : 𝒴.p.Fiber S) (φ : (mapFiber f S).obj a ≅ (mapFiber g S).obj b) :
    ∃ (c : 𝒵.p.Fiber S) (i : (mapFiber p S).obj c ≅ a) (j : (mapFiber q S).obj c ≅ b),
      (mapFiber f S).map i.hom ≫ φ.hom = (squareIso α c).hom ≫ (mapFiber g S).map j.hom := by
  obtain ⟨b, rfl⟩ := b
  obtain ⟨a, ha⟩ := a
  let k : f.obj a ≅ g.obj b := Functor.Fiber.fiberInclusion.mapIso φ
  have hk : ℬ.p.IsHomLift (𝟙 (𝒴.p.obj b)) k.hom := φ.hom.2
  have hk' : ℬ.p.IsHomLift (𝟙 (𝒴.p.obj b)) k.inv := φ.inv.2
  let X : FiberProduct f g := ⟨a, b, k, hk⟩
  let e := (toFiberProduct α).objObjPreimageIso X
  let c' := (toFiberProduct α).objPreimage X
  let i : p.obj c' ⟶ a := e.hom.fst
  let j : q.obj c' ⟶ b := e.hom.snd
  have : IsIso i := ⟨e.inv.fst, congrArg (fun k : FiberProduct.Hom _ _ => k.fst) e.hom_inv_id,
    congrArg (fun k : FiberProduct.Hom _ _ => k.fst) e.inv_hom_id⟩
  have : IsIso j := ⟨e.inv.snd, congrArg (fun k : FiberProduct.Hom _ _ => k.snd) e.hom_inv_id,
    congrArg (fun k : FiberProduct.Hom _ _ => k.snd) e.inv_hom_id⟩
  let s (x : 𝒵.obj) : f.obj (p.obj x) ⟶ g.obj (q.obj x) := α.hom.toNatTrans.app x
  have hs : ℬ.p.IsHomLift (𝟙 (𝒵.p.obj c')) (s c') := α.hom.isHomLift rfl
  have w : f.map i ≫ k.hom = s c' ≫ g.map j := e.hom.w
  let l : 𝒵.p.obj c' ⟶ 𝒴.p.obj b := eqToHom (q.w_obj c').symm ≫ 𝒴.p.map j
  have hj : 𝒴.p.IsHomLift l j := inferInstanceAs (𝒴.p.IsHomLift (eqToHom _ ≫ 𝒴.p.map j) j)
  have hi : 𝒳.p.IsHomLift l i := by
    have h₁ : ℬ.p.IsHomLift l (g.map j) := g.preserves_isHomLift l j
    have h₂ : ℬ.p.IsHomLift l (s c' ≫ g.map j) :=
      IsHomLift.comp_lift_id_left' ℬ.p (𝒵.p.obj c') _ l _
    have h₃ : f.map i = (s c' ≫ g.map j) ≫ k.inv := by
      rw [← w, Category.assoc, k.hom_inv_id, Category.comp_id]
    have h₄ : ℬ.p.IsHomLift l (f.map i) :=
      h₃ ▸ IsHomLift.comp_lift_id_right' ℬ.p l _ (𝒴.p.obj b) _
    exact f.isHomLift_map l i
  have : IsIso l := IsHomLift.isIso_of_lift_isIso 𝒴.p l j
  obtain ⟨c, ψ, hψ⟩ := Functor.IsFiberedInGroupoids.exists_lift (p := 𝒵.p) (inv l)
  have : IsIso ψ := Functor.IsStronglyCartesian.isIso_of_base_isIso 𝒵.p (inv l) ψ
  have hp : IsIso (p.map ψ) := Functor.map_isIso p.toFunctor ψ
  have hq : IsIso (q.map ψ) := Functor.map_isIso q.toFunctor ψ
  have hi' : 𝒳.p.IsHomLift (𝟙 (𝒴.p.obj b)) (p.map ψ ≫ i) := by
    rw [← IsIso.inv_hom_id l]
    infer_instance
  have hj' : 𝒴.p.IsHomLift (𝟙 (𝒴.p.obj b)) (q.map ψ ≫ j) := by
    rw [← IsIso.inv_hom_id l]
    infer_instance
  let i' : p.obj c ≅ a := asIso (p.map ψ) ≪≫ asIso i
  let j' : q.obj c ≅ b := asIso (q.map ψ) ≪≫ asIso j
  refine ⟨⟨c, IsHomLift.domain_eq 𝒵.p (inv l) ψ⟩, fiberIso i' hi', fiberIso j' hj',
    Subtype.ext ?_⟩
  change f.map (p.map ψ ≫ i) ≫ k.hom = s c ≫ g.map (q.map ψ ≫ j)
  have hψ' : f.map (p.map ψ) ≫ s c' = s c ≫ g.map (q.map ψ) := α.hom.toNatTrans.naturality ψ
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, w, reassoc_of% hψ']

end FurtherNotions
