/-
Operations of two variables of a Segal diagram.
-/
import Canon.Lemmas.PrTensor.Proofs.GridReadings.Codes
import Canon.PrTensor.Presentation.Proofs.Model.Level

/-!
# Compositions of a Segal diagram

A grid of two boxes, restricted to the box that contains both, gives a functor of two variables on
the categories of a Segal diagram at the boxes; a grid without boxes gives an object.

## Main definitions

* `PrTensor.curryBool`: a functor on a product of two categories in curried form.
* `PrTensor.IsSegalDiagram.IsHalving`: a grid of two boxes inside a grid of one box.
* `PrTensor.IsSegalDiagram.product`, `PrTensor.IsSegalDiagram.productNatIso`: the functor of two
  variables and its values at the restrictions of an object.
* `PrTensor.IsSegalDiagram.unit`, `PrTensor.IsSegalDiagram.unitNatIso`: the object of a grid without
  boxes, which every object restricts to.
-/

universe v₁ v₂ u u₁ u₂

open CategoryTheory Simplicial SSet InfinityCat Published2.DuskinNerve
open BraidedDualizability.TensModel (PrCode bimap)

namespace PrTensor

section Pairing

variable (C : Bool → Type u₁) [∀ c, Category.{v₁} (C c)]

/-- The family of two objects. -/
@[simps]
def pairing : C false ⥤ C true ⥤ ∀ c, C c where
  obj X :=
    { obj := fun Y c => match c with
        | false => X
        | true => Y
      map := fun g c => match c with
        | false => 𝟙 X
        | true => g
      map_id := fun _ => funext fun c => match c with
        | false => rfl
        | true => rfl
      map_comp := fun _ _ => funext fun c => match c with
        | false => (Category.comp_id _).symm
        | true => rfl }
  map f :=
    { app := fun Y c => match c with
        | false => f
        | true => 𝟙 Y
      naturality := fun _ _ _ => funext fun c => match c with
        | false => (Category.id_comp _).trans (Category.comp_id _).symm
        | true => (Category.comp_id _).trans (Category.id_comp _).symm }
  map_id _ := NatTrans.ext (funext fun _ => funext fun c => match c with
    | false => rfl
    | true => rfl)
  map_comp _ _ := NatTrans.ext (funext fun _ => funext fun c => match c with
    | false => rfl
    | true => (Category.comp_id _).symm)

variable {C} {D : Type u₂} [Category.{v₂} D] (G : (∀ c, C c) ⥤ D)

/-- A functor of two variables in curried form. -/
def curryBool : C false ⥤ C true ⥤ D :=
  pairing C ⋙ (Functor.whiskeringRight _ _ _).obj G

/-- Two functors as a functor to a product. -/
@[simps]
def pairFunctor {E : Type u} [Category.{v₁} E] (F : E ⥤ C false) (F' : E ⥤ C true) :
    E ⥤ ∀ c, C c where
  obj X c := match c with
    | false => F.obj X
    | true => F'.obj X
  map f c := match c with
    | false => F.map f
    | true => F'.map f
  map_id _ := funext fun c => match c with
    | false => F.map_id _
    | true => F'.map_id _
  map_comp _ _ := funext fun c => match c with
    | false => F.map_comp _ _
    | true => F'.map_comp _ _

/-- The morphisms of a functor of two variables in curried form. -/
theorem bimap_curryBool {E : Type u} [Category.{v₁} E] (F : E ⥤ C false) (F' : E ⥤ C true) {x y : E}
    (f : x ⟶ y) :
    bimap (curryBool G) (F.map f) (F'.map f) = (pairFunctor F F' ⋙ G).map f :=
  (G.map_comp _ _).symm.trans (congrArg G.map (funext fun c => match c with
    | false => Category.comp_id _
    | true => Category.id_comp _))

/-- Isomorphic functors to the factors give isomorphic functors to a product. -/
def pairFunctorIso {E : Type u} [Category.{v₁} E] {F : E ⥤ C false} {F' : E ⥤ C true}
    {H : ∀ c, E ⥤ C c} (α : F ≅ H false) (α' : F' ≅ H true) : pairFunctor F F' ≅ Functor.pi' H :=
  NatIso.ofComponents (fun X => Pi.isoMk fun c => match c with
    | false => α.app X
    | true => α'.app X) fun f => funext fun c => match c with
      | false => α.hom.naturality f
      | true => α'.hom.naturality f

end Pairing

section Cocontinuous

variable {k : Type u} [Field k] {C : Bool → Type (u + 1)} [∀ c, Category.{u} (C c)]
  [∀ c, Preadditive (C c)] [∀ c, Linear k (C c)] {D : Type (u + 1)} [Category.{u} D]
  [Preadditive D] [Linear k D] {G : (∀ c, C c) ⥤ D} (hG : IsCocontinuousMultilinear k G)

include hG

/-- A functor that is cocontinuous and linear in each variable is so in its second variable. -/
theorem isCocontinuousLinear_curryBool_obj [Nonempty (C true)] (X : C false) :
    Canon.IsCocontinuousLinear k ((curryBool G).obj X) := by
  let x : ∀ c, C c := fun c => match c with
    | false => X
    | true => Classical.arbitrary _
  have h : (pairing C).obj X = single x true := Functor.pi_ext _ _ fun c => match c with
    | false => (single_comp_eval_of_ne (i := true) (j := false) x (by decide)).symm
    | true => (single_comp_eval_self x true).symm
  have e := hG true x
  rw [← h] at e
  exact ⟨e.1, e.2.1, e.2.2⟩

/-- A functor that is cocontinuous and linear in each variable is so in its first variable. -/
theorem isCocontinuousLinear_curryBool_flip_obj [Nonempty (C false)] (Y : C true) :
    Canon.IsCocontinuousLinear k ((curryBool G).flip.obj Y) := by
  let x : ∀ c, C c := fun c => match c with
    | false => Classical.arbitrary _
    | true => Y
  have h : (pairing C).flip.obj Y = single x false := Functor.pi_ext _ _ fun c => match c with
    | false => (single_comp_eval_self x false).symm
    | true => (single_comp_eval_of_ne (i := false) (j := true) x (by decide)).symm
  have e := hG false x
  rw [← h] at e
  exact ⟨e.1, e.2.1, e.2.2⟩

end Cocontinuous

namespace IsSegalDiagram

variable {n : ℕ} {I : Fin n → SimplexCategory} {k : Type u} [Field k]
  {X : Diagram (NDelta.over.{u + 2} I) (PrOp2.{u} k)} (hX : IsSegalDiagram X) {s a b d : Grid.{u} I}

/-- The grids of the two halves of a grid of two boxes. -/
def halves (a b : Grid.{u} I) (c : Bool) : Grid.{u} I := match c with
  | false => a
  | true => b

/-- The restrictions of a grid to its two halves. -/
def toHalves (f : s ⟶ a) (g : s ⟶ b) (c : Bool) : s ⟶ halves a b c := match c with
  | false => f
  | true => g

/-- The halves are grids of one box. -/
theorem len_halves (ha : ∀ i, (a.shape i).len = 1) (hb : ∀ i, (b.shape i).len = 1) (c : Bool) :
    ∀ i, ((halves a b c).shape i).len = 1 := match c with
  | false => ha
  | true => hb

/-- Restrictions `f` and `g` of a grid are those to its two unit boxes, and `o` is the restriction
to a grid of one box that contains both. -/
structure IsHalving (ha : ∀ i, (a.shape i).len = 1) (hb : ∀ i, (b.shape i).len = 1)
    (hd : ∀ i, (d.shape i).len = 1) (f : s ⟶ a) (g : s ⟶ b) (o : s ⟶ d) : Prop where
  /-- The two restrictions cut out the two unit boxes. -/
  exists_equiv : ∃ i : Bool ≃ DeltaN.Cell s.shape, ∀ c,
    DeltaN.IsInert (toHalves f g c).unop.left ∧
      DeltaN.cutCell (toHalves f g c).unop.left (i c) = some (onlyBox (len_halves ha hb c))
  /-- The box of the third grid contains both unit boxes. -/
  cutCell_eq (c : DeltaN.Cell s.shape) : DeltaN.cutCell o.unop.left c = some (onlyBox hd)

variable (ha : ∀ i, (a.shape i).len = 1) (hb : ∀ i, (b.shape i).len = 1)
    (hd : ∀ i, (d.shape i).len = 1) {f : s ⟶ a} {g : s ⟶ b} {o : s ⟶ d}

/-- The category at a grid of two boxes is the product of those at the boxes. -/
theorem isSpine_halves (h : IsHalving ha hb hd f g o) :
    (hX.parts (toHalves f g) (len_halves ha hb)).IsSpine := by
  obtain ⟨i, hi⟩ := h.exists_equiv
  exact hX.isSpine_parts _ i (fun c => (hi c).1) fun c => (hi c).2

/-- The functor of two variables that a grid of two boxes defines. -/
noncomputable def product (h : IsHalving ha hb hd f g o) :
    (hX.code ha).Obj ⥤ (hX.code hb).Obj ⥤ (hX.code hd).Obj :=
  haveI := hX.isSpine_halves ha hb hd h
  curryBool ((hX.parts (toHalves f g) (len_halves ha hb)).operation o (hX.toCode hd))

/-- The category of a code has an object. -/
instance (A : PrCode k) : Nonempty A.Obj :=
  ⟨Limits.colimit (Discrete.functor (PEmpty.elim : PEmpty.{u + 1} → A.Obj))⟩

/-- The functor of two variables that a grid of two boxes defines is cocontinuous and linear in each
variable. -/
theorem isCocontinuousMultilinear_halves (h : IsHalving ha hb hd f g o) :
    haveI := hX.isSpine_halves ha hb hd h
    IsCocontinuousMultilinear k
      ((hX.parts (toHalves f g) (len_halves ha hb)).operation o (hX.toCode hd)) := by
  obtain ⟨i, hi⟩ := h.exists_equiv
  exact hX.isCocontinuousMultilinear_operation _ i (fun c => (hi c).1) (fun c => (hi c).2) o hd
    h.cutCell_eq

/-- The functor of two variables that a grid of two boxes defines is cocontinuous and linear in its
second variable. -/
theorem isCocontinuousLinear_product_obj (h : IsHalving ha hb hd f g o) (Y : (hX.code ha).Obj) :
    Canon.IsCocontinuousLinear k ((hX.product ha hb hd h).obj Y) :=
  isCocontinuousLinear_curryBool_obj (hX.isCocontinuousMultilinear_halves ha hb hd h) Y

/-- The functor of two variables that a grid of two boxes defines is cocontinuous and linear in its
first variable. -/
theorem isCocontinuousLinear_product_flip_obj (h : IsHalving ha hb hd f g o)
    (Y : (hX.code hb).Obj) :
    Canon.IsCocontinuousLinear k ((hX.product ha hb hd h).flip.obj Y) :=
  isCocontinuousLinear_curryBool_flip_obj (hX.isCocontinuousMultilinear_halves ha hb hd h) Y

section ProductIso

variable {ha hb hd} (h : IsHalving ha hb hd f g o) {x : Grid.{u} I} {p : x ⟶ s} {r : x ⟶ a}
  {r' : x ⟶ b} {r'' : x ⟶ d} {F : (totalDiagram X).value x ⥤ (hX.code ha).Obj}
  {F' : (totalDiagram X).value x ⥤ (hX.code hb).Obj}
  {F'' : (totalDiagram X).value x ⥤ (hX.code hd).Obj}

/-- The restrictions of an object to the two boxes of a grid, and the functor of two variables that
this grid defines, give the restriction to the box that contains both. -/
noncomputable def productNatIso (hr : p ≫ f = r) (hr' : p ≫ g = r') (hr'' : p ≫ o = r'')
    (α : F ≅ (totalDiagram X).arrow r ⋙ hX.toCode ha)
    (α' : F' ≅ (totalDiagram X).arrow r' ⋙ hX.toCode hb)
    (α'' : F'' ≅ (totalDiagram X).arrow r'' ⋙ hX.toCode hd) :
    haveI := hX.isSpine_halves ha hb hd h
    pairFunctor F F' ⋙
      (hX.parts (toHalves f g) (len_halves ha hb)).operation o (hX.toCode hd) ≅ F'' :=
  haveI := hX.isSpine_halves ha hb hd h
  Functor.isoWhiskerRight (pairFunctorIso (H := fun c =>
      (totalDiagram X).arrow (toHalves r r' c) ⋙ hX.toCode (len_halves ha hb c)) α α') _ ≪≫
    (hX.parts (toHalves f g) (len_halves ha hb)).operationIso (hX.toCode hd) (h := p)
      (r := toHalves r r') (fun c => match c with
        | false => hr
        | true => hr') hr'' ≪≫ α''.symm

/-- An isomorphism from the functor of two variables that a grid of two boxes defines is natural in
the curried form. -/
theorem bimap_product_comp
    (θ : haveI := hX.isSpine_halves ha hb hd h
      pairFunctor F F' ⋙
        (hX.parts (toHalves f g) (len_halves ha hb)).operation o (hX.toCode hd) ≅ F'')
    {V V' : (totalDiagram X).value x} (φ : V ⟶ V') :
    bimap (hX.product ha hb hd h) (F.map φ) (F'.map φ) ≫ θ.hom.app V' =
      θ.hom.app V ≫ F''.map φ :=
  haveI := hX.isSpine_halves ha hb hd h
  (congrArg (· ≫ θ.hom.app V') (bimap_curryBool
    ((hX.parts (toHalves f g) (len_halves ha hb)).operation o (hX.toCode hd)) F F' φ)).trans
      (θ.hom.naturality φ)

end ProductIso

section Unit

/-- The restrictions of a grid without unit boxes to these. -/
noncomputable abbrev noParts (s : Grid.{u} I) :
    (totalDiagram X).Parts s fun c : Empty => (hX.code (s := c.elim) (fun _ => c.elim)).Obj :=
  hX.parts (fun c => c.elim) fun c => c.elim

variable [hs : IsEmpty (DeltaN.Cell s.shape)]

instance isSpine_noParts : (hX.noParts s).IsSpine :=
  hX.isSpine_parts _ (Equiv.equivOfIsEmpty _ _) (fun c => c.elim) fun c => c.elim

/-- The object that a grid without unit boxes defines. -/
noncomputable def unit (o : s ⟶ d) : (hX.code hd).Obj :=
  ((hX.noParts s).operation o (hX.toCode hd)).obj fun c => c.elim

variable {hd} {x : Grid.{u} I} {p : x ⟶ s} {r : x ⟶ d}
  {F : (totalDiagram X).value x ⥤ (hX.code hd).Obj}

/-- The object that a grid without unit boxes defines is the restriction of every object. -/
noncomputable def unitNatIso (hr : p ≫ o = r) (α : F ≅ (totalDiagram X).arrow r ⋙ hX.toCode hd) :
    (Functor.const _).obj (hX.unit hd o) ≅ F :=
  NatIso.ofComponents (G := (hX.noParts s).images (fun c => c.elim) ⋙
      (hX.noParts s).operation o (hX.toCode hd))
      (fun _ => ((hX.noParts s).operation o (hX.toCode hd)).mapIso (Pi.isoMk fun c => c.elim))
      (fun _ => (Category.id_comp _).trans ((congrArg _ (funext fun c => c.elim)).trans
        (((hX.noParts s).operation o (hX.toCode hd)).map_comp _ _))) ≪≫
    (hX.noParts s).operationIso (hX.toCode hd) (h := p) (r := fun c => c.elim) (fun c => c.elim)
      hr ≪≫ α.symm

end Unit

end IsSegalDiagram

end PrTensor
