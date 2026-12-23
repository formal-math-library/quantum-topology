import Canon.HigherFusion.Ribbon.FixedPoint.RigidBraided
import Canon.Lemmas.FurtherTheory.RibbonTurns.DiagonalRotations

/-!
# Diagonally framed cells

The cells with one of the diagonal rotations as framing form a category on which the diagonal
rotations act by turning the framings.  It is equivalent to the category of cells and operators, the
cells framed by the identity, and it has two functors that respect the action: to the solidly framed
boxes, whose framings the rotations turn, and to the multi-indices, whose directions they reverse.

## Main definitions

* `Supplements.diagonalFramings`: the diagonal framings of cells.
* `Supplements.diagonalFramings.toSolid`: the functor to solidly framed boxes.
* `Supplements.diagonalFramings.index`: the functor to multi-indices.
* `Supplements.reverse ε`: the reversal of the directions with sign `-1`.
-/

open CategoryTheory Simplicial Opposite HigherBord HigherCat HigherFusion
open FurtherTheory.RibbonTurns

noncomputable section

namespace Supplements

/-- The diagonal framings of cells. -/
def diagonalFramings : SignedCellᵒᵖ ⥤ Type where
  obj _ := diagonalSigns
  map f := ↾fun ε => (SignedOperator.sign f.unop)⁻¹ * ε
  map_id _ := ConcreteCategory.hom_ext _ _ fun ε => (congrArg (· * ε) inv_one).trans (one_mul ε)
  map_comp f g := ConcreteCategory.hom_ext _ _ fun ε =>
    (congrArg (· * ε) (mul_inv_rev (SignedOperator.sign f.unop) (SignedOperator.sign g.unop))).trans
      (mul_assoc _ _ ε)

namespace diagonalFramings

/-- The framing of a diagonally framed cell. -/
abbrev framing (x : diagonalFramings.Elements) : diagonalSigns :=
  x.2

/-- A diagonal rotation turns the framings. -/
def turn (δ : diagonalSigns) : diagonalFramings ⟶ diagonalFramings where
  app _ := ↾fun ε : diagonalSigns => ε * δ
  naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun ε : diagonalSigns => mul_assoc _ ε δ

/-- The identity turns nothing. -/
theorem turn_one : turn 1 = 𝟙 _ :=
  NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun ε : diagonalSigns => mul_one ε

/-- A product turns one after the other. -/
theorem turn_mul (δ δ' : diagonalSigns) : turn (δ * δ') = turn δ ≫ turn δ' :=
  NatTrans.ext <| funext fun _ => ConcreteCategory.hom_ext _ _ fun ε : diagonalSigns =>
    (mul_assoc ε δ δ').symm

/-- The diagonally framed cells as solidly framed boxes. -/
def toSolid : diagonalFramings.Elements ⥤ (solidFramings ⦋0⦌).Elements where
  obj x := ⟨op (PictureCell.mk x.1.unop.cell),
    (ContinuousMap.const _ (diagonalRotation (framing x)), OrderHom.const _ 0)⟩
  map {x _} f := ⟨(SignedCell.toPicture.map f.1.unop).op, Prod.ext (ContinuousMap.ext fun _ =>
    (congrArg (· * diagonalRotation (framing x)) (map_inv diagonalRotation _).symm).trans
      ((map_mul diagonalRotation _ _).symm.trans (congrArg diagonalRotation f.2))) rfl⟩
  map_id x := Subtype.ext (congrArg Quiver.Hom.op (SignedCell.toPicture.map_id x.1.unop))
  map_comp f g := Subtype.ext (congrArg Quiver.Hom.op
    (SignedCell.toPicture.map_comp g.1.unop f.1.unop))

/-- The numbers of intervals of the diagonally framed cells, in the directions of the framings. -/
def index : diagonalFramings.Elements ⥤ (Fin 3 → SimplexCategory)ᵒᵖ where
  obj x := op fun i => ⦋x.1.unop.cell.len i⦌
  map {x y} f := Quiver.Hom.op fun i =>
    SimplexCategory.Hom.mk (signConj ((framing x).1 i) (SignedOperator.maps f.1.unop i))
  map_id x := congrArg Quiver.Hom.op (funext fun i =>
    congrArg SimplexCategory.Hom.mk (signConj_id ((framing x).1 i)))
  map_comp {x y z} f g := congrArg Quiver.Hom.op (funext fun i =>
    congrArg SimplexCategory.Hom.mk (by
      have h : (framing x).1 i * Subtype.val (SignedOperator.sign f.1.unop) i =
          (framing y).1 i := by
        rw [mul_comm]
        refine Eq.trans ?_ (congrArg (fun ε : diagonalSigns => ε.1 i) f.2)
        exact congrArg (· * (framing x).1 i) (Int.units_inv_eq_self _).symm
      refine (signConj_comp _ (SignedOperator.maps f.1.unop i) _).trans
        (congrArg (signConj ((framing x).1 i) (SignedOperator.maps f.1.unop i)).comp ?_)
      exact (signConj_mul _ _ _).symm.trans (congrArg (signConj · _) h)))

/-- The cells framed by the identity. -/
def ofBox : BoxCellᵒᵖ ⥤ diagonalFramings.Elements where
  obj J := ⟨op (SignedCell.ofBox.obj J.unop), (1 : diagonalSigns)⟩
  map e := ⟨(SignedCell.ofBox.map e.unop).op,
    ((mul_one (1 : diagonalSigns)⁻¹).trans inv_one :)⟩
  map_comp e e' := Subtype.ext (congrArg Quiver.Hom.op
    (SignedCell.ofBox.map_comp e'.unop e.unop))

instance : ofBox.Faithful where
  map_injective {J K e e'} h := Quiver.Hom.unop_inj (by
    have h' : SignedOperator.ofOperator (J := K.unop.cell) (K := J.unop.cell) e.unop =
        SignedOperator.ofOperator (J := K.unop.cell) (K := J.unop.cell) e'.unop :=
      congrArg (fun f => Quiver.Hom.unop (Subtype.val f)) h
    exact Subtype.ext (Prod.ext (congrArg SignedOperator.param h')
      (congrArg SignedOperator.maps h')))

instance : ofBox.Full where
  map_surjective {J K} f := by
    let g : SignedOperator K.unop.cell J.unop.cell := f.1.unop
    have hg : g.sign = 1 := by
      have h : g.sign⁻¹ * 1 = 1 := f.2
      rwa [mul_one, inv_eq_one] at h
    have hm (i j s) (x : ℝ) (hx : x ∈ Set.Icc ((K.unop.cell.I i).a j s) ((K.unop.cell.I i).b j s)) :
        x ∈ Set.Icc ((J.unop.cell.I i).a (g.maps i j) (ExtSimplex.map g.param s))
          ((J.unop.cell.I i).b (g.maps i j) (ExtSimplex.map g.param s)) := by
      have h := g.mem i j s x hx
      have hi : g.sign.1 i = 1 := congrFun (congrArg Subtype.val hg) i
      rwa [hi, signValue_one, one_mul, signRev_one] at h
    refine ⟨Quiver.Hom.op ⟨(g.param, g.maps), fun i j s =>
      ⟨(hm i j s _ ⟨le_rfl, ((K.unop.cell.I i).lt j s).le⟩).1,
        (hm i j s _ ⟨((K.unop.cell.I i).lt j s).le, le_rfl⟩).2⟩⟩, Subtype.ext
          (Quiver.Hom.unop_inj (SignedOperator.ext hg.symm rfl rfl))⟩

instance : ofBox.EssSurj where
  mem_essImage x := ⟨op ((flip (framing x)).obj x.1.unop), ⟨CategoryOfElements.isoMk _ _
    ((flipIso (framing x)).app x.1.unop).symm.op
      ((mul_one (framing x)⁻¹).trans (inv_eq_of_mul_eq_one_left (sign_mul_self _)) :)⟩⟩

instance : ofBox.IsEquivalence where

end diagonalFramings

/-- The reversal of the multisimplices in the directions with sign `-1`.  A triple simplicial space
composed with it is the opposite in these directions. -/
def reverse (ε : diagonalSigns) : (Fin 3 → SimplexCategory) ⥤ (Fin 3 → SimplexCategory) where
  obj k := k
  map f i := if ε.1 i = 1 then f i else SimplexCategory.rev.map (f i)
  map_id k := funext fun i => by
    split_ifs
    · rfl
    · exact SimplexCategory.rev.map_id (k i)
  map_comp f g := funext fun i => by
    simp only [Pi.comp_apply]
    split_ifs
    · rfl
    · exact SimplexCategory.rev.map_comp (f i) (g i)

/-- The signs one reverse nothing. -/
theorem reverse_one : reverse 1 = 𝟭 _ :=
  CategoryTheory.Functor.hext (fun _ => rfl) fun _ _ _ => HEq.rfl

/-- The product of the signs reverses the directions one after the other. -/
theorem reverse_mul (δ δ' : diagonalSigns) : reverse (δ * δ') = reverse δ ⋙ reverse δ' := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun k l f => heq_of_eq (funext fun i => ?_)
  change (if δ.1 i * δ'.1 i = 1 then f i else SimplexCategory.rev.map (f i)) =
    if δ'.1 i = 1 then (if δ.1 i = 1 then f i else SimplexCategory.rev.map (f i))
    else SimplexCategory.rev.map (if δ.1 i = 1 then f i else SimplexCategory.rev.map (f i))
  rcases Int.units_eq_one_or (δ.1 i) with h | h <;>
    rcases Int.units_eq_one_or (δ'.1 i) with h' | h' <;> simp [h, h']

/-- Two functors to a category of elements with the same underlying functor and the same elements
are equal. -/
theorem elementsFunctor_ext {A C : Type*} [Category* A] [Category* C] {P : C ⥤ Type*}
    {F G : A ⥤ P.Elements} (h : F ⋙ CategoryOfElements.π P = G ⋙ CategoryOfElements.π P)
    (h' : ∀ a, HEq (F.obj a).2 (G.obj a).2) : F = G := by
  have hobj (a) : F.obj a = G.obj a := Sigma.ext (congrArg (fun Φ => Φ.obj a) h) (h' a)
  have hval {x y : P.Elements} (e : x = y) : (eqToHom e).1 = eqToHom (congrArg Sigma.fst e) := by
    subst e
    rfl
  refine CategoryTheory.Functor.ext hobj fun a b f => Subtype.ext ?_
  refine (Functor.congr_hom h f).trans ?_
  change _ = (eqToHom (hobj a)).1 ≫ (G.map f).1 ≫ (eqToHom (hobj b).symm).1
  rw [hval, hval]
  rfl

namespace diagonalFramings

variable (δ : diagonalSigns)

/-- Turning the diagonal framings turns the solid ones. -/
theorem map_turn_comp_toSolid : CategoryOfElements.map (turn δ) ⋙ toSolid =
    toSolid ⋙ CategoryOfElements.map (solidFramings.turn
      (ContinuousMap.const _ (diagonalRotation δ))) :=
  elementsFunctor_ext rfl fun x => heq_of_eq (Prod.ext (ContinuousMap.ext fun _ =>
    map_mul diagonalRotation (framing x) δ) rfl)

/-- Turning the diagonal framings reverses directions. -/
theorem map_turn_comp_index : CategoryOfElements.map (turn δ) ⋙ index = index ⋙ (reverse δ).op := by
  refine CategoryTheory.Functor.hext (fun _ => rfl) fun x y f => heq_of_eq
    (Quiver.Hom.unop_inj (funext fun i => ?_))
  change SimplexCategory.Hom.mk (signConj ((framing x).1 i * δ.1 i)
      (SignedOperator.maps f.1.unop i)) =
    if δ.1 i = 1 then SimplexCategory.Hom.mk (signConj _ (SignedOperator.maps f.1.unop i))
    else SimplexCategory.rev.map (SimplexCategory.Hom.mk (signConj _ _))
  rcases Int.units_eq_one_or (δ.1 i) with h | h <;> rw [h]
  · rw [mul_one, if_pos rfl]
  · rw [mul_comm, signConj_mul, if_neg (by decide)]
    rfl

end diagonalFramings

end Supplements

end
