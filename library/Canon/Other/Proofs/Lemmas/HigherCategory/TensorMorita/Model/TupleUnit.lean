import Canon.Other.Proofs.Lemmas.HigherCategory.TensorMorita.Model.TupleConstraint

/-!
# The unit of a tupling

The pure cells of the empty tuples form a point of the collage at an empty colour, and the unit
isomorphism of a tupling commutes with composition and respects units.

Original citation: Segal, Categories and cohomology theories.
See more: Mandell, An inverse K-theory functor, arXiv:1002.3622, Construction 3.1 with Variant 3.4
(after Segal, 1974).
-/

noncomputable section

open CategoryTheory
open scoped CategoryTheory.Prod

namespace Canon

universe w

variable {k : Type w} [Field k] {m : ℕ} {P : Type} [Preorder P] {B : Fin m → Collage k P}

variable {E : Fin m → Bool}

/-- The pure cells of the empty tuples form a point. -/
def CollageSpan.point (X : CollageSpan B E) (hE : IsColourEmpty E) : CollagePoint X.collage where
  cell i j h := (X.pure i j h).obj (TupleCell.nil B hE i j h)
  compIso h h' := X.μ h h' _ _ ≪≫ (X.pure _ _ _).mapIso
    (TupleCell.emptyIso hE _ (TupleCell.nil B hE _ _ _))
  unitIso i := X.ε i ≪≫ (X.pure i i le_rfl).mapIso
    (TupleCell.emptyIso hE _ (TupleCell.nil B hE i i le_rfl))
  compIso_assoc {i j l p} h h' h'' := by
    have n₁ := X.μ_naturality (h.trans h') h''
      (TupleCell.emptyIso hE (TupleCell.mul h h' (TupleCell.nil B hE i j h)
        (TupleCell.nil B hE j l h')) (TupleCell.nil B hE i l (h.trans h'))).hom
      (𝟙 (TupleCell.nil B hE l p h''))
    have n₂ := X.μ_naturality h (h'.trans h'') (𝟙 (TupleCell.nil B hE i j h))
      (TupleCell.emptyIso hE (TupleCell.mul h' h'' (TupleCell.nil B hE j l h')
        (TupleCell.nil B hE l p h'')) (TupleCell.nil B hE j p (h'.trans h''))).hom
    have a := X.μ_assoc h h' h'' (TupleCell.nil B hE i j h) (TupleCell.nil B hE j l h')
      (TupleCell.nil B hE l p h'')
    rw [CategoryTheory.Functor.map_id] at n₁ n₂
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [← Collage.mulHom_id_right, ← Collage.mulHom_id_left,
      ← Category.comp_id (𝟙 ((X.pure _ _ h'').obj (TupleCell.nil B hE l p h''))),
      ← Category.comp_id (𝟙 ((X.pure _ _ h).obj (TupleCell.nil B hE i j h))), ← Collage.mulHom_comp,
      ← Collage.mulHom_comp, Category.assoc, Category.assoc, reassoc_of% n₁, reassoc_of% n₂,
      ← Functor.map_comp, ← Functor.map_comp, ← reassoc_of% a, ← Functor.map_comp]
    exact congrArg (_ ≫ _ ≫ ·) (congrArg _ (TupleCell.hom_eq hE _ _))
  compIso_lu {i j} h := by
    have n₁ := X.μ_naturality le_rfl h
      (TupleCell.emptyIso hE (TupleCell.unit B E i) (TupleCell.nil B hE i i le_rfl)).hom
      (𝟙 (TupleCell.nil B hE i j h))
    have a := X.μ_lu h (TupleCell.nil B hE i j h)
    rw [CategoryTheory.Functor.map_id] at n₁
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [← Collage.mulHom_id_right,
        ← Category.comp_id (𝟙 ((X.pure _ _ h).obj (TupleCell.nil B hE i j h))),
      ← Collage.mulHom_comp, Category.assoc, reassoc_of% n₁, ← Functor.map_comp, ← a]
    exact congrArg (_ ≫ _ ≫ ·) (congrArg _ (TupleCell.hom_eq hE _ _))
  compIso_ru {i j} h := by
    have n₁ := X.μ_naturality h le_rfl (𝟙 (TupleCell.nil B hE i j h))
      (TupleCell.emptyIso hE (TupleCell.unit B E j) (TupleCell.nil B hE j j le_rfl)).hom
    have a := X.μ_ru h (TupleCell.nil B hE i j h)
    rw [CategoryTheory.Functor.map_id] at n₁
    simp only [Iso.trans_hom, Functor.mapIso_hom]
    rw [← Collage.mulHom_id_left,
        ← Category.comp_id (𝟙 ((X.pure _ _ h).obj (TupleCell.nil B hE i j h))),
      ← Collage.mulHom_comp, Category.assoc, reassoc_of% n₁, ← Functor.map_comp, ← a]
    exact congrArg (_ ≫ _ ≫ ·) (congrArg _ (TupleCell.hom_eq hE _ _))

namespace Tupling

variable (M : Tupling B) {S : Fin m → Bool} {i j l : P}

/-- The pure cells of the empty tuples of a tupling form a point. -/
abbrev point (hE : IsColourEmpty E) : CollagePoint (M.span E).collage :=
  (M.span E).point hE

theorem υ_comp (hE : IsColourEmpty E) (d : IsColourSum E S S) (h : i ≤ j) (h' : j ≤ l)
    (X : (M.span S).collage.Cell i j h) (X' : (M.span S).collage.Cell j l h') :
    ((M.product d).interchange h h' _ X _ X').hom ≫
        (M.product d).map (h.trans h') ((M.point hE).compIso h h').hom (𝟙 _) ≫
          (M.υ hE d (h.trans h') _).hom =
      (M.span S).collage.mulHom h h' (M.υ hE d h X).hom (M.υ hE d h' X').hom := by
  change ((M.product d).interchange h h' (M.cell E h (TupleCell.nil B hE i j h)) X
      (M.cell E h' (TupleCell.nil B hE j l h')) X').hom ≫
    (M.product d).map (h.trans h') (((M.span E).μ h h' _ _).hom ≫ M.cellMap E (h.trans h')
      (TupleCell.emptyIso hE _ (TupleCell.nil B hE i l (h.trans h'))).hom) (𝟙 _) ≫
        (M.υ hE d (h.trans h') _).hom = _
  refine ((M.span S).isSpanningBase i j h).hom_ext
    (((M.product d).rightExactLinear_left i j h _).comp
      ((M.span S).collage.rightExactLinear_right h h' _)) fun x a ↦ ?_
  refine ((M.span S).isSpanningBase j l h').hom_ext
    (((M.product d).rightExactLinear_left j l h' _).comp
      ((M.span S).collage.rightExactLinear_left h h' _)) fun y b ↦ ?_
  change (M.span S).collage.mulLeft h h' _ (((M.product d).functor j l h').obj _ |>.map b) ≫
      (M.span S).collage.mulRight h h' (((M.product d).functor i j h).obj _ |>.map a) _ ≫ _ =
    (M.span S).collage.mulLeft h h' _ (((M.product d).functor j l h').obj _ |>.map b) ≫
      (M.span S).collage.mulRight h h' (((M.product d).functor i j h).obj _ |>.map a) _ ≫ _
  simp only [CollageProduct.obj_map, ← Collage.mulHom_id_left, ← Collage.mulHom_id_right,
    Collage.mulHom_comp_assoc, Category.id_comp, Category.comp_id]
  rw [reassoc_of% (M.product d).interchange_naturality h h', CollageProduct.map_comp_assoc,
    Collage.mulHom_id, Category.id_comp, Category.comp_id,
    ← Category.comp_id (((M.span E).μ h h' _ _).hom ≫ _),
    ← Category.id_comp ((M.span S).collage.mulHom h h' a b), ← CollageProduct.map_comp_assoc,
    M.υ_naturality, Collage.mulHom_comp, M.υ_naturality, M.υ_naturality, ← Collage.mulHom_comp]
  simp only [← Category.assoc]
  refine congrArg (fun t ↦ t ≫ (M.span S).collage.mulHom h h' a b) ?_
  let e := TupleCell.emptyIso hE (TupleCell.nil B hE i j h) ((TupleCell.left d i j h).obj x)
  let e' := TupleCell.emptyIso hE (TupleCell.nil B hE j l h') ((TupleCell.left d j l h').obj y)
  let e'' := TupleCell.emptyIso hE (TupleCell.nil B hE i l (h.trans h'))
    ((TupleCell.left d i l (h.trans h')).obj (TupleCell.mul h h' x y))
  let c := TupleCell.emptyIso hE
    (TupleCell.mul h h' (TupleCell.nil B hE i j h) (TupleCell.nil B hE j l h'))
    (TupleCell.nil B hE i l (h.trans h'))
  refine (cancel_mono ((M.span S).μ h h' x y).hom).1 ?_
  rw [Category.assoc, Category.assoc]
  have hc : (((M.span E).μ h h' _ _).hom ≫ M.cellMap E (h.trans h') c.hom) ≫
        M.cellMap E (h.trans h') e''.hom =
      (M.span E).collage.mulHom h h' (M.cellMap E h e.hom) (M.cellMap E h' e'.hom) ≫
        ((M.span E).μ h h' _ _).hom := by
    rw [(M.span E).μ_naturality h h' e.hom e'.hom]
    rw [Category.assoc, ← Functor.map_comp]
    exact congrArg (_ ≫ ·) (congrArg _ (TupleCell.hom_eq hE _ _))
  have n : (M.product d).map (h.trans h') (𝟙 (M.cell E (h.trans h')
        (TupleCell.nil B hE i l (h.trans h')))) ((M.span S).μ h h' x y).hom ≫
      (M.product d).map (h.trans h') (M.cellMap E (h.trans h') e''.hom) (𝟙 _) ≫
        ((M.pairing d).ν (h.trans h') (TupleCell.mul h h' x y)).hom =
      (M.υ hE d (h.trans h') _).hom ≫ ((M.span S).μ h h' x y).hom := by
    rw [← M.υ_naturality, M.υ_pure]
    rfl
  rw [← n, CollageProduct.map_comp_assoc, Category.comp_id, Category.id_comp]
  erw [CollageProduct.map_comp_assoc, Category.comp_id, hc]
  rw [← Category.id_comp ((M.span S).μ h h' x y).hom]
  erw [← CollageProduct.map_comp_assoc]
  rw [← Collage.mulHom_id]
  erw [← reassoc_of% (M.product d).interchange_naturality h h', M.υ_pure, M.υ_pure,
    (M.pairing d).ν_comp h h' x y]
  erw [Collage.mulHom_comp_assoc, Collage.mulHom_id, Category.id_comp]
  rfl

theorem υ_unit (hE : IsColourEmpty E) (d : IsColourSum E S S) (i : P) :
    ((M.product d).unitIso i).hom ≫ (M.product d).map le_rfl ((M.point hE).unitIso i).hom (𝟙 _) ≫
        (M.υ hE d le_rfl _).hom = 𝟙 _ := by
  let c := TupleCell.emptyIso hE (TupleCell.unit B E i) (TupleCell.nil B hE i i le_rfl)
  let e := TupleCell.emptyIso hE (TupleCell.nil B hE i i le_rfl)
    ((TupleCell.left d i i le_rfl).obj (TupleCell.unit B S i))
  refine (cancel_mono ((M.span S).ε i).hom).1 ?_
  have hc : ((M.point hE).unitIso i).hom ≫ M.cellMap E le_rfl e.hom = ((M.span E).ε i).hom := by
    change ((M.span E).ε i ≪≫ ((M.span E).pure _ _ _).mapIso c).hom ≫ _ = _
    rw [Iso.trans_hom, Functor.mapIso_hom, Category.assoc, ← Functor.map_comp,
      TupleCell.hom_eq hE (c.hom ≫ e.hom) (𝟙 _)]
    exact (congrArg (_ ≫ ·) (((M.span E).pure i i le_rfl).map_id _)).trans (Category.comp_id _)
  simp only [Category.assoc]
  erw [Category.assoc, ← M.υ_naturality, M.υ_pure, CollageProduct.map_comp_assoc,
    Category.comp_id, Category.id_comp]
  erw [CollageProduct.map_comp_assoc, Category.comp_id, hc]
  exact (M.pairing d).ν_unit i

end Tupling

end Canon

end
