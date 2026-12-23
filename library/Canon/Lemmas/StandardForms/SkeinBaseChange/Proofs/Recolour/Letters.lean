/-
The changes of colour at the legs of a coupon of data coloured by pairs.
-/
import Canon.Lemmas.RibbonGraph.Assembly
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.Axes
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.LegMaps
import Canon.Lemmas.StandardForms.SkeinBaseChange.Proofs.Recolour.RowExpr

/-!
# Changes of colour at legs

A signed pair of colours has morphisms between its two signed colours. The tensor product of these
over a row is the morphism of the pair of the row, so a scaled coupon between rows of such changes
has the second colour, up to its scalar, as its value.

## Main definitions

* `StandardForms.SkeinBaseChange.fwdChange`, `bwdChange`: the changes of colour of a letter.

## Main results

* `StandardForms.SkeinBaseChange.changeMorphism_comp`: the value for a scaled coupon.
* `StandardForms.SkeinBaseChange.prod_scalar_eq`: the scalars of the ribbons and of the top
  bases of coherent data have one product.
-/

open CategoryTheory MonoidalCategory Set RibbonGraphB RibbonDiagramB
open LatticeConjectures.Skein

universe v u w

noncomputable section

namespace StandardForms.SkeinBaseChange

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [Preadditive C] {k : Type w} [CommRing k] [Linear k C] [MonoidalPreadditive C]
  [MonoidalLinear k C]

/-- A signed pair of colours in the first colours. -/
abbrev leftLetter (a : ColourPair C k × Bool) : C × Bool :=
  mapSigned (ColourPair.fst C k) a

/-- A signed pair of colours in the second colours. -/
abbrev rightLetter (a : ColourPair C k × Bool) : C × Bool :=
  mapSigned (ColourPair.snd C k) a

/-- The morphism from the first to the second signed colour. -/
def letterFwd : ∀ a : ColourPair C k × Bool, signedObj (leftLetter a) ⟶ signedObj (rightLetter a)
  | (P, true) => P.fwd
  | (P, false) => P.bwdᘁ

/-- The morphism from the second to the first signed colour. -/
def letterBwd : ∀ a : ColourPair C k × Bool, signedObj (rightLetter a) ⟶ signedObj (leftLetter a)
  | (P, true) => P.bwd
  | (P, false) => P.fwdᘁ

/-- The two morphisms of a letter compose to the scalar of its pair. -/
theorem letterFwd_comp_letterBwd :
    ∀ a : ColourPair C k × Bool, letterFwd a ≫ letterBwd a = a.1.scalar • 𝟙 _
  | (P, true) => P.fwd_bwd
  | (P, false) => P.dual.fwd_bwd

/-- The change to the second colour. -/
def fwdChange (a : ColourPair C k × Bool) : ColourChange C :=
  ⟨leftLetter a, rightLetter a, letterFwd a⟩

/-- The change to the first colour. -/
def bwdChange (a : ColourPair C k × Bool) : ColourChange C :=
  ⟨rightLetter a, leftLetter a, letterBwd a⟩

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The rows of the changes to the second colours. -/
theorem rows_fwdChange (l : List (ColourPair C k × Bool)) :
    srcRow (l.map fwdChange) = listRow (l.map leftLetter) ∧
      tgtRow (l.map fwdChange) = listRow (l.map rightLetter) := by
  constructor <;> simp only [srcRow, tgtRow, List.map_map] <;> rfl

omit [MonoidalPreadditive C] [MonoidalLinear k C] in
/-- The rows of the changes to the first colours. -/
theorem rows_bwdChange (l : List (ColourPair C k × Bool)) :
    srcRow (l.map bwdChange) = listRow (l.map rightLetter) ∧
      tgtRow (l.map bwdChange) = listRow (l.map leftLetter) := by
  constructor <;> simp only [srcRow, tgtRow, List.map_map] <;> rfl

/-- The tensor products of the changes over a row are the morphisms of the pair of the row. -/
theorem arrow_changeMorphism : ∀ l : List (ColourPair C k × Bool),
    Arrow.mk (changeMorphism (l.map fwdChange)) =
        Arrow.mk (RibbonDiagramB.obj (listRow l)).fwd ∧
      Arrow.mk (changeMorphism (l.map bwdChange)) =
        Arrow.mk (RibbonDiagramB.obj (listRow l)).bwd
  | [] => ⟨rfl, rfl⟩
  | [(_, true)] => ⟨rfl, rfl⟩
  | [(_, false)] => ⟨rfl, rfl⟩
  | (P, s) :: b :: l => by
    obtain ⟨h₁, h₂⟩ := arrow_changeMorphism (b :: l)
    cases s <;> exact ⟨arrow_tensor_congr rfl h₁, arrow_tensor_congr rfl h₂⟩

/-- Equal arrows are conjugate by equalities of objects. -/
theorem exists_eqToHom_of_arrow_eq {D : Type*} [Category D] {X Y X' Y' : D} {f : X ⟶ Y}
    {g : X' ⟶ Y'} (h : Arrow.mk f = Arrow.mk g) :
    ∃ (e : X = X') (e' : Y = Y'), f = eqToHom e ≫ g ≫ eqToHom e'.symm := by
  obtain rfl : X = X' := congrArg (fun φ : Arrow D => φ.left) h
  obtain rfl : Y = Y' := congrArg (fun φ : Arrow D => φ.right) h
  exact ⟨rfl, rfl, by simp [Arrow.mk_injective _ _ h]⟩

/-- **The value of a scaled coupon between changes of colour** is the second colour times the
scalar. -/
theorem changeMorphism_comp {lb lt : List (ColourPair C k × Bool)}
    {φ : RibbonDiagramB.obj (listRow lb) ⟶ RibbonDiagramB.obj (listRow lt)}
    (hφ : ColourPair.IsScaled (Arrow.mk φ))
    {f : RibbonDiagramB.obj (tgtRow (lb.map bwdChange)) ⟶
      RibbonDiagramB.obj (srcRow (lt.map fwdChange))} (hf : Arrow.mk f = Arrow.mk φ.left)
    {g : RibbonDiagramB.obj (srcRow (lb.map bwdChange)) ⟶
      RibbonDiagramB.obj (tgtRow (lt.map fwdChange))} (hg : Arrow.mk g = Arrow.mk φ.right) :
    changeMorphism (lb.map bwdChange) ≫ f ≫ changeMorphism (lt.map fwdChange) =
      φ.weight • g := by
  obtain ⟨e₁, e₂, he⟩ := exists_eqToHom_of_arrow_eq (arrow_changeMorphism lb).2
  obtain ⟨e₃, e₄, he'⟩ := exists_eqToHom_of_arrow_eq (arrow_changeMorphism lt).1
  obtain ⟨e₅, e₆, hf'⟩ := exists_eqToHom_of_arrow_eq hf
  obtain ⟨e₇, e₈, hg'⟩ := exists_eqToHom_of_arrow_eq hg
  rw [he, he', hf', hg']
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← Linear.comp_smul, ← Linear.smul_comp]
  change _ = _ ≫ (φ.weight • φ.right) ≫ _
  rw [show φ.weight • φ.right = _ from hφ.symm]
  simp only [Category.assoc, Arrow.mk_left, Arrow.mk_right, Arrow.mk_hom]

/-- The scalar of a row is the product of the scalars of its letters. -/
theorem scalar_obj_listRow : ∀ l : List (ColourPair C k × Bool),
    (RibbonDiagramB.obj (listRow l)).scalar = (l.map fun a => a.1.scalar).prod
  | [] => rfl
  | [(P, s)] => by cases s <;> exact (mul_one P.scalar).symm
  | (P, s) :: b :: l => by
    rw [List.map_cons, List.prod_cons, ← scalar_obj_listRow (b :: l)]
    cases s <;> rfl

/-- **The scalars of coherent data.** Each ribbon has one base at a top base, so the product of
the scalars of the objects at the top bases is that of the scalars of all ribbons. -/
theorem prod_scalar_eq {S : Shape (ColourPair C k)} (hS : IsCoherent S) :
    ∏ c, (Arrow.mk (S.colouring.coupon c)).right.scalar =
      ∏ r, (S.colouring.ribbon r).scalar := by
  have h : ∀ c, (Arrow.mk (S.colouring.coupon c)).right.scalar =
      ∏ i : Fin (S.graph.legs c true).length,
        (S.colouring.ribbon ((S.graph.legs c true).get i).1).scalar := fun c => by
    change (S.graph.baseColour S.colouring.ribbon c true).scalar = _
    rw [← obj_legsRow, legsRow, scalar_obj_listRow, List.map_map, ← List.ofFn_getElem_eq_map,
      List.prod_ofFn]
    rfl
  simp only [h]
  refine (Fintype.prod_sigma (fun x : Σ c, Fin (S.graph.legs c true).length =>
    (S.colouring.ribbon ((S.graph.legs x.1 true).get x.2).1).scalar)).symm.trans ?_
  refine Fintype.prod_bijective
    (fun x : Σ c, Fin (S.graph.legs c true).length => ((S.graph.legs x.1 true).get x.2).1)
    ⟨?_, fun r => ?_⟩ _ _ fun _ => rfl
  · rintro ⟨c, i⟩ ⟨c', i'⟩ hr
    have hb : (S.graph.legs c true).get i = (S.graph.legs c' true).get i' := by
      refine Prod.ext hr ?_
      rw [eq_topEnd hS (r := ((S.graph.legs c true).get i).1)
          (e := ((S.graph.legs c true).get i).2) (List.get_mem _ i),
        eq_topEnd hS (r := ((S.graph.legs c' true).get i').1)
          (e := ((S.graph.legs c' true).get i').2) (List.get_mem _ i')]
      exact congrArg (topEnd hS) hr
    obtain rfl : c = c' := (eq_of_mem_legs (List.get_mem _ i) (hb ▸ List.get_mem _ i')).1
    rw [List.Nodup.get_inj_iff (S.graph.legs_nodup c true)] at hb
    rw [hb]
  · obtain ⟨i, hi⟩ := List.mem_iff_get.1 (topEnd_spec hS r).1
    exact ⟨⟨_, i⟩, congrArg Prod.fst hi⟩

end StandardForms.SkeinBaseChange

end
