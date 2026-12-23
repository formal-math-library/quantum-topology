import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Arrows.Proofs.PlacedValues

/-!
# Products of values over placed steps

A pair of objects over one step with an arrow over the convolution of both steps has a value: a map
from the product of the values of its members.  It is natural and commutes with faces.

## Main definitions and results

* `SatakeTheory.IsTriangle`: the steps between three places.
* `SatakeTheory.PlacedValues.product`: the value of a pair, with
  `SatakeTheory.PlacedValues.colourFace_comp_map_product` on a face.
-/

noncomputable section

universe w u₁ v₁ u₂ v₂ u₃ v₃

open CategoryTheory MonoidalCategory InfinityCat InfinityCat.Operators LanglandsStatement
open InfinityCat.SymmetricMonoidalInfinityCategory (IsSymmetricMonoidalFunctor)
open LanglandsTheory.UnitAssociative (steps)
open SatakeTheory.PlacedSteps (toOperad along toFirst toLast toWhole)

namespace SatakeTheory

section Selections

/-- The output of an input when one step is alone. -/
theorem output_singleStep {p : ℕ} (i a : Fin p) :
    output (singleStep.{w} i) a = if i = a then some 0 else none := by
  split_ifs with h
  · exact output_selectSteps.2 h
  · refine Option.eq_none_iff_forall_ne_some.2 fun b hb => h (output_selectSteps.1 hb)

/-- Different steps are disjoint. -/
theorem disjoint_singleStep {p : ℕ} {i j : Fin p} (h : i ≠ j) :
    Operators.Disjoint (FactorisationOperad.toFinPtd.map (singleStep.{w} i))
      (FactorisationOperad.toFinPtd.map (singleStep j)) := fun (a : Fin p) => by
  change output (singleStep.{w} i) a = none ∨ output (singleStep.{w} j) a = none
  rw [output_singleStep, output_singleStep]
  grind

/-- Two steps together are both. -/
theorem union_singleStep : union (FactorisationOperad.toFinPtd.map (singleStep.{w} (0 : Fin 2)))
    (FactorisationOperad.toFinPtd.map (singleStep 1)) =
      FactorisationOperad.toFinPtd.map (convolveSteps 1) := by
  refine funext fun (a : Fin 2) => ?_
  change (output (singleStep.{w} 0) a).or (output (singleStep.{w} 1) a) = some 0
  rw [output_singleStep, output_singleStep]
  revert a
  decide

theorem disjoint_firstSteps_lastSteps :
    Operators.Disjoint (FactorisationOperad.toFinPtd.map (firstSteps.{w} 1))
      (FactorisationOperad.toFinPtd.map (lastSteps 1)) := by
  rw [firstSteps_one, lastSteps_one]
  exact disjoint_singleStep (by decide)

theorem union_firstSteps_lastSteps : union (FactorisationOperad.toFinPtd.map (firstSteps.{w} 1))
    (FactorisationOperad.toFinPtd.map (lastSteps 1)) =
      FactorisationOperad.toFinPtd.map (convolveSteps 1) := by
  rw [firstSteps_one, lastSteps_one]
  exact union_singleStep

/-- Steps that are selected have one input. -/
theorem existsUnique_selectSteps {p q : ℕ} (g : Fin q ↪ Fin p) (b : Fin q) :
    ∃! a : Fin p, output (selectSteps.{w} g) a = some b :=
  ⟨g b, output_selectSteps.2 rfl, fun _ h => (output_selectSteps.1 h).symm⟩

end Selections

/-- The first and the last edge and the whole of a pair of steps between places. -/
structure IsTriangle {n : ℕ} (e : Fin 3 ↪o Fin n) (e₁ e₂ e₃ : Fin 2 ↪o Fin n) : Prop where
  first (i : Fin 2) : e₁ i = e i.castSucc
  last (i : Fin 2) : e₂ i = e i.succ
  start : e₃ 0 = e 0
  stop : e₃ 1 = e 2

/-- Triangles in a part of the places. -/
theorem IsTriangle.trans {n m : ℕ} {e : Fin 3 ↪o Fin m} {e₁ e₂ e₃ : Fin 2 ↪o Fin m}
    (h : IsTriangle e e₁ e₂ e₃) (c : Fin m ↪o Fin n) :
    IsTriangle (e.trans c) (e₁.trans c) (e₂.trans c) (e₃.trans c) where
  first i := congrArg c (h.first i)
  last i := congrArg c (h.last i)
  start := congrArg c h.start
  stop := congrArg c h.stop

variable {ℬ : Type u₁} [Category.{v₁} ℬ] {T : ℬ → SymmetricMonoidalInfinityCategory.{w}}
  {F : ∀ {X Y : ℬ}, (X ⟶ Y) → ((T Y).total ⟶ (T X).total)}
  {hF : ∀ {X Y : ℬ} (f : X ⟶ Y), IsSymmetricMonoidalFunctor (T Y) (T X) (F f)}
  {Q : ℕ → ℬ} {face : ∀ {n m : ℕ}, (Fin (m + 2) ↪o Fin (n + 2)) → (Q n ⟶ Q m)}
  {𝒳 : Type u₂} [Category.{v₂} 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{w}}

theorem StepPair.obj_pair {x y z : 𝒳} (p : StepPair P x y z) : P.obj p.pair = steps 2 :=
  have := p.isHomLift_mul
  IsHomLift.domain_eq P (convolveSteps 1) p.mul

/-- An arrow over the join of steps between places. -/
@[reducible]
def placedJoin {n m : ℕ} {e : Fin (m + 2) ↪o Fin (n + 1)} {d : Fin 2 ↪o Fin (n + 1)} {x y : 𝒳}
    (hx : P.obj x = steps (m + 1)) (hy : P.obj y = steps 1) (h₀ : d 0 = e 0)
    (h₁ : d 1 = e (Fin.last _)) (φ : x ⟶ y) (h : P.IsHomLift (convolveSteps m) φ) :
    (⟨⟨m + 1, e⟩, x, hx⟩ : Placed (toOperad.{w} n) P) ⟶ ⟨⟨1, d⟩, y, hy⟩ :=
  ⟨toWhole h₀ h₁, φ, h⟩

namespace PlacedValues

variable (E : PlacedValues hF face P) {n m l : ℕ} {x y z : 𝒳} (p : StepPair P x y z)
  (hx : P.obj x = steps 1) (hy : P.obj y = steps 1) (hz : P.obj z = steps 1)
  {e : Fin 3 ↪o Fin (n + 2)} {e₁ e₂ e₃ : Fin 2 ↪o Fin (n + 2)} (h : IsTriangle e e₁ e₂ e₃)

/-- The first member of a pair between places. -/
@[reducible]
def placedFst : (⟨⟨2, e⟩, p.pair, p.obj_pair⟩ : Placed (toOperad.{w} (n + 1)) P) ⟶
    ⟨⟨1, e₁⟩, x, hx⟩ :=
  ⟨toFirst h.first, p.fst, p.isStronglyCocartesian_fst.toIsHomLift⟩

/-- The last member of a pair between places. -/
@[reducible]
def placedSnd : (⟨⟨2, e⟩, p.pair, p.obj_pair⟩ : Placed (toOperad.{w} (n + 1)) P) ⟶
    ⟨⟨1, e₂⟩, y, hy⟩ :=
  ⟨toLast h.last, p.snd, p.isStronglyCocartesian_snd.toIsHomLift⟩

/-- The product of a pair between places. -/
@[reducible]
def placedMul : (⟨⟨2, e⟩, p.pair, p.obj_pair⟩ : Placed (toOperad.{w} (n + 1)) P) ⟶
    ⟨⟨1, e₃⟩, z, hz⟩ :=
  placedJoin p.obj_pair hz h.start h.stop p.mul p.isHomLift_mul

/-- The selection of an arrow over one step. -/
theorem selection_map {a : Placed (toOperad.{w} (n + 1)) P} (f : a ⟶ ⟨⟨1, e₁⟩, x, hx⟩) :
    selection (x := E.colour e₁ hx) ((E.functor n).map f) = eqToHom (E.index_obj a) ≫
      FactorisationOperad.toFinPtd.map ((toOperad (n + 1)).map f.place) :=
  selection_of_isHomLift _ (E.isHomLift f)

/-- The value of a pair is a pair of colours. -/
theorem isColourPair : IsColourPair (x := E.colour e₁ hx) (y := E.colour e₂ hy)
    ((E.functor n).map (placedFst p hx h)) ((E.functor n).map (placedSnd p hy h)) where
  disjoint := (congrArg₂ Operators.Disjoint (E.selection_map hx _) (E.selection_map hy _)).mpr
    (disjoint_firstSteps_lastSteps.comp _)
  isUniversalArrow_fst := E.isUniversalArrow p.isStronglyCocartesian_fst
    (existsUnique_selectSteps.{w} Fin.castSuccEmb)
  isUniversalArrow_snd := E.isUniversalArrow p.isStronglyCocartesian_snd
    (existsUnique_selectSteps.{w} (Fin.succEmb 1))

/-- Both members are selected by the product. -/
theorem union_selection : union
    (selection (x := E.colour e₁ hx) ((E.functor n).map (placedFst p hx h)))
    (selection (x := E.colour e₂ hy) ((E.functor n).map (placedSnd p hy h))) =
      (eqToHom (E.index_obj ⟨⟨2, e⟩, p.pair, p.obj_pair⟩) ≫
        FactorisationOperad.toFinPtd.map (convolveSteps 1) :) :=
  (congrArg₂ union (E.selection_map hx _) (E.selection_map hy _)).trans
    ((comp_union _ _ _).symm.trans (congrArg (_ ≫ ·) union_firstSteps_lastSteps))

/-- The product selects both members. -/
theorem isUnion : IsColourPair.IsUnion (x := E.colour e₁ hx) (y := E.colour e₂ hy)
    (z := E.colour e₃ hz) ((E.functor n).map (placedFst p hx h))
    ((E.functor n).map (placedSnd p hy h)) ((E.functor n).map (placedMul p hz h)) :=
  (E.selection_map hz _).trans (E.union_selection p hx hy h).symm

/-- **The product of values.** -/
def product : E.colour e₁ hx ⊗ E.colour e₂ hy ⟶ E.colour e₃ hz :=
  (E.isColourPair p hx hy h).desc _ (E.isUnion p hx hy hz h)

/-- **Products on a face** are pullbacks of products. -/
theorem colourFace_comp_map_product (c : Fin (m + 2) ↪o Fin (n + 2)) {e : Fin 3 ↪o Fin (m + 2)}
    {e₁ e₂ e₃ : Fin 2 ↪o Fin (m + 2)} (h : IsTriangle e e₁ e₂ e₃) :
    ((E.colourFace c e₁ hx).hom ⊗ₘ (E.colourFace c e₂ hy).hom) ≫
        Functor.LaxMonoidal.μ (colourMap (hF (face c))) _ _ ≫
          (colourMap (hF (face c))).map (E.product p hx hy hz h) =
      E.product p hx hy hz (h.trans c) ≫ (E.colourFace c e₃ hz).hom := by
  refine (congrArg (_ ≫ ·) (IsColourPair.μ_map_desc (ofSymMon (hF (face c)))
    (E.isColourPair p hx hy h) (E.isUnion p hx hy hz h))).trans ?_
  exact IsColourPair.desc_naturality _ _ _ _
    (e := (E.restrict c).hom.app ⟨⟨2, e⟩, p.pair, p.obj_pair⟩)
    ((E.restrict c).hom.naturality (placedFst p hx h)).symm
    ((E.restrict c).hom.naturality (placedSnd p hy h)).symm
    ((E.restrict c).hom.naturality (placedMul p hz h)).symm

/-- Products are natural. -/
theorem colourHom_comp_product {x' y' z' : 𝒳} {p' : StepPair P x' y' z'} (hx' : P.obj x' = steps 1)
    (hy' : P.obj y' = steps 1) (hz' : P.obj z' = steps 1) {f : x ⟶ x'} {g : y ⟶ y'} {d : z ⟶ z'}
    (hf : P.IsHomLift (𝟙 (steps 1)) f) (hg : P.IsHomLift (𝟙 (steps 1)) g)
    (hd : P.IsHomLift (𝟙 (steps 1)) d) (hi : p.Induces p' f g d) :
    (E.colourHom e₁ hx hx' f hf ⊗ₘ E.colourHom e₂ hy hy' g hg) ≫ E.product p' hx' hy' hz' h =
      E.product p hx hy hz h ≫ E.colourHom e₃ hz hz' d hd := by
  obtain ⟨i, hi, i₁, i₂, i₃⟩ := hi
  let i' : (⟨⟨2, e⟩, p.pair, p.obj_pair⟩ : Placed (toOperad.{w} (n + 1)) P) ⟶
    ⟨⟨2, e⟩, p'.pair, p'.obj_pair⟩ := ⟨𝟙 _, i, hi⟩
  have key {x y : Placed (toOperad.{w} (n + 1)) P} {a : _ ⟶ x} {b : _ ⟶ y} {f : y ⟶ x}
      (h : i' ≫ a = b ≫ f) : (E.functor n).map i' ≫ (E.functor n).map a =
        (E.functor n).map b ≫ (E.functor n).map f := by
    rw [← Functor.map_comp, h, Functor.map_comp]
  exact IsColourPair.desc_naturality _ _ _ _ (e := (E.functor n).map i')
    (key (Placed.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) i₁))
    (key (Placed.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) i₂))
    (key (Placed.Hom.ext ((Category.id_comp _).trans (Category.comp_id _).symm) i₃))

end PlacedValues

end SatakeTheory

end
