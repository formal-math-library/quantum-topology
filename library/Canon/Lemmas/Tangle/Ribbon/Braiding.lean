import Canon.Lemmas.Tangle.Ribbon.Presented
import Mathlib.CategoryTheory.Monoidal.Braided.Basic

/-!
# The braiding of the presented ribbon category

The braiding of two sign words is the diagram in which every strand of the first word crosses
over every strand of the second word. It is defined as a word of crossings between passive
strands; it is compatible with the tensor product in both variables, and modulo the relations of
`TangleB.RibbonCat.Rel` it is natural in both variables. With it `TangleB.RibbonCat` is a braided
monoidal category.
-/

open CategoryTheory MonoidalCategory Autonomous.WordCat

namespace TangleB

namespace RibbonCat

/-! ### Words of crossings -/

/-- The word of slabs in which a strand of sign `s` crosses over the strands of `w`, from their
left to their right, between the passive strands `l` and `r`. -/
def strandOver (s : Bool) : (l w r : List Bool) → List (Slab sig)
  | _, [], _ => []
  | l, t :: w, r => ⟨l, Gen.box (S := sig) (true, s, t), w ++ r⟩ :: strandOver s (l ++ [t]) w r

theorem isPath_cast {X X' Y Y' : List Bool} {w : List (Slab sig)} (h : IsPath X w Y)
    (hX : X = X') (hY : Y = Y') : IsPath X' w Y' := by
  subst hX hY
  exact h

theorem isPath_strandOver (s : Bool) (l w r : List Bool) :
    IsPath (S := sig) (l ++ s :: (w ++ r)) (strandOver s l w r) (l ++ (w ++ s :: r)) := by
  induction w generalizing l with
  | nil => exact (rfl : l ++ s :: ([] ++ r) = l ++ ([] ++ s :: r))
  | cons t w ih =>
    refine ⟨rfl, ?_⟩
    exact isPath_cast (ih (l ++ [t])) (by simp [Slab.tgt, Gen.cod]) (by simp)

theorem strandOver_map_addLeft (s : Bool) (Z l w r : List Bool) :
    (strandOver s l w r).map (Slab.addLeft Z) = strandOver s (Z ++ l) w r := by
  induction w generalizing l with
  | nil => rfl
  | cons t w ih => simp [strandOver, Slab.addLeft, ih, List.append_assoc]

theorem strandOver_map_addRight (s : Bool) (Z l w r : List Bool) :
    (strandOver s l w r).map (Slab.addRight Z) = strandOver s l w (r ++ Z) := by
  induction w generalizing l with
  | nil => rfl
  | cons t w ih => simp [strandOver, Slab.addRight, ih, List.append_assoc]

theorem strandOver_append (s : Bool) (l w w' r : List Bool) :
    strandOver s l (w ++ w') r = strandOver s l w (w' ++ r) ++ strandOver s (l ++ w) w' r := by
  induction w generalizing l with
  | nil => simp [strandOver]
  | cons t w ih => simp [strandOver, ih, List.append_assoc]

/-- The word of slabs in which the strands of `v` cross over the strands of `w`, between the
passive strands `l` and `r`: first the strands of `v` after the first one, then the first
one. -/
def braidSlabs : (l v w r : List Bool) → List (Slab sig)
  | _, [], _, _ => []
  | l, s :: v, w, r => braidSlabs (l ++ [s]) v w r ++ strandOver s l w (v ++ r)

theorem isPath_braidSlabs (l v w r : List Bool) :
    IsPath (S := sig) (l ++ (v ++ (w ++ r))) (braidSlabs l v w r) (l ++ (w ++ (v ++ r))) := by
  induction v generalizing l with
  | nil => exact (rfl : l ++ ([] ++ (w ++ r)) = l ++ (w ++ ([] ++ r)))
  | cons s v ih =>
    refine IsPath.append (Y := l ++ s :: (w ++ (v ++ r))) ?_ ?_
    · exact isPath_cast (ih (l ++ [s])) (by simp) (by simp)
    · exact isPath_cast (isPath_strandOver s l w (v ++ r)) rfl (by simp)

theorem braidSlabs_map_addLeft (Z l v w r : List Bool) :
    (braidSlabs l v w r).map (Slab.addLeft Z) = braidSlabs (Z ++ l) v w r := by
  induction v generalizing l with
  | nil => rfl
  | cons s v ih => simp [braidSlabs, ih, strandOver_map_addLeft, List.append_assoc]

theorem braidSlabs_map_addRight (Z l v w r : List Bool) :
    (braidSlabs l v w r).map (Slab.addRight Z) = braidSlabs l v w (r ++ Z) := by
  induction v generalizing l with
  | nil => rfl
  | cons s v ih => simp [braidSlabs, ih, strandOver_map_addRight, List.append_assoc]

theorem braidSlabs_append_left (l u v w r : List Bool) :
    braidSlabs l (u ++ v) w r = braidSlabs (l ++ u) v w r ++ braidSlabs l u w (v ++ r) := by
  induction u generalizing l with
  | nil => simp [braidSlabs]
  | cons s u ih => simp [braidSlabs, ih, List.append_assoc]

theorem braidSlabs_nil_right (l v r : List Bool) : braidSlabs l v [] r = [] := by
  induction v generalizing l with
  | nil => rfl
  | cons s v ih => simp [braidSlabs, ih, strandOver]

theorem braidSlabs_singleton (l : List Bool) (s : Bool) (w r : List Bool) :
    braidSlabs l [s] w r = strandOver s l w r := by
  simp [braidSlabs]

/-! ### The braiding of planar diagrams -/

namespace Diag

/-- Induction on the objects: the unit, and a one-letter word followed by a word. -/
theorem obj_induction {P : Diag → Prop} (unit : P (𝟙_ Diag))
    (tensor : ∀ (s : Bool) (w : Diag), P w → P (pt s ⊗ w)) (w : Diag) : P w := by
  suffices h : ∀ l : List Bool, P (Obj.mk l) from h w
  intro l
  induction l with
  | nil => exact unit
  | cons s l ih => exact tensor s (Obj.mk l) ih

/-- The braiding of two words of planar diagrams: the strands of `v` cross over the strands of
`w`. -/
def braid (v w : Diag) : v ⊗ w ⟶ w ⊗ v :=
  homMk ⟨braidSlabs [] v.as w.as [],
    isPath_cast (isPath_braidSlabs [] v.as w.as []) (by simp [tensor_as]) (by simp [tensor_as])⟩

theorem braid_pt_pt (s t : Bool) : braid (pt s) (pt t) = cross true s t :=
  homMk_congr (by simp [braidSlabs, strandOver, Word.gen, pt])

theorem braid_unit_left (w : Diag) : braid (𝟙_ Diag) w = (λ_ w).hom ≫ (ρ_ w).inv :=
  homMk_congr (by simp [braidSlabs, unit_as, Word.comp, Word.ofEq])

theorem braid_unit_right (v : Diag) : braid v (𝟙_ Diag) = (ρ_ v).hom ≫ (λ_ v).inv :=
  homMk_congr (by simp [braidSlabs_nil_right, unit_as, Word.comp, Word.ofEq])

theorem braid_tensor_left (u v w : Diag) :
    braid (u ⊗ v) w = (α_ u v w).hom ≫ u ◁ braid v w ≫ (α_ u w v).inv ≫ braid u w ▷ v ≫
      (α_ w u v).hom :=
  homMk_congr (by
    simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.ofEq, tensor_as,
      braidSlabs_append_left, braidSlabs_map_addLeft, braidSlabs_map_addRight])

theorem braid_pt_tensor_right (s : Bool) (w w' : Diag) :
    braid (pt s) (w ⊗ w') = (α_ (pt s) w w').inv ≫ braid (pt s) w ▷ w' ≫ (α_ w (pt s) w').hom ≫
      w ◁ braid (pt s) w' ≫ (α_ w w' (pt s)).inv :=
  homMk_congr (by
    simp [Word.comp, Word.whiskerLeft, Word.whiskerRight, Word.ofEq, tensor_as, pt,
      braidSlabs_singleton, strandOver_append, strandOver_map_addLeft, strandOver_map_addRight])

theorem braid_tensor_right (v w w' : Diag) :
    braid v (w ⊗ w') = (α_ v w w').inv ≫ braid v w ▷ w' ≫ (α_ w v w').hom ≫
      w ◁ braid v w' ≫ (α_ w w' v).inv := by
  induction v using obj_induction with
  | unit =>
    rw [braid_unit_left, braid_unit_left, braid_unit_left]
    monoidal
  | tensor s v ih =>
    rw [braid_tensor_left, braid_tensor_left, braid_tensor_left, ih, braid_pt_tensor_right]
    calc _ = 𝟙 _ ⊗≫ pt s ◁ braid v w ▷ w' ⊗≫
          ((pt s ⊗ w) ◁ braid v w' ≫ braid (pt s) w ▷ (w' ⊗ v)) ⊗≫
          w ◁ braid (pt s) w' ▷ v ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ pt s ◁ braid v w ▷ w' ⊗≫
          (braid (pt s) w ▷ (v ⊗ w') ≫ (w ⊗ pt s) ◁ braid v w') ⊗≫
          w ◁ braid (pt s) w' ▷ v ⊗≫ 𝟙 _ := by rw [whisker_exchange]
      _ = _ := by monoidal

end Diag

/-! ### Generation of the presented category -/

/-- Induction on the objects: the unit, and a one-letter word followed by a word. -/
theorem obj_induction {P : RibbonCat → Prop} (unit : P (𝟙_ RibbonCat))
    (tensor : ∀ (s : Bool) (w : RibbonCat), P w → P (pt s ⊗ w)) (w : RibbonCat) : P w :=
  Diag.obj_induction (P := P) unit tensor w

/-- Every morphism is a composite of crossings, inverse crossings, cups and caps between passive
strands. -/
theorem hom_induction_gen {motive : ∀ {v w : RibbonCat}, (v ⟶ w) → Prop}
    (id : ∀ w : RibbonCat, motive (𝟙 w))
    (cross : ∀ s t : Bool, motive (X s t).hom) (crossInv : ∀ s t : Bool, motive (X s t).inv)
    (cup : ∀ s : Bool, motive (cup s)) (cap : ∀ s : Bool, motive (cap s))
    (whiskerLeft : ∀ (u : RibbonCat) {v w : RibbonCat} (f : v ⟶ w), motive f → motive (u ◁ f))
    (whiskerRight : ∀ {v w : RibbonCat} (f : v ⟶ w) (u : RibbonCat), motive f → motive (f ▷ u))
    (comp : ∀ {u v w : RibbonCat} (f : u ⟶ v) (g : v ⟶ w), motive f → motive g → motive (f ≫ g))
    {v w : RibbonCat} (f : v ⟶ w) : motive f := by
  induction f using MonoidalQuotient.hom_induction with | _ g =>
  suffices h : ∀ {a b : Diag} (g : a ⟶ b), motive (proj.map g) from h g
  intro a b g
  induction g using Autonomous.WordCat.hom_induction_gen with
  | id Y => exact id Y
  | slab l g r =>
    refine whiskerLeft (ofList l) (proj.map (genHom g) ▷ ofList r)
      (whiskerRight (proj.map (genHom g)) (ofList r) ?_)
    match g with
    | .box (true, s, t) => exact cross s t
    | .box (false, s, t) => exact crossInv t s
    | .cup x => exact cup x
    | .cap x => exact cap x
  | comp f g hf hg => exact comp _ _ hf hg

/-! ### The relations in the presented category -/

theorem yang_baxter (s t u : Bool) :
    (α_ (pt s) (pt t) (pt u)).inv ≫ (X s t).hom ▷ pt u ≫ (α_ (pt t) (pt s) (pt u)).hom ≫
      pt t ◁ (X s u).hom ≫ (α_ (pt t) (pt u) (pt s)).inv ≫ (X t u).hom ▷ pt s ≫
      (α_ (pt u) (pt t) (pt s)).hom =
    pt s ◁ (X t u).hom ≫ (α_ (pt s) (pt u) (pt t)).inv ≫ (X s u).hom ▷ pt t ≫
      (α_ (pt u) (pt s) (pt t)).hom ≫ pt u ◁ (X s t).hom :=
  MonoidalQuotient.functor_map_eq (Rel.yangBaxter s t u)

theorem cup_right (s t : Bool) :
    pt t ◁ cup s ≫ (α_ (pt t) (pt s) (pt (!s))).inv ≫ (X t s).hom ▷ pt (!s) ≫
      (α_ (pt s) (pt t) (pt (!s))).hom ≫ pt s ◁ (X t (!s)).hom ≫
      (α_ (pt s) (pt (!s)) (pt t)).inv =
    (ρ_ (pt t)).hom ≫ (λ_ (pt t)).inv ≫ cup s ▷ pt t :=
  MonoidalQuotient.functor_map_eq (Rel.cupRight s t)

theorem cup_left (s t : Bool) :
    cup s ▷ pt t ≫ (α_ (pt s) (pt (!s)) (pt t)).hom ≫ pt s ◁ (X (!s) t).hom ≫
      (α_ (pt s) (pt t) (pt (!s))).inv ≫ (X s t).hom ▷ pt (!s) ≫
      (α_ (pt t) (pt s) (pt (!s))).hom =
    (λ_ (pt t)).hom ≫ (ρ_ (pt t)).inv ≫ pt t ◁ cup s :=
  MonoidalQuotient.functor_map_eq (Rel.cupLeft s t)

theorem cap_right (s t : Bool) :
    (α_ (pt t) (pt (!s)) (pt s)).inv ≫ (X t (!s)).hom ▷ pt s ≫
      (α_ (pt (!s)) (pt t) (pt s)).hom ≫ pt (!s) ◁ (X t s).hom ≫
      (α_ (pt (!s)) (pt s) (pt t)).inv ≫ cap s ▷ pt t =
    pt t ◁ cap s ≫ (ρ_ (pt t)).hom ≫ (λ_ (pt t)).inv :=
  MonoidalQuotient.functor_map_eq (Rel.capRight s t)

theorem cap_left (s t : Bool) :
    (α_ (pt (!s)) (pt s) (pt t)).hom ≫ pt (!s) ◁ (X s t).hom ≫
      (α_ (pt (!s)) (pt t) (pt s)).inv ≫ (X (!s) t).hom ▷ pt s ≫
      (α_ (pt t) (pt (!s)) (pt s)).hom ≫ pt t ◁ cap s =
    cap s ▷ pt t ≫ (λ_ (pt t)).hom ≫ (ρ_ (pt t)).inv :=
  MonoidalQuotient.functor_map_eq (Rel.capLeft s t)

/-! ### The braiding -/

/-- The braiding of two words: the strands of `v` cross over the strands of `w`. -/
def braid (v w : RibbonCat) : v ⊗ w ⟶ w ⊗ v := proj.map (Diag.braid v w)

theorem braid_pt_pt (s t : Bool) : braid (pt s) (pt t) = (X s t).hom :=
  congrArg proj.map (Diag.braid_pt_pt s t)

theorem braid_unit_left (w : RibbonCat) :
    braid (𝟙_ RibbonCat) w = (λ_ w).hom ≫ (ρ_ w).inv :=
  congrArg proj.map (Diag.braid_unit_left w)

theorem braid_unit_right (v : RibbonCat) :
    braid v (𝟙_ RibbonCat) = (ρ_ v).hom ≫ (λ_ v).inv :=
  congrArg proj.map (Diag.braid_unit_right v)

theorem braid_tensor_left (u v w : RibbonCat) :
    braid (u ⊗ v) w = (α_ u v w).hom ≫ u ◁ braid v w ≫ (α_ u w v).inv ≫ braid u w ▷ v ≫
      (α_ w u v).hom :=
  congrArg proj.map (Diag.braid_tensor_left u v w)

theorem braid_tensor_right (v w w' : RibbonCat) :
    braid v (w ⊗ w') = (α_ v w w').inv ≫ braid v w ▷ w' ≫ (α_ w v w').hom ≫
      w ◁ braid v w' ≫ (α_ w w' v).inv :=
  congrArg proj.map (Diag.braid_tensor_right v w w')

instance braid_pt_isIso (s : Bool) (w : RibbonCat) : IsIso (braid (pt s) w) := by
  induction w using obj_induction with
  | unit => rw [braid_unit_right]; infer_instance
  | tensor t w ih => rw [braid_tensor_right, braid_pt_pt]; infer_instance

instance braid_isIso (v w : RibbonCat) : IsIso (braid v w) := by
  induction v using obj_induction with
  | unit => rw [braid_unit_left]; infer_instance
  | tensor s v ih => rw [braid_tensor_left]; infer_instance

/-! ### Naturality in the second variable -/

private theorem natR_whiskerLeft (s : Bool) (u : RibbonCat) {w w' : RibbonCat} (f : w ⟶ w')
    (h : pt s ◁ f ≫ braid (pt s) w' = braid (pt s) w ≫ f ▷ pt s) :
    pt s ◁ (u ◁ f) ≫ braid (pt s) (u ⊗ w') = braid (pt s) (u ⊗ w) ≫ (u ◁ f) ▷ pt s := by
  rw [braid_tensor_right, braid_tensor_right]
  calc _ = 𝟙 _ ⊗≫ ((pt s ⊗ u) ◁ f ≫ braid (pt s) u ▷ w') ⊗≫ u ◁ braid (pt s) w' ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ braid (pt s) u ▷ w ⊗≫ u ◁ (pt s ◁ f ≫ braid (pt s) w') ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]; monoidal
    _ = 𝟙 _ ⊗≫ braid (pt s) u ▷ w ⊗≫ u ◁ (braid (pt s) w ≫ f ▷ pt s) ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by monoidal

private theorem natR_whiskerRight (s : Bool) {w w' : RibbonCat} (f : w ⟶ w') (u : RibbonCat)
    (h : pt s ◁ f ≫ braid (pt s) w' = braid (pt s) w ≫ f ▷ pt s) :
    pt s ◁ (f ▷ u) ≫ braid (pt s) (w' ⊗ u) = braid (pt s) (w ⊗ u) ≫ (f ▷ u) ▷ pt s := by
  rw [braid_tensor_right, braid_tensor_right]
  calc _ = 𝟙 _ ⊗≫ (pt s ◁ f ≫ braid (pt s) w') ▷ u ⊗≫ w' ◁ braid (pt s) u ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ (braid (pt s) w ≫ f ▷ pt s) ▷ u ⊗≫ w' ◁ braid (pt s) u ⊗≫ 𝟙 _ := by rw [h]
    _ = 𝟙 _ ⊗≫ braid (pt s) w ▷ u ⊗≫ (f ▷ (pt s ⊗ u) ≫ w' ◁ braid (pt s) u) ⊗≫ 𝟙 _ := by
        monoidal
    _ = 𝟙 _ ⊗≫ braid (pt s) w ▷ u ⊗≫ (w ◁ braid (pt s) u ≫ f ▷ (u ⊗ pt s)) ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = _ := by monoidal

private theorem natR_inv (s : Bool) {w w' : RibbonCat} (e : w ≅ w')
    (h : pt s ◁ e.hom ≫ braid (pt s) w' = braid (pt s) w ≫ e.hom ▷ pt s) :
    pt s ◁ e.inv ≫ braid (pt s) w = braid (pt s) w' ≫ e.inv ▷ pt s := by
  rw [← cancel_epi (pt s ◁ e.hom), whiskerLeft_hom_inv_assoc, reassoc_of% h,
    hom_inv_whiskerRight, Category.comp_id]

private theorem natR_cross (s t u : Bool) :
    pt s ◁ (X t u).hom ≫ braid (pt s) (pt u ⊗ pt t) =
      braid (pt s) (pt t ⊗ pt u) ≫ (X t u).hom ▷ pt s := by
  rw [braid_tensor_right, braid_tensor_right, braid_pt_pt, braid_pt_pt,
    ← cancel_mono (α_ (pt u) (pt t) (pt s)).hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  exact (yang_baxter s t u).symm

/-- The braiding of one strand with a word is natural in the word. -/
theorem braid_pt_naturality_right (s : Bool) {w w' : RibbonCat} (f : w ⟶ w') :
    pt s ◁ f ≫ braid (pt s) w' = braid (pt s) w ≫ f ▷ pt s := by
  induction f using hom_induction_gen with
  | id w => simp
  | cross t u => exact natR_cross s t u
  | crossInv t u => exact natR_inv s (X t u) (natR_cross s t u)
  | cup t =>
    rw [braid_tensor_right, braid_pt_pt, braid_pt_pt, braid_unit_right]
    simpa only [Category.assoc] using cup_right t s
  | cap t =>
    rw [braid_tensor_right, braid_pt_pt, braid_pt_pt, braid_unit_right]
    simpa only [Category.assoc] using (cap_right t s).symm
  | whiskerLeft u f h => exact natR_whiskerLeft s u f h
  | whiskerRight f u h => exact natR_whiskerRight s f u h
  | comp f g hf hg =>
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, hg, reassoc_of% hf, comp_whiskerRight]

/-- The braiding is natural in the second variable. -/
theorem braid_naturality_right (v : RibbonCat) {w w' : RibbonCat} (f : w ⟶ w') :
    v ◁ f ≫ braid v w' = braid v w ≫ f ▷ v := by
  induction v using obj_induction with
  | unit =>
    rw [braid_unit_left, braid_unit_left]
    simp
  | tensor s v ih =>
    rw [braid_tensor_left, braid_tensor_left]
    calc _ = 𝟙 _ ⊗≫ pt s ◁ (v ◁ f ≫ braid v w') ⊗≫ braid (pt s) w' ▷ v ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ pt s ◁ (braid v w ≫ f ▷ v) ⊗≫ braid (pt s) w' ▷ v ⊗≫ 𝟙 _ := by rw [ih]
      _ = 𝟙 _ ⊗≫ pt s ◁ braid v w ⊗≫ (pt s ◁ f ≫ braid (pt s) w') ▷ v ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ pt s ◁ braid v w ⊗≫ (braid (pt s) w ≫ f ▷ pt s) ▷ v ⊗≫ 𝟙 _ := by
        rw [braid_pt_naturality_right]
      _ = _ := by monoidal

/-! ### Naturality in the first variable -/

private theorem natL_whiskerLeft (u : RibbonCat) {v v' : RibbonCat} (f : v ⟶ v') (w : RibbonCat)
    (h : f ▷ w ≫ braid v' w = braid v w ≫ w ◁ f) :
    (u ◁ f) ▷ w ≫ braid (u ⊗ v') w = braid (u ⊗ v) w ≫ w ◁ (u ◁ f) := by
  rw [braid_tensor_left, braid_tensor_left]
  calc _ = 𝟙 _ ⊗≫ u ◁ (f ▷ w ≫ braid v' w) ⊗≫ braid u w ▷ v' ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ (braid v w ≫ w ◁ f) ⊗≫ braid u w ▷ v' ⊗≫ 𝟙 _ := by rw [h]
    _ = 𝟙 _ ⊗≫ u ◁ braid v w ⊗≫ ((u ⊗ w) ◁ f ≫ braid u w ▷ v') ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ u ◁ braid v w ⊗≫ (braid u w ▷ v ≫ (w ⊗ u) ◁ f) ⊗≫ 𝟙 _ := by
        rw [whisker_exchange]
    _ = _ := by monoidal

private theorem natL_whiskerRight {v v' : RibbonCat} (f : v ⟶ v') (u w : RibbonCat)
    (h : f ▷ w ≫ braid v' w = braid v w ≫ w ◁ f) :
    (f ▷ u) ▷ w ≫ braid (v' ⊗ u) w = braid (v ⊗ u) w ≫ w ◁ (f ▷ u) := by
  rw [braid_tensor_left, braid_tensor_left]
  calc _ = 𝟙 _ ⊗≫ (f ▷ (u ⊗ w) ≫ v' ◁ braid u w) ⊗≫ braid v' w ▷ u ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ (v ◁ braid u w ≫ f ▷ (w ⊗ u)) ⊗≫ braid v' w ▷ u ⊗≫ 𝟙 _ := by
        rw [← whisker_exchange]
    _ = 𝟙 _ ⊗≫ v ◁ braid u w ⊗≫ (f ▷ w ≫ braid v' w) ▷ u ⊗≫ 𝟙 _ := by monoidal
    _ = 𝟙 _ ⊗≫ v ◁ braid u w ⊗≫ (braid v w ≫ w ◁ f) ▷ u ⊗≫ 𝟙 _ := by rw [h]
    _ = _ := by monoidal

private theorem natL_of_pt {v v' : RibbonCat} (f : v ⟶ v')
    (h : ∀ t : Bool, f ▷ pt t ≫ braid v' (pt t) = braid v (pt t) ≫ pt t ◁ f) (w : RibbonCat) :
    f ▷ w ≫ braid v' w = braid v w ≫ w ◁ f := by
  induction w using obj_induction with
  | unit =>
    rw [braid_unit_right, braid_unit_right]
    simp
  | tensor t w ih =>
    rw [braid_tensor_right, braid_tensor_right]
    calc _ = 𝟙 _ ⊗≫ (f ▷ pt t ≫ braid v' (pt t)) ▷ w ⊗≫ pt t ◁ braid v' w ⊗≫ 𝟙 _ := by
          monoidal
      _ = 𝟙 _ ⊗≫ (braid v (pt t) ≫ pt t ◁ f) ▷ w ⊗≫ pt t ◁ braid v' w ⊗≫ 𝟙 _ := by rw [h]
      _ = 𝟙 _ ⊗≫ braid v (pt t) ▷ w ⊗≫ pt t ◁ (f ▷ w ≫ braid v' w) ⊗≫ 𝟙 _ := by monoidal
      _ = 𝟙 _ ⊗≫ braid v (pt t) ▷ w ⊗≫ pt t ◁ (braid v w ≫ w ◁ f) ⊗≫ 𝟙 _ := by rw [ih]
      _ = _ := by monoidal

private theorem natL_inv {v v' : RibbonCat} (e : v ≅ v') (w : RibbonCat)
    (h : e.hom ▷ w ≫ braid v' w = braid v w ≫ w ◁ e.hom) :
    e.inv ▷ w ≫ braid v w = braid v' w ≫ w ◁ e.inv := by
  rw [← cancel_epi (e.hom ▷ w), hom_inv_whiskerRight_assoc, reassoc_of% h,
    whiskerLeft_hom_inv, Category.comp_id]

private theorem natL_cross (s u t : Bool) :
    (X s u).hom ▷ pt t ≫ braid (pt u ⊗ pt s) (pt t) =
      braid (pt s ⊗ pt u) (pt t) ≫ pt t ◁ (X s u).hom := by
  rw [braid_tensor_left, braid_tensor_left, braid_pt_pt, braid_pt_pt,
    ← cancel_epi (α_ (pt s) (pt u) (pt t)).inv]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  exact yang_baxter s u t

/-- The braiding is natural in the first variable. -/
theorem braid_naturality_left {v v' : RibbonCat} (f : v ⟶ v') (w : RibbonCat) :
    f ▷ w ≫ braid v' w = braid v w ≫ w ◁ f := by
  induction f using hom_induction_gen generalizing w with
  | id v => simp
  | cross s u => exact natL_of_pt _ (natL_cross s u) w
  | crossInv s u =>
    exact natL_inv (X s u) w (natL_of_pt _ (natL_cross s u) w)
  | cup s =>
    refine natL_of_pt _ (fun t => ?_) w
    rw [braid_tensor_left, braid_pt_pt, braid_pt_pt, braid_unit_left]
    simpa only [Category.assoc] using cup_left s t
  | cap s =>
    refine natL_of_pt _ (fun t => ?_) w
    rw [braid_tensor_left, braid_pt_pt, braid_pt_pt, braid_unit_left]
    simpa only [Category.assoc] using (cap_left s t).symm
  | whiskerLeft u f h => exact natL_whiskerLeft u f w (h w)
  | whiskerRight f u h => exact natL_whiskerRight f u w (h w)
  | comp f g hf hg =>
    rw [comp_whiskerRight, Category.assoc, hg, reassoc_of% hf, MonoidalCategory.whiskerLeft_comp]

/-- The presented ribbon category is braided: the strands of the first word cross over the
strands of the second word. -/
noncomputable instance : BraidedCategory RibbonCat where
  braiding v w := asIso (braid v w)
  braiding_naturality_right v _ _ f := braid_naturality_right v f
  braiding_naturality_left f w := braid_naturality_left f w
  hexagon_forward v w w' := by
    change (α_ v w w').hom ≫ braid v (w ⊗ w') ≫ (α_ w w' v).hom =
      braid v w ▷ w' ≫ (α_ w v w').hom ≫ w ◁ braid v w'
    rw [braid_tensor_right]
    simp
  hexagon_reverse u v w := by
    change (α_ u v w).inv ≫ braid (u ⊗ v) w ≫ (α_ w u v).inv =
      u ◁ braid v w ≫ (α_ u w v).inv ≫ braid u w ▷ v
    rw [braid_tensor_left]
    simp

theorem braiding_hom (v w : RibbonCat) : (β_ v w).hom = braid v w := rfl

/-- The braiding of two one-letter words is the crossing. -/
theorem braiding_pt_pt (s t : Bool) : β_ (pt s) (pt t) = X s t :=
  Iso.ext (braid_pt_pt s t)

end RibbonCat

end TangleB
