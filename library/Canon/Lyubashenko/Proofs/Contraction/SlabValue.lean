import Canon.Bridge.Proofs.TensorCat.RibbonCategory
import Canon.Lyubashenko.Proofs.Contraction.SlabEvents
import Canon.Other.Proofs.Lemmas.QuantumInvariant.LeftDuality

/-!
# The value of a word of slabs is its contraction

A word of slabs without closed components that closes up its bottom line has no minimum that
closes an arc on itself, so the contraction of its events on coloured ends is the value of the
coloured class of the word.

## Main definitions

* `Lyubashenko.Contraction.lineIso`: a product of signed objects is the object of a line.

## Main results

* `Lyubashenko.Contraction.zv_evOfSlab`: the contraction of a word of slabs is its value.
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Autonomous Autonomous.WordCat TangleB TangleB.RibbonCat
open Canon Canon.SlicedTangle Canon.RibbonCategory

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C]
  [MonoidalPreadditive C] [RightRigidCategory C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- A signed colour stands for one object, as an end and as a letter. -/
theorem signedObj_eq_endObject : ∀ q : C × Bool, signedObj q = endObject (id : C → C) q
  | (_, true) => rfl
  | (_, false) => rfl

/-- The product of the objects of signed colours is the object of the line that they form. -/
def lineIso : ∀ l : List (C × Bool), listObj signedObj l ≅ lineObj l
  | [] => Iso.refl _
  | q :: l => eqToIso (signedObj_eq_endObject q) ⊗ᵢ lineIso l

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The identifications agree with the splittings of a concatenation. -/
theorem lineIso_append : ∀ a b : List (C × Bool),
    (lineIso (a ++ b)).hom ≫ (tensorListAppendIso (endObject id) a b).hom =
      (appIso signedObj a b).hom ≫ ((lineIso a).hom ⊗ₘ (lineIso b).hom)
  | [], b => by simp [lineIso, id_tensorHom]
  | q :: a, b => by
    have key : ∀ {A A' P P' Q Q' R R' : C} (e : A ⟶ A') {f : P ⟶ P'} {u : P ⟶ Q ⊗ R}
        {u' : P' ⟶ Q' ⊗ R'} {g : Q ⟶ Q'} {h : R ⟶ R'}, f ≫ u' = u ≫ (g ⊗ₘ h) →
        (e ⊗ₘ f) ≫ A' ◁ u' ≫ (α_ A' Q' R').inv =
          (A ◁ u ≫ (α_ A Q R).inv) ≫ ((e ⊗ₘ g) ⊗ₘ h) := by
      intro A A' P P' Q Q' R R' e f u u' g h H
      rw [Category.assoc, ← associator_inv_naturality, ← id_tensorHom, ← id_tensorHom,
        tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, Category.comp_id,
        Category.id_comp, H]
    exact key _ (lineIso_append a b)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- On two ends the identification is a transport. -/
theorem lineIso_pair : ∀ (p q : C × Bool) (h : listObj signedObj [p, q] = lineObj [p, q]),
    (lineIso [p, q]).hom = eqToHom h
  | (_, true), (_, true), _ | (_, true), (_, false), _
  | (_, false), (_, true), _ | (_, false), (_, false), _ =>
    (congrArg (𝟙 _ ⊗ₘ ·) (id_tensorHom_id _ _)).trans (id_tensorHom_id _ _)

omit [Preadditive C] [MonoidalPreadditive C] in
/-- Identities put beside a morphism, in products of signed objects and in lines. -/
theorem lineIso_padEnds (l r : List (C × Bool)) {s t : List (C × Bool)}
    {f : lineObj s ⟶ lineObj t} {g : listObj signedObj s ⟶ listObj signedObj t}
    (h : (lineIso s).hom ≫ f = g ≫ (lineIso t).hom) :
    (lineIso (l ++ (s ++ r))).hom ≫ padEnds id l r f =
      listWhiskerLeft signedObj l ((appIso signedObj s r).hom ≫ g ▷ listObj signedObj r ≫
        (appIso signedObj t r).inv) ≫ (lineIso (l ++ (t ++ r))).hom := by
  have hback : ∀ a b : List (C × Bool), (appIso signedObj a b).inv ≫ (lineIso (a ++ b)).hom =
      ((lineIso a).hom ⊗ₘ (lineIso b).hom) ≫ (tensorListAppendIso (endObject id) a b).inv :=
    fun a b => by rw [Iso.inv_comp_eq, ← Category.assoc, Iso.eq_comp_inv, lineIso_append]
  rw [listWhiskerLeft_eq]
  unfold padEnds
  rw [← Category.assoc, lineIso_append]
  simp only [Category.assoc]
  congr 1
  rw [hback, ← id_tensorHom, ← id_tensorHom, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp]
  congr 2
  rw [← Category.assoc, lineIso_append]
  simp only [Category.assoc]
  congr 1
  rw [hback, ← tensorHom_id, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    tensorHom_comp_tensorHom_assoc, Category.comp_id, Category.id_comp, h]

variable [BraidedCategory C] [Canon.RibbonCategory C]

omit [Preadditive C] [MonoidalPreadditive C] in
/-- The morphism of a slice is the whiskered value of its generator. -/
theorem eval_slice_eq (x : Sl C) {g : listObj signedObj x.gen.src ⟶ listObj signedObj x.gen.tgt}
    (h : (lineIso x.gen.src).hom ≫ x.gen.eval id boxMap = g ≫ (lineIso x.gen.tgt).hom) :
    x.eval id boxMap =
      (lineIso x.src).inv ≫ listWhiskerLeft signedObj x.left
        ((appIso signedObj x.gen.src x.right).hom ≫ g ▷ listObj signedObj x.right ≫
          (appIso signedObj x.gen.tgt x.right).inv) ≫ (lineIso x.tgt).hom :=
  (Iso.eq_inv_comp _).2 (lineIso_padEnds x.left x.right h)

variable {θ : 𝟭 C ≅ 𝟭 C} (hθ : TensorCat.IsRibbon θ)
  (hθe : ∀ X : C, RibbonCategory.twist X = θ.app X)

/-- The value of a coloured crossing is the morphism of the slice. -/
theorem lineIso_crossing (p s t : Bool) (x y : C) :
    (lineIso [(x, s), (y, t)]).hom ≫
        Generator.eval id boxMap (Generator.crossing (Coupon := Box C) (x, s) (y, t) p) =
      (genClass (.box (p, s, t))).cval hθ [(x, s), (y, t)] [(y, t), (x, s)] ≫
        (lineIso [(y, t), (x, s)]).hom := by
  rw [lineIso_pair _ _ (by cases s <;> cases t <;> rfl),
    lineIso_pair _ _ (by cases s <;> cases t <;> rfl)]
  cases p
  · rw [show (genClass (.box (false, s, t))).cval hθ [(x, s), (y, t)] [(y, t), (x, s)] =
      _ from FramedHom.cval_of_isClassOf_crossing_false hθ (FramedHom.isClassOf_mk _ _) x y]
    cases s <;> cases t <;> exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rw [show (genClass (.box (true, s, t))).cval hθ [(x, s), (y, t)] [(y, t), (x, s)] =
      _ from FramedHom.cval_of_isClassOf_crossing_true hθ (FramedHom.isClassOf_mk _ _) x y]
    cases s <;> cases t <;> exact (Category.id_comp _).trans (Category.comp_id _).symm

omit hθ [Preadditive C] [MonoidalPreadditive C] in
include hθe in
/-- The pairing twisted by the ribbon structure is the opposite duality. -/
theorem twistedPairing_eq (X : C) : TensorCat.twistedPairing θ X = leftExactPairing X := by
  unfold TensorCat.twistedPairing Pivotal.twistedSwap leftExactPairing
  rw [hθe]

include hθe in
/-- The value of a coloured cup is the morphism of the slice. -/
theorem lineIso_cup (s : Bool) (x : C) :
    (lineIso ([] : List (C × Bool))).hom ≫
        Generator.eval id boxMap (Generator.cup (Coupon := Box C) (x, s)) =
      (genClass (.cup s)).cval hθ [] [(x, s), (x, !s)] ≫
        (lineIso [(x, s), (x, !s)]).hom := by
  rw [show (genClass (.cup s)).cval hθ [] [(x, s), (x, !s)] = _ from
    FramedHom.cval_cup hθ s x]
  rw [lineIso_pair _ _ (by cases s <;> rfl)]
  cases s
  · refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine congrArg (· ≫ _) (Eq.trans (leftExactPairing_coevaluation x).symm ?_)
    rw [← twistedPairing_eq hθe x]
    rfl
  · exact (Category.id_comp _).trans (Category.comp_id _).symm

include hθe in
/-- The value of a coloured cap is the morphism of the slice. -/
theorem lineIso_cap (s : Bool) (x : C) :
    (lineIso [(x, s), (x, !s)]).hom ≫
        Generator.eval id boxMap (Generator.cap (Coupon := Box C) (x, s)) =
      (genClass (.cap (!s))).cval hθ [(x, s), (x, !s)] [] ≫
        (lineIso ([] : List (C × Bool))).hom := by
  rw [lineIso_pair _ _ (by cases s <;> rfl)]
  cases s
  · rw [show (genClass (.cap (!false))).cval hθ [(x, false), (x, !false)] [] = _ from
      FramedHom.cval_cap hθ true x]
    exact (Category.id_comp _).trans (Category.comp_id _).symm
  · rw [show (genClass (.cap (!true))).cval hθ [(x, true), (x, !true)] [] = _ from
      FramedHom.cval_cap hθ false x]
    refine (Category.id_comp _).trans (Eq.trans ?_ (Category.comp_id _).symm)
    refine congrArg (_ ≫ ·) (Eq.trans (leftExactPairing_evaluation x).symm ?_)
    rw [← twistedPairing_eq hθe x]
    rfl

omit [Preadditive C] [MonoidalPreadditive C] [BraidedCategory C] [Canon.RibbonCategory C]
  [RightRigidCategory C] in
/-- An end of a line is found again behind a minimum. -/
theorem joinColour_eq {w : List Ev} {La Lc : List (TangleEnd C)} {x : C} {d : Bool}
    (hV : Valid w ((La ++ (x, d) :: (x, !d) :: Lc).map Prod.snd))
    (hf : Fit (mate w) (La ++ (x, d) :: (x, !d) :: Lc))
    (hne : mate w La.length ≠ La.length + 1) : joinColour w (La ++ Lc) La.length = x := by
  have hm := hV.mate
  have h0 : La.length < ((La ++ (x, d) :: (x, !d) :: Lc).map Prod.snd).length := by simp
  have hlt := hm.lt _ h0
  have hn := hm.ne h0
  have e := hf La.length (by simp)
  obtain ⟨a, ha, hma⟩ : ∃ a, a = del2 La.length (mate w La.length) ∧
      mate w La.length = ins2 La.length a :=
    ⟨_, rfl, by unfold ins2 del2; split_ifs <;> omega⟩
  rw [hma, ← insert2_append, getElem?_insert2 (by simp)] at e
  simp only [insert2_append, List.getElem?_append_right le_rfl, Nat.sub_self,
    List.getElem?_cons_zero, Option.map_some] at e
  obtain ⟨q, hq, rfl⟩ := Option.map_eq_some_iff.1 e
  simp [joinColour, endAt, List.getD_eq_getElem?_getD, ← ha, hq]

variable [HasZeroMorphisms C] {F : C} (j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F) (α : 𝟙_ C ⟶ F)

omit hθ hθe [Preadditive C] [MonoidalPreadditive C] in
/-- A family pulled back along a slice, on the product of the signed objects of its line. -/
theorem lineIso_pullW (x : Sl C) (K : Val C) {g : listObj signedObj x.gen.src ⟶
      listObj signedObj x.gen.tgt}
    (h : (lineIso x.gen.src).hom ≫ x.gen.eval id boxMap = g ≫ (lineIso x.gen.tgt).hom) :
    (lineIso x.src).hom ≫ pullW [x] K x.src =
      listWhiskerLeft signedObj x.left ((appIso signedObj x.gen.src x.right).hom ≫
        g ▷ listObj signedObj x.right ≫ (appIso signedObj x.gen.tgt x.right).inv) ≫
      (lineIso x.tgt).hom ≫ K x.tgt := by
  rw [pullW_singleton_src, eval_slice_eq x h]
  exact (congrArg (_ ≫ ·) (Category.assoc _ _ _)).trans
    ((Iso.hom_inv_id_assoc _ _).trans (Category.assoc _ _ _))

include hθe in
/-- The contraction of a word of slabs without closed components is the value of its class. -/
theorem zv_evOfSlab : ∀ {W : List (Slab sig)} {v : List Bool} (h : WordCat.IsPath v W [])
    (_hc : (FramedHom.stacking.wordClass W h).NoCircles) {vb : List (C × Bool)}
    (_hv : vb.map Prod.snd = v)
    (_hA : (FramedHom.stacking.wordClass W h).Admits (vb.map Prod.fst) ([] : List C)),
    (lineIso vb).hom ≫ zv j α (W.map evOfSlab) vb =
      (FramedHom.stacking.wordClass W h).cval hθ vb []
  | [], _, h, _, vb, hv, _ => by
    obtain rfl := h
    obtain rfl := List.map_eq_nil_iff.1 hv
    refine Eq.trans ?_ (FramedHom.cval_strands hθ ([] : List (C × Bool))).symm
    exact (Category.id_comp _).trans (single_self _ _)
  | ⟨l, g, r⟩ :: W, _, ⟨rfl, h⟩, hc, vb, hv, hA => by
    have : Nonempty C := ⟨𝟙_ C⟩
    obtain ⟨β, hs, hw⟩ := (FramedHom.stacking.admits_comp_iff
      (FramedHom.stacking.slabClass ⟨l, g, r⟩) (FramedHom.stacking.wordClass W h)).1 hA
    obtain ⟨a, m, m', c, hα, rfl, hla, hlc, hg⟩ :=
      (admits_slabClass_iff FramedHom.stacking ⟨l, g, r⟩).1 hs
    obtain ⟨La, rfl, rfl⟩ := FramedHom.exists_coloured a l hla
    obtain ⟨Lc, rfl, rfl⟩ := FramedHom.exists_coloured c r hlc
    obtain ⟨hcs, hcW⟩ := FramedHom.stacking.noCircles_comp hc
    cases g with
    | box g =>
      obtain ⟨p, s, t⟩ := g
      obtain ⟨x, y, rfl, rfl⟩ := hg
      obtain rfl : vb = La ++ (x, s) :: (y, t) :: Lc :=
        FramedHom.eq_of_map_fst_snd hα hv (by simp) (by simp [Slab.src, Gen.dom])
      have hw' : (FramedHom.stacking.wordClass W h).Admits
          ((La ++ (y, t) :: (x, s) :: Lc).map Prod.fst) ([] : List C) := by simpa using hw
      have ih := zv_evOfSlab h hcW (vb := La ++ (y, t) :: (x, s) :: Lc)
        (by simp [Slab.tgt, Gen.cod]) hw'
      rw [FramedHom.cval_wordClass_cons hθ _ W ⟨rfl, h⟩ hc
        (vm := La ++ (y, t) :: (x, s) :: Lc) (vt := []) (by simpa using hs) hw'
        hv (by simp [Slab.tgt, Gen.cod]) rfl,
        show (FramedHom.stacking.slabClass _).cval hθ (La ++ (x, s) :: (y, t) :: Lc)
          (La ++ (y, t) :: (x, s) :: Lc) = _ from
          FramedHom.cval_slabClass hθ _ hcs La [(x, s), (y, t)] [(y, t), (x, s)] Lc rfl rfl
            (by simp [Gen.dom]) (by simp [Gen.cod])
            ((admits_genClass_iff _).2 ⟨x, y, rfl, rfl⟩), ← ih]
      simp only [List.map_cons, evOfSlab, List.length_map]
      rw [zv_cross_append]
      exact lineIso_pullW ⟨La, .crossing (x, s) (y, t) p, Lc⟩ _
        (lineIso_crossing hθ p s t x y)
    | cup s =>
      obtain ⟨x, rfl, rfl⟩ := hg
      obtain rfl : vb = La ++ Lc :=
        FramedHom.eq_of_map_fst_snd hα hv (by simp) (by simp [Slab.src, Gen.dom])
      have hw' : (FramedHom.stacking.wordClass W h).Admits
          ((La ++ (x, s) :: (x, !s) :: Lc).map Prod.fst) ([] : List C) := by simpa using hw
      have ih := zv_evOfSlab h hcW (vb := La ++ (x, s) :: (x, !s) :: Lc)
        (by simp [Slab.tgt, Gen.cod]) hw'
      obtain ⟨w, hp, he⟩ := exists_slices_of_admits h (vb := La ++ (x, s) :: (x, !s) :: Lc)
        (by simp [Slab.tgt, Gen.cod]) hw'
      have hne : mate (W.map evOfSlab) La.length ≠ La.length + 1 := by
        simpa using mate_ne_of_noCircles ⟨rfl, h⟩ hc
      have hj := joinColour_eq (he ▸ valid_evs hp) (he ▸ fit_evs hp) hne
      rw [FramedHom.cval_wordClass_cons hθ _ W ⟨rfl, h⟩ hc
        (vm := La ++ (x, s) :: (x, !s) :: Lc) (vt := []) (by simpa using hs) hw'
        hv (by simp [Slab.tgt, Gen.cod]) rfl,
        show (FramedHom.stacking.slabClass _).cval hθ (La ++ Lc)
          (La ++ (x, s) :: (x, !s) :: Lc) = _ from
          FramedHom.cval_slabClass hθ _ hcs La [] [(x, s), (x, !s)] Lc rfl rfl
            (by simp [Gen.dom]) (by simp [Gen.cod])
            ((admits_genClass_iff _).2 ⟨x, rfl, rfl⟩), ← ih]
      simp only [List.map_cons, evOfSlab, List.length_map]
      rw [zv_cup_join _ _ _ _ hne, hj]
      exact lineIso_pullW ⟨La, .cup (x, s), Lc⟩ _ (lineIso_cup hθ hθe s x)
    | cap s =>
      obtain ⟨x, rfl, rfl⟩ := hg
      obtain rfl : vb = La ++ (x, !s) :: (x, s) :: Lc :=
        FramedHom.eq_of_map_fst_snd hα hv (by simp) (by simp [Slab.src, Gen.dom])
      have hw' : (FramedHom.stacking.wordClass W h).Admits
          ((La ++ Lc).map Prod.fst) ([] : List C) := by simpa using hw
      have ih := zv_evOfSlab h hcW (vb := La ++ Lc) (by simp [Slab.tgt, Gen.cod]) hw'
      rw [FramedHom.cval_wordClass_cons hθ _ W ⟨rfl, h⟩ hc
        (vm := La ++ Lc) (vt := []) (by simpa using hs) hw'
        hv (by simp [Slab.tgt, Gen.cod]) rfl,
        show (FramedHom.stacking.slabClass _).cval hθ (La ++ (x, !s) :: (x, s) :: Lc)
          (La ++ Lc) = _ from
          FramedHom.cval_slabClass hθ _ hcs La [(x, !s), (x, s)] [] Lc rfl rfl
            (by simp [Gen.dom]) (by simp [Gen.cod])
            ((admits_genClass_iff _).2 ⟨x, rfl, rfl⟩), ← ih]
      simp only [List.map_cons, evOfSlab, List.length_map]
      rw [zv_cap_append]
      cases s
      exacts [lineIso_pullW ⟨La, .cap (x, true), Lc⟩ _ (lineIso_cap hθ hθe true x),
        lineIso_pullW ⟨La, .cap (x, false), Lc⟩ _ (lineIso_cap hθ hθe false x)]

end Lyubashenko.Contraction
