/-
A level of coupons and a braid word in a braided category over the trivial group.
-/
import Canon.Lemmas.RibbonDiagram.RowComparison
import Canon.Lemmas.ShortProofs.SurgeryHQFT.Bridge.Proofs.Neutral
import Canon.Lemmas.TensorCat.PivotalTwistBalanced
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.RegionValue.SlotWindow
import Canon.Lemmas.FieldTheoryResults.Orbifold.Proofs.Book.SlotBraid
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.CouponColours
import Canon.Lemmas.FieldTheoryResults.SurgeryHQFT.Proofs.Algebra.DrawnColours

/-!
# Closed braids with coupons over the trivial group

Over the trivial group a crossing only exchanges the labels of a row, the morphism of a word is
the braid on the slots and the morphism of a level of coupons is the product of those of its
segments.  So the invariant of a closed braid with coupons is a ribbon trace.

## Main definitions

* `ShortProofs.SurgeryHQFT.levelHom`: a level of coupons between products of colours.

## Main results

* `ShortProofs.SurgeryHQFT.layerBottom_eq_ofFn`: the labels below the word.
* `ShortProofs.SurgeryHQFT.arrow_wordHom`: the morphism of a word is the braid on the slots.
* `ShortProofs.SurgeryHQFT.arrow_levelHom_inl`, `arrow_levelHom_inr`: a level, segment by segment.
* `ShortProofs.SurgeryHQFT.couponBraidTrace_eq_ribbonTrace`: the invariant as a ribbon trace.
* `ShortProofs.SurgeryHQFT.couponBraidTrace_congr_iso`: isomorphic colours give the same invariant.
-/

open CategoryTheory MonoidalCategory TensorCat FieldTheoryResults.SurgeryHQFT RibbonGraphB DefectTQFT
open DefectTQFT.SurgeryHQFT (rowMap rowMap_comp rowMap_id length_wordRow)
open TensorCat.BraidedGCrossed (overPUnit)
open Braid (strandPerm)
open Braid.BraidGroup (adjSwap)
open FieldTheoryResults.Orbifold (slotsObj slotsMap slotsMap_eqToHom cross headCross slotCross slotBraid
  slotsListIso adjSwap_succ_apply)
open RibbonDiagramB (arrow_comp_congr arrow_tensor_congr)

noncomputable section

universe w v' v u

namespace ShortProofs.SurgeryHQFT

section Rows

variable {ι : Type} {n : ℕ}

/-- A row over the trivial group is given by its labels. -/
theorem eq_ofFn_row (r : List (PUnit.{1} × ι)) (hr : r.length = n) :
    r = List.ofFn fun s : Fin n => ((1 : PUnit.{1}), (r[s.val]'(hr ▸ s.2)).2) := by
  refine List.ext_getElem (by simp [hr]) fun p hp hp' => ?_
  rw [List.getElem_ofFn]

/-- A crossing exchanges the labels of the two slots. -/
theorem crossRow_ofFn (d : ι → PUnit.{1}) : ∀ {n : ℕ} (i : Fin (n - 1)) (e : Bool) (a : Fin n → ι),
    crossRow d i.val e (List.ofFn fun s => ((1 : PUnit.{1}), a s)) =
      List.ofFn fun s => ((1 : PUnit.{1}), a (adjSwap n i s))
  | 0, i, _, _ => i.elim0
  | 1, i, _, _ => i.elim0
  | n + 2, ⟨0, _⟩, e, a => by
    simp only [List.ofFn_succ]
    cases e <;>
      refine List.cons_eq_cons.2 ⟨Prod.ext (Subsingleton.elim _ _)
        (congrArg a (Equiv.swap_apply_left _ _).symm), List.cons_eq_cons.2
        ⟨Prod.ext (Subsingleton.elim _ _) (congrArg a (Equiv.swap_apply_right _ _).symm),
          congrArg List.ofFn (funext fun s => Prod.ext rfl (congrArg a ?_))⟩⟩ <;>
      exact (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).symm
  | n + 2, ⟨i + 1, hi⟩, e, a => by
    rw [List.ofFn_succ (f := fun s => ((1 : PUnit.{1}), a s)),
      List.ofFn_succ (f := fun s => ((1 : PUnit.{1}), a (adjSwap (n + 2) ⟨i + 1, hi⟩ s)))]
    refine List.cons_eq_cons.2 ⟨Prod.ext rfl (congrArg a (Equiv.swap_apply_of_ne_of_ne
      (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])).symm), ?_⟩
    refine (crossRow_ofFn d (⟨i, by omega⟩ : Fin ((n + 1) - 1)) e fun s => a s.succ).trans
      (congrArg List.ofFn (funext fun s => ?_))
    rw [adjSwap_succ_apply i (by omega) s]

/-- A word carries the labels along its strands. -/
theorem wordRow_ofFn (d : ι → PUnit.{1}) : ∀ (w : List (Fin (n - 1) × Bool)) (a : Fin n → ι),
    wordRow d w (List.ofFn fun s => ((1 : PUnit.{1}), a s)) =
      List.ofFn fun s => ((1 : PUnit.{1}), a (strandPerm w s))
  | [], _ => rfl
  | x :: w, a => by
    rw [wordRow, wordRow_ofFn d w a, crossRow_ofFn]
    rfl

variable {m : ℕ} (d : ι → PUnit.{1}) (inputs outputs : Fin m → List (PUnit.{1} × ι))
  (shift : Fin m → PUnit.{1})

/-- The labels below the word are those above it, moved back along the strands. -/
theorem layerBottom_eq_ofFn {w : List (Fin (n - 1) × Bool)}
    {segs : List (Fin m ⊕ (PUnit.{1} × ι))}
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    {lab : Fin n → ι}
    (htop : layerTop inputs shift segs = List.ofFn fun s => ((1 : PUnit.{1}), lab s)) :
    layerBottom outputs shift segs =
      List.ofFn fun s => ((1 : PUnit.{1}), lab ((strandPerm w).symm s)) := by
  have hn : (layerBottom outputs shift segs).length = n := by
    rw [← length_wordRow (d := d) w, h, htop, List.length_ofFn]
  have hb := eq_ofFn_row _ hn
  rw [hb, wordRow_ofFn, htop, List.ofFn_inj] at h
  rw [hb]
  refine congrArg List.ofFn (funext fun s => ?_)
  simpa using congrFun h ((strandPerm w).symm s)

end Rows

section Arrows

variable {C : Type u} [Category.{v} C]

private theorem arrow_eqToHom {X Y : C} (h : X = Y) : Arrow.mk (eqToHom h) = Arrow.mk (𝟙 Y) := by
  subst h
  rfl

private theorem arrow_conj {X X' Y Y' : C} (h : X = X') (f : X' ⟶ Y') (h' : Y' = Y) :
    Arrow.mk (eqToHom h ≫ f ≫ eqToHom h') = Arrow.mk f :=
  arrow_mk_eqToHom_comp h f h'

private theorem arrow_inv {X X' Y Y' : C} (e : X ≅ Y) (e' : X' ≅ Y')
    (h : Arrow.mk e.hom = Arrow.mk e'.hom) : Arrow.mk e.inv = Arrow.mk e'.inv := by
  obtain rfl : X = X' := congrArg (fun φ : Arrow C => φ.left) h
  obtain rfl : Y = Y' := congrArg (fun φ : Arrow C => φ.right) h
  obtain rfl : e = e' := Iso.ext (Arrow.mk_injective _ _ h)
  rfl

variable [MonoidalCategory C] [BraidedCategory C]

private theorem arrow_headCross (e : Bool) {X X' Y Y' Z Z' : C} (hX : X = X') (hY : Y = Y')
    (hZ : Z = Z') : Arrow.mk (headCross e X Y Z) = Arrow.mk (headCross e X' Y' Z') := by
  subst hX hY hZ
  rfl

end Arrows

variable {k : Type w} [Field k] {A : Type u} [Category.{v} A] [Preadditive A] [Linear k A]
  [MonoidalCategory A] [MonoidalPreadditive A] [BraidedCategory A] {ι : Type}

variable (k) in
/-- The object of a row of labels is the product at the slots. -/
theorem rowObj_ofFn (V : ι → A) : ∀ {n : ℕ} (a : Fin n → ι),
    rowObj (overPUnit k A) V (List.ofFn fun s => ((1 : PUnit.{1}), a s)) = slotsObj fun s => V (a s)
  | 0, a => by simp [rowObj, List.ofFn_zero]
  | _ + 1, a => by
    rw [List.ofFn_succ]
    exact congrArg (V (a 0) ⊗ ·) (rowObj_ofFn V fun s => a s.succ)

section Word

variable {V : ι → A} {d : ι → PUnit.{1}} (hV : ∀ a, (overPUnit k A).grading.component (d a) (V a))

/-- A crossing at the first slot is the crossing of two objects. -/
theorem arrow_crossHom_zero (e : Bool) (x y : PUnit.{1} × ι) (r : List (PUnit.{1} × ι)) :
    Arrow.mk (crossHom (overPUnit k A) d V hV 0 e (x :: y :: r)) =
      Arrow.mk (headCross e (V x.2) (V y.2) (rowObj (overPUnit k A) V r)) := by
  cases e
  · change Arrow.mk ((α_ (V x.2) (V y.2) (rowObj (overPUnit k A) V r)).inv ≫
      ((𝟙 (V x.2) ≫ 𝟙 (V x.2)) ▷ V y.2 ≫ (β_ (V y.2) (V x.2)).inv) ▷ rowObj (overPUnit k A) V r ≫
        (α_ (V y.2) (V x.2) (rowObj (overPUnit k A) V r)).hom) = _
    simp [headCross, cross]
  · change Arrow.mk ((α_ (V x.2) (V y.2) (rowObj (overPUnit k A) V r)).inv ≫
      ((β_ (V x.2) (V y.2)).hom ≫ 𝟙 (V y.2) ▷ V x.2) ▷ rowObj (overPUnit k A) V r ≫
        (α_ (V y.2) (V x.2) (rowObj (overPUnit k A) V r)).hom) = _
    simp [headCross, cross]

/-- A crossing is the crossing of two neighbouring slots. -/
theorem arrow_crossHom : ∀ {n : ℕ} (i : Fin (n - 1)) (e : Bool) (a b : Fin n → ι)
    (hb : ∀ s, b s = a (adjSwap n i s)),
    Arrow.mk (crossHom (overPUnit k A) d V hV i.val e (List.ofFn fun s => ((1 : PUnit.{1}), b s))) =
      Arrow.mk (slotCross i e (a := fun s => V (a s)) (b := fun s => V (b s))
        fun s => congrArg V (hb s))
  | 0, i, _, _, _, _ => i.elim0
  | 1, i, _, _, _, _ => i.elim0
  | n + 2, ⟨0, _⟩, e, a, b, hb => by
    rw [List.ofFn_succ, List.ofFn_succ, arrow_crossHom_zero]
    rw [slotCross, slotsMap_eqToHom]
    refine Eq.trans ?_ (arrow_comp_congr ((arrow_tensor_congr (arrow_eqToHom _)
      (arrow_tensor_congr (arrow_eqToHom _) (arrow_eqToHom _))).trans
        (congrArg Arrow.mk (by rw [id_tensorHom_id, id_tensorHom_id]))) rfl).symm
    refine (arrow_headCross e ?_ ?_ ?_).trans (congrArg Arrow.mk (Category.id_comp _)).symm
    · exact congrArg V ((hb 0).trans (congrArg a (Equiv.swap_apply_left _ _)))
    · exact congrArg V ((hb (Fin.succ 0)).trans (congrArg a (Equiv.swap_apply_right _ _)))
    · refine (rowObj_ofFn k V fun s : Fin n => b s.succ.succ).trans (congrArg slotsObj
        (funext fun s => congrArg V ((hb s.succ.succ).trans (congrArg a
          (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff])))))) 
  | n + 2, ⟨i + 1, hi⟩, e, a, b, hb => by
    rw [List.ofFn_succ]
    change Arrow.mk (V (b 0) ◁ crossHom (overPUnit k A) d V hV i e _) = _
    rw [← id_tensorHom, slotCross]
    refine arrow_tensor_congr ?_ (arrow_crossHom (⟨i, by omega⟩ : Fin ((n + 1) - 1)) e
      (fun s => a s.succ) (fun s => b s.succ) fun s =>
        (hb s.succ).trans (congrArg a (adjSwap_succ_apply i (by omega) s)))
    rw [arrow_eqToHom, congrArg V ((hb 0).trans (congrArg a
      (Equiv.swap_apply_of_ne_of_ne (by simp [Fin.ext_iff]) (by simp [Fin.ext_iff]))))]

/-- **The morphism of a word is the braid on the slots.** -/
theorem arrow_wordHom {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (a : Fin n → ι),
    Arrow.mk (wordHom (overPUnit k A) d V hV w
        (List.ofFn fun s => ((1 : PUnit.{1}), a ((strandPerm w).symm s)))) =
      Arrow.mk (slotBraid w fun s => V (a s))
  | [], a => by
    change Arrow.mk (𝟙 (rowObj (overPUnit k A) V (List.ofFn fun s => ((1 : PUnit.{1}), a s)))) = _
    rw [rowObj_ofFn]
    rfl
  | x :: w, a => by
    have h₁ := arrow_wordHom w fun s => a (adjSwap n x.1 s)
    have h₂ : wordRow d w (List.ofFn fun s =>
          ((1 : PUnit.{1}), a ((strandPerm (x :: w)).symm s))) =
        List.ofFn fun s => ((1 : PUnit.{1}), a (adjSwap n x.1 s)) := by
      rw [wordRow_ofFn]
      refine congrArg List.ofFn (funext fun s => ?_)
      simp [Equiv.Perm.mul_def, adjSwap]
    rw [wordHom, slotBraid]
    refine arrow_comp_congr h₁ ?_
    exact (congrArg (fun r => Arrow.mk (crossHom (overPUnit k A) d V hV x.1.val x.2 r)) h₂).trans
      (arrow_crossHom hV x.1 x.2 a _ fun _ => rfl)

end Word

section Level

variable (k) in
/-- The product of colours of a row at the slots. -/
theorem arrow_rowIso_ofFn (V : ι → A) : ∀ {n : ℕ} (a : Fin n → ι),
    Arrow.mk (rowIso k V (List.ofFn fun s => ((1 : PUnit.{1}), a s))).hom =
      Arrow.mk (slotsListIso fun s => V (a s)).hom
  | 0, a => by
    rw [List.ofFn_zero]
    exact (arrow_eqToHom (congrArg RibbonGraphB.tensorList
      (List.ofFn_zero (f := fun s => V (a s))))).symm
  | _ + 1, a => by
    rw [List.ofFn_succ]
    have hl : (List.ofFn fun s => ((1 : PUnit.{1}), a (Fin.succ s))).map (fun p => V p.2) =
        List.ofFn fun s => V (a s.succ) := by
      simp [List.map_ofFn, Function.comp_def]
    refine (arrow_comp_congr (congrArg (fun l => Arrow.mk (tensorListCons (V (a 0)) l).hom) hl)
      ?_).trans ((arrow_comp_congr
        (arrow_eqToHom (congrArg RibbonGraphB.tensorList (List.ofFn_succ (f := fun s => V (a s)))))
        (rfl : Arrow.mk ((tensorListCons (V (a 0)) (List.ofFn fun s => V (a s.succ))).hom ≫
          (whiskerLeftIso (V (a 0)) (slotsListIso fun s => V (a s.succ))).hom) = _)).trans
        (congrArg Arrow.mk (Category.id_comp _))).symm
    rw [whiskerLeftIso_hom, whiskerLeftIso_hom, ← id_tensorHom, ← id_tensorHom]
    exact arrow_tensor_congr rfl (arrow_rowIso_ofFn V fun s => a s.succ)

variable (k) in
/-- The products of colours of renamed rows. -/
theorem arrow_rowIso_map {ι' : Type} (V : ι → A) (g : ι' → ι) : ∀ r : List (PUnit.{1} × ι'),
    Arrow.mk (rowIso k V (r.map (Prod.map id g))).hom =
      Arrow.mk (rowIso k (fun a => V (g a)) r).hom
  | [] => rfl
  | a :: r => by
    have hl : (r.map (Prod.map id g)).map (fun p => V p.2) = r.map fun p => V (g p.2) := by
      simp [List.map_map, Function.comp_def]
    refine arrow_comp_congr (congrArg (fun l => Arrow.mk (tensorListCons (V (g a.2)) l).hom) hl) ?_
    rw [whiskerLeftIso_hom, whiskerLeftIso_hom, ← id_tensorHom, ← id_tensorHom]
    exact arrow_tensor_congr rfl (arrow_rowIso_map V g r)

/-- A morphism between renamed rows, read between products of colours. -/
theorem arrow_rowIso_map_conj {ι' : Type} (V : ι → A) (g : ι' → ι) (r r' : List (PUnit.{1} × ι'))
    (f : rowObj (overPUnit k A) (fun a => V (g a)) r ⟶
      rowObj (overPUnit k A) (fun a => V (g a)) r') :
    Arrow.mk ((rowIso k V (r.map (Prod.map id g))).hom ≫
        (eqToHom (rowObj_map (overPUnit k A) V g r) ≫ f ≫
          eqToHom (rowObj_map (overPUnit k A) V g r').symm) ≫
        (rowIso k V (r'.map (Prod.map id g))).inv) =
      Arrow.mk ((rowIso k (fun a => V (g a)) r).hom ≫ f ≫
        (rowIso k (fun a => V (g a)) r').inv) :=
  arrow_comp_congr (arrow_rowIso_map k V g r)
    (arrow_comp_congr (arrow_conj _ f _) (arrow_inv _ _ (arrow_rowIso_map k V g r')))

variable {V : ι → A}

/-- The product of colours of two rows side by side. -/
theorem rowIso_append (l l' : List (PUnit.{1} × ι)) :
    (tensorListAppend (l.map fun p => V p.2) (l'.map fun p => V p.2)).hom ≫
        eqToHom (congrArg RibbonGraphB.tensorList
          (List.map_append (f := fun p : PUnit.{1} × ι => V p.2)).symm) ≫
          (rowIso k V (l ++ l')).hom ≫ (rowAppendIso (overPUnit k A) V l l').hom =
      (rowIso k V l).hom ⊗ₘ (rowIso k V l').hom := by
  induction l with
  | nil =>
    change (λ_ (RibbonGraphB.tensorList (l'.map fun p => V p.2))).hom ≫ 𝟙 _ ≫ (rowIso k V l').hom ≫
      (λ_ (rowObj (overPUnit k A) V l')).inv = 𝟙 (𝟙_ A) ⊗ₘ (rowIso k V l').hom
    simp
  | cons x l ih =>
    let o : PUnit.{1} × ι → A := fun p => V p.2
    have h' := tensorListCons_inv_eqToHom (o x)
      (List.map_append (f := o) (l₁ := l) (l₂ := l')).symm
    have ih' := congrArg (fun f => o x ◁ f) ih
    simp only [MonoidalCategory.whiskerLeft_comp] at ih'
    change ((tensorListCons (o x) (l.map o)).hom ▷ RibbonGraphB.tensorList (l'.map o) ≫
        (α_ (o x) (RibbonGraphB.tensorList (l.map o)) (RibbonGraphB.tensorList (l'.map o))).hom ≫
        o x ◁ (tensorListAppend (l.map o) (l'.map o)).hom ≫
        (tensorListCons (o x) (l.map o ++ l'.map o)).inv) ≫
        eqToHom (congrArg (fun M => RibbonGraphB.tensorList (o x :: M))
          (List.map_append (f := o) (l₁ := l) (l₂ := l')).symm) ≫
        ((tensorListCons (o x) ((l ++ l').map o)).hom ≫ o x ◁ (rowIso k V (l ++ l')).hom) ≫
        (o x ◁ (rowAppendIso (overPUnit k A) V l l').hom ≫
          (α_ (o x) (rowObj (overPUnit k A) V l) (rowObj (overPUnit k A) V l')).inv) =
      ((tensorListCons (o x) (l.map o)).hom ≫ o x ◁ (rowIso k V l).hom) ⊗ₘ (rowIso k V l').hom
    simp only [Category.assoc]
    rw [reassoc_of% h', Iso.inv_hom_id_assoc, reassoc_of% ih']
    simp only [o, MonoidalCategory.tensorHom_def, comp_whiskerRight, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    simp

/-- Morphisms of rows side by side, read between products of colours. -/
theorem arrow_rowIso_split {l l' b b' : List (PUnit.{1} × ι)}
    (M : rowObj (overPUnit k A) V l ⟶ rowObj (overPUnit k A) V b)
      (N : rowObj (overPUnit k A) V l' ⟶ rowObj (overPUnit k A) V b') :
    Arrow.mk ((rowIso k V (l ++ l')).hom ≫
        ((rowAppendIso (overPUnit k A) V l l').hom ≫ (M ⊗ₘ N) ≫
          (rowAppendIso (overPUnit k A) V b b').inv) ≫
        (rowIso k V (b ++ b')).inv) =
      Arrow.mk ((tensorListAppend (l.map fun p => V p.2) (l'.map fun p => V p.2)).inv ≫
        (((rowIso k V l).hom ≫ M ≫ (rowIso k V b).inv) ⊗ₘ
          ((rowIso k V l').hom ≫ N ≫ (rowIso k V b').inv)) ≫
        (tensorListAppend (b.map fun p => V p.2) (b'.map fun p => V p.2)).hom) := by
  refine (congrArg Arrow.mk ?_).trans (arrow_conj
    (congrArg RibbonGraphB.tensorList (List.map_append (f := fun p : PUnit.{1} × ι => V p.2))) _
    (congrArg RibbonGraphB.tensorList (List.map_append (f := fun p : PUnit.{1} × ι => V p.2)).symm))
  have h : ∀ {P Q R T T' : A} (t : P ≅ T) (e : T ≅ Q) (s : R ≅ T') (r : P ⟶ R),
      t.hom ≫ e.hom ≫ (e.inv ≫ t.inv ≫ r ≫ s.hom) ≫ s.inv = r :=
    fun t e s r => by simp
  have h₁ := rowIso_append (k := k) (V := V) l l'
  have h₂ := rowIso_append (k := k) (V := V) b b'
  rw [← cancel_mono (rowIso k V (b ++ b')).hom,
    ← cancel_mono (rowAppendIso (overPUnit k A) V b b').hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [h₂, tensorHom_comp_tensorHom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [← tensorHom_comp_tensorHom, ← h₁]
  simp

variable {m : ℕ} (inputs outputs : Fin m → List (PUnit.{1} × ι)) (shift : Fin m → PUnit.{1})

/-- Moving a row over the trivial group does nothing. -/
theorem map_moveLabel (g : PUnit.{1}) (r : List (PUnit.{1} × ι)) : r.map (moveLabel g) = r :=
  List.map_id'' (fun _ => rfl) r

/-- The comparison of a moved row is the identity. -/
theorem arrow_rowMoveIso (g : PUnit.{1}) : ∀ r : List (PUnit.{1} × ι),
    Arrow.mk (rowMoveIso (overPUnit k A) V g r).hom = Arrow.mk (𝟙 (rowObj (overPUnit k A) V r))
  | [] => rfl
  | a :: r => by
    change Arrow.mk ((𝟙 (V a.2) ⊗ₘ (rowMoveIso (overPUnit k A) V g r).hom) ≫
      𝟙 (V a.2 ⊗ rowObj (overPUnit k A) V r)) =
      Arrow.mk (𝟙 (V a.2 ⊗ rowObj (overPUnit k A) V r))
    exact (congrArg Arrow.mk (Category.comp_id _)).trans
      ((arrow_tensor_congr rfl (arrow_rowMoveIso g r)).trans
        (congrArg Arrow.mk (id_tensorHom_id _ _)))

variable (f : ∀ c, rowObj (overPUnit k A) V (inputs c) ⟶
  rowObj (overPUnit k A) V (outputs c))

variable (k) in
/-- A level of coupons between the products of the colours. -/
def levelHom (segs : List (Fin m ⊕ (PUnit.{1} × ι))) :
    RibbonGraphB.tensorList ((layerTop inputs shift segs).map fun p => V p.2) ⟶
      RibbonGraphB.tensorList ((layerBottom outputs shift segs).map fun p => V p.2) :=
  (rowIso k V _).hom ≫ layerHom (overPUnit k A) V inputs outputs shift f segs ≫
    (rowIso k V _).inv

/-- An empty level. -/
theorem levelHom_nil : levelHom k inputs outputs shift f [] = 𝟙 (𝟙_ A) := by
  change 𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A) ≫ 𝟙 (𝟙_ A) = _
  simp

/-- **A coupon beside the rest of a level.** -/
theorem arrow_levelHom_inl (c : Fin m) (segs : List (Fin m ⊕ (PUnit.{1} × ι))) :
    Arrow.mk (levelHom k inputs outputs shift f (.inl c :: segs)) =
      Arrow.mk ((tensorListAppend ((inputs c).map fun p => V p.2)
          ((layerTop inputs shift segs).map fun p => V p.2)).inv ≫
        (((rowIso k V (inputs c)).hom ≫ f c ≫ (rowIso k V (outputs c)).inv) ⊗ₘ
          levelHom k inputs outputs shift f segs) ≫
        (tensorListAppend ((outputs c).map fun p => V p.2)
          ((layerBottom outputs shift segs).map fun p => V p.2)).hom) := by
  rw [levelHom, layerHom]
  refine (arrow_rowIso_split _ _).trans ?_
  refine arrow_comp_congr (congrArg (fun l : List (PUnit.{1} × ι) => Arrow.mk (tensorListAppend
      (l.map fun p => V p.2) _).inv) (map_moveLabel _ _))
    (arrow_comp_congr (arrow_tensor_congr ?_ rfl) (congrArg (fun l : List (PUnit.{1} × ι) =>
      Arrow.mk (tensorListAppend (l.map fun p => V p.2) _).hom) (map_moveLabel _ _)))
  refine arrow_comp_congr (congrArg (fun l => Arrow.mk (rowIso k V l).hom) (map_moveLabel _ _))
    (arrow_comp_congr ?_ (congrArg (fun l => Arrow.mk (rowIso k V l).inv) (map_moveLabel _ _)))
  refine (arrow_comp_congr (arrow_rowMoveIso _ _)
    (arrow_comp_congr (rfl : _ = Arrow.mk (f c)) (arrow_inv _ (Iso.refl _)
      (arrow_rowMoveIso _ _)))).trans (congrArg Arrow.mk ?_)
  simp

/-- **A passing strand beside the rest of a level.** -/
theorem arrow_levelHom_inr (a : PUnit.{1} × ι) (segs : List (Fin m ⊕ (PUnit.{1} × ι))) :
    Arrow.mk (levelHom k inputs outputs shift f (.inr a :: segs)) =
      Arrow.mk ((tensorListAppend [V a.2] ((layerTop inputs shift segs).map fun p => V p.2)).inv ≫
        (𝟙 (RibbonGraphB.tensorList [V a.2]) ⊗ₘ levelHom k inputs outputs shift f segs) ≫
        (tensorListAppend [V a.2] ((layerBottom outputs shift segs).map fun p => V p.2)).hom) := by
  rw [levelHom, layerHom]
  refine (arrow_rowIso_split _ _).trans ?_
  refine arrow_comp_congr rfl (arrow_comp_congr (arrow_tensor_congr ?_ rfl) rfl)
  simp
  rfl

end Level

section Trace

variable [RightRigidCategory A] [PivotalCategoryB A]

omit [MonoidalPreadditive A] in
/-- The ribbon trace of the pivotal twist of a spherical category is its scalar trace. -/
theorem endScalar_ribbonTrace_pivotalTwist [IsSpherical A] {X : A} (f : X ⟶ X) :
    endScalar k (ribbonTrace (pivotalTwist A PivotalCategoryB.pivotalIso
        PivotalCategoryB.pivotalIso_naturality) f) = PivotalCategoryB.scalarTrace k f := by
  rw [ribbonTrace, pivotalTwist_hom_app_comp_drinfeldMorphism]
  change endScalar k (PivotalCategoryB.rightTrace f) = _
  rw [← IsSpherical.leftTrace_eq_rightTrace]
  rfl

omit [BraidedCategory A] [MonoidalPreadditive A] in
private theorem scalarTrace_eq_of_arrow {X Y : A} {f : X ⟶ X} {g : Y ⟶ Y}
    (h : Arrow.mk f = Arrow.mk g) :
    PivotalCategoryB.scalarTrace k f = PivotalCategoryB.scalarTrace k g := by
  obtain rfl : X = Y := congrArg (fun φ : Arrow A => φ.left) h
  rw [Arrow.mk_injective _ _ h]

variable {V : ι → A} {m n : ℕ} (inputs outputs : Fin m → List (PUnit.{1} × ι))
  (shift : Fin m → PUnit.{1})
  (f : ∀ c, rowObj (overPUnit k A) V (inputs c) ⟶
    rowObj (overPUnit k A) V (outputs c))
  {d : ι → PUnit.{1}} (hV : ∀ a, (overPUnit k A).grading.component (d a) (V a))

/-- **The invariant of a closed braid with coupons is the ribbon trace** of its level followed by
the braid on the slots. -/
theorem couponBraidTrace_eq_ribbonTrace [IsSpherical A] (w : List (Fin (n - 1) × Bool))
    (segs : List (Fin m ⊕ (PUnit.{1} × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (lab : Fin n → ι)
    (htop : layerTop inputs shift segs = List.ofFn fun s => ((1 : PUnit.{1}), lab s))
    (L : RibbonGraphB.tensorList (List.ofFn fun s => V (lab s)) ⟶
      RibbonGraphB.tensorList (List.ofFn fun s => V (lab ((strandPerm w).symm s))))
    (hL : Arrow.mk L = Arrow.mk (levelHom k inputs outputs shift f segs)) :
    couponBraidTrace (overPUnit k A) V inputs outputs shift f d hV w segs h =
      endScalar k (ribbonTrace (pivotalTwist A PivotalCategoryB.pivotalIso
          PivotalCategoryB.pivotalIso_naturality)
        (((slotsListIso fun s => V (lab s)).inv ≫ L ≫
            (slotsListIso fun s => V (lab ((strandPerm w).symm s))).hom) ≫
          slotBraid w fun s => V (lab s))) := by
  have hbot := layerBottom_eq_ofFn d inputs outputs shift h htop
  have hw : Arrow.mk (wordHom (overPUnit k A) d V hV w (layerBottom outputs shift segs)) =
      Arrow.mk (slotBraid w fun s => V (lab s)) :=
    (congrArg (fun r => Arrow.mk (wordHom (overPUnit k A) d V hV w r)) hbot).trans
      (arrow_wordHom hV w lab)
  have hlev : Arrow.mk ((slotsListIso fun s => V (lab s)).inv ≫ L ≫
        (slotsListIso fun s => V (lab ((strandPerm w).symm s))).hom) =
      Arrow.mk (layerHom (overPUnit k A) V inputs outputs shift f segs) := by
    refine (arrow_comp_congr (arrow_inv _ _ ((arrow_rowIso_ofFn k V lab).symm.trans
      (congrArg (fun r => Arrow.mk (rowIso k V r).hom) htop.symm)))
      (arrow_comp_congr hL ((arrow_rowIso_ofFn k V _).symm.trans
        (congrArg (fun r => Arrow.mk (rowIso k V r).hom) hbot.symm)))).trans
      (congrArg Arrow.mk ?_)
    simp [levelHom]
  rw [endScalar_ribbonTrace_pivotalTwist, couponBraidTrace, ← Category.assoc,
    PivotalCategoryB.scalarTrace_comp_comm]
  refine scalarTrace_eq_of_arrow (arrow_comp_congr hlev.symm ?_)
  exact (arrow_comp_congr hw ((arrow_eqToHom _).trans
    ((congrArg (fun r => Arrow.mk (𝟙 (rowObj (overPUnit k A) V r))) htop).trans
      (congrArg (fun Z => Arrow.mk (𝟙 Z)) (rowObj_ofFn k V lab))))).trans
        (congrArg Arrow.mk (Category.comp_id _))

end Trace

section Colours

variable {G : Type*} [Group G] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [RightRigidCategory C] [PivotalCategoryB C] {S : BraidedGCrossed k G C}
  {V V' : ι → C} {d : ι → G} {m : ℕ}

/-- **Isomorphic colours give the same invariant.** -/
theorem couponBraidTrace_congr_iso (inputs outputs : Fin m → List (G × ι)) (shift : Fin m → G)
    (hlen : ∀ c, (inputs c).length = (outputs c).length)
    (hV : ∀ a, S.grading.component (d a) (V a)) (hV' : ∀ a, S.grading.component (d a) (V' a))
    (e : ∀ a, V a ≅ V' a)
    (f : ∀ c, rowObj S V (inputs c) ⟶ rowObj S V (outputs c))
    (f' : ∀ c, rowObj S V' (inputs c) ⟶ rowObj S V' (outputs c))
    (hf : ∀ c, rowMap S (inputs c) (fun _ a => (e a).hom) ≫ f' c =
      f c ≫ rowMap S (outputs c) (fun _ a => (e a).hom))
    {n : ℕ} (w : List (Fin (n - 1) × Bool)) (segs : List (Fin m ⊕ (G × ι)))
    (h : wordRow d w (layerBottom outputs shift segs) = layerTop inputs shift segs)
    (hn : (layerTop inputs shift segs).length = n) :
    couponBraidTrace S V' inputs outputs shift f' d hV' w segs h =
      couponBraidTrace S V inputs outputs shift f d hV w segs h := by
  let e₁ : ℕ → ∀ a, V a ⟶ V' a := fun _ a => (e a).hom
  let e₂ : ℕ → ∀ a, V' a ⟶ V a := fun _ a => (e a).inv
  have hlay : rowMap S (layerTop inputs shift segs) e₁ ≫
      layerHom S V' inputs outputs shift f' segs =
      layerHom S V inputs outputs shift f segs ≫ rowMap S (layerBottom outputs shift segs) e₁ :=
    rowMap_layerHom inputs S outputs shift f f' hlen hf segs e₁ e₁ (fun _ _ => rfl)
      fun _ _ => ⟨rfl, rfl⟩
  have hword := wordHom_eqToHom_rowMap S hV hV' w h hn e₁ e₁ fun _ => rfl
  have h₂₁ : rowMap S (layerBottom outputs shift segs) e₂ ≫
      rowMap S (layerBottom outputs shift segs) e₁ = 𝟙 _ := by
    simp [rowMap_comp, e₁, e₂, rowMap_id]
  have h₁₂ : rowMap S (layerBottom outputs shift segs) e₁ ≫
      rowMap S (layerBottom outputs shift segs) e₂ = 𝟙 _ := by
    simp [rowMap_comp, e₁, e₂, rowMap_id]
  rw [couponBraidTrace, couponBraidTrace, ← Category.id_comp (wordHom S d V' hV' w _ ≫ _),
    ← h₂₁, Category.assoc, ← reassoc_of% hword, hlay, PivotalCategoryB.scalarTrace_comp_comm]
  simp only [Category.assoc]
  rw [h₁₂, Category.comp_id]

/-- Isomorphic colours of the link give the same invariant of a drawing. -/
theorem drawnTrace_congr_link {X : Type v'} [TopologicalSpace X] {x : X}
    {φ : FundamentalGroup.Concat X x ≃* G} {P : Filling S φ} (Q : SurgeryPresentation P)
    {Arc : P.graph.Arc → C} (hA : ∀ a, S.grading.component (P.colouring.degree a) (Arc a))
    {B B' : Fin Q.components → C} (hB : ∀ c, S.grading.component (Q.linkDegree c) (B c))
    (hB' : ∀ c, S.grading.component (Q.linkDegree c) (B' c)) (e : ∀ c, B c ≅ B' c)
    (f : ∀ c, rowObj S Arc (P.colouring.inputs c) ⟶ rowObj S Arc (P.colouring.outputs c)) :
    Q.drawnTrace hA hB' f = Q.drawnTrace hA hB f := by
  refine couponBraidTrace_congr_iso _ _ _
    (fun c => by rw [P.length_drawnInputs, P.length_drawnOutputs]) _ _
    (fun a => match a with
      | .inl b => Iso.refl (Arc b)
      | .inr c => e c) _ _ (fun c => ?_) _ _ _ Q.length_eq
  have key : ∀ {X X' Y Z Z' W : C} (a : X ⟶ X') (h : X = Y) (h' : X' = Y) (b : Z ⟶ Z') (g : Y ⟶ W)
      (hz : Z = W) (hz' : Z' = W), a ≫ eqToHom h' = eqToHom h → b ≫ eqToHom hz' = eqToHom hz →
      a ≫ eqToHom h' ≫ g ≫ eqToHom hz'.symm = (eqToHom h ≫ g ≫ eqToHom hz.symm) ≫ b := by
    intro X X' Y Z Z' W a h h' b g hz hz' ha hb
    subst h h' hz hz'
    simp_all
  refine key _ (rowObj_map S (Sum.elim Arc B) Sum.inl (P.colouring.inputs c))
    (rowObj_map S (Sum.elim Arc B') Sum.inl (P.colouring.inputs c)) _ (f c)
    (rowObj_map S (Sum.elim Arc B) Sum.inl (P.colouring.outputs c))
    (rowObj_map S (Sum.elim Arc B') Sum.inl (P.colouring.outputs c)) ?_ ?_ <;>
  · refine (rowMap_map S Sum.inl _ _).trans ((congrArg (eqToHom _ ≫ ·) ?_).trans
      (Category.comp_id _))
    exact rowMap_id S _

end Colours

end ShortProofs.SurgeryHQFT

end
