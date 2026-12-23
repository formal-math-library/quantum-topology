import Canon.Other.Proofs.Lemmas.QuantumInvariant.EvaluationRibbon
import Canon.Lyubashenko.Proofs.Contraction.Minima

/-!
# A minimum with its direction turned

A minimum whose left end points down is one whose left end points up, followed by a curl on the
left strand and a crossing, also when it closes an arc: the legs of the coend for the two
directions differ by the twisted braiding.

## Main definitions

* `Lyubashenko.Contraction.flipEvs`: the curl and the crossing.

## Main results

* `Lyubashenko.Contraction.sim_cupFlip`
-/

open CategoryTheory MonoidalCategory ExactPairing Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

/-- A curl on the strand at `i` and then a crossing with its right neighbour. -/
def flipEvs (i : ℕ) : List Ev := [.cup (i + 1) true, .cross i true, .cap (i + 1), .cross i true]

theorem valid_flipEvs {a : List Ev} (l r : List Bool) :
    Valid (flipEvs l.length ++ a) (l ++ true :: false :: r) ↔
      Valid a (l ++ false :: true :: r) := by
  have e1 : insert2 (l ++ true :: false :: r) (l.length + 1) true false =
      l ++ true :: true :: false :: false :: r := by
    rw [show l ++ true :: false :: r = (l ++ [true]) ++ false :: r by simp,
      show l.length + 1 = (l ++ [true]).length by simp, insert2_append]
    simp
  have e2 : erase2 (l ++ true :: true :: false :: false :: r) (l.length + 1) =
      l ++ true :: false :: r := by
    rw [show l ++ true :: true :: false :: false :: r = (l ++ [true]) ++ true :: false :: false :: r
      by simp, show l.length + 1 = (l ++ [true]).length by simp, erase2_append]
    simp
  simp only [flipEvs, List.cons_append, List.nil_append, Valid, Bool.not_true, e1, swapAt_append,
    e2]
  refine ⟨fun h => h.2.2.2.2.2, fun h => ⟨by simp, by simp, by simp; omega, ?_, by simp, h⟩⟩
  rw [List.getElem?_append_right (by omega), List.getElem?_append_right (by omega)]
  simp [show l.length + 1 + 1 - l.length = 2 by omega]

theorem mate_flipEvs {a : List Ev} {E : List Bool} {i : ℕ} (hV : Valid (.cross i true :: a) E) :
    mate (flipEvs i ++ a) = mate (.cross i true :: a) := by
  funext n
  exact mate_curlRight (hV.mate.ne (n := i) (Nat.lt_of_succ_lt hV.1)) n

/-- A minimum and then a crossing of its ends pair as the minimum turned. -/
theorem mate_cup_swap {a : List Ev} {E : List Bool} (hm : IsArcPairing (mate a) E) {i n : ℕ}
    (o d d' : Bool) (hi : i + 1 < E.length) (hn : ins2 i n < E.length) :
    mate (.cup i d :: .cross i o :: a) n = mate (.cup i d' :: a) n := by
  obtain ⟨n0, n1⟩ := ins2_ne i n
  have := hm.inv i (by omega)
  have := hm.inv (i + 1) hi
  have := hm.inv _ hn
  have := hm.ne (n := i) (by omega)
  have := hm.ne hi
  rw [mate_cup, mate_cup]
  refine congrArg _ ?_
  simp only [jump, mate, Equiv.swap_apply_def]
  grind

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- A curl is the twist of its strand. -/
theorem evalEq_curl_twist (a : TangleEnd C) :
    Same [⟨[a], .cup a, []⟩, ⟨[], .crossing a a true, [a.flip]⟩, ⟨[a], .cap a, []⟩]
      [arrowS [] [] (a := a) (b := a) (twist (endObject id a)).hom] := by
  refine ⟨[a], [a], (curlDiagram a).isPath, ⟨rfl, rfl⟩, ?_⟩
  refine (eval_curlDiagram (F := id) (G := boxMap) a).trans ?_
  change _ = 𝟙 (endsObject id [a]) ≫ Slice.eval id boxMap
    (arrowS [] [] (a := a) (b := a) (twist (endObject id a)).hom) ≫ 𝟙 (endsObject id [a])
  simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, Generator.src,
    Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons, tensorList_nil,
    tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom, Iso.trans_inv, Iso.symm_hom,
    Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  monoidal

/-- The coevaluations for the two directions differ by the twisted braiding. -/
theorem evalEq_cup_turn (c : C) :
    Same [⟨[], .cup (c, false), []⟩]
      [⟨[], .cup (c, true), []⟩, arrowS [] [(c, false)] (a := (c, true)) (b := (c, true))
        (twist c).hom, ⟨[], .crossing (c, true) (c, false) true, []⟩] := by
  refine ⟨[], [(c, false), (c, true)], ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (c, false), []⟩ ≫
      𝟙 (endsObject id [(c, false), (c, true)]) =
    𝟙 (endsObject id []) ≫ Slice.eval id boxMap ⟨[], .cup (c, true), []⟩ ≫
      𝟙 (endsObject id [(c, true), (c, false)]) ≫
        Slice.eval id boxMap (arrowS [] [(c, false)] (a := (c, true)) (b := (c, true))
          (twist c).hom) ≫ 𝟙 (endsObject id [(c, true), (c, false)]) ≫
        Slice.eval id boxMap ⟨[], .crossing (c, true) (c, false) true, []⟩ ≫
      𝟙 (endsObject id [(c, false), (c, true)])
  simp only [arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval, crossingMap, cupMap,
    Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append, tensorList_cons,
    tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom, whiskerLeftIso_inv]
  dsimp [endObject, TangleEnd.flip, leftCoevaluation]
  calc
    _ = 𝟙 _ ⊗≫ (η_ c (cᘁ : C) ≫ (β_ c (cᘁ : C)).hom ≫ (cᘁ : C) ◁ (twist c).hom) ▷ 𝟙_ C ⊗≫
        𝟙 _ := by monoidal
    _ = _ := by rw [← BraidedCategory.braiding_naturality_left]; monoidal

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F}

/-- The legs for the two directions differ by the twisted braiding. -/
theorem evalEq_leg_turn (X : C) :
    Same [legS j [] [] true X]
      [arrowS [] [(X, false)] (a := (X, true)) (b := (X, true)) (twist X).hom,
        ⟨[], .crossing (X, true) (X, false) true, []⟩, legS j [] [] false X] := by
  refine ⟨[(X, true), (X, false)], [(F, true)], ⟨rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, ?_⟩
  change 𝟙 (endsObject id [(X, true), (X, false)]) ≫ Slice.eval id boxMap (legS j [] [] true X) ≫
      𝟙 (endsObject id [(F, true)]) =
    𝟙 (endsObject id [(X, true), (X, false)]) ≫
      Slice.eval id boxMap (arrowS [] [(X, false)] (a := (X, true)) (b := (X, true))
        (twist X).hom) ≫ 𝟙 (endsObject id [(X, true), (X, false)]) ≫
      Slice.eval id boxMap ⟨[], .crossing (X, true) (X, false) true, []⟩ ≫
      𝟙 (endsObject id [(X, false), (X, true)]) ≫
      Slice.eval id boxMap (legS j [] [] false X) ≫ 𝟙 (endsObject id [(F, true)])
  simp only [legS, legBox, pairIso, arrowS, arrow, boxMap, Slice.eval, padEnds, Generator.eval,
    crossingMap, Generator.src, Generator.tgt, Slice.tgt, List.nil_append, List.cons_append,
    tensorList_cons, tensorList_nil, tensorListAppendIso_cons, tensorListAppendIso_nil,
    Iso.trans_hom, Iso.trans_inv, Iso.symm_hom, Iso.symm_inv, whiskerLeftIso_hom,
    whiskerLeftIso_inv]
  dsimp [endObject]
  simp only [whiskerRightIso_hom, whiskerLeftIso_hom]
  monoidal

variable [HasZeroMorphisms C] {α : 𝟙_ C ⟶ F}

/-- The value of the curl and the crossing. -/
theorem zv_flipEvs {a : List Ev} {l r : List (TangleEnd C)} {x x' : C}
    (hV : Valid (.cross l.length true :: a) (l.map Prod.snd ++ true :: false :: r.map Prod.snd))
    (hx : (l ++ (x, true) :: (x', false) :: r)[mate (.cross l.length true :: a) l.length]?.map
      Prod.fst = some x) :
    zv j α (flipEvs l.length ++ a) (l ++ (x, true) :: (x', false) :: r) =
      pullW [arrowS l ((x', false) :: r) (a := (x, true)) (b := (x, true)) (twist x).hom,
        ⟨l, .crossing (x, true) (x', false) true, r⟩] (zv j α a)
        (l ++ (x, true) :: (x', false) :: r) := by
  obtain ⟨h1, h2⟩ := mate_curlRight_inner (a := .cross l.length true :: a) (o := true)
    (hV.mate.ne (n := l.length) (by simp))
  have hcol : joinColour (.cross l.length true :: .cap (l.length + 1) ::
      .cross l.length true :: a) (l ++ (x, true) :: (x', false) :: r) (l.length + 1) = x := by
    obtain ⟨w, hw, hw'⟩ := Option.map_eq_some_iff.1 hx
    rw [joinColour, h2, endAt, List.getD_eq_getElem?_getD, hw]
    exact hw'
  have e1 := zv_cup_join_succ (j := j) (α := α)
    (.cross l.length true :: .cap (l.length + 1) :: .cross l.length true :: a) true l
    ((x', false) :: r) (x, true) h1
  rw [hcol] at e1
  have p1 : IsPath (l ++ (x, true) :: (x', false) :: r)
      [(⟨l ++ [(x, true)], .cup (x, true), (x', false) :: r⟩ : Sl C)]
      (l ++ (x, true) :: (x, true) :: (x, false) :: (x', false) :: r) :=
    ⟨by simp [Slice.src, Generator.src],
      by simp [IsPath, Slice.tgt, Generator.tgt, TangleEnd.flip]⟩
  have p2 : IsPath (l ++ (x, true) :: (x, true) :: (x, false) :: (x', false) :: r)
      [(⟨l, .crossing (x, true) (x, true) true, (x, false) :: (x', false) :: r⟩ : Sl C)]
      (l ++ (x, true) :: (x, true) :: (x, false) :: (x', false) :: r) := ⟨rfl, rfl⟩
  have p3 : IsPath (l ++ (x, true) :: (x, true) :: (x, false) :: (x', false) :: r)
      [(⟨l ++ [(x, true)], .cap (x, true), (x', false) :: r⟩ : Sl C)]
      (l ++ (x, true) :: (x', false) :: r) :=
    ⟨by simp [Slice.src, Generator.src, TangleEnd.flip],
      by simp [IsPath, Slice.tgt, Generator.tgt]⟩
  refine (e1.trans (pullW_cons_congr p1 ((zv_cross_append _ true l _ _ _).trans
    (pullW_cons_congr p2 ((zv_cap_succ _ l _ _ _ _).trans
      (pullW_cons_congr p3 (zv_cross_append a true l r _ _))))))).trans ?_
  have e := pullW_eq_of_evalEq (evalEq_curl_twist (C := C) (x, true)) l ((x', false) :: r)
    (L := l ++ (x, true) :: (x', false) :: r) (t := l ++ (x, true) :: (x', false) :: r)
    (t' := l ++ (x, true) :: (x', false) :: r)
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
      TangleEnd.flip])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt, arrowS])
    (pullW [⟨l, .crossing (x, true) (x', false) true, r⟩] (zv j α a))
  simpa [Slice.whisker, arrowS, TangleEnd.flip, endObject] using e

/-- A minimum may be turned. -/
theorem sim_cupFlip (hj : IsRightDualCoend F j) {a : List Ev} {D : List Bool} {i : ℕ}
    (hV : Valid (.cup i false :: a) D) :
    Sim j α D (.cup i false :: a) (.cup i true :: (flipEvs i ++ a)) := by
  obtain ⟨hi, ha⟩ := hV
  obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, D = l ++ r ∧ l.length = i :=
    ⟨D.take i, D.drop i, (List.take_append_drop _ _).symm, by simp; omega⟩
  rw [insert2_append, Bool.not_false] at ha
  have hX : Valid (.cross l.length true :: a) (l ++ true :: false :: r) :=
    ⟨by simp, by rwa [swapAt_append]⟩
  have hmT := mate_flipEvs hX
  refine ⟨⟨hi, by rwa [insert2_append]⟩,
    ⟨hi, by rw [insert2_append]; exact (valid_flipEvs _ _).2 ha⟩, fun n hn => ?_, fun L hL hf => ?_⟩
  · have hn' : ins2 l.length n < (l ++ false :: true :: r).length := by
      simp at hn ⊢; unfold ins2; split_ifs <;> omega
    rw [mate_cup _ _ true, hmT, ← mate_cup _ _ true]
    exact (mate_cup_swap ha.mate true true false (by simp) hn').symm
  obtain ⟨l', r', rfl, hl', hl₂, hr₂⟩ : ∃ l' r', L = l' ++ r' ∧ l'.length = l.length ∧
      l'.map Prod.snd = l ∧ r'.map Prod.snd = r := by
    obtain ⟨l', r', e, e1, e2⟩ := List.map_eq_append_iff.1 hL
    exact ⟨l', r', e, by rw [← e1, List.length_map], e1, e2⟩
  subst hl₂ hr₂
  rw [← hl'] at hmT hX hf ⊢
  have hm := ha.mate
  have hlen : (l'.map Prod.snd ++ false :: true :: r'.map Prod.snd).length =
      l'.length + (r'.length + 2) := by simp
  have hs : ∀ y, y ≠ l'.length → y ≠ l'.length + 1 →
      Equiv.swap l'.length (l'.length + 1) y = y := fun y h h' =>
    Equiv.swap_apply_of_ne_of_ne h h'
  by_cases hc : mate a l'.length = l'.length + 1
  · have hc' : mate (.cross l'.length true :: a) l'.length = l'.length + 1 := by
      simp [mate, ← hc, hm.inv l'.length (by omega)]
    obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (l := l') (r := r') (d := false) ha hc
    have hH' : IsLift j l' r' true (zv j α (flipEvs l'.length ++ a)) H := by
      intro X
      simp only [List.cons_append, List.nil_append]
      rw [zv_flipEvs hX (by rw [hc']; simp)]
      have p : IsPath (l' ++ (X, true) :: (X, false) :: r')
          [arrowS l' ((X, false) :: r') (a := (X, true)) (b := (X, true)) (twist X).hom,
            (⟨l', .crossing (X, true) (X, false) true, r'⟩ : Sl C)]
          (l' ++ (X, false) :: (X, true) :: r') := ⟨rfl, rfl, rfl⟩
      have hX' := hH X
      simp only [List.cons_append, List.nil_append] at hX'
      refine Eq.trans ?_ (pullW_congr p hX')
      rw [pullW_run]
      have e := pullW_eq_of_evalEq (evalEq_leg_turn (j := j) X) l' r'
        (L := l' ++ (X, true) :: (X, false) :: r') (t := l' ++ (F, true) :: r')
        (t' := l' ++ (F, true) :: r')
        (by simp [IsPath, legS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
        (by simp [IsPath, legS, arrowS, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
          Generator.tgt]) H
      simpa [Slice.whisker, legS, arrowS] using e
    rw [zv_cup_close hj a false l' r' hc hH, zv_cup_close hj _ true l' r' (by rw [hmT, hc']) hH']
  · have hne := hm.ne (n := l'.length) (by omega)
    have hne1 := hm.ne (n := l'.length + 1) (by omega)
    have hc1 : mate a (l'.length + 1) ≠ l'.length := fun e => hc (by
      have := hm.inv (l'.length + 1) (by omega); rwa [e] at this)
    have hmc : mate (.cross l'.length true :: a) l'.length = mate a (l'.length + 1) := by
      simp [mate, hs _ hc1 hne1]
    have hcT : mate (flipEvs l'.length ++ a) l'.length ≠ l'.length + 1 := by
      rw [hmT, hmc]; exact hne1
    generalize hx : joinColour a (l' ++ r') l'.length = x
    have hp : del2 l'.length (mate a l'.length) < (l' ++ r').length := by
      have := hm.lt l'.length (by omega)
      unfold del2; simp at *; split_ifs <;> omega
    have hq : (l' ++ r')[del2 l'.length (mate a (l'.length + 1))]?.map Prod.fst = some x := by
      have e := hf _ hp
      rw [getElem?_map_joinColour hp, hx] at e
      rw [mate_cup, ins2_del2 hne hc, jump, if_pos (hm.inv _ (by omega))] at e
      exact e
    have hcol : joinColour (flipEvs l'.length ++ a) (l' ++ r') l'.length = x := by
      obtain ⟨w, hw, hw'⟩ := Option.map_eq_some_iff.1 hq
      rw [joinColour, hmT, hmc, endAt, List.getD_eq_getElem?_getD, hw]
      exact hw'
    rw [zv_cup_join a false l' r' hc, hx, zv_cup_join _ true l' r' hcT, hcol]
    have hz := zv_flipEvs (j := j) (α := α) (a := a) (l := l') (r := r') (x := x) (x' := x) hX (by
      rw [hmc]
      conv_lhs => rw [← insert2_append, ← ins2_del2 hc1 hne1]
      rw [getElem?_insert2 (by simp)]
      exact hq)
    rw [pullW_cons_congr (t := l' ++ (x, true) :: (x, false) :: r') (by
      simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt, TangleEnd.flip]) hz]
    have e := pullW_eq_of_evalEq (evalEq_cup_turn x) l' r'
      (L := l' ++ r') (t := l' ++ (x, false) :: (x, true) :: r')
      (t' := l' ++ (x, false) :: (x, true) :: r')
      (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        TangleEnd.flip])
      (by simp [IsPath, arrowS, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
        TangleEnd.flip]) (zv j α a)
    simpa [Slice.whisker, arrowS] using e

end Lyubashenko.Contraction
