import Canon.Lyubashenko.Proofs.Bichrome.Value
import Canon.Other.Proofs.Lemmas.QuantumInvariant.ColourSubstitution

/-!
# Reversed red components keep the value

A map of colours that is the identity on blue ones, with red colours whose strands are turned
round, acts on a word with red and blue colours.  The lowered ends and their vector stay, and what
is left is turned round.  So for an element fixed by the reversals of the legs the value of the
new word is that of the old one, with the red colours pulled back.

## Main results

* `Lyubashenko.Bichrome.isSeparated_redirect`: blue coupons stay blue.
* `Lyubashenko.Bichrome.value_redirect`: the value of a turned and recoloured word.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Words

variable {κ : Type u} {κ' : Type w} (g : κ → κ') (s : κ → Bool)

/-- Turned crossings and maxima have the old events. -/
theorem evs_map_redirect_of_cupFree {u : List (Slice κ (NoCoupon κ))} (h : CupFree u) :
    evs (u.map (Slice.redirect g s)) = evs u := by
  simp only [evs, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | cup a => exact absurd rfl (h _ hx a)
  | _ => simp [evOf, Slice.redirect, Generator.redirect]

/-- The events of a turned word do not see the strands on the right. -/
theorem evs_map_redirect_whisker_right (u : List (Slice κ (NoCoupon κ)))
    (R : List (TangleEnd κ)) :
    evs ((u.map (Slice.whisker · [] R)).map (Slice.redirect g s)) =
      evs (u.map (Slice.redirect g s)) := by
  simp only [evs, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l, x, r⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [evOf, Slice.whisker, Slice.redirect, Generator.redirect]

end Words

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [HasZeroMorphisms C] {red : C → Prop} {g : C → C} {s : C → Bool}

/-- A slice with mapped colours, the strands of chosen colours turned round. -/
abbrev redirectSlice (g : C → C) (s : C → Bool) : Sl C → Sl C :=
  Slice.mapEnds (redirectEnd g s) (castBox (redirectEnd g s))

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] [HasZeroMorphisms C] in
/-- Blue ends are fixed. -/
theorem redirectEnd_of_blue (hb : ∀ X, ¬ red (g X) → g X = X ∧ s X = false) {a : TangleEnd C}
    (ha : ¬ red (g a.1)) : redirectEnd g s a = a := by
  simp [redirectEnd, hb _ ha]

omit [HasZeroMorphisms C] in
/-- A generator with a blue block has blue ends. -/
theorem not_red_of_block {x : Generator C (Box C)} (hx : ∀ a ∈ block x, ¬ red (g a.1)) :
    (∀ a ∈ x.src, ¬ red (g a.1)) ∧ ∀ a ∈ x.tgt, ¬ red (g a.1) :=
  ⟨fun a ha => hx a.flip (List.mem_append_left _
      (List.mem_reverse.2 (List.mem_map_of_mem ha))),
    fun a ha => hx a (List.mem_append_right _ ha)⟩

/-- The kept generators are the turned kept generators. -/
theorem keep_mapEnds (x : Generator C (Box C)) :
    keep red (x.mapEnds (redirectEnd g s) (castBox (redirectEnd g s))) =
      (keep (fun X => red (g X)) x).map (Generator.redirect g s) := by
  cases x with
  | cup a =>
    simp only [Generator.mapEnds, keep, redirectEnd]
    split_ifs <;> rfl
  | _ => rfl

/-- A lowered generator stays. -/
theorem mapEnds_of_keep_none (hb : ∀ X, ¬ red (g X) → g X = X ∧ s X = false)
    {x : Generator C (Box C)} (hk : keep (fun X => red (g X)) x = none)
    (hx : ∀ a ∈ block x, ¬ red (g a.1)) :
    x.mapEnds (redirectEnd g s) (castBox (redirectEnd g s)) = x := by
  obtain ⟨hs, ht⟩ := not_red_of_block hx
  cases x with
  | crossing a b o => simp [keep] at hk
  | cap a => simp [keep] at hk
  | cup a =>
    exact congrArg Generator.cup (redirectEnd_of_blue hb (ht a (by simp [Generator.tgt])))
  | @coupon u t box =>
    have fixed : ∀ m : List (TangleEnd C), (∀ a ∈ m, ¬ red (g a.1)) →
        m.map (redirectEnd g s) = m := fun m hm =>
      (List.map_congr_left fun a ha => redirectEnd_of_blue hb (hm a ha)).trans (List.map_id' m)
    have e := CouponLabel.mk_castBox (redirectEnd g s) ⟨u, t, box⟩ (fixed u hs) (fixed t ht)
    exact congrArg (fun a : CouponLabel C (CouponColour C) =>
      (Generator.coupon a.box : Generator C (Box C))) e

/-- Blue coupons and minima stay blue. -/
theorem isSeparated_redirect (hb : ∀ X, ¬ red (g X) → g X = X ∧ s X = false)
    {W : List (Sl C)} (hW : IsSeparated (fun X => red (g X)) W) :
    IsSeparated red (W.map (redirectSlice g s)) := by
  intro y hy hk a ha
  obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
  simp only [Slice.mapEnds, keep_mapEnds, Option.map_eq_none_iff] at hk
  simp only [Slice.mapEnds, mapEnds_of_keep_none hb hk (hW x hx hk)] at ha
  have h : ¬ red (g a.1) := hW x hx hk a ha
  rwa [(hb _ h).1] at h

/-- The normal form of a turned word has the lowered ends and their vector, and the turned word
left. -/
theorem nf_redirect (hb : ∀ X, ¬ red (g X) → g X = X ∧ s X = false) :
    ∀ {W : List (Sl C)}, IsSeparated (fun X => red (g X)) W →
      (nf red (W.map (redirectSlice g s))).ends = (nf (fun X => red (g X)) W).ends ∧
      (nf red (W.map (redirectSlice g s))).vec = (nf (fun X => red (g X)) W).vec ∧
      evs (nf red (W.map (redirectSlice g s))).word =
        evs ((nf (fun X => red (g X)) W).word.map (Slice.redirect g s))
  | [], _ => ⟨rfl, rfl, rfl⟩
  | x :: W, hW => by
    obtain ⟨he, hv, hw⟩ := nf_redirect hb fun y hy => hW y (List.mem_cons_of_mem x hy)
    obtain ⟨le, lv, lw⟩ : (low red (redirectSlice g s x)).ends =
          (low (fun X => red (g X)) x).ends ∧
        (low red (redirectSlice g s x)).vec = (low (fun X => red (g X)) x).vec ∧
        evs (low red (redirectSlice g s x)).word =
          evs ((low (fun X => red (g X)) x).word.map (Slice.redirect g s)) := by
      rcases hk : keep (fun X => red (g X)) x.gen with _ | y
      · have hk' : keep red (redirectSlice g s x).gen = none := by
          simp [Slice.mapEnds, keep_mapEnds, hk]
        rw [low_of_keep_none hk, low_of_keep_none hk',
          evs_map_redirect_of_cupFree g s (cupFree_carryWord _ _ _ _ _)]
        simp only [Slice.mapEnds, mapEnds_of_keep_none hb hk (hW x List.mem_cons_self hk)]
        exact ⟨trivial, trivial, evs_carryWord_congr (by simp) rfl (by simp) rfl⟩
      · have hk' : keep red (redirectSlice g s x).gen = some (y.redirect g s) := by
          simp [Slice.mapEnds, keep_mapEnds, hk]
        rw [low_of_keep hk, low_of_keep hk']
        exact ⟨rfl, rfl, rfl⟩
    simp only [List.map_cons, nf, Normal.below, List.map_append, evs_append,
      evs_map_whisker_right, evs_map_redirect_whisker_right]
    exact ⟨by rw [le, he], by rw [lv, hv, he], by rw [lw, hw]⟩

variable [BraidedCategory C] [Canon.RibbonCategory C]

omit [HasZeroMorphisms C] in
/-- Unmarked lines are joined by the identity. -/
theorem revIso_unmarked : ∀ E : List (TangleEnd C),
    ∃ h, (revIso (E.map fun a => (((a.1, false), a.2) : TangleEnd (C × Bool)))).hom = eqToHom h
  | [] => ⟨rfl, Category.id_comp _⟩
  | (X, d) :: E => by
    obtain ⟨h, e⟩ := revIso_unmarked E
    simp only [revIso, Iso.trans_hom, Iso.symm_hom] at e
    have key : ∀ {A P Q R : C} (i : R ≅ P) (k : R ≅ Q) (h : P = Q),
        i.inv ≫ k.hom = eqToHom h →
        (tensorIso (Iso.refl A) i).inv ≫ (tensorIso (Iso.refl A) k).hom =
          eqToHom (congrArg (A ⊗ ·) h) := by
      intro A P Q R i k h e
      subst h
      rw [eqToHom_refl] at e ⊢
      simp only [tensorIso_inv, tensorIso_hom, Iso.refl_inv, Iso.refl_hom, id_tensorHom,
        ← whiskerLeft_comp, e, whiskerLeft_id]
    cases d <;> exact ⟨_, key _ _ h e⟩

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- The contraction of a turned word on a line of blue ends. -/
theorem zv_redirect_blue (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    {w : List (Slice C (NoCoupon C))} {E : List (TangleEnd C)} (hw : IsPath E w [])
    (hE : ∀ a ∈ E, s a.1 = false) :
    zv j α (evs (w.map (Slice.redirect g s))) E = zv j α (evs w) E := by
  let mark : TangleEnd C → TangleEnd (C × Bool) := fun a => ((a.1, false), a.2)
  have hR : (E.map mark).map markOf = E.map (labelMark s) := by
    rw [List.map_map]
    exact List.map_congr_left fun a ha => by simp [mark, markOf, labelMark, hE a ha]
  have hfit : Fit (mate (evs w)) (E.map mark) := fun n hn => by
    have h := congrArg (Option.map fun X : C => (X, false))
      (fit_evs hw n (by simpa using hn))
    simpa [mark, Function.comp_def] using h
  have hN : (E.map mark).map revEnd = E := by
    simp [mark, Function.comp_def, redirectEnd]
  have hO : (E.map mark).map origEnd = E := by
    simp [mark, Function.comp_def, redirectEnd, origColour, colourBack]
  have e := zv_redirect hj hα g s hw hR hfit
  obtain ⟨h, hh⟩ := revIso_unmarked E
  rw [hh] at e
  have key : ∀ {L L' : List (TangleEnd C)}, L = E → L' = E → ∀ {K K' : Val C}
      (p : lineObj L' = lineObj L), eqToHom p ≫ K L = K' L' → K E = K' E := by
    rintro _ _ rfl rfl K K' p e
    simpa using e
  exact key hN hO h e

variable {I : ObjectProperty C} {k : Type w} [Zero k]
  {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}

/-- **Reversed and recoloured red strands keep the value**: a map of colours that turns only
strands that become red and fixes the others. -/
theorem value_redirect (hj : IsRightDualCoend F j) (hα : IsReversalFixed j α)
    (hb : ∀ X, ¬ red (g X) → g X = X ∧ s X = false) {W : List (Sl C)} (hW : IsPath [] W [])
    (hs : IsSeparated (fun X => red (g X)) W) :
    value j α red t (W.map (redirectSlice g s)) = value j α (fun X => red (g X)) t W := by
  obtain ⟨he, hv, hw⟩ := nf_redirect hb hs
  have r := reads_nf hW hs
  have key : ∀ (E : List (TangleEnd C)) (q : I (lineObj E)) (V : List (Sl C))
      (p : IsPath [] V E) (G : List (Slice C (NoCoupon C))),
      E = (nf (fun X => red (g X)) W).ends → V = (nf (fun X => red (g X)) W).vec →
      evs G = evs ((nf (fun X => red (g X)) W).word.map (Slice.redirect g s)) →
      ∀ q' (p' : IsPath [] (nf (fun X => red (g X)) W).vec (nf (fun X => red (g X)) W).ends),
      t ⟨lineObj E, q⟩ (zv j α (evs G) E ≫ evalPath id boxMap V p) =
        t ⟨lineObj (nf (fun X => red (g X)) W).ends, q'⟩
          (zv j α (evs (nf (fun X => red (g X)) W).word) (nf (fun X => red (g X)) W).ends ≫
            evalPath id boxMap (nf (fun X => red (g X)) W).vec p') := by
    rintro _ q _ p G rfl rfl hG q' p'
    rw [hG, zv_redirect_blue hj hα (by simpa using r.word) fun a ha => (hb _ (r.blue a ha)).2]
  by_cases h : IsPath [] (nf (fun X => red (g X)) W).vec (nf (fun X => red (g X)) W).ends ∧
      I (lineObj (nf (fun X => red (g X)) W).ends)
  · have h' : IsPath [] (nf red (W.map (redirectSlice g s))).vec
        (nf red (W.map (redirectSlice g s))).ends ∧
        I (lineObj (nf red (W.map (redirectSlice g s))).ends) := by rwa [he, hv]
    rw [value, value, dif_pos h, dif_pos h']
    exact key _ h'.2 _ h'.1 _ he hv hw h.2 h.1
  · rw [value, value, dif_neg h, dif_neg (by rwa [he, hv])]

end Lyubashenko.Bichrome
