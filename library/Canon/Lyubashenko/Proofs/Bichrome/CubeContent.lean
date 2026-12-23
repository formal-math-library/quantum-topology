import Canon.Lyubashenko.Proofs.Bichrome.CubeSubstitution
import Canon.Lyubashenko.Proofs.Bichrome.GraphValue
import Canon.Lyubashenko.Proofs.Bichrome.NoCoupon
import Canon.Lyubashenko.Proofs.Contraction.Cable
import Canon.Lyubashenko.Proofs.Contraction.Juxtaposition

/-!
# The content of a cube as one coupon

A middle of a closed word between blue lines may have red minima, so red loops inside it.  It is
one coupon: the morphism read from its normal form, its upper line bent down, with the element
put in on the loops.

## Main results

* `Lyubashenko.Contraction.zv_append_beside`: a word that closes up the first strands of a line
  and a word after it.
* `Lyubashenko.Bichrome.exists_coupon_of_middle`: a middle with blue ends and an end in the ideal
  is one coupon in all surroundings.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat

noncomputable section

namespace Lyubashenko.Contraction

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C]

/-- The coupon on the first strands of a line. -/
abbrev headS (M R : List (TangleEnd C)) (h : lineObj M ⟶ 𝟙_ C) : Sl C :=
  ⟨[], .coupon (show Box C M [] from h), R⟩

/-- A slice below a coupon through no points is one coupon. -/
theorem evalEq_headS (x : Sl C) (h : lineObj x.tgt ⟶ 𝟙_ C) :
    Same [x, headS x.tgt [] h] [headS x.src [] (x.eval id boxMap ≫ h)] := by
  let D₁ : SlicedTangle C (Box C) x.src [] :=
    (⟨[x], rfl, rfl⟩ : SlicedTangle C (Box C) x.src x.tgt).comp
      (couponDiagram (show Box C x.tgt [] from h))
  let D₂ : SlicedTangle C (Box C) x.src [] :=
    couponDiagram (show Box C x.src [] from x.eval id boxMap ≫ h)
  have h₁ : D₁.slices = [x, headS x.tgt [] h] := by
    simp [D₁, SlicedTangle.comp, ofGenerator]
  have h₂ : D₂.slices = [headS x.src [] (x.eval id boxMap ≫ h)] := by
    simp [D₂, ofGenerator]
  refine ⟨x.src, [], h₁ ▸ D₁.isPath, h₂ ▸ D₂.isPath, ?_⟩
  refine (evalPath_heq_eq id boxMap h₁ D₁.isPath).trans
    (Eq.trans ?_ (evalPath_heq_eq id boxMap h₂ D₂.isPath).symm)
  show D₁.eval id boxMap = D₂.eval id boxMap
  rw [eval_comp, eval_couponDiagram, eval_couponDiagram]
  exact congrArg (· ≫ h) (show evalPath id boxMap [x] _ = x.eval id boxMap by simp [evalPath])

variable [HasZeroMorphisms C]

/-- A family on the first strands of a line followed by one on the others. -/
def headV (K₀ K : Val C) (M R : List (TangleEnd C)) : lineObj (M ++ R) ⟶ 𝟙_ C :=
  pullW [headS M R (K₀ M)] K (M ++ R)

/-- A slice below such a family is taken into its first part. -/
theorem pullW_headS (x : Sl C) {T : List (TangleEnd C)} (hT : x.tgt = T) (K₀ K : Val C)
    (R : List (TangleEnd C)) :
    pullW [x.whisker [] R] (pullW [headS T R (K₀ T)] K) (x.src ++ R) =
      headV (pullW [x] K₀) K x.src R := by
  subst hT
  rw [headV, pullW_singleton_src x K₀]
  have e := pullW_eq_of_evalEq (evalEq_headS x (K₀ x.tgt)) [] R
    (L := x.src ++ R) (t := R) (t' := R)
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt])
    (by simp [IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt]) K
  simpa [Slice.whisker] using e

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- **A word that closes up the first strands of a line and a word after it**: the contraction of
the first is a coupon on these strands below that of the second. -/
theorem zv_append_beside (hj : IsRightDualCoend F j) {B : List Ev} :
    ∀ {A : List Ev} {D : List Bool}, Valid A D → ∀ M R : List (TangleEnd C),
      M.map Prod.snd = D → Fit (mate A) M →
        zv j α (A ++ B) (M ++ R) = headV (zv j α A) (zv j α B) M R
  | [], _, h, M, R, hM, _ => by
    obtain rfl := h
    obtain rfl : M = [] := by simpa using hM
    refine (pullW_coupon_id [] R [] (zv j α B)).symm.trans ?_
    rw [headV, show zv j α [] ([] : List (TangleEnd C)) = 𝟙 _ from single_self _ _]
    rfl
  | .cross i o :: A, _, ⟨hi, hA⟩, M, R, hM, hf => by
    subst hM
    have hi' : i + 1 < M.length := by simpa using hi
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split_two hi'
    have ih := zv_append_beside hj (B := B) hA (l ++ b :: a :: r) R
      (by rw [← map_swapAt, swapAt_append]) (by simpa [swapAt_append] using hf.swapAt o hi')
    have e₀ := zv_cross_append (j := j) (α := α) A o l r a b
    let x : Sl C := ⟨l, .crossing a b o, r⟩
    calc zv j α ((.cross l.length o :: A) ++ B) ((l ++ a :: b :: r) ++ R)
        = pullW [x.whisker [] R] (zv j α (A ++ B)) ((l ++ a :: b :: r) ++ R) :=
          eq_of_line_eq (show (l ++ a :: b :: r) ++ R = l ++ a :: b :: (r ++ R) by simp)
            (zv_cross_append (A ++ B) o l (r ++ R) a b)
      _ = pullW [x.whisker [] R]
            (pullW [headS (l ++ b :: a :: r) R (zv j α A (l ++ b :: a :: r))] (zv j α B))
            ((l ++ a :: b :: r) ++ R) :=
          pullW_congr (t := (l ++ b :: a :: r) ++ R)
            (by simp [x, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
              Generator.tgt]) ih
      _ = headV (pullW [x] (zv j α A)) (zv j α B) (l ++ a :: b :: r) R :=
          pullW_headS x rfl (zv j α A) (zv j α B) R
      _ = _ := by simp only [headV, e₀]; rfl
  | .cap i :: A, _, ⟨hi, hd, hA⟩, M, R, hM, hf => by
    subst hM
    have hi' : i + 1 < M.length := by simpa using hi
    obtain ⟨l, a, b, r, rfl, rfl⟩ := exists_split_two hi'
    obtain rfl : b = a.flip := by
      have e := hf.getElem? ⟨hi, hd, hA⟩ (n := l.length) (by simp)
      simpa [mate] using e
    have ih := zv_append_beside hj (B := B) hA (l ++ r) R
      (by rw [List.map_append, List.map_append, List.map_cons, List.map_cons,
          ← List.length_map (f := Prod.snd) (as := l), erase2_append])
      (by simpa [erase2_append] using hf.erase2 hi')
    have e₀ := zv_cap_append (j := j) (α := α) A l r a a.flip
    let x : Sl C := ⟨l, .cap a, r⟩
    calc zv j α ((.cap l.length :: A) ++ B) ((l ++ a :: a.flip :: r) ++ R)
        = pullW [x.whisker [] R] (zv j α (A ++ B)) ((l ++ a :: a.flip :: r) ++ R) :=
          eq_of_line_eq (show (l ++ a :: a.flip :: r) ++ R = l ++ a :: a.flip :: (r ++ R) by simp)
            (zv_cap_append (A ++ B) l (r ++ R) a a.flip)
      _ = pullW [x.whisker [] R] (pullW [headS (l ++ r) R (zv j α A (l ++ r))] (zv j α B))
            ((l ++ a :: a.flip :: r) ++ R) :=
          pullW_congr (t := (l ++ r) ++ R)
            (by simp [x, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src,
              Generator.tgt]) ih
      _ = headV (pullW [x] (zv j α A)) (zv j α B) (l ++ a :: a.flip :: r) R :=
          pullW_headS x rfl (zv j α A) (zv j α B) R
      _ = _ := by simp only [headV, e₀]; rfl
  | .cup i d :: A, _, ⟨hi, hA⟩, M, R, hM, hf => by
    subst hM
    have hi' : i ≤ M.length := by simpa using hi
    obtain ⟨l, r, rfl, rfl⟩ : ∃ l r, M = l ++ r ∧ l.length = i :=
      ⟨M.take i, M.drop i, (List.take_append_drop i M).symm, by simp [hi']⟩
    have hA' : Valid A (insert2 ((l ++ r).map Prod.snd) l.length d !d) := hA
    have hmi : mate (A ++ B) l.length = mate A l.length :=
      mate_append hA B l.length (by rw [length_insert2 hi]; omega)
    have hins : ∀ X : C, insert2 (l ++ r) l.length (X, d) (X, !d) =
        l ++ (pairLine d X X ++ r) := fun X => by
      rw [insert2_append, pairLine_self]; rfl
    have hmap : ∀ X : C, (l ++ (pairLine d X X ++ r)).map Prod.snd =
        insert2 ((l ++ r).map Prod.snd) l.length d !d := fun X => by
      rw [← hins]; simp [Contraction.insert2]
    simp only [List.cons_append]
    refine eq_of_line_eq (List.append_assoc l r R) ?_
    by_cases hc : mate A l.length = l.length + 1
    · obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (w := A) (l := l) (r := r) (d := d)
        (by rwa [List.map_append, show l.length = (l.map Prod.snd).length by simp,
          insert2_append] at hA') hc
      have hfit : ∀ X : C, Fit (mate A) (l ++ (pairLine d X X ++ r)) := fun X => by
        rw [← hins]
        exact hf.insert2_close d X hi' hc hA'
      have hH' : IsLift j l (r ++ R) d (zv j α (A ++ B))
          (pullW [headS (l ++ (F, true) :: r) R (H (l ++ (F, true) :: r))] (zv j α B)) :=
          fun X => by
        have e := pullW_headS (legS j l r d X) (T := l ++ (F, true) :: r) rfl H (zv j α B) R
        refine eq_of_line_eq (show l ++ (pairLine d X X ++ (r ++ R)) =
          (l ++ (pairLine d X X ++ r)) ++ R by simp) (Eq.trans ?_ (e.trans ?_))
        · simp [legS, Slice.whisker, Slice.src, Generator.src]
        · show headV _ _ (l ++ (pairLine d X X ++ r)) R = _
          rw [zv_append_beside hj hA _ R (hmap X) (hfit X)]
          simp only [headV, hH X]
      have e₁ := zv_cup_close hj (A ++ B) d l (r ++ R) (hmi.trans hc) hH'
      have e₂ := zv_cup_close hj A d l r hc hH
      rw [e₁]
      have e := pullW_headS (pointS l r α) (T := l ++ (F, true) :: r) rfl H (zv j α B) R
      refine Eq.trans ?_ (eq_of_line_eq (List.append_assoc l r R).symm
        (e.trans (by simp only [headV]; rw [e₂]; rfl)))
      simp [pointS, Slice.whisker]
    · have hp : del2 l.length (mate A l.length) < (l ++ r).length := by
        simpa using del2_mate_lt (D := (l ++ r).map Prod.snd) (by simp) hA' hc
      set X := joinColour A (l ++ r) l.length with hX
      have hX' : joinColour (A ++ B) (l ++ (r ++ R)) l.length = X := by
        simp only [X, joinColour, endAt, hmi, ← List.append_assoc, List.getD_eq_getElem?_getD,
          List.getElem?_append_left hp]
      have hfX : Fit (mate A) (l ++ (pairLine d X X ++ r)) := by
        rw [← hins]
        exact hf.insert2_join d X hi' hc hA' (getElem?_map_joinColour hp)
      have ih := zv_append_beside hj (B := B) hA _ R (hmap X) hfX
      let x : Sl C := ⟨l, .cup (X, d), r⟩
      have hxt : x.tgt = l ++ (pairLine d X X ++ r) := by
        rw [pairLine_self]; rfl
      rw [zv_cup_join (A ++ B) d l (r ++ R) (hmi ▸ hc), hX']
      have e := pullW_headS x hxt (zv j α A) (zv j α B) R
      refine Eq.trans ?_ (eq_of_line_eq (List.append_assoc l r R).symm
        ((pullW_congr (t := (l ++ (pairLine d X X ++ r)) ++ R) ?_ ih).trans
          (e.trans (by simp only [headV]; rw [zv_cup_join A d l r hc, ← hX]; rfl))))
      · simp [x, Slice.whisker]
      · simp [x, IsPath, Slice.src, Slice.tgt, Slice.whisker, Generator.src, Generator.tgt,
          pairLine_self, TangleEnd.flip]

end Lyubashenko.Contraction

namespace Lyubashenko.Bichrome

open Lyubashenko.Contraction Canon.Skein Canon.Skein.RibbonLevel

universe w v u

section Word

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}
  {I : ObjectProperty C} {k : Type w} [Zero k] {t : ∀ P : I.FullSubcategory, (P.obj ⟶ P.obj) → k}
  (hj : IsRightDualCoend F j) (hI : ModifiedTrace.IsIdeal I)
  (ht : ∀ (P Q : I.FullSubcategory) (f : P.obj ⟶ Q.obj) (g : Q.obj ⟶ P.obj),
    t P (f ≫ g) = t Q (g ≫ f))

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- Whiskering changes no lowered ends. -/
theorem isSeparated_map_whisker_iff {w : List (Sl C)} (l r : List (TangleEnd C)) :
    IsSeparated red (w.map (Slice.whisker · l r)) ↔ IsSeparated red w := by
  simp [IsSeparated, Slice.whisker]

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- A separated closed word with a blue colour of the ideal on a line is admissible. -/
theorem isAdmissible_of_mem {W : List (Sl C)} (hW : IsPath [] W []) (hs : IsSeparated red W)
    {x : Sl C} (hx : x ∈ W) {z : TangleEnd C} (hz : z ∈ x.src ++ x.tgt) (hzb : ¬ red z.1)
    (hzI : I z.1) : IsAdmissible red I W := by
  obtain ⟨e, he, hez⟩ := exists_mem_ends_of_mem (red := red) hW hx hz hzb
  exact ⟨hs, e, he, hez.symm ▸ hzI⟩

omit [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C] in
/-- Maxima are kept. -/
theorem isSeparated_capsWord (s : List (TangleEnd C)) :
    IsSeparated red (capsWord (Coupon := Box C) s) := by
  rw [← map_liftNoCoupon_capsWord]
  exact isSeparated_map_liftNoCoupon red _

include hj in
/-- A word from no points to a blue line is, below every upper word, one coupon. -/
theorem exists_coupon_relatedMiddles {B : List (TangleEnd C)} (d₀ : List (Sl C))
    (hd : IsPath [] d₀ B) (hs : IsSeparated red d₀) (hB : ∀ e ∈ B, ¬ red e.1)
    {Z : C} (hZ : ¬ red Z) :
    ∃ g : Box C [] B, ∀ a, IsPath B a [] → IsSeparated red a →
      RelatedMiddles j α red [] d₀ [(⟨[], .coupon g, []⟩ : Sl C)] a := by
  have rd := reads_nf hd hs
  set E := (nf red d₀).ends
  set V := (nf red d₀).vec
  set G := (nf red d₀).word
  have hG : IsPath E G B := by simpa [E, G] using rd.word
  set A : List (Slice C (NoCoupon C)) := G.map (Slice.whisker · [] (dualEnds B)) ++ capsWord B
  set M := E ++ dualEnds B with hM
  have hA : IsPath M A [] := by
    refine IsPath.append (t := B ++ dualEnds B) ?_ (isPath_capsWord B)
    simpa [M] using hG.whisker [] (dualEnds B)
  have hcups : IsPath (Coupon := Box C) E ((cupsWord (dualEnds B)).map (Slice.whisker · E []))
      (M ++ B) := by
    simpa [M, dualEnds_dualEnds] using
      (isPath_cupsWord (Coupon := Box C) (dualEnds B)).whisker E []
  set W := V ++ ((cupsWord (dualEnds B)).map (Slice.whisker · E []) ++
    [headS M B (zv j α (evs A) M)]) with hW_def
  have hW : IsPath [] W B := by
    refine rd.vec.append (hcups.append ?_)
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  set g : Box C [] B := evalPath id boxMap W hW
  refine ⟨g, fun a ha sa => ?_⟩
  set R := (nf red a).ends
  have ra := reads_nf ha sa
  have hga : IsPath (B ++ R) (nf red a).word [] := ra.word
  have hp₂ : IsPath [] [(⟨[], .coupon g, []⟩ : Sl C)] B := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have sp₂ : IsSeparated red [(⟨[], .coupon g, []⟩ : Sl C)] :=
    isSeparated_coupon g fun e he => hB e (by simpa using he)
  have up₁ := isUpper_nf hd ha hs sa
  have up₂ := isUpper_nf hp₂ ha sp₂ sa
  refine ⟨up₁, up₂, fun L hL => ?_, fun L hL _ => ?_⟩
  · obtain rfl := hL.eq_of_blue (by simp)
    exact iff_of_true (fit_evs up₁.word) (fit_evs up₂.word)
  obtain rfl := hL.eq_of_blue (by simp)
  -- the upper line bent down
  have hcaps : IsPath ((B ++ dualEnds B) ++ (B ++ R))
      ((capsWord (Coupon := NoCoupon C) B).map (Slice.whisker · [] (B ++ R))) (B ++ R) := by
    simpa using (isPath_capsWord (Coupon := NoCoupon C) B).whisker [] (B ++ R)
  have h₀ : Related j α red B R R (dualEnds B ++ (B ++ R)) []
      ((cupsWord (dualEnds B)).map (Slice.whisker · [] R)) (nf red a).word
      ((capsWord B).map (Slice.whisker · [] (B ++ R)) ++ (nf red a).word) := by
    have f₂ : Fit (mate (evs ((capsWord B).map (Slice.whisker · [] (B ++ R)) ++
        (nf red a).word))) (B ++ (dualEnds B ++ (B ++ R))) := by
      rw [← List.append_assoc]
      exact fit_evs (hcaps.append hga)
    refine ⟨⟨rfl, hga, ra.blue⟩, ⟨?_, ?_, ?_⟩, fun L hL => ?_, fun L hL _ => ?_⟩
    · simpa [dualEnds_dualEnds] using
        (isPath_cupsWord (Coupon := Box C) (dualEnds B)).whisker [] R
    · rw [← List.append_assoc]
      exact hcaps.append hga
    · intro e he
      simp only [List.mem_append] at he
      rcases he with he | he | he
      · simp only [dualEnds, List.mem_reverse, List.mem_map] at he
        obtain ⟨b, hb, rfl⟩ := he
        exact hB b hb
      · exact hB e he
      · exact ra.blue e he
    · obtain rfl : B = L := (hL.eq_of_blue hB).symm
      exact iff_of_true (fit_evs hga) f₂
    · obtain rfl : B = L := (hL.eq_of_blue hB).symm
      have e := zv_cupFree_read (j := j) (α := α) (evs (nf red a).word) hcaps
        ((cupFree_capsWord B).map_whisker _ _)
      rw [map_liftNoCoupon_whisker, map_liftNoCoupon_capsWord] at e
      have pc : IsPath (Coupon := Box C) (B ++ R)
          ((cupsWord (dualEnds B)).map (Slice.whisker · B R))
          ((B ++ dualEnds B) ++ (B ++ R)) := by
        simpa [dualEnds_dualEnds] using
          (isPath_cupsWord (Coupon := Box C) (dualEnds B)).whisker B R
      simp only [List.map_nil, pullW_nil, evs_append, List.map_map, Function.comp_def,
        Slice.whisker_whisker, List.append_nil]
      refine Eq.symm ((pullW_congr pc e).trans ?_)
      rw [pullW_run]
      have z := (((wordIsotopic_cups_caps_left (Coupon := Box C) (dualEnds B)).cast
        (s' := B) (t' := B) (dualEnds_dualEnds _) (dualEnds_dualEnds _)).whisker [] R).cast
        (s' := B ++ R) (t' := B ++ R) (by simp) (by simp)
      refine Eq.trans ?_ (pullW_eq_of_wordIsotopic z (zv j α (evs (nf red a).word)))
      simp [Function.comp_def, Slice.whisker_whisker, dualEnds_dualEnds]
  have h₁ := h₀.prepend hj hZ hG rd.cups
  have e₁ := h₁.value E (Recoloured.refl E) (fit_evs h₁.fst.word)
  have e₂ := zv_append_beside (α := α) hj (B := evs (nf red a).word) (valid_evs hA) M (B ++ R) rfl
    (fit_evs hA)
  have hev₁ : evs (nf red (d₀ ++ a)).word = evs G ++ evs (nf red a).word := by
    simp [nf_append, Normal.below, evs_append, G]
  have hev₂ : evs (nf red ([(⟨[], .coupon g, []⟩ : Sl C)] ++ a)).word =
      evs (nf red [(⟨[], .coupon g, []⟩ : Sl C)]).word ++ evs (nf red a).word := by
    rw [nf_append]
    simp only [Normal.below, evs_append, evs_map_whisker_right]
  have hcupsR : IsPath (Coupon := Box C) (E ++ R)
      ((cupsWord (dualEnds B)).map (Slice.whisker · E R)) (M ++ (B ++ R)) := by
    simpa [M, dualEnds_dualEnds] using
      (isPath_cupsWord (Coupon := Box C) (dualEnds B)).whisker E R
  have key : zv j α (evs G ++ evs (nf red a).word) (E ++ R) =
      pullW ((cupsWord (dualEnds B)).map (Slice.whisker · E R))
        (pullW [headS M (B ++ R) (zv j α (evs A) M)] (zv j α (evs (nf red a).word))) (E ++ R) := by
    refine Eq.trans ?_ ((e₁.trans ?_).trans (pullW_congr hcupsR e₂))
    · simp [evs_append]
    · simp [evs_append, A, Function.comp_def, Slice.whisker_whisker]
  have hVR : IsPath R (V.map (Slice.whisker · [] R)) (E ++ R) := by
    simpa [V, E] using rd.vec.whisker [] R
  rw [hev₁, hev₂]
  refine Eq.trans ?_ ((pullW_nf (j := j) (α := α) red (evs (nf red a).word) hp₂ sp₂
    (by simp [keep]) R).symm.trans ?_)
  · refine Eq.trans ?_ ((pullW_congr hVR key).trans ?_)
    · simp [V, R, Function.comp_def]
    rw [pullW_run, pullW_run]
    have hs₂ : (SlicedTangle.couponDiagram g).slices = [(⟨[], .coupon g, []⟩ : Sl C)] := by
      simp [ofGenerator]
    have e : Same W [(⟨[], .coupon g, []⟩ : Sl C)] :=
      ⟨[], B, hW, hp₂, Eq.trans (eval_couponDiagram id boxMap g).symm
        (evalPath_heq_eq id boxMap hs₂ (SlicedTangle.couponDiagram g).isPath).symm⟩
    refine Eq.trans ?_ ((pullW_eq_of_evalEq e [] R (L := R) (t := B ++ R) (t' := B ++ R)
      (by simpa using hW.whisker [] R) (by simpa using hp₂.whisker [] R)
      (zv j α (evs (nf red a).word))).trans ?_)
    · simp [W, Function.comp_def, Slice.whisker]
    · simp
  · simp [R, Function.comp_def]

include hj hI ht in
/-- A word from no points to a blue line with an end in the ideal is one coupon in every closed
word, wherever it stands. -/
theorem exists_coupon_of_isPath_nil {B : List (TangleEnd C)} (d₀ : List (Sl C))
    (hd : IsPath [] d₀ B) (hB : ∀ e ∈ B, ¬ red e.1) {z : TangleEnd C} (hz : z ∈ B)
    (hzI : I z.1) (hs : IsSeparated red d₀) :
    ∃ g : Box C [] B, ∀ {b a : List (Sl C)} {l r : List (TangleEnd C)}, IsPath [] b (l ++ r) →
      IsPath (l ++ (B ++ r)) a [] →
      IsAdmissible red I (b ++ (d₀.map (Slice.whisker · l r) ++ a)) →
        value j α red t (b ++ (d₀.map (Slice.whisker · l r) ++ a)) =
          value j α red t (b ++ (⟨l, .coupon g, r⟩ :: a)) := by
  obtain ⟨g, hg⟩ :=
    exists_coupon_relatedMiddles (α := α) hj d₀ hd hs hB (Z := z.1) (hB z hz)
  refine ⟨g, fun {b a l r} hb ha hadm => ?_⟩
  set P : List (Sl C) := (braidWord true r B).map (Slice.whisker · l [])
  have hP : IsPath ((l ++ r) ++ B) P (l ++ (B ++ r)) := by
    simpa [P] using (isPath_braidWord (Coupon := Box C) true r B).whisker l []
  have hba : IsPath B (b.map (Slice.whisker · [] B) ++ (P ++ a)) [] :=
    IsPath.append (by simpa using hb.whisker [] B) (hP.append ha)
  -- a word at the place is that word at the bottom
  have mv : ∀ v : List (Sl C), IsPath [] v B → WordIsotopic [] [] (b ++ (v.map
      (Slice.whisker · l r) ++ a)) (v ++ (b.map (Slice.whisker · [] B) ++ (P ++ a))) := by
    intro v hv
    have h₁ := (((wordIsotopic_braidWord_natural_right true r hv).symm.whisker l []).cast
      (s' := l ++ r) (t' := l ++ (B ++ r)) (by simp) (by simp))
    simp only [List.map_append, List.map_map, Function.comp_def, Slice.whisker_whisker,
      braidWord_nil_right, List.nil_append, List.append_nil] at h₁
    have h₂ := ((h₁.appendRight ha).appendLeft hb)
    have h₃ := ((wordIsotopic_comm hb hv []).cast (s' := []) (t' := (l ++ r) ++ B) (by simp)
      (by simp)).appendRight (hP.append ha)
    simp only [map_whisker_nil, List.append_nil, List.nil_append] at h₃
    refine h₂.trans ?_
    simpa [P, Function.comp_def, Slice.whisker_whisker, List.append_assoc] using h₃
  have hc : IsPath [] [(⟨[], .coupon g, []⟩ : Sl C)] B := by
    simp [IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  obtain ⟨p₁, p₁', i₁⟩ := mv d₀ hd
  obtain ⟨p₂, p₂', i₂⟩ := mv _ hc
  obtain ⟨hiff₁, hv₁⟩ := value_eq_of_equivalent (red := red) (α := α) hj hI ht i₁
  obtain ⟨hiff₂, hv₂⟩ := value_eq_of_equivalent (red := red) (α := α) hj hI ht i₂
  obtain ⟨sb, sda⟩ := isSeparated_append.1 hadm.1
  obtain ⟨-, sa⟩ := isSeparated_append.1 sda
  have sc : IsSeparated red [(⟨l, .coupon g, r⟩ : Sl C)] :=
    isSeparated_coupon g fun e he => hB e (by simpa using he)
  have hcw : [(⟨[], .coupon g, []⟩ : Sl C)].map (Slice.whisker · l r) =
      [(⟨l, .coupon g, r⟩ : Sl C)] := by simp [Slice.whisker]
  have hadm₂ : IsAdmissible red I (b ++ ([(⟨l, .coupon g, r⟩ : Sl C)] ++ a)) :=
    isAdmissible_of_mem (by simpa [hcw] using p₂)
      (isSeparated_append.2 ⟨sb, isSeparated_append.2 ⟨sc, sa⟩⟩)
      (x := ⟨l, .coupon g, r⟩) (z := z) (by simp)
      (by simp [Slice.src, Slice.tgt, Generator.tgt, hz]) (hB z hz) hzI
  have hw₂ : b ++ ([(⟨[], .coupon g, []⟩ : Sl C)].map (Slice.whisker · l r) ++ a) =
      b ++ ([(⟨l, .coupon g, r⟩ : Sl C)] ++ a) := by rw [hcw]
  have hadm₂' : IsAdmissible red I
      ([(⟨[], .coupon g, []⟩ : Sl C)] ++ (b.map (Slice.whisker · [] B) ++ (P ++ a))) :=
    hiff₂.1 ((congrArg (IsAdmissible red I) hw₂).mpr hadm₂)
  obtain ⟨-, sa'⟩ := isSeparated_append.1 hadm₂'.1
  obtain ⟨p, q, hpq⟩ := List.append_of_mem hz
  have low : ∀ {u : List (Sl C)}, IsPath [] u B → ∃ e ∈ (nf red u).ends, I e.1 := fun hu => by
    rcases exists_mem_ends (red := red) hu hz (hB z hz) with ⟨e, he, -⟩ | ⟨e, he, he'⟩
    · exact absurd he List.not_mem_nil
    · exact ⟨e, he, he'.symm ▸ hzI⟩
  obtain ⟨e₁, he₁, heI₁⟩ := low hd
  obtain ⟨e₂, he₂, heI₂⟩ := low hc
  have v₁ := value_insert_id (α := α) hj hI ht (p := p) (q := q) (c := z)
    (show IsPath [] _ _ from hpq ▸ hd)
    (by rw [← hpq]; exact hba) hs sa' (hB z hz)
    (List.mem_append_left _ he₁) heI₁
  have v₂ := value_insert_id (α := α) hj hI ht (p := p) (q := q) (c := z)
    (show IsPath [] _ _ from hpq ▸ hc)
    (by rw [← hpq]; exact hba)
    (isSeparated_coupon g fun e he => hB e (by simpa using he)) sa' (hB z hz)
    (List.mem_append_left _ he₂) heI₂
  have sa'' : IsSeparated red
      (idSlice p q z :: (b.map (Slice.whisker · [] B) ++ (P ++ a))) :=
    isSeparated_append.2 ⟨isSeparated_idSlice p q (hB z hz), sa'⟩
  have pa : IsPath B (idSlice p q z :: (b.map (Slice.whisker · [] B) ++ (P ++ a))) [] := by
    rw [hpq]
    exact (isPath_idSlice p q z).append (hpq ▸ hba)
  have v₃ := value_eq_of_related hj hI ht (b := []) rfl hd hc pa
    (fun _ h => absurd h List.not_mem_nil) hs
    (isSeparated_coupon g fun e he => hB e (by simpa using he)) sa'' (hg _ pa sa'') (c := z)
    (List.mem_append_right _ (by
      rw [nf, low_of_keep_none (x := idSlice p q z) rfl]
      simp [Normal.below, block, idSlice, Generator.tgt])) hzI
  refine (hv₁ hadm).trans (((v₁.trans v₃).trans v₂.symm).trans ?_)
  exact ((hv₂ ((congrArg (IsAdmissible red I) hw₂).mpr hadm₂)).symm).trans
    (congrArg (value j α red t) hw₂)

include hj hI ht in
/-- **A middle with blue ends and an end in the ideal is one coupon**, red loops inside it
included, whatever surrounds it. -/
theorem exists_coupon_of_middle {s u : List (TangleEnd C)} (d : SlicedTangle C (Box C) s u)
    (hsu : ∀ e ∈ s ++ u, ¬ red e.1) (hP : ∃ e ∈ s ++ u, I e.1)
    (hd : IsSeparated red d.slices) :
    ∃ g : Box C s u, ∀ {b a : List (Sl C)} {l r : List (TangleEnd C)},
      IsPath [] b (l ++ (s ++ r)) → IsPath (l ++ (u ++ r)) a [] →
      IsAdmissible red I (b ++ (d.slices.map (Slice.whisker · l r) ++ a)) →
        value j α red t (b ++ (d.slices.map (Slice.whisker · l r) ++ a)) =
          value j α red t (b ++ (⟨l, .coupon g, r⟩ :: a)) := by
  set d₀ : List (Sl C) := cupsWord (dualEnds s) ++ d.slices.map (Slice.whisker · (dualEnds s) [])
  have hd₀ : IsPath [] d₀ (dualEnds s ++ u) := by
    refine (isPath_cupsWord (dualEnds s)).append ?_
    simpa [dualEnds_dualEnds] using d.isPath.whisker (dualEnds s) []
  have hsd : ∀ e ∈ dualEnds s, ¬ red e.1 := fun e he => by
    simp only [dualEnds, List.mem_reverse, List.mem_map] at he
    obtain ⟨b, hb, rfl⟩ := he
    exact hsu b (List.mem_append_left u hb)
  have hB : ∀ e ∈ dualEnds s ++ u, ¬ red e.1 := fun e he =>
    (List.mem_append.1 he).elim (hsd e) fun he => hsu e (List.mem_append_right s he)
  obtain ⟨z, hz, hzI⟩ : ∃ z ∈ dualEnds s ++ u, I z.1 := by
    obtain ⟨e, he, heI⟩ := hP
    rcases List.mem_append.1 he with he | he
    · exact ⟨e.flip, List.mem_append_left _
        (List.mem_reverse.2 (List.mem_map_of_mem he)), heI⟩
    · exact ⟨e, List.mem_append_right _ he, heI⟩
  have sd₀ : IsSeparated red d₀ := isSeparated_append.2
    ⟨fun x hx _ e he => ?_, (isSeparated_map_whisker_iff _ _).2 hd⟩
  swap
  · obtain ⟨c, hgen⟩ := exists_cup_of_mem_cupsWord hx
    have hc := mem_of_cup_mem_cupsWord hx c hgen
    simp only [hgen, block, Generator.src, Generator.tgt, dualEnds_nil, List.nil_append,
      List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl
    exacts [hsd e hc, hsd c hc]
  obtain ⟨g₀, hg₀⟩ := exists_coupon_of_isPath_nil (α := α) hj hI ht d₀ hd₀ hB hz hzI sd₀
  let d₁ : SlicedTangle C (Box C) s u :=
    ⟨(⟨s, .coupon g₀, []⟩ : Sl C) :: (capsWord s).map (Slice.whisker · [] u), by
      refine ⟨by simp [Slice.src, Generator.src], ?_⟩
      simpa [Slice.tgt, Generator.tgt] using (isPath_capsWord (Coupon := Box C) s).whisker [] u⟩
  refine ⟨d₁.eval id boxMap, fun {b a l r} hb ha hadm => ?_⟩
  obtain ⟨sb, sda⟩ := isSeparated_append.1 hadm.1
  obtain ⟨-, sa⟩ := isSeparated_append.1 sda
  -- the middle pulled down
  have h₁ : WordIsotopic s u d.slices
      (d₀.map (Slice.whisker · s []) ++ (capsWord s).map (Slice.whisker · [] u)) := by
    have p₁ : IsPath s ((cupsWord (Coupon := Box C) (dualEnds s)).map (Slice.whisker · s []))
        ((s ++ dualEnds s) ++ s) := by
      simpa [dualEnds_dualEnds] using
        (isPath_cupsWord (Coupon := Box C) (dualEnds s)).whisker s []
    have h₂ := ((wordIsotopic_comm (isPath_capsWord (Coupon := Box C) s) d.isPath []).symm.cast
      (s' := (s ++ dualEnds s) ++ s) (t' := u) (by simp) (by simp)).appendLeft p₁
    have h₃ := ((wordIsotopic_cups_caps_left (Coupon := Box C) (dualEnds s)).cast (s' := s)
      (t' := s) (dualEnds_dualEnds _) (dualEnds_dualEnds _)).appendRight d.isPath
    refine ((h₂.trans ?_).symm.trans ?_)
    · simpa [Function.comp_def, Slice.whisker_whisker, dualEnds_dualEnds] using h₃
    · have pd : IsPath s (d₀.map (Slice.whisker · s [])) (s ++ (dualEnds s ++ u)) := by
        simpa only [List.append_nil] using hd₀.whisker s []
      have pk : IsPath (s ++ (dualEnds s ++ u))
          ((capsWord (Coupon := Box C) s).map (Slice.whisker · [] u)) u := by
        simpa using (isPath_capsWord (Coupon := Box C) s).whisker [] u
      exact .of_eq (by
          simpa [d₀, Function.comp_def, Slice.whisker_whisker, dualEnds_dualEnds] using
            pd.append pk)
        (by simp [d₀, Function.comp_def, Slice.whisker_whisker])
  have h₄ := ((h₁.whisker l r).appendRight ha).appendLeft hb
  obtain ⟨p, p', i⟩ := h₄
  obtain ⟨hiff, hv⟩ := value_eq_of_equivalent (red := red) (α := α) hj hI ht i
  set a₁ := (capsWord s).map (Slice.whisker · l (u ++ r)) ++ a
  have hw : (d₀.map (Slice.whisker · s []) ++ (capsWord s).map (Slice.whisker · [] u)).map
      (Slice.whisker · l r) ++ a = d₀.map (Slice.whisker · (l ++ s) r) ++ a₁ := by
    simp [a₁, Function.comp_def, Slice.whisker_whisker]
  have hadm₀ := (congrArg (IsAdmissible red I) (congrArg (b ++ ·) hw)).mp (hiff.1 hadm)
  have ha₁ : IsPath ((l ++ s) ++ ((dualEnds s ++ u) ++ r)) a₁ [] := by
    refine IsPath.append ?_ ha
    simpa [List.append_assoc] using (isPath_capsWord (Coupon := Box C) s).whisker l (u ++ r)
  have hslices : b ++ (⟨l ++ s, .coupon g₀, r⟩ :: a₁) =
      b ++ (d₁.slices.map (Slice.whisker · l r) ++ a) := by
    simp [d₁, a₁, Slice.whisker, Function.comp_def]
  have sd₁ : IsSeparated red d₁.slices :=
    (isSeparated_append (W := [(⟨s, .coupon g₀, []⟩ : Sl C)])).2
      ⟨isSeparated_coupon g₀ fun e he => hB e (by simpa using he),
        (isSeparated_map_whisker_iff _ _).2 (isSeparated_capsWord s)⟩
  have hadm₁ : IsAdmissible red I (b ++ (d₁.slices.map (Slice.whisker · l r) ++ a)) :=
    isAdmissible_of_mem (hb.append ((d₁.isPath.whisker l r).append ha))
      (isSeparated_append.2 ⟨sb, isSeparated_append.2
        ⟨(isSeparated_map_whisker_iff _ _).2 sd₁, sa⟩⟩)
      (x := ⟨l ++ s, .coupon g₀, r⟩) (z := z) (by rw [← hslices]; simp)
      (by simp [Slice.src, Slice.tgt, Generator.tgt] at hz ⊢; tauto) (hB z hz) hzI
  refine (hv hadm).trans ((congrArg (value j α red t) (congrArg (b ++ ·) hw)).trans ?_)
  refine (hg₀ (by simpa using hb) ha₁ hadm₀).trans ?_
  rw [hslices]
  refine value_middle_eq_coupon hj hI ht d₁ hsu ?_ hb ha hadm₁ (Or.inl hP)
  intro x hx c hc
  simp only [d₁, List.mem_cons, List.mem_map] at hx
  rcases hx with rfl | ⟨y, hy, rfl⟩
  · cases hc
  · exact absurd hc (gen_ne_cup_of_mem_capsWord hy c)

end Word

end Lyubashenko.Bichrome

end
