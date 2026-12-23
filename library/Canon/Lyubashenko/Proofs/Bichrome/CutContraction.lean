import Canon.Lyubashenko.LinkNumber
import Canon.Lyubashenko.Proofs.Bichrome.CutWord
import Canon.Lyubashenko.Proofs.Bichrome.Reading
import Canon.Lyubashenko.Proofs.Contraction.CutMate
import Mathlib.CategoryTheory.EffectiveEpi.Comp
import Mathlib.CategoryTheory.ExtremalEpi

/-!
# The minima of a cut contract to a power of the element of the coend

If a word behind pairs of ends of given colours is, on the line of these colours, the legs of
the coend followed by a morphism, and these legs are epimorphisms, then behind the minima that
make the pairs it is the power of the element put in followed by the same morphism.

## Main definitions

* `Lyubashenko.Bichrome.legsLine`: the legs of the coend on the pairs of a line.

## Main results

* `Lyubashenko.Bichrome.legsLine_append`: the legs on a longer line.
* `Lyubashenko.Bichrome.zv_pairCups`: the contraction behind the minima.
-/

open CategoryTheory MonoidalCategory
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RigidCategory C] [Preadditive C]
  [BraidedCategory C] [Canon.RibbonCategory C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

variable (j) in
/-- The legs of the coend on the pairs at the left of a line, the other ends kept. -/
def legsLine : (cs : List C) → (S : List (TangleEnd C)) →
    (lineObj (redPairs cs ++ S) ⟶ BraidRep.tensorPow F cs.length ⊗ lineObj S)
  | [], S => (λ_ (lineObj S)).inv
  | c :: cs, S =>
    (α_ (cᘁ : C) c (lineObj (redPairs cs ++ S))).inv ≫ (j c ⊗ₘ legsLine cs S) ≫
      (α_ F (BraidRep.tensorPow F cs.length) (lineObj S)).inv

omit [Preadditive C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- An identification of lines behind a common end. -/
theorem endObject_whiskerLeft_eqToHom (a : TangleEnd C) {L L' : List (TangleEnd C)} (e : L = L') :
    eqToHom (congrArg (fun l => lineObj (a :: l)) e) =
      endObject id a ◁ eqToHom (congrArg lineObj e) := by
  subst e
  exact (MonoidalCategory.whiskerLeft_id _ _).symm

omit [Preadditive C] [BraidedCategory C] [Canon.RibbonCategory C] in
/-- The legs on a longer line are the legs followed by the ends that are added. -/
theorem legsLine_append (S R : List (TangleEnd C)) : ∀ (cs : List C),
    eqToHom (congrArg lineObj (List.append_assoc (redPairs cs) S R)) ≫ legsLine j cs (S ++ R) =
      (tensorListAppendIso (endObject id) (redPairs cs ++ S) R).hom ≫
        legsLine j cs S ▷ lineObj R ≫ (α_ _ _ _).hom ≫
          BraidRep.tensorPow F cs.length ◁ (tensorListAppendIso (endObject id) S R).inv
  | [] => by
    refine (Category.id_comp _).trans ?_
    change (λ_ (lineObj (S ++ R))).inv = (tensorListAppendIso (endObject id) S R).hom ≫
      (λ_ (lineObj S)).inv ▷ lineObj R ≫ (α_ (𝟙_ C) (lineObj S) (lineObj R)).hom ≫
        𝟙_ C ◁ (tensorListAppendIso (endObject id) S R).inv
    rw [← cancel_epi (tensorListAppendIso (endObject id) S R).inv, Iso.inv_hom_id_assoc]
    monoidal
  | c :: cs => by
    have ih := legsLine_append S R cs
    rw [show eqToHom (congrArg lineObj (List.append_assoc (redPairs (c :: cs)) S R)) =
        (cᘁ : C) ◁ (c ◁ eqToHom (congrArg lineObj (List.append_assoc (redPairs cs) S R))) from
      (endObject_whiskerLeft_eqToHom (c, false)
          (congrArg ((c, true) :: ·) (List.append_assoc (redPairs cs) S R))).trans
        (congrArg _ (endObject_whiskerLeft_eqToHom (c, true)
          (List.append_assoc (redPairs cs) S R)))]
    change (cᘁ : C) ◁ (c ◁ _) ≫ (α_ _ _ _).inv ≫ (j c ⊗ₘ legsLine j cs (S ++ R)) ≫
      (α_ _ _ _).inv = _
    rw [associator_inv_naturality_right_assoc, MonoidalCategory.tensorHom_def]
    simp only [Category.assoc]
    rw [whisker_exchange_assoc, ← MonoidalCategory.whiskerLeft_comp_assoc, ih]
    simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc]
    rw [← whisker_exchange_assoc]
    change _ = ((cᘁ : C) ◁ (c ◁ (tensorListAppendIso (endObject id) (redPairs cs ++ S) R).hom ≫
        (α_ _ _ _).inv) ≫ (α_ _ _ _).inv) ≫
      ((α_ _ _ _).inv ≫ (j c ⊗ₘ legsLine j cs S) ≫ (α_ _ _ _).inv) ▷ lineObj R ≫ (α_ _ _ _).hom ≫
        (F ⊗ BraidRep.tensorPow F cs.length) ◁ (tensorListAppendIso (endObject id) S R).inv
    rw [MonoidalCategory.tensorHom_def]
    monoidal

/-- One minimum puts the element in for the first pair. -/
theorem pullW_zv_cup (hj : IsRightDualCoend F j) {c : C} {cs : List C}
    {S B : List (TangleEnd C)} [Epi (j c ▷ lineObj (redPairs cs ++ S))] {w : List Ev}
    (hV : Valid w ((redPairs (c :: cs) ++ S ++ B).map Prod.snd)) (hm : mate w 0 = 1)
    {Φ : List (Sl C)} (hΦ : IsPath [] Φ B)
    {f : BraidRep.tensorPow F (c :: cs).length ⊗ lineObj S ⟶ 𝟙_ C}
    (h : pullW (Φ.map (Slice.whisker · (redPairs (c :: cs) ++ S) [])) (zv j α w)
      (redPairs (c :: cs) ++ S) = legsLine j (c :: cs) S ≫ f) :
    pullW (Φ.map (Slice.whisker · (redPairs cs ++ S) [])) (zv j α (.cup 0 false :: w))
        (redPairs cs ++ S) =
      legsLine j cs S ≫ ((λ_ _).inv ≫ α ▷ BraidRep.tensorPow F cs.length) ▷ lineObj S ≫ f := by
  set rest := redPairs cs ++ S with hrest
  obtain ⟨H, hH⟩ := exists_isLift_zv (α := α) hj (l := []) (r := rest ++ B) (d := false)
    (by simpa [redPairs, hrest] using hV) hm
  -- the word above the minimum passes the element
  have p₀ : IsPath rest [pointS [] rest α] ((F, true) :: rest) := by
    simp [pointS, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have e₀ : pullW [pointS [] rest α]
      (pullW (Φ.map (Slice.whisker · ((F, true) :: rest) [])) H) rest =
        pullW (Φ.map (Slice.whisker · rest [])) (pullW [pointS [] (rest ++ B) α] H) rest := by
    refine eq_of_line_eq (List.append_nil rest).symm ?_
    simpa [pointS, Slice.whisker] using pullW_comm p₀ hΦ H
  have e₁ : pullW (Φ.map (Slice.whisker · rest [])) (zv j α (.cup 0 false :: w)) rest =
      (pointS [] rest α).eval id boxMap ≫
        pullW (Φ.map (Slice.whisker · ((F, true) :: rest) [])) H ((F, true) :: rest) := by
    refine Eq.trans ?_ (pullW_singleton_src (pointS [] rest α) _)
    refine Eq.trans ?_ e₀.symm
    refine pullW_congr (t := rest ++ B) (by simpa using hΦ.whisker rest []) ?_
    exact zv_cup_close hj w false [] (rest ++ B) hm hH
  -- the legs
  have pX : IsPath (pairLine false c c ++ rest) [legS j [] rest false c] ((F, true) :: rest) := by
    simp [legS, IsPath, Slice.src, Slice.tgt, Generator.src, Generator.tgt]
  have e₂ : pullW [legS j [] rest false c]
      (pullW (Φ.map (Slice.whisker · ((F, true) :: rest) [])) H) (pairLine false c c ++ rest) =
        pullW (Φ.map (Slice.whisker · (pairLine false c c ++ rest) []))
          (pullW [legS j [] (rest ++ B) false c] H) (pairLine false c c ++ rest) := by
    refine eq_of_line_eq (List.append_nil _).symm ?_
    simpa [legS, Slice.whisker] using pullW_comm pX hΦ H
  have e₃ : (legS j [] rest false c).eval id boxMap ≫
        pullW (Φ.map (Slice.whisker · ((F, true) :: rest) [])) H ((F, true) :: rest) =
      legsLine j (c :: cs) S ≫ f := by
    refine Eq.trans ?_ h
    refine Eq.trans (pullW_singleton_src (legS j [] rest false c) _).symm ?_
    refine Eq.trans e₂ ?_
    refine pullW_congr (t := pairLine false c c ++ rest ++ B)
      (by simpa [redPairs, pairLine, hrest] using hΦ.whisker (redPairs (c :: cs) ++ S) []) ?_
    exact eq_of_line_eq (by simp) (hH c)
  rw [e₁, eval_pointS]
  rw [eval_legS_false] at e₃
  generalize pullW (Φ.map (Slice.whisker · ((F, true) :: rest) [])) H ((F, true) :: rest) = g
    at e₃ ⊢
  let g' : F ⊗ lineObj rest ⟶ 𝟙_ C := g
  let f' : (F ⊗ BraidRep.tensorPow F cs.length) ⊗ lineObj S ⟶ 𝟙_ C := f
  have key : g' = F ◁ legsLine j cs S ≫
      (α_ F (BraidRep.tensorPow F cs.length) (lineObj S)).inv ≫ f' := by
    have e₃' : (α_ (cᘁ : C) c (lineObj rest)).inv ≫ j c ▷ lineObj rest ≫ g' = _ :=
      (Category.assoc _ _ _).symm.trans e₃
    rw [← cancel_epi (j c ▷ lineObj rest), ← cancel_epi (α_ (cᘁ : C) c (lineObj rest)).inv, e₃']
    change ((α_ (cᘁ : C) c (lineObj rest)).inv ≫ (j c ⊗ₘ legsLine j cs S) ≫
      (α_ F (BraidRep.tensorPow F cs.length) (lineObj S)).inv) ≫ f' = _
    simp [MonoidalCategory.tensorHom_def]
  change ((λ_ (lineObj rest)).inv ≫ α ▷ lineObj rest) ≫ g' =
    legsLine j cs S ≫ ((λ_ (BraidRep.tensorPow F cs.length)).inv ≫
      α ▷ BraidRep.tensorPow F cs.length) ▷ lineObj S ≫ f'
  rw [key, Category.assoc, ← whisker_exchange_assoc, ← leftUnitor_inv_naturality_assoc]
  congr 1
  simp

/-- **The minima of a cut put the element in once for every pair.** -/
theorem zv_pairCups (hj : IsRightDualCoend F j) {S B : List (TangleEnd C)} {Φ : List (Sl C)}
    (hΦ : IsPath [] Φ B) : ∀ (cs : List C), (∀ c ∈ cs, ∀ Z : C, Epi (j c ▷ Z)) →
    ∀ {w : List Ev}, Valid w ((redPairs cs ++ S ++ B).map Prod.snd) →
    (∀ a < cs.length, mate w (2 * a) = 2 * a + 1) →
    ∀ {f : BraidRep.tensorPow F cs.length ⊗ lineObj S ⟶ 𝟙_ C},
      pullW (Φ.map (Slice.whisker · (redPairs cs ++ S) [])) (zv j α w) (redPairs cs ++ S) =
          legsLine j cs S ≫ f →
        pullW (Φ.map (Slice.whisker · S [])) (zv j α (List.replicate cs.length (.cup 0 false) ++ w))
            S = ((λ_ (lineObj S)).inv ≫ powPoint α cs.length ▷ lineObj S) ≫ f
  | [], _, w, _, _, f, h => by
    refine Eq.trans (h : _ = (λ_ (lineObj S)).inv ≫ f) ?_
    change _ = ((λ_ (lineObj S)).inv ≫ (𝟙 (𝟙_ C)) ▷ lineObj S) ≫ f
    rw [id_whiskerRight, Category.comp_id]
    rfl
  | c :: cs, he, w, hV, hm, f, h => by
    have := he c List.mem_cons_self (lineObj (redPairs cs ++ S))
    have hV' : Valid (.cup 0 false :: w) ((redPairs cs ++ S ++ B).map Prod.snd) :=
      ⟨Nat.zero_le _, by simpa [insert2, redPairs] using hV⟩
    refine Eq.trans (congrArg (fun l => pullW (Φ.map (Slice.whisker · S [])) (zv j α l) S) ?_)
      ((zv_pairCups hj hΦ cs (fun b hb => he b (List.mem_cons_of_mem c hb)) hV' (mate_cup_cut hm)
        (pullW_zv_cup hj hV (hm 0 Nat.succ_pos') hΦ h)).trans ?_)
    · simp [List.replicate_succ']
    let f' : (F ⊗ BraidRep.tensorPow F cs.length) ⊗ lineObj S ⟶ 𝟙_ C := f
    change ((λ_ (lineObj S)).inv ≫ powPoint α cs.length ▷ lineObj S) ≫
        ((λ_ (BraidRep.tensorPow F cs.length)).inv ≫ α ▷ BraidRep.tensorPow F cs.length) ▷
          lineObj S ≫ f' =
      ((λ_ (lineObj S)).inv ≫ ((λ_ (𝟙_ C)).inv ≫ (α ⊗ₘ powPoint α cs.length)) ▷ lineObj S) ≫ f'
    rw [Category.assoc, ← comp_whiskerRight_assoc, leftUnitor_inv_naturality_assoc,
      ← MonoidalCategory.tensorHom_def', Category.assoc]

end Lyubashenko.Bichrome

end
