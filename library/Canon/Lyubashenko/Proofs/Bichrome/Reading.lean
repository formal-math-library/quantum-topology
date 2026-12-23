import Canon.Lyubashenko.Proofs.Bichrome.NormalForm

/-!
# A normal form read back as the word

Crossings and maxima are read as slices of the category, and a lowered generator with its
carrying word is the generator.  So a word without red minima is read back from its normal form.

## Main results

* `Lyubashenko.Bichrome.pullW_eq_of_wordIsotopic`: isotopic words pull back alike.
* `Lyubashenko.Bichrome.pullW_nf`: the normal form pulls back as the word.
* `Lyubashenko.Bichrome.fit_cupFree_iff`: colours fit along crossings and maxima.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w w' v u

section Events

variable {κ : Type w} {κ' : Type w'}

/-- The events of whiskered slices are the shifted events. -/
theorem evs_map_whisker (u : List (Slice κ (NoCoupon κ))) (l r : List (TangleEnd κ)) :
    evs (u.map (Slice.whisker · l r)) = (evs u).map (Ev.shift l.length) := by
  simp only [evs, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l', x, r'⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [evOf, Slice.whisker, Ev.shift]

/-- The events do not see the strands on the right. -/
@[simp]
theorem evs_map_whisker_right (u : List (Slice κ (NoCoupon κ))) (r : List (TangleEnd κ)) :
    evs (u.map (Slice.whisker · [] r)) = evs u := by
  simp only [evs, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l', x, r'⟩ := x
  cases x with
  | coupon box => exact nomatch box
  | _ => simp [evOf, Slice.whisker]

theorem evs_passRight_congr (a : TangleEnd κ) (a' : TangleEnd κ') (o : Bool) :
    ∀ {s : List (TangleEnd κ)} {s' : List (TangleEnd κ')}, s.length = s'.length →
      evs (passRight a o s) = evs (passRight a' o s')
  | [], [], _ => rfl
  | b :: s, b' :: s', h => by
    simp only [passRight, evs, List.map_cons, List.cons.injEq]
    refine ⟨rfl, ?_⟩
    show evs _ = evs _
    rw [evs_map_whisker, evs_map_whisker,
      evs_passRight_congr a a' o (Nat.succ_injective (by simpa using h))]
    rfl

theorem evs_braidWord_congr (o : Bool) :
    ∀ {s : List (TangleEnd κ)} {s' : List (TangleEnd κ')}, s.length = s'.length →
      ∀ {t : List (TangleEnd κ)} {t' : List (TangleEnd κ')}, t.length = t'.length →
        evs (braidWord o s t) = evs (braidWord o s' t')
  | [], [], _, _, _, _ => rfl
  | a :: s, a' :: s', h, t, t', ht => by
    simp only [braidWord, evs_append, evs_map_whisker, evs_passRight_congr a a' o ht,
      evs_braidWord_congr o (Nat.succ_injective (by simpa using h)) ht]
    rfl

theorem evs_capsWord_congr :
    ∀ {s : List (TangleEnd κ)} {s' : List (TangleEnd κ')}, s.length = s'.length →
      evs (capsWord s) = evs (capsWord s')
  | [], [], _ => rfl
  | a :: s, a' :: s', h => by
    simp only [capsWord, evs_append, evs_map_whisker,
      evs_capsWord_congr (Nat.succ_injective (by simpa using h))]
    rfl

/-- The events of a carrying word depend on the numbers of strands. -/
theorem evs_carryWord_congr {l s r b t : List (TangleEnd κ)} {l' s' r' b' t' : List (TangleEnd κ')}
    (hl : l.length = l'.length) (hs : s.length = s'.length) (hr : r.length = r'.length)
    (hb : b.length = b'.length) :
    evs (carryWord l s r b t) = evs (carryWord l' s' r' b' t') := by
  simp only [carryWord, evs_append, evs_map_whisker, List.length_append, hl, hs,
    evs_braidWord_congr true hr hb, evs_capsWord_congr hs]

variable {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

theorem map_liftNoCoupon_passRight (a : TangleEnd κ) (o : Bool) : ∀ s : List (TangleEnd κ),
    (passRight a o s).map (Slice.liftNoCoupon (Coupon := Coupon)) = passRight a o s
  | [] => rfl
  | b :: s => by
    simp only [passRight, List.map_cons, map_liftNoCoupon_whisker, map_liftNoCoupon_passRight a o s]
    rfl

theorem map_liftNoCoupon_braidWord (o : Bool) : ∀ s t : List (TangleEnd κ),
    (braidWord o s t).map (Slice.liftNoCoupon (Coupon := Coupon)) = braidWord o s t
  | [], _ => rfl
  | a :: s, t => by
    simp only [braidWord, List.map_append, map_liftNoCoupon_whisker,
      map_liftNoCoupon_braidWord o s t, map_liftNoCoupon_passRight]

theorem map_liftNoCoupon_carryWord (l s r b t : List (TangleEnd κ)) :
    (carryWord l s r b t).map (Slice.liftNoCoupon (Coupon := Coupon)) = carryWord l s r b t := by
  simp only [carryWord, List.map_append, map_liftNoCoupon_whisker, map_liftNoCoupon_braidWord,
    map_liftNoCoupon_capsWord]

end Events

section Fit

variable {κ : Type w} {L : List (TangleEnd κ)} {w : List Ev} {i : ℕ}

theorem fit_cross_iff (o : Bool) (hi : i + 1 < L.length) :
    Fit (mate (.cross i o :: w)) L ↔ Fit (mate w) (swapAt L i) := by
  refine ⟨fun h => h.swapAt o hi, fun h n hn => ?_⟩
  have e := h (Equiv.swap i (i + 1) n) (by
    rw [Canon.SlicedTangle.length_swapAt, Equiv.swap_apply_def]; split_ifs <;> omega)
  rw [getElem?_swapAt _ _ _ hi, getElem?_swapAt _ _ _ hi, Equiv.swap_apply_self] at e
  exact e

theorem fit_cap_iff (hi : i + 1 < L.length)
    (hc : L[i + 1]?.map Prod.fst = L[i]?.map Prod.fst) :
    Fit (mate (.cap i :: w)) L ↔ Fit (mate w) (erase2 L i) := by
  refine ⟨fun h => h.erase2 hi, fun h n hn => ?_⟩
  simp only [mate]
  split_ifs with h₀ h₁
  · rw [h₀, hc]
  · rw [h₁, hc]
  · have e := h (del2 i n) (by rw [length_erase2 hi, del2]; split_ifs <;> omega)
    rw [getElem?_erase2 hi, getElem?_erase2 hi, ins2_del2 h₀ h₁] at e
    exact e

/-- Colours fit below crossings and maxima exactly when they fit above. -/
theorem fit_cupFree_iff (g : List Ev) : ∀ {u : List (Slice κ (NoCoupon κ))}
    {s t : List (TangleEnd κ)}, IsPath s u t → CupFree u →
      (Fit (mate (evs u ++ g)) s ↔ Fit (mate g) t)
  | [], _, _, h, _ => by obtain rfl := h; rfl
  | ⟨l, x, r⟩ :: u, _, _, ⟨rfl, h⟩, hu => by
    have ih := fit_cupFree_iff g h fun y hy => hu y (List.mem_cons_of_mem _ hy)
    cases x with
    | coupon box => exact nomatch box
    | cup a => exact absurd rfl (hu _ List.mem_cons_self a)
    | crossing a b o =>
      simp only [evs, List.map_cons, evOf, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        List.cons_append, List.nil_append] at ih ⊢
      rw [fit_cross_iff o (by simp), swapAt_append]
      exact ih
    | cap a =>
      simp only [evs, List.map_cons, evOf, Slice.src, Slice.tgt, Generator.src, Generator.tgt,
        List.cons_append, List.nil_append] at ih ⊢
      rw [fit_cap_iff (by simp) (by simp [TangleEnd.flip]), erase2_append]
      exact ih

end Fit

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]

/-- Isotopic words pull back alike. -/
theorem pullW_eq_of_wordIsotopic {s t : List (TangleEnd C)} {w w' : List (Sl C)}
    (h : WordIsotopic s t w w') (K : Val C) : pullW w K s = pullW w' K s := by
  obtain ⟨p, p', e⟩ := h
  rw [pullW_of_isPath p, pullW_of_isPath p']
  exact congrArg (· ≫ K t)
    (eval_eq_of_equivalent (respectsCouponMoves (id : C → C) boxMap) e)

/-- Words on two sides of a line commute. -/
theorem pullW_comm {L T R R' : List (TangleEnd C)} {w v : List (Sl C)} (hw : IsPath L w T)
    (hv : IsPath R v R') (K : Val C) :
    pullW (w.map (Slice.whisker · [] R)) (pullW (v.map (Slice.whisker · T [])) K) (L ++ R) =
      pullW (v.map (Slice.whisker · L [])) (pullW (w.map (Slice.whisker · [] R')) K) (L ++ R) := by
  rw [pullW_run, pullW_run]
  simpa using pullW_eq_of_wordIsotopic (wordIsotopic_comm hw hv []) K

variable {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F}

/-- Crossings and maxima are read as slices. -/
theorem zv_cupFree_read (g : List Ev) : ∀ {u : List (Slice C (NoCoupon C))}
    {s t : List (TangleEnd C)}, IsPath s u t → CupFree u →
      zv j α (evs u ++ g) s =
        pullW (u.map (Slice.liftNoCoupon (Coupon := Box C))) (zv j α g) s
  | [], _, _, _, _ => rfl
  | ⟨l, x, r⟩ :: u, _, _, ⟨rfl, h⟩, hu => by
    have ih := zv_cupFree_read g h fun y hy => hu y (List.mem_cons_of_mem _ hy)
    cases x with
    | coupon box => exact nomatch box
    | cup a => exact absurd rfl (hu _ List.mem_cons_self a)
    | crossing a b o =>
      refine (zv_cross_append _ o l r a b).trans (pullW_congr (t := l ++ b :: a :: r)
        (w := [⟨l, .crossing a b o, r⟩]) ⟨rfl, rfl⟩ ?_)
      exact ih
    | cap a =>
      refine (zv_cap_append _ l r a a.flip).trans (pullW_congr (t := l ++ r)
        (w := [⟨l, .cap a, r⟩]) ⟨rfl, rfl⟩ ?_)
      exact ih

/-- A word without red minima is read back from its normal form, beside the strands `R` and
below the events `g`. -/
theorem pullW_nf (red : C → Prop) (g : List Ev) : ∀ {W : List (Sl C)}
    {L T : List (TangleEnd C)}, IsPath L W T → IsSeparated red W →
      (∀ x ∈ W, ∀ a, keep red x.gen ≠ some (.cup a)) → ∀ R : List (TangleEnd C),
      pullW ((nf red W).vec.map (Slice.whisker · L R))
          (zv j α (evs (nf red W).word ++ g)) (L ++ R) =
        pullW (W.map (Slice.whisker · [] R)) (zv j α g) (L ++ R)
  | [], _, _, _, _, _, _ => rfl
  | x :: W, _, _, ⟨rfl, h⟩, hs, hc, R => by
    have hs' : IsSeparated red W := fun y hy => hs y (List.mem_cons_of_mem x hy)
    have ih := pullW_nf red g h hs' (fun y hy => hc y (List.mem_cons_of_mem x hy)) R
    have rW := reads_nf h hs'
    have rx := reads_low (red := red) (hs x List.mem_cons_self)
    set B := (nf red W).ends with hB
    -- the head of the word, beside the ends of the rest
    have key : pullW ((low red x).vec.map (Slice.whisker · x.src (B ++ R)))
        (zv j α (evs (low red x).word ++ (evs (nf red W).word ++ g))) (x.src ++ (B ++ R)) =
        pullW [x.whisker [] (B ++ R)] (zv j α (evs (nf red W).word ++ g))
          (x.src ++ (B ++ R)) := by
      rcases hk : keep red x.gen with _ | y
      · rw [low_of_keep_none hk]
        have pc : IsPath (x.src ++ (block x.gen ++ (B ++ R)))
            ((carryWord (Coupon := NoCoupon C) x.left x.gen.src x.right (block x.gen)
              x.gen.tgt).map (Slice.whisker · [] (B ++ R))) (x.tgt ++ (B ++ R)) := by
          simpa [Slice.src, Slice.tgt, block] using (isPath_carryWord (Coupon := NoCoupon C)
            x.left x.gen.src x.right x.gen.tgt).whisker [] (B ++ R)
        have pb : IsPath (x.src ++ (B ++ R))
            ((blockWord x.gen).map (Slice.whisker · x.src (B ++ R)))
            (x.src ++ (block x.gen ++ (B ++ R))) := by
          simpa using (isPath_blockWord x.gen).whisker x.src (B ++ R)
        have e := zv_cupFree_read (j := j) (α := α) (evs (nf red W).word ++ g) pc
          ((cupFree_carryWord _ _ _ _ _).map_whisker _ _)
        rw [evs_map_whisker_right, map_liftNoCoupon_whisker, map_liftNoCoupon_carryWord] at e
        refine (pullW_congr pb e).trans ?_
        rw [pullW_run]
        exact pullW_eq_of_wordIsotopic (t := x.tgt ++ (B ++ R)) (by
          simpa [Slice.src, Slice.tgt, Slice.whisker, Function.comp_def] using
            (wordIsotopic_lowered x.gen x.left x.right).whisker [] (B ++ R)) _
      · obtain ⟨hsrc, htgt⟩ := src_tgt_of_keep hk
        rw [low_of_keep hk]
        have py : IsPath (x.src ++ (B ++ R))
            [(⟨x.left, y, x.right ++ (B ++ R)⟩ : Slice C (NoCoupon C))]
            (x.tgt ++ (B ++ R)) := by
          simp [IsPath, Slice.src, Slice.tgt, hsrc, htgt]
        have hy : CupFree [(⟨x.left, y, x.right ++ (B ++ R)⟩ : Slice C (NoCoupon C))] := by
          intro z hz a ha
          obtain rfl := List.mem_singleton.1 hz
          exact hc x List.mem_cons_self a (hk.trans (congrArg some ha))
        have e := zv_cupFree_read (j := j) (α := α) (evs (nf red W).word ++ g) py hy
        have ex : evs [(⟨x.left, y, x.right ++ (B ++ R)⟩ : Slice C (NoCoupon C))] =
            evs [⟨x.left, y, x.right⟩] := by
          simpa [Slice.whisker] using
            evs_map_whisker_right [(⟨x.left, y, x.right⟩ : Slice C (NoCoupon C))] (B ++ R)
        simpa [ex, Slice.whisker, Slice.liftNoCoupon, liftNoCoupon_of_keep hk] using e
    -- the creation of the other ends passes the head
    have pv : IsPath (x.src ++ R) ((nf red W).vec.map (Slice.whisker · x.src R))
        (x.src ++ (B ++ R)) := by simpa using rW.vec.whisker x.src R
    have hcomm := pullW_comm (w := [x]) (T := x.tgt) (L := x.src) ⟨rfl, rfl⟩
      (by simpa using rW.vec.whisker [] R) (zv j α (evs (nf red W).word ++ g))
    refine Eq.trans ?_ ((pullW_congr pv key).trans ?_)
    · simp [nf, Normal.below, pullW_append, evs_append, List.append_assoc, Function.comp_def,
        Slice.whisker_whisker, B]
    refine Eq.trans ?_ ((hcomm.symm).trans ?_)
    · simp [Function.comp_def, Slice.whisker_whisker, B]
    · refine Eq.trans ?_ (pullW_congr (t := x.tgt ++ R) (show IsPath (x.src ++ R)
        [x.whisker [] R] (x.tgt ++ R) by simp [IsPath, Slice.src_whisker, Slice.tgt_whisker]) ih)
      simp [Function.comp_def, Slice.whisker_whisker]

end Lyubashenko.Bichrome
