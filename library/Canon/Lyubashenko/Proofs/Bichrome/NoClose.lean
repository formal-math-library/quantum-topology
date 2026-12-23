import Canon.Lyubashenko.Proofs.Bichrome.Middle

/-!
# Words whose red minima continue arcs

When no red minimum of a word up to no points closes an arc on itself, the normal form of the
word is read back as the word: every such minimum gets the colour of the arc it continues, and
this is its own colour.

## Main definitions

* `Lyubashenko.Bichrome.NoClose`: no red minimum closes an arc on itself.

## Main results

* `Lyubashenko.Bichrome.zv_nf_of_noClose`: the word is read back from its normal form.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w v u

section Shapes

variable {κ : Type w} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}

/-- No red minimum of the word closes an arc on itself. -/
def NoClose (red : κ → Prop) : List (Slice κ Coupon) → Prop
  | [] => True
  | x :: W => (∀ a, keep red x.gen = some (.cup a) →
      mate (evs (nf red W).word) x.left.length ≠ x.left.length + 1) ∧ NoClose red W

end Shapes

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : C → Prop}

/-- A red minimum that continues an arc of its own colour is read as the minimum. -/
theorem zv_cup_self {G : List (Slice C (NoCoupon C))} {l r : List (TangleEnd C)} {a : TangleEnd C}
    (hG : IsPath (l ++ a :: a.flip :: r) G []) (hm : mate (evs G) l.length ≠ l.length + 1) :
    zv j α (.cup l.length a.2 :: evs G) (l ++ r) =
      pullW [(⟨l, .cup a, r⟩ : Sl C)] (zv j α (evs G)) (l ++ r) := by
  have hV : Valid (evs G) (insert2 ((l ++ r).map Prod.snd) l.length a.2 !a.2) := by
    have e : insert2 ((l ++ r).map Prod.snd) l.length a.2 (!a.2) =
        (l ++ a :: a.flip :: r).map Prod.snd := by
      rw [List.map_append, ← List.length_map (f := Prod.snd) (as := l), insert2_append]
      simp [TangleEnd.flip]
    exact e ▸ valid_evs hG
  have hp := del2_mate_lt (by simp) hV hm
  rw [List.length_map] at hp
  have hne : mate (evs G) l.length ≠ l.length := (valid_evs hG).mate.ne (by simp)
  have hf := fit_evs hG l.length (by simp)
  rw [← insert2_append l r a a.flip, ← ins2_del2 hne hm, getElem?_insert2 (by simp),
    getElem?_insert2_left (by simp), getElem?_map_joinColour hp] at hf
  have hcol : joinColour (evs G) (l ++ r) l.length = a.1 := by simpa using hf
  rw [zv_cup_join _ _ _ _ hm, hcol]

/-- **A word without closing red minima is read back from its normal form.** -/
theorem zv_nf_of_noClose : ∀ {W : List (Sl C)} {L : List (TangleEnd C)},
    IsPath L W [] → IsSeparated red W → NoClose red W →
      pullW ((nf red W).vec.map (Slice.whisker · L [])) (zv j α (evs (nf red W).word)) L =
        pullW W (single [] (𝟙 (𝟙_ C))) L
  | [], _, h, _, _ => by
    obtain rfl := h
    rfl
  | x :: W, _, ⟨rfl, h⟩, hs, ⟨hx, hc⟩ => by
    have hs' : IsSeparated red W := fun y hy => hs y (List.mem_cons_of_mem x hy)
    have ih := zv_nf_of_noClose h hs' hc
    have rW := reads_nf h hs'
    set B := (nf red W).ends with hB
    -- the head of the word, beside the ends of the rest
    have key : pullW ((low red x).vec.map (Slice.whisker · x.src B))
        (zv j α (evs (low red x).word ++ evs (nf red W).word)) (x.src ++ B) =
        pullW [x.whisker [] B] (zv j α (evs (nf red W).word)) (x.src ++ B) := by
      by_cases hk : ∃ a, keep red x.gen = some (.cup a)
      · obtain ⟨a, hk⟩ := hk
        obtain ⟨l, g, r⟩ := x
        obtain rfl : g = .cup a := (liftNoCoupon_of_keep hk).symm
        rw [low_of_keep hk]
        have hG : IsPath (l ++ a :: a.flip :: (r ++ B)) (nf red W).word [] := by
          simpa [Slice.tgt, Generator.tgt] using rW.word
        refine eq_of_line_eq (show (⟨l, .cup a, r⟩ : Sl C).src ++ B = l ++ (r ++ B) by
          simp [Slice.src, Generator.src]) ?_
        simpa [evs, evOf, Slice.whisker] using zv_cup_self (j := j) (α := α) hG (hx a hk)
      · have e := pullW_nf (j := j) (α := α) red (evs (nf red W).word) (W := [x])
          (L := x.src) (T := x.tgt) ⟨rfl, rfl⟩
          (fun y hy => hs y (by simp only [List.mem_singleton] at hy; simp [hy]))
          (fun y hy a ha => hk ⟨a, by obtain rfl := List.mem_singleton.1 hy; exact ha⟩) B
        simpa [nf_singleton] using e
    -- the creation of the other ends passes the head
    have pv : IsPath x.src ((nf red W).vec.map (Slice.whisker · x.src [])) (x.src ++ B) := by
      simpa using rW.vec.whisker x.src []
    have hcomm := pullW_comm (w := [x]) (T := x.tgt) (L := x.src) ⟨rfl, rfl⟩ rW.vec
      (zv j α (evs (nf red W).word))
    refine Eq.trans ?_ ((pullW_congr pv key).trans ?_)
    · simp [nf, Normal.below, pullW_append, evs_append, Function.comp_def,
        Slice.whisker_whisker, B]
    · simp only [List.map_cons, List.map_nil, Slice.whisker_nil] at hcomm
      rw [List.append_nil] at hcomm
      exact hcomm.symm.trans (pullW_congr (w := [x]) (t := x.tgt) ⟨rfl, rfl⟩ ih)

end Lyubashenko.Bichrome

end
