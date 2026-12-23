import Canon.Lyubashenko.Proofs.Bichrome.NoClose
import Canon.Other.Proofs.Lemmas.Knot.Tangle.MapColoursMoves

/-!
# Normal forms read in other colours

A map of colours need not keep red and blue apart.  The normal form is still taken in the old
colours: a word whose red minima continue arcs is read back from it on the lines with the new
colours.

## Main results

* `Lyubashenko.Bichrome.nf_mapColours`: the normal form, if red and blue are kept apart.
* `Lyubashenko.Bichrome.zv_nf_map_of_noClose`: the word with new colours is read back.
-/

open CategoryTheory MonoidalCategory Limits
open Canon Canon.SlicedTangle Canon.RibbonCategory TensorCat Lyubashenko.Contraction

noncomputable section

namespace Lyubashenko.Bichrome

universe w' w v u

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {κ : Type w'} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type w}
  (σ : κ → C) (φ : ∀ {s t : List (TangleEnd κ)}, Coupon s t →
    Box C (s.map (Prod.map σ _root_.id)) (t.map (Prod.map σ _root_.id)))

/-- A slice without coupon with new colours. -/
abbrev bareMap : Slice κ (NoCoupon κ) → Slice C (NoCoupon C) :=
  Slice.mapColours σ (fun {_ _} box => nomatch box)

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
theorem evs_map_bareMap (G : List (Slice κ (NoCoupon κ))) : evs (G.map (bareMap σ)) = evs G := by
  simp only [evs, List.map_map]
  refine List.map_congr_left fun x _ => ?_
  obtain ⟨l, g, r⟩ := x
  cases g with
  | coupon box => exact nomatch box
  | _ => simp [evOf, bareMap, Slice.mapColours, Generator.mapColours]

theorem map_blockWord (g : Generator κ Coupon) :
    (blockWord g).map (Slice.mapColours σ φ) = blockWord (g.mapColours σ φ) := by
  simp [blockWord, map_mapColours_cupsWord σ φ, Slice.mapColours, dualEnds_map σ,
    Generator.src_mapColours σ φ]

theorem map_block (g : Generator κ Coupon) :
    (block g).map (Prod.map σ _root_.id) = block (g.mapColours σ φ) := by
  simp [block, dualEnds_map σ, Generator.src_mapColours σ φ, Generator.tgt_mapColours σ φ]

/-- A slice is lowered alike in the new colours, if these are red or blue like the old ones on its
minima. -/
theorem low_mapColours {red : κ → Prop} {red' : C → Prop} (x : Slice κ Coupon)
    (hx : ∀ a, x.gen = .cup a → (red' (σ a.1) ↔ red a.1)) :
    (low red x).vec.map (Slice.mapColours σ φ) = (low red' (x.mapColours σ φ)).vec ∧
      (low red x).ends.map (Prod.map σ _root_.id) = (low red' (x.mapColours σ φ)).ends ∧
      evs (low red x).word = evs (low red' (x.mapColours σ φ)).word := by
  obtain ⟨l, g, r⟩ := x
  have lowered : keep red g = none → keep red' (Slice.mapColours σ φ ⟨l, g, r⟩).gen = none →
      (low red ⟨l, g, r⟩).vec.map (Slice.mapColours σ φ) =
          (low red' (Slice.mapColours σ φ ⟨l, g, r⟩)).vec ∧
        (low red ⟨l, g, r⟩).ends.map (Prod.map σ _root_.id) =
          (low red' (Slice.mapColours σ φ ⟨l, g, r⟩)).ends ∧
        evs (low red ⟨l, g, r⟩).word = evs (low red' (Slice.mapColours σ φ ⟨l, g, r⟩)).word := by
    intro hk hk'
    rw [low_of_keep_none hk', low_of_keep_none (x := ⟨l, g, r⟩) hk]
    refine ⟨map_blockWord σ φ g, map_block σ φ g, evs_carryWord_congr ?_ ?_ ?_ ?_⟩
    · simp [Slice.mapColours]
    · simp [Slice.mapColours, Generator.src_mapColours σ φ]
    · simp [Slice.mapColours]
    · simp [Slice.mapColours, ← map_block σ φ g]
  cases g with
  | crossing a b o =>
    rw [low_of_keep (x := ⟨l, .crossing a b o, r⟩) rfl,
      low_of_keep (g := .crossing (Prod.map σ _root_.id a) (Prod.map σ _root_.id b) o) (by rfl)]
    simp [evs, evOf, Slice.mapColours]
  | cap a =>
    rw [low_of_keep (x := ⟨l, .cap a, r⟩) rfl,
      low_of_keep (g := .cap (Prod.map σ _root_.id a)) (by rfl)]
    simp [evs, evOf, Slice.mapColours]
  | cup a =>
    by_cases ha : red a.1
    · have ha' : red' (σ a.1) := (hx a rfl).2 ha
      rw [low_of_keep (x := ⟨l, .cup a, r⟩) (by simp [keep, ha]; rfl),
        low_of_keep (g := .cup (Prod.map σ _root_.id a))
          (by simp [Slice.mapColours, Generator.mapColours, keep, ha'])]
      simp [evs, evOf, Slice.mapColours]
    · have ha' : ¬ red' (σ a.1) := fun h => ha ((hx a rfl).1 h)
      exact lowered (by simp [keep, ha])
        (by simp [Slice.mapColours, Generator.mapColours, keep, ha'])
  | coupon box => exact lowered rfl rfl

/-- The normal form in the new colours, if these are red or blue like the old ones on all minima. -/
theorem nf_mapColours {red : κ → Prop} {red' : C → Prop} : ∀ {W : List (Slice κ Coupon)},
    (∀ x ∈ W, ∀ a, x.gen = .cup a → (red' (σ a.1) ↔ red a.1)) →
      (nf red W).vec.map (Slice.mapColours σ φ) = (nf red' (W.map (Slice.mapColours σ φ))).vec ∧
        (nf red W).ends.map (Prod.map σ _root_.id) =
          (nf red' (W.map (Slice.mapColours σ φ))).ends ∧
        evs (nf red W).word = evs (nf red' (W.map (Slice.mapColours σ φ))).word
  | [], _ => ⟨rfl, rfl, rfl⟩
  | x :: W, h => by
    obtain ⟨e₁, e₂, e₃⟩ := low_mapColours σ φ x (h x List.mem_cons_self)
    obtain ⟨f₁, f₂, f₃⟩ := nf_mapColours (W := W) fun y hy => h y (List.mem_cons_of_mem x hy)
    simp only [nf, Normal.below, List.map_cons, List.map_append, map_mapColours_whisker σ φ,
      evs_append, evs_map_whisker_right, e₁, e₂, e₃, f₁, f₂, f₃, List.map_nil, and_self]

variable [BraidedCategory C] [Canon.RibbonCategory C] [HasZeroMorphisms C]
  {F : C} {j : ∀ X : C, (Xᘁ : C) ⊗ X ⟶ F} {α : 𝟙_ C ⟶ F} {red : κ → Prop}

/-- **A word without closing red minima is read back from its normal form, in new colours.** -/
theorem zv_nf_map_of_noClose : ∀ {W : List (Slice κ Coupon)} {L : List (TangleEnd κ)},
    IsPath L W [] → IsSeparated red W → NoClose red W →
      pullW (((nf red W).vec.map (Slice.mapColours σ φ)).map
          (Slice.whisker · (L.map (Prod.map σ _root_.id)) []))
          (zv j α (evs (nf red W).word)) (L.map (Prod.map σ _root_.id)) =
        pullW (W.map (Slice.mapColours σ φ)) (single [] (𝟙 (𝟙_ C))) (L.map (Prod.map σ _root_.id))
  | [], _, h, _, _ => by
    obtain rfl := h
    rfl
  | x :: W, _, ⟨rfl, h⟩, hs, ⟨hx, hc⟩ => by
    have hs' : IsSeparated red W := fun y hy => hs y (List.mem_cons_of_mem x hy)
    have ih := zv_nf_map_of_noClose h hs' hc
    have rW := reads_nf h hs'
    set y := Slice.mapColours σ φ x with hy
    have esrc : x.src.map (Prod.map σ _root_.id) = y.src := (Slice.src_mapColours σ φ x).symm
    have etgt : x.tgt.map (Prod.map σ _root_.id) = y.tgt := (Slice.tgt_mapColours σ φ x).symm
    rw [etgt] at ih
    rw [esrc]
    set B := (nf red W).ends.map (Prod.map σ _root_.id) with hB
    -- the head of the word, beside the ends of the rest
    have key : pullW (((low red x).vec.map (Slice.mapColours σ φ)).map (Slice.whisker · y.src B))
        (zv j α (evs (low red x).word ++ evs (nf red W).word)) (y.src ++ B) =
        pullW [y.whisker [] B] (zv j α (evs (nf red W).word)) (y.src ++ B) := by
      by_cases hk : ∃ a, keep red x.gen = some (.cup a)
      · obtain ⟨a, hk⟩ := hk
        obtain ⟨l, g, r⟩ := x
        obtain rfl : g = .cup a := (liftNoCoupon_of_keep hk).symm
        rw [low_of_keep hk]
        have hG : IsPath (l ++ a :: a.flip :: (r ++ (nf red W).ends)) (nf red W).word [] := by
          simpa [Slice.tgt, Generator.tgt] using rW.word
        have hG' := hG.mapColours σ (fun {_ _} box => nomatch box) (Coupon' := NoCoupon C)
        simp only [List.map_append, List.map_cons, List.map_nil] at hG'
        refine eq_of_line_eq (show y.src ++ B = l.map (Prod.map σ _root_.id) ++
          (r.map (Prod.map σ _root_.id) ++ B) by
            simp [hy, Slice.mapColours, Slice.src, Generator.mapColours, Generator.src]) ?_
        have e := zv_cup_self (j := j) (α := α) (l := l.map (Prod.map σ _root_.id))
          (r := r.map (Prod.map σ _root_.id) ++ B) (a := Prod.map σ _root_.id a) hG'
          (by simpa [evs_map_bareMap] using hx a hk)
        rw [evs_map_bareMap] at e
        simpa [evs, evOf, hy, Slice.mapColours, Generator.mapColours, Slice.whisker] using e
      · obtain ⟨e₁, -, e₃⟩ := low_mapColours σ φ (red := red) (red' := fun _ => False) x
          fun a ha => iff_of_false not_false fun h => hk ⟨a, by simp [ha, keep, h]⟩
        have e := pullW_nf (j := j) (α := α) (fun _ : C => False) (evs (nf red W).word) (W := [y])
          (L := y.src) (T := y.tgt) ⟨rfl, rfl⟩ (fun z _ _ b _ => not_false)
          (fun z hz b hb => red_of_keep_cup hb) B
        rw [e₁, e₃]
        simpa [nf_singleton] using e
    -- the creation of the other ends passes the head
    have pB : IsPath [] ((nf red W).vec.map (Slice.mapColours σ φ)) B :=
      rW.vec.mapColours σ φ
    have pv : IsPath y.src (((nf red W).vec.map (Slice.mapColours σ φ)).map
        (Slice.whisker · y.src [])) (y.src ++ B) := by simpa using pB.whisker y.src []
    have hcomm := pullW_comm (w := [y]) (T := y.tgt) (L := y.src) ⟨rfl, rfl⟩ pB
      (zv j α (evs (nf red W).word))
    refine Eq.trans ?_ ((pullW_congr pv key).trans ?_)
    · simp [nf, Normal.below, pullW_append, evs_append, Function.comp_def,
        map_mapColours_whisker σ φ, Slice.whisker_whisker, B]
    · simp only [List.map_cons, List.map_nil, Slice.whisker_nil] at hcomm
      rw [List.append_nil] at hcomm
      refine hcomm.symm.trans ((pullW_congr (w := [y]) (t := y.tgt) ⟨rfl, rfl⟩ ih).trans ?_)
      rfl

end Lyubashenko.Bichrome

end
