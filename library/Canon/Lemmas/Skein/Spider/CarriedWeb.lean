/-
Planar webs whose colourings correspond are isotopic.
-/
import Canon.Lemmas.Planar.Slices.Loops
import Canon.Lemmas.Skein.Spider.Drawing.Layers
import Canon.Lemmas.Skein.Spider.SliceLift

/-!
# Webs whose colourings correspond

Two planar webs lie over lists of slices, and the strands and gaps of one list correspond to those
of the other, such that all colourings are carried along. If corresponding strands have the same
colours, the webs are isotopic. Closed strands are allowed: each of them is marked at its lowest
point by a disc with two points, which stands for a cup.

## Main results

* `Skein.PlanarWebSignature.IsOver.upwardRule`: the colours of the strands change into the dual ones
  where a strand turns around.
* `Skein.PlanarWebSignature.isotopic_of_carries`: webs whose colourings correspond are isotopic.
-/

open ShadedPlanar PlanarSlices

namespace Skein.PlanarWebSignature

variable {S : PlanarWebSignature} {ι L : Type} {s t : List S.Colour} {P : ι → S.Piece}
  {X X' : List (ShadedPlanar.Slice ι)} {d : S.Web s t} {k : ℕ} {o : L} {U : ℕ → ℕ → L}

/-- The words below and above the piece that lies over a slice. -/
theorem IsOver.exists_layer (hX : IsOver P X (slicesOf d.1)) (hk : k < X.length) :
    ∃ p y q, (slicesOf d.1)[k]? = some (X[k].pos, y) ∧ Holds P X[k] y ∧ p.length = X[k].pos ∧
      levelWord s d.1 k = p ++ y.dom ++ q ∧ levelWord s d.1 (k + 1) = p ++ y.cod ++ q := by
  obtain ⟨h₁, h₂⟩ := List.forall₂_iff_get.1 hX
  have hk' : k < d.1.length := by simpa [slicesOf] using hk.trans_eq h₁
  obtain ⟨h₃, h₄⟩ := h₂ k hk (hk.trans_eq h₁)
  have h₅ := List.getElem?_eq_getElem hk'
  simp only [slicesOf, List.get_eq_getElem, List.getElem_map] at h₃ h₄
  exact ⟨d.1[k].1, d.1[k].2.1, d.1[k].2.2, by simp [slicesOf, hk', h₃], h₄, h₃, levelWord_eq d.2 h₅,
    by simp [levelWord, hk']⟩

/-- The colours of the strands of a web change into the dual ones where a strand turns around. -/
theorem IsOver.upwardRule (hP : ∀ i, (P i).dom = []) (hX : IsOver P X (slicesOf d.1))
    (hk : k < X.length) : UpwardRule (fun i => (P i).cod.length) (Option.map S.dual) X[k]
      (fun i => (levelWord s d.1 k)[i]?) fun i => (levelWord s d.1 (k + 1))[i]? := by
  obtain ⟨p, y, q, -, h₁, h₂, h₃, h₄⟩ := hX.exists_layer hk
  obtain ⟨l, m, r⟩ := getElem?_parts p y.dom q
  obtain ⟨l', m', r'⟩ := getElem?_parts p y.cod q
  rw [h₃, h₄]
  refine ⟨fun i hi => ?_, fun i hi => ?_, ?_⟩
  · exact (l' i (by omega)).trans (l i (by omega)).symm
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [h₁.length_dom hP, h₁.length_cod, ← h₂]
    exact (r' i).trans (r i).symm
  · generalize X[k] = g at *
    cases g with
    | min n =>
      obtain ⟨c, rfl⟩ := h₁
      obtain rfl : p.length = n := h₂
      exact (m' 1 Nat.one_lt_two).trans (congrArg (Option.map S.dual) (m' 0 Nat.two_pos)).symm
    | max n =>
      obtain ⟨c, rfl⟩ := h₁
      obtain rfl : p.length = n := h₂
      exact (m 1 Nat.one_lt_two).trans (congrArg (Option.map S.dual) (m 0 Nat.two_pos)).symm
    | disc n i => trivial

/-- A minimum stands for a cup, whose colour is that of its left strand. -/
theorem IsOver.exists_cup (hX : IsOver P X (slicesOf d.1)) (hk : k < X.length) {p : ℕ}
    (hp : X[k] = .min p) : ∃ c, (slicesOf d.1)[k]? = some (p, .cup c) ∧
      (levelWord s d.1 (k + 1))[p]? = some c := by
  obtain ⟨l, y, q, h₁, h₂, h₃, -, h₄⟩ := hX.exists_layer hk
  rw [hp] at h₁ h₂ h₃
  obtain ⟨c, rfl⟩ := h₂
  obtain rfl : l.length = p := h₃
  exact ⟨c, h₁, h₄ ▸ (getElem?_parts l _ q).2.1 0 Nat.two_pos⟩

/-- The colours of the closed strands at their lowest points. -/
theorem IsOver.exists_colour [Nonempty S.Colour] (hX : IsOver P X (slicesOf d.1)) :
    ∃ c : L → S.Colour, ∀ k, (hk : k < X.length) → ∀ p, X[k] = .min p → IsLowest o U k p →
      (levelWord s d.1 (k + 1))[p]? = some (c (U (k + 1) p)) := by
  have key : ∀ a, ∃ c : S.Colour, ∀ k, (hk : k < X.length) → ∀ p, X[k] = .min p →
      IsLowest o U k p → U (k + 1) p = a → (levelWord s d.1 (k + 1))[p]? = some c := by
    intro a
    by_cases h : ∃ k, ∃ hk : k < X.length, ∃ p, X[k] = .min p ∧ IsLowest o U k p ∧ U (k + 1) p = a
    · obtain ⟨k, hk, p, hp, hlow, rfl⟩ := h
      obtain ⟨c, -, hc⟩ := hX.exists_cup hk hp
      refine ⟨c, fun j hj q hq hlow' h => ?_⟩
      obtain rfl : j = k := by
        rcases lt_trichotomy j k with h₁ | h₁ | h₁
        · exact absurd h (hlow.2 (j + 1) h₁ q)
        · exact h₁
        · exact absurd h.symm (hlow'.2 (k + 1) h₁ p)
      exact Slice.min_inj.1 (hp.symm.trans hq) ▸ hc
    · exact ⟨Classical.arbitrary _, fun k hk p hp hl h' => absurd ⟨k, hk, p, hp, hl, h'⟩ h⟩
  choose c hc using key
  exact ⟨c, fun k hk p hp hl => hc _ k hk p hp hl rfl⟩

/-- A web over a list of slices lies over the marked list, when the marks stand for cups with the
colours of the lowest points. -/
theorem IsOver.mark {c : L → S.Colour} (hX : IsOver P X (slicesOf d.1))
    (hc : ∀ k, (hk : k < X.length) → ∀ p, X[k] = .min p → IsLowest o U k p →
      (levelWord s d.1 (k + 1))[p]? = some (c (U (k + 1) p))) :
    IsOver (Sum.elim P fun a => .cup (c a)) (mark o U X) (slicesOf d.1) := by
  obtain ⟨h₁, h₂⟩ := List.forall₂_iff_get.1 hX
  refine List.forall₂_iff_get.2 ⟨length_mark.trans h₁, fun k h₃ h₄ => ?_⟩
  have hk : k < X.length := by rwa [length_mark] at h₃
  have h₅ := h₂ k hk h₄
  have h₆ := fun p => hX.exists_cup (p := p) hk
  have h₇ := hc k hk
  rw [List.getElem?_eq_getElem h₄] at h₆
  simp only [List.get_eq_getElem, getElem_mark] at h₅ ⊢
  generalize X[k] = g at *
  cases g with
  | min p =>
    by_cases h : IsLowest o U k p
    · rw [markSlice_min_pos h]
      obtain ⟨e, h₈, h₉⟩ := h₆ p rfl
      rw [Option.some.inj h₈, Option.some.inj (h₉.symm.trans (h₇ p rfl h))]
      exact ⟨rfl, rfl⟩
    · rw [markSlice_min_neg h]
      exact h₅
  | max p => exact h₅
  | disc p i => exact h₅

/-- **Webs whose colourings correspond are isotopic.** The strands and gaps of the list `X`
correspond by `R` to those of `X'`, with turned discs, such that all colourings are carried along
in both directions. A strand and one that corresponds to it have the same colour if both are read in
the same direction, and dual colours otherwise. -/
theorem isotopic_of_carries {P P' : ι → S.Piece} {ρ : ι → ℕ} {R : Bool → ℕ × ℕ → ℕ × ℕ → Prop}
    {d d' : S.Web [] t} (hX : IsOver P X (slicesOf d.1)) (hX' : IsOver P' X' (slicesOf d'.1))
    (hn : (discs X).Nodup) (hn' : (discs X').Nodup) (hi : ∀ i, i ∈ discs X ↔ i ∈ discs X')
    (hP' : ∀ i, (P' i).dom = []) (hρ : ∀ i, ρ i ≤ (P' i).cod.length)
    (hP : ∀ i, P i = Piece.turn^[ρ i] (P' i))
    (h : Carries (fun i => (P' i).cod.length) ρ (fun _ => 0) X X' R)
    (h' : Carries (fun i => (P' i).cod.length) (fun _ => 0) ρ X' X fun s => flip (R s))
    (hR : ∀ s x x', R s x x' → (levelWord [] d'.1 x'.1)[x'.2]? =
      bif s then (levelWord [] d.1 x.1)[x.2]? else ((levelWord [] d.1 x.1)[x.2]?).map S.dual) :
    Isotopic d d' := by
  classical
  obtain ⟨hP₀, hν⟩ : (∀ i, (P i).dom = []) ∧
      (fun i => (P i).cod.length) = fun i => (P' i).cod.length := by
    have key (i : ι) : (P i).dom = [] ∧ (P i).cod.length = (P' i).cod.length := by
      rw [hP i]
      exact Function.Iterate.rec (fun y : S.Piece => y.dom = [] ∧ y.cod.length = (P' i).cod.length)
        ⟨hP' i, rfl⟩ (fun y hy => ⟨Piece.dom_turn hy.1, by
          rw [Piece.cod_turn, List.length_rotate, hy.2]⟩) _
    exact ⟨fun i => (key i).1, funext fun i => (key i).2⟩
  have hw : Runs (fun i => (P' i).cod.length) 0 X t.length :=
    hν ▸ hX.runs hP₀ (runs_slicesOf d.2)
  have hw' : Runs (fun i => (P' i).cod.length) 0 X' t.length := hX'.runs hP' (runs_slicesOf d'.2)
  cases isEmpty_or_nonempty S.Colour
  · -- there are no strands
    have h₀ : ∀ a : List S.Colour, a = [] := fun a => Subsingleton.elim a []
    obtain rfl : ρ = fun _ => 0 := funext fun i =>
      Nat.le_zero.1 ((hρ i).trans_eq (congrArg _ (h₀ (P' i).cod)))
    obtain rfl : P = P' := funext hP
    have hT : Tight (fun i => (P i).cod.length) X' := fun u v huv c _ hc i => by
      rw [free_eq_of_inp (fun g hg => ?_) hc]
      · exact not_false
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (huv ▸ List.mem_append_right u hg : g ∈ X')
      obtain ⟨-, y, -, -, hy, -⟩ := hX'.exists_layer hk
      rw [hy.length_dom hP', h₀ y.dom]
      rfl
    obtain ⟨d₁, hd₁, h₁⟩ := exists_isotopic_of_isoIn (w := []) hP'
      (isoIn_of_carries hw hw' hn hn' hi h h') d hX
    exact eq_of_isOver hP' hT hd₁ hX' ▸ h₁
  obtain ⟨L, o, U, hU⟩ := exists_isLabelling (fun i => (P' i).cod.length) X
  obtain ⟨U', hU', hR₁⟩ := hU.exists_carried h h'
  obtain ⟨c, hc⟩ := hX.exists_colour (o := o) (U := U)
  have hc' : ∀ k, (hk : k < X'.length) → ∀ p, X'[k] = .min p → IsLowest o U' k p →
      (levelWord [] d'.1 (k + 1))[p]? = some (c (U' (k + 1) p)) := by
    intro k hk p hp hlow
    have hτ : Function.Involutive (Option.map S.dual) := fun x => by
      cases x <;> simp [S.dual_dual]
    obtain ⟨_, _, _, h₁⟩ := h.exists_lowest_eq (K := Unit) hU hR₁ hw hw' hn hτ
      (κ := fun k i => (levelWord [] d.1 k)[i]?) (κ' := fun k i => (levelWord [] d'.1 k)[i]?)
      (fun k hk => hν ▸ hX.upwardRule hP₀ hk) hR (d := fun _ _ => ())
      (G := fun _ _ => ()) (fun k hk => ⟨fun _ _ => rfl, fun _ _ => rfl, by split <;> simp⟩)
    obtain ⟨j, hj, q, hq, hlow', h₂, h₃, -⟩ := h₁ k hk p hp hlow
    exact h₃.trans (h₂ ▸ hc j hj q hq hlow')
  -- the marks stand for cups
  let Q : ι ⊕ L → S.Piece := Sum.elim P' fun a => .cup (c a)
  have hQ : ∀ i, (Q i).dom = [] := Sum.rec hP' fun _ => rfl
  have hμ : markValency (fun i => (P' i).cod.length) = fun i => (Q i).cod.length :=
    funext (Sum.rec (fun _ => rfl) fun _ => rfl)
  have key := isoIn_mark_of_carries hw hw' hn hn' hi hρ (fun _ => Nat.zero_le _) h h' hU hU' hR₁
  rw [show markStart (L := L) (fun _ : ι => 0) = fun _ => 0 from funext (Sum.rec (fun _ => rfl)
    fun _ => rfl), rotate_zero, hμ] at key
  obtain ⟨d₁, hd₁, h₁⟩ := exists_isotopic_rotate (P' := Q) (ρ := markStart ρ) hQ
    (Sum.rec hρ fun _ => Nat.zero_le _) (Sum.rec hP fun _ => rfl) d (hX.mark hc)
  obtain ⟨d₂, hd₂, h₂⟩ := exists_isotopic_of_isoIn (w := []) hQ key d₁ hd₁
  obtain rfl := eq_of_isOver hQ (hμ ▸ tight_mark hU' hw') hd₂ (hX'.mark hc')
  exact .trans _ _ _ h₁ h₂

end Skein.PlanarWebSignature
