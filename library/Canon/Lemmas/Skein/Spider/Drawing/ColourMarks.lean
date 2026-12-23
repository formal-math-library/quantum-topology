/-
Marked strands of drawn webs.
-/
import Canon.Lemmas.Skein.Spider.Drawing.ColourStrands
import Canon.Lemmas.Skein.Spider.Drawing.LabelledIsotopy
import Canon.Lemmas.Skein.Spider.Drawing.View
import Mathlib.Data.List.Duplicate

/-!
# Marked strands of drawn webs

Let each vertex have at most one leg of a colour.  Then the components of the strands of this colour
in a drawing are edges.  If they all reach the real line, then so does each set of such strands that
contains with a strand all those that continue it.

## Main results

* `Skein.PlanarWebSignature.Isotopic.forall_strandsOf`: isotopies keep the property that all edges
  of a colour reach the real line.
* `Skein.PlanarWebSignature.not_of_isEdgeColouring`: a set of strands without members at the top is
  empty.
* `Skein.PlanarWebSignature.not_contains_of_marks`: no edge lies inside of a picture.
-/

open Complex Set

namespace Skein.PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {s : List S.Colour} {c : S.Colour}

/-- Isotopies keep the property that the edges of a colour reach the real line. -/
theorem Isotopic.forall_strandsOf {d d' : S.Web [] s} (hi : Isotopic d d') (hc : S.dual c = c)
    (h : ∀ z ∈ strandsOf c d.1,
      ¬ Disjoint (connectedComponentIn (strandsOf c d.1) z) {z | z.im = 0}) :
    ∀ z ∈ strandsOf c d'.1,
      ¬ Disjoint (connectedComponentIn (strandsOf c d'.1) z) {z | z.im = 0} := by
  obtain ⟨ψ, hψ⟩ := hi.exists_carriesLabels
  rw [← hψ.image_strandsOf hc]
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨z, hz, hz'⟩ := not_disjoint_iff.1 (h p hp)
  rw [← ψ.image_connectedComponentIn hp]
  exact not_disjoint_iff.2 ⟨_, ⟨z, hz, rfl⟩, by rwa [hψ.fix z (ge_of_eq hz')]⟩

/-- If a web is isotopic to one in which no strand of a colour ends from below, then all edges of
this colour reach the real line. -/
theorem Isotopic.strandsOf_of_notMem_dom {d d' : S.Web [] s} (hi : Isotopic d d')
    (hc : S.dual c = c) (hd' : ∀ x ∈ d'.1, c ∉ x.2.1.dom) : ∀ z ∈ strandsOf c d.1,
      ¬ Disjoint (connectedComponentIn (strandsOf c d.1) z) {z | z.im = 0} := by
  refine Isotopic.forall_strandsOf (.symm _ _ hi) hc fun p hp => ?_
  obtain ⟨i, -, C, hC, hpre, hpC, hiC⟩ := exists_isPreconnected_strandsOf d'.2 hd' hp
  exact not_disjoint_iff.2 ⟨i, hpre.subset_connectedComponentIn hpC hC hiC, by simp⟩

/-- The point of a piece lies only on the strands of its legs. -/
theorem exists_leg {t : List S.Colour} (d : S.Web [] t)
    {j L i : ℕ} {x : S.Layer} {c : S.Colour} (hx : d.1[j]? = some x)
    (hc : (levelWord [] d.1 L)[i]? = some c)
    (h : (numbers d).point j ∈ (numbers d).strandSet L i) : ∃ r, i = x.1.length + r ∧
      (L = j ∧ x.2.1.dom[r]? = some c ∨ L = j + 1 ∧ x.2.1.cod[r]? = some c) := by
  obtain ⟨h₁, h₂, h₃⟩ := Numbers.re_eq_of_mem_strandSet (List.getElem?_eq_some_iff.1 hc).1 h
  simp only [Numbers.point] at h₁ h₂ h₃
  have e₁ : (numbers d).height j ≤ (numbers d).height L := by linarith
  have e₂ : (numbers d).height L ≤ (numbers d).height (j + 1) := by
    rw [Numbers.height_succ]
    linarith
  rw [Numbers.height_le_height] at e₁ e₂
  have hword {u v w : List S.Colour} (hm : merge u.length v.length i = u.length)
      (h : (u ++ v ++ w)[i]? = some c) : ∃ r, i = u.length + r ∧ v[r]? = some c := by
    unfold merge at hm
    obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (show u.length ≤ i by omega)
    refine ⟨r, rfl, ?_⟩
    rwa [List.append_assoc, List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
      List.getElem?_append_left (by omega)] at h
  obtain rfl | rfl : L = j ∨ L = j + 1 := by omega
  · rw [add_sub_cancel_left, Numbers.strand, strand_of_nonneg zero_le_one, sub_self, zero_mul,
      zero_add, one_mul] at h₃
    rw [levelWord_eq d.2 hx] at hc
    obtain ⟨r, hr, h⟩ := hword (by
      simpa [numbers, hx] using ((Numbers.place_strictMono L).injective h₃).symm) hc
    exact ⟨r, hr, .inl ⟨rfl, h⟩⟩
  · rw [Numbers.height_succ, (by ring :
      (numbers d).height j + 1 - ((numbers d).height j + 2) = -1), Numbers.strand,
      strand_of_nonpos (by norm_num), add_neg_cancel, zero_mul, zero_sub, neg_one_mul, neg_neg,
      Nat.add_sub_cancel] at h₃
    rw [levelWord, hx, Option.elim_some] at hc
    obtain ⟨r, hr, h⟩ := hword (by
      simpa [numbers, hx] using ((Numbers.place_strictMono j).injective h₃).symm) hc
    exact ⟨r, hr, .inr ⟨rfl, h⟩⟩

variable {d : S.Web [] s} {m : ℕ → ℕ → Prop} [DecidableEq S.Colour]

/-- Two strands of a colour that meet are marked both or not at all, when no vertex has two legs of
this colour. -/
theorem eq_of_mem_strandSet_of_count_le_one (hS : ∀ v, (S.legs v).count c ≤ 1)
    (hm : (numbers d).IsEdgeColouring id m) {L L' i i' : ℕ} {z : ℂ} (hL : L ≤ d.1.length)
    (hL' : L' ≤ d.1.length) (hc : (levelWord [] d.1 L)[i]? = some c)
    (hc' : (levelWord [] d.1 L')[i']? = some c) (h : z ∈ (numbers d).strandSet L i)
    (h' : z ∈ (numbers d).strandSet L' i') : m L i = m L' i' := by
  by_cases hz : ∀ j < d.1.length, z ≠ (numbers d).point j
  · wlog hLL : L ≤ L' generalizing L L' i i'
    · exact (this hL' hL hc' hc h' h (le_of_not_ge hLL)).symm
    rcases Numbers.eq_or_eq_succ_of_mem_strandSet hLL hL' (List.getElem?_eq_some_iff.1 hc).1
      (List.getElem?_eq_some_iff.1 hc').1 hz h h' with
      ⟨rfl, rfl⟩ | ⟨rfl, ⟨rfl, h₁⟩ | ⟨r, hr, rfl, rfl⟩⟩
    · rfl
    · exact ((hm L hL').1 _ h₁).symm
    · exact ((hm L hL').2.1 _ hr).symm
  push Not at hz
  obtain ⟨j, hj, rfl⟩ := hz
  have hx := List.getElem?_eq_getElem hj
  obtain ⟨r, rfl, h₁⟩ := exists_leg d hx hc h
  obtain ⟨r', rfl, h₁'⟩ := exists_leg d hx hc' h'
  obtain ⟨-, -, h₃, h₄⟩ := hm j hj
  simp only [numbers, hx, Option.elim_some] at h₃ h₄
  cases hp : d.1[j].2.1 with
  | cup a =>
    simp only [hp, Piece.dom, Piece.cod, List.getElem?_nil, reduceCtorEq, and_false, false_or]
      at h₁ h₁' h₃
    obtain ⟨rfl, h₁⟩ := h₁
    obtain ⟨rfl, h₁'⟩ := h₁'
    have h₃ := h₃ rfl
    rcases r with _ | _ | r <;> rcases r' with _ | _ | r' <;>
      first | rfl | exact h₃ | exact h₃.symm | simp at h₁ h₁'
  | cap a =>
    simp only [hp, Piece.dom, Piece.cod, List.getElem?_nil, reduceCtorEq, and_false, or_false]
      at h₁ h₁' h₄
    obtain ⟨rfl, h₁⟩ := h₁
    obtain ⟨rfl, h₁'⟩ := h₁'
    have h₄ := h₄ rfl
    rcases r with _ | _ | r <;> rcases r' with _ | _ | r' <;>
      first | rfl | exact h₄ | exact h₄.symm | simp at h₁ h₁'
  | vertex v =>
    simp only [hp, Piece.dom, Piece.cod, List.getElem?_nil, reduceCtorEq, and_false, false_or]
      at h₁ h₁'
    obtain ⟨rfl, h₁⟩ := h₁
    obtain ⟨rfl, h₁'⟩ := h₁'
    have key {a b : ℕ} (ha : (S.legs v)[a]? = some c) (hb : (S.legs v)[b]? = some c) : ¬ a < b := by
      intro hab
      obtain ⟨ha, ha'⟩ := List.getElem?_eq_some_iff.1 ha
      obtain ⟨hb, hb'⟩ := List.getElem?_eq_some_iff.1 hb
      have h := List.duplicate_iff_two_le_count.1 (List.duplicate_iff_exists_distinct_get.2
        ⟨⟨a, ha⟩, ⟨b, hb⟩, hab, ha'.symm, hb'.symm⟩)
      exact absurd (hS v) (by omega)
    obtain rfl : r = r' := le_antisymm (not_lt.1 (key h₁' h₁)) (not_lt.1 (key h₁ h₁'))
    rfl

/-- **Marked strands.** If all edges of a colour reach the real line, then there are no marked
strands of this colour that go on and end below the top. -/
theorem not_of_isEdgeColouring (hS : ∀ v, (S.legs v).count c ≤ 1) (h : ∀ z ∈ strandsOf c d.1,
      ¬ Disjoint (connectedComponentIn (strandsOf c d.1) z) {z | z.im = 0})
    (hm : (numbers d).IsEdgeColouring id m)
    (hd : ∀ L i, m L i → (levelWord [] d.1 L)[i]? = some c)
    (h₁ : ∀ i, ¬ m (numbers d).length i) : ∀ L ≤ (numbers d).length, ∀ i, ¬ m L i := by
  intro L hL i hi
  have hw := hd L i hi
  have hx : (L, i) ∈ (numbers d).strandIndex := ⟨hL, (List.getElem?_eq_some_iff.1 hw).1⟩
  have hmid := Numbers.mid_mem_strandSet hx
  let A (p : Prop) : Set ℂ :=
    (numbers d).strands fun l r => (levelWord [] d.1 l)[r]? = some c ∧ m l r = p
  have hA {p : Prop} {z : ℂ} : z ∈ A p ↔ ∃ l ≤ d.1.length, ∃ r,
      (levelWord [] d.1 l)[r]? = some c ∧ m l r = p ∧ z ∈ (numbers d).strandSet l r := by
    rw [Numbers.mem_strands_iff]
    exact exists_congr fun l => and_congr_right fun _ => exists_congr fun r =>
      ⟨fun ⟨_, h, hz⟩ => ⟨h.1, h.2, hz⟩,
        fun ⟨h₁, h₂, hz⟩ => ⟨(List.getElem?_eq_some_iff.1 h₁).1, ⟨h₁, h₂⟩, hz⟩⟩
  have hcov (y : ℂ) (hy : y ∈ strandsOf c d.1) : y ∈ A True ∪ A False := by
    obtain ⟨T, hT, e, hy⟩ := hy
    obtain ⟨-, l, hl, r, hr, hy⟩ := exists_strandSet_of_mem_strands d hT hy
    rw [e] at hr
    by_cases h : m l r
    exacts [.inl (hA.2 ⟨l, hl, r, hr, eq_true h, hy⟩), .inr (hA.2 ⟨l, hl, r, hr, eq_false h, hy⟩)]
  have hz : (numbers d).mid (L, i) ∈ strandsOf c d.1 := by
    have hp : ∀ j < d.1.length, (numbers d).mid (L, i) ≠ (numbers d).point j := fun j hj e =>
      (Numbers.mid_mem_diff (V := univ) hx).2 ⟨j, hj, mem_univ _, e⟩
    obtain ⟨j, hj, e⟩ | ⟨T, hT, hz⟩ := exists_mem_strands d (z := (numbers d).mid (L, i)) (by
      rw [drawing_eq]
      exact Numbers.strandSet_subset_drawing hx hmid)
    · exact absurd e (hp j hj)
    · obtain ⟨-, l, hl, r, hr, hz'⟩ := exists_strandSet_of_mem_strands d hT hz
      exact ⟨T, hT, eq_of_mem_strandSet d hl hL hr hw hp hz' hmid, hz⟩
  refine h _ hz (disjoint_left.2 fun z hzK h0 => ?_)
  have hsub : connectedComponentIn (strandsOf c d.1) ((numbers d).mid (L, i)) ⊆ A True := by
    intro w hw'
    by_contra hwA
    obtain ⟨y, -, hy, hy'⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn
      (A True) (A False) (Numbers.isClosed_strands _) (Numbers.isClosed_strands _)
      (fun y hy => hcov y (connectedComponentIn_subset _ _ hy))
      ⟨_, mem_connectedComponentIn hz, hA.2 ⟨L, hL, i, hw, eq_true hi, hmid⟩⟩
      ⟨w, hw', (hcov w (connectedComponentIn_subset _ _ hw')).resolve_left hwA⟩
    obtain ⟨l, hl, r, hr, e, hy⟩ := hA.1 hy
    obtain ⟨l', hl', r', hr', e', hy'⟩ := hA.1 hy'
    simpa [e, e'] using eq_of_mem_strandSet_of_count_le_one hS hm hl hl' hr hr' hy hy'
  obtain ⟨l, hl, r, hr, e, hy⟩ := hA.1 (hsub hzK)
  have h₂ := (Numbers.re_eq_of_mem_strandSet (List.getElem?_eq_some_iff.1 hr).1 hy).2.1
  rw [mem_ofPred_eq] at h0
  rw [h0, zero_sub] at h₂
  have h₃ : (numbers d).height (numbers d).length < (numbers d).height (l + 1) := by
    rw [Numbers.height_length, Numbers.height_succ]
    linarith
  rw [Numbers.height_lt_height] at h₃
  obtain rfl : l = (numbers d).length := le_antisymm hl (Nat.lt_succ_iff.1 h₃)
  exact h₁ r (of_eq_true e)

/-! ### Edges inside of a picture -/

/-- The marked strands with the numbers `a` below the layer `x` go on as those with the numbers `b`
above it, which have the colour `c`. -/
def MarksGoOn (c : S.Colour) (x : S.Layer) (a b : List ℕ) : Prop :=
  (∀ i ∈ a, (i < x.1.length → i ∈ b) ∧
    (x.1.length + x.2.1.dom.length ≤ i → i - x.2.1.dom.length + x.2.1.cod.length ∈ b)) ∧
  (∀ i ∈ b, (x.1 ++ x.2.1.cod ++ x.2.2)[i]? = some c ∧ (i < x.1.length → i ∈ a) ∧
    (x.1.length + x.2.1.cod.length ≤ i → i - x.2.1.cod.length + x.2.1.dom.length ∈ a)) ∧
  (x.2.1.cod.length = 2 → (x.1.length + 1 ∈ b ↔ x.1.length ∈ b)) ∧
  (x.2.1.dom.length = 2 → (x.1.length + 1 ∈ a ↔ x.1.length ∈ a))

instance {x : S.Layer} {a b : List ℕ} : Decidable (MarksGoOn c x a b) :=
  inferInstanceAs (Decidable (_ ∧ _))

/-- **No edge inside of a picture.** If all edges of a colour reach the real line, then no picture
in the web has strands of this colour that go on and do not reach the ends of the picture. The list
`r` gives the numbers of these strands at the levels of the picture. -/
theorem not_contains_of_marks (hS : ∀ v, (S.legs v).count c ≤ 1) (hc : S.dual c = c)
    (h : ∀ z ∈ strandsOf c d.1,
      ¬ Disjoint (connectedComponentIn (strandsOf c d.1) z) {z | z.im = 0})
    {s' t' : List S.Colour} {w : S.Web s' t'} (r : List (List ℕ)) (h₀ : r.getD 0 [] = [])
    (hr : r.length ≤ w.1.length) (hne : ∃ k : Fin w.1.length, r.getD (k + 1) [] ≠ [])
    (hgo : ∀ k : Fin w.1.length, MarksGoOn c w.1[k] (r.getD k []) (r.getD (k + 1) [])) :
    ¬ Contains d w := by
  rintro ⟨u, v, below, above, d', -, -, e, hi⟩
  have hlen : d'.1.length = below.length + w.1.length + above.length := by
    rw [e]
    simp [whiskLayers, Nat.add_assoc]
  have hx {k : ℕ} (hk : k < w.1.length) : d'.1[below.length + k]? =
      some (u ++ w.1[k].1, w.1[k].2.1, w.1[k].2.2 ++ v) := by
    rw [e, List.append_assoc, List.getElem?_append_right (Nat.le_add_right ..),
      Nat.add_sub_cancel_left, List.getElem?_append_left (by simpa [whiskLayers] using hk)]
    simp [whiskLayers, hk]
  have hout {L : ℕ} (hL : L ≤ below.length ∨ below.length + w.1.length ≤ L) :
      r.getD (L - below.length) [] = [] := by
    rcases hL with hL | hL
    · rw [Nat.sub_eq_zero_of_le hL, h₀]
    · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega), Option.getD_none]
  have hm : (numbers d').IsEdgeColouring id fun L i =>
      u.length ≤ i ∧ i - u.length ∈ r.getD (L - below.length) [] := by
    intro j hj
    by_cases hjb : below.length ≤ j ∧ j < below.length + w.1.length
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hjb.1
      have hk : k < w.1.length := by omega
      obtain ⟨g₁, g₂, g₃, g₄⟩ := hgo ⟨k, hk⟩
      simp only [numbers, hx hk, Option.elim_some, List.length_append, id, Nat.add_assoc,
        Nat.add_sub_cancel_left]
      change ∀ i ∈ r.getD k [], _ at g₁
      change ∀ i ∈ r.getD (k + 1) [], _ at g₂
      refine ⟨fun i hi => propext (and_congr_right fun hu => ⟨fun h => (g₂ _ h).2.1 ?_,
        fun h => (g₁ _ h).1 ?_⟩), fun i hi => propext (and_congr ?_ ⟨fun h => ?_, fun h => ?_⟩),
          fun hu => propext (and_congr ?_ (g₃ hu)), fun hl => propext (and_congr ?_ (g₄ hl))⟩
      · exact (Nat.sub_lt_iff_lt_add' hu).2 hi
      · exact (Nat.sub_lt_iff_lt_add' hu).2 hi
      · omega
      · convert (g₂ _ h).2.2 ?_ using 1
        · change _ = i + _ - u.length - (w.1[k]).2.1.cod.length + (w.1[k]).2.1.dom.length
          omega
        · change (w.1[k]).1.length + (w.1[k]).2.1.cod.length ≤ _
          omega
      · convert (g₁ _ h).2 ?_ using 1
        · change _ = i + _ - u.length - (w.1[k]).2.1.dom.length + (w.1[k]).2.1.cod.length
          omega
        · change (w.1[k]).1.length + (w.1[k]).2.1.dom.length ≤ _
          omega
      · omega
      · omega
    · have h₁ := hout (L := j) (by omega)
      have h₂ := hout (L := j + 1) (by omega)
      simp only [h₁, h₂, List.not_mem_nil, and_false, implies_true, id, and_self]
  obtain ⟨k, hk⟩ := hne
  obtain ⟨i, hi'⟩ := List.exists_mem_of_ne_nil _ hk
  refine not_of_isEdgeColouring hS (hi.forall_strandsOf hc h) hm ?_ ?_ (below.length + (k + 1)) ?_
    (u.length + i) ?_
  · rintro L i ⟨hu, hi⟩
    have hL : ¬ (L ≤ below.length ∨ below.length + w.1.length ≤ L) := fun hL => by
      rw [hout hL] at hi
      exact List.not_mem_nil hi
    obtain ⟨k, rfl⟩ : ∃ k, L = below.length + k + 1 := ⟨L - below.length - 1, by omega⟩
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hu
    rw [Nat.add_assoc, Nat.add_sub_cancel_left, Nat.add_sub_cancel_left] at hi
    have h₂ := ((hgo ⟨k, by omega⟩).2.1 i hi).1
    rw [levelWord, hx (by omega), Option.elim_some]
    have e₁ {a b q : List S.Colour} : u ++ a ++ b ++ (q ++ v) = u ++ (a ++ b ++ q ++ v) := by simp
    rw [e₁, List.getElem?_append_right (Nat.le_add_right ..), Nat.add_sub_cancel_left]
    exact (List.getElem?_append_left (List.getElem?_eq_some_iff.1 h₂).1).trans h₂
  · rintro i ⟨-, hi⟩
    rw [hout (.inr ?_)] at hi
    · exact List.not_mem_nil hi
    · exact hlen.ge.trans' (Nat.le_add_right ..)
  · exact hlen.ge.trans' (by omega)
  · exact ⟨Nat.le_add_right .., by rwa [Nat.add_sub_cancel_left, Nat.add_sub_cancel_left]⟩

end Skein.PlanarWebSignature
