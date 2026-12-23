import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Crossings
import Canon.Other.Proofs.Lemmas.Braid.Closure.Components
import Canon.Other.Proofs.Lemmas.Knot.ProjectionCode
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The braid word of a braided link

A braided link in general position is the projection of the closure of a braid word: one letter
for each crossing in the order of its angle, in the position given by the number of sheets
further out.
-/

noncomputable section

open Filter Topology Set

namespace Canon

namespace BraidWord

variable {n : ℕ} {w : BraidWord n}

/-- Suppose that the crossings are numbered along an angle, that crossings in one position have
different angles, and that no crossing in position `p` lies strictly between the angles `a` and
`b`, congruent to those of `c` and `c'`, at most one turn apart. Then `c'` follows `c`. -/
theorem nextCrossing_eq_of_angle {α : Fin w.length → ℝ} (hmono : Monotone α)
    (hα : ∀ c, α c ∈ Ico (0 : ℝ) 1) {p : Fin n}
    (hinj : ∀ c d, w.Touches c p → w.Touches d p → α c = α d → c = d)
    {c c' : Fin w.length} (hc : w.Touches c p) (hc' : w.Touches c' p) {a b : ℝ} {ka kb : ℤ}
    (ha : a = α c + ka) (hb : b = α c' + kb) (hab : a < b)
    (hbet : ∀ d, w.Touches d p → ∀ l : ℤ, α d + l ∉ Ioo a b) :
    w.nextCrossing p c = c' := by
  have hle : b ≤ a + 1 := by
    by_contra h
    exact hbet c hc (ka + 1) ⟨by push_cast; linarith, by push_cast; linarith⟩
  have hlt : ∀ x y, w.Touches x p → w.Touches y p → x < y → α x < α y := fun x y hx hy h =>
    (hmono h.le).lt_of_ne fun e => h.ne (hinj x y hx hy e)
  obtain ⟨hc0, hc1⟩ := hα c
  obtain ⟨hc0', hc1'⟩ := hα c'
  have hdiff : (b - a = α c' - α c ∧ α c < α c') ∨ (b - a = α c' - α c + 1 ∧ α c' ≤ α c) := by
    have e : b - a = α c' - α c + ((kb - ka : ℤ) : ℝ) := by push_cast; linarith
    have h₁ : ((-1 : ℤ) : ℝ) < (kb - ka : ℤ) := by
      push_cast at e ⊢; linarith
    have h₂ : ((kb - ka : ℤ) : ℝ) < ((2 : ℤ) : ℝ) := by push_cast at e ⊢; linarith
    have h₁' := Int.cast_lt.1 h₁
    have h₂' := Int.cast_lt.1 h₂
    obtain hk | hk : kb - ka = 0 ∨ kb - ka = 1 := by omega
    · rw [hk] at e; push_cast at e
      exact Or.inl ⟨by linarith, by linarith⟩
    · rw [hk] at e; push_cast at e
      exact Or.inr ⟨by linarith, by linarith⟩
  have hd : w.Touches (w.nextCrossing p c) p := w.touches_nextCrossing hc
  set d := w.nextCrossing p c with hd'
  by_contra hne
  rcases nextCrossing_spec hc with ⟨hcd, hnone⟩ | ⟨hnone, hnone'⟩
  · rw [← hd'] at hcd hnone
    have hαd := hlt c d hc hd hcd
    rcases lt_or_ge c c' with hcc | hcc
    · have hdc' : d < c' := lt_of_le_of_ne (not_lt.1 fun h => hnone c' hcc h hc') hne
      have hαd' := hlt d c' hd hc' hdc'
      rcases hdiff with ⟨e, -⟩ | ⟨-, e⟩
      · exact hbet d hd ka ⟨by linarith, by linarith⟩
      · linarith
    · rcases hdiff with ⟨-, e⟩ | ⟨e, -⟩
      · exact absurd (hmono hcc) e.not_ge
      · exact hbet d hd ka ⟨by linarith, by linarith [(hα d).2]⟩
  · rw [← hd'] at hnone'
    have hdc : d ≤ c := not_lt.1 fun h => hnone d h hd
    have hc'c : c' ≤ c := not_lt.1 fun h => hnone c' h hc'
    have hdc' : d < c' := lt_of_le_of_ne (not_lt.1 fun h => hnone' c' h hc') hne
    have hαd' := hlt d c' hd hc' hdc'
    rcases hdiff with ⟨-, e⟩ | ⟨e, -⟩
    · exact absurd (hmono hc'c) e.not_ge
    · exact hbet d hd (ka + 1) ⟨by push_cast; linarith [(hα d).1], by push_cast; linarith⟩

end BraidWord

/-- The strands of a projection form a placement of the visits. -/
theorem LinkDiagram.IsProjectionVia.isVisitPlacement {D : LinkDiagram} {L : Link}
    {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hs : D.IsProjectionVia L strand) : D.IsVisitPlacement L strand :=
  ⟨hs.1, hs.2.1, fun c => (hs.2.2.1 c).1, fun c => (hs.2.2.1 c).2.2⟩

namespace Link.IsBraided

variable {L : Link} (hb : L.IsBraided) {D : LinkDiagram}
  {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
  (hV : D.IsVisitPlacement L strand)

/-- The letters of the crossings in the order of their angles. -/
def braidWord : BraidWord (Fintype.card hb.Sheet) :=
  List.ofFn fun j => let c := Tuple.sort (L.crossingAngle strand) j
    (⟨hb.level strand c, by have := hb.level_add_one_lt hV c; omega⟩, D.isPositive c)

lemma length_braidWord : (hb.braidWord hV).length = D.numCrossings := List.length_ofFn

/-- The place of each crossing in the word. -/
def letterEquiv : Fin D.numCrossings ≃ Fin (hb.braidWord hV).length :=
  (Tuple.sort (L.crossingAngle strand)).symm.trans (finCongr (hb.length_braidWord hV).symm)

lemma get_letterEquiv (c : Fin D.numCrossings) :
    (((hb.braidWord hV).get (hb.letterEquiv hV c)).1 : ℕ) = hb.level strand c ∧
      ((hb.braidWord hV).get (hb.letterEquiv hV c)).2 = D.isPositive c := by
  have h : Fin.cast (hb.length_braidWord hV) (hb.letterEquiv hV c) =
      (Tuple.sort (L.crossingAngle strand)).symm c := Fin.ext rfl
  simp only [braidWord, List.get_ofFn]
  exact ⟨congrArg (hb.level strand) (by erw [h, Equiv.apply_symm_apply]),
    congrArg D.isPositive (by erw [h, Equiv.apply_symm_apply])⟩

lemma touches_letterEquiv (c : Fin D.numCrossings) (p : Fin (Fintype.card hb.Sheet)) :
    (hb.braidWord hV).Touches (hb.letterEquiv hV c) p ↔
      (p : ℕ) = hb.level strand c ∨ (p : ℕ) = hb.level strand c + 1 := by
  rw [BraidWord.touches_iff, (hb.get_letterEquiv hV c).1]

lemma monotone_angle :
    Monotone (L.crossingAngle strand ∘ (hb.letterEquiv hV).symm) := fun x y h => by
  have := Tuple.monotone_sort (L.crossingAngle strand)
    (show Fin.cast (hb.length_braidWord hV) x ≤ Fin.cast (hb.length_braidWord hV) y from h)
  simpa [letterEquiv] using this

include hV in
lemma eq_of_touches (hL : L.IsGeneric) {p : Fin (Fintype.card hb.Sheet)}
    {x y : Fin (hb.braidWord hV).length} (hx : (hb.braidWord hV).Touches x p)
    (hy : (hb.braidWord hV).Touches y p)
    (h : L.crossingAngle strand ((hb.letterEquiv hV).symm x) =
      L.crossingAngle strand ((hb.letterEquiv hV).symm y)) : x = y := by
  by_contra hne
  rw [← (hb.letterEquiv hV).apply_symm_apply x, hb.touches_letterEquiv hV] at hx
  rw [← (hb.letterEquiv hV).apply_symm_apply y, hb.touches_letterEquiv hV] at hy
  rcases hb.level_apart hV hL h ((hb.letterEquiv hV).symm.injective.ne hne) with h' | h' <;> omega

include hV in
lemma edge_letterEquiv (hL : L.IsGeneric)
    (hedge : ∀ c b, ∃ c' b', D.edge (c, D.outSlot c b) = (c', D.inSlot c' b') ∧
      (strand (c', b')).1 = (strand (c, b)).1 ∧
      ∃ δ : ℝ, 0 < δ ∧ δ ≤ 1 ∧ (∃ k : ℤ, (strand (c, b)).2 + δ = (strand (c', b')).2 + k) ∧
        ∀ u ∈ Ioo (strand (c, b)).2 ((strand (c, b)).2 + δ),
          ¬ L.IsDoublePoint ((strand (c, b)).1, u))
    (c : Fin D.numCrossings) (b : Bool) :
    Prod.map (hb.letterEquiv hV) id (D.edge (c, D.outSlot c b)) =
      (hb.braidWord hV).closureDiagram.edge (hb.letterEquiv hV c, D.outSlot c b) := by
  obtain ⟨c', b', hc', hi, δ, hδ, -, ⟨k, hk⟩, hnd⟩ := hedge c b
  set i := (strand (c, b)).1
  set s := (strand (c, b)).2
  obtain ⟨-, ka, hka⟩ := hb.turns_visit hV (c, b)
  obtain ⟨hr', kb, hkb⟩ := hb.turns_visit hV (c', b')
  have hs' : L.turns i (s + δ) = L.crossingAngle strand c' + (kb + k * hb.winding i : ℤ) := by
    rw [hk, hb.turns_add_int, ← hi, hkb]; push_cast; ring
  obtain ⟨u₀, hu₀⟩ := nonempty_Ioo.2 (show s < s + δ by linarith)
  obtain ⟨p, hp⟩ : ∃ p : Fin (Fintype.card hb.Sheet), (p : ℕ) = hb.rank i u₀ :=
    ⟨⟨_, hb.rank_lt_card i u₀⟩, rfl⟩
  have h₁ : (p : ℕ) = hb.level strand c + if (D.isPositive c != b) then 1 else 0 := by
    rw [hp, hb.rank_eq_right hL hδ (hV.shadow_other (c, b)) (hV.not_sameParam_other (c, b)) hnd
      u₀ hu₀, hb.rank_visit hV (c, b)]
    simp only [hV.planeCross_neg_iff hL]
  have h₂ : (p : ℕ) = hb.level strand c' + if (D.isPositive c' != b') then 0 else 1 := by
    have hrk : hb.rank i (s + δ) = hb.level strand c' := by
      rw [← hb.numOuter_eq_of_turns hs', hk, hb.radius_add_int, ← hi, hr', level]
    have hsh : L.shadow i (s + δ) =
        L.shadow (strand (c', !b')).1 (strand (c', !b')).2 := by
      rw [hk, L.shadow_add_int, ← hi]; exact (hV.shadow_other (c', b'))
    have hne' : ¬ SameParam (i, s + δ) (strand (c', !b')) := fun h => by
      refine (hV.not_sameParam_other (c', b')) (SameParam.trans ?_ h)
      exact ⟨hi, k, hk⟩
    have hder : deriv (L.shadow i) (s + δ) =
        deriv (L.shadow (strand (c', b')).1) (strand (c', b')).2 := by
      rw [hk, L.deriv_shadow_add_int, hi]
    rw [hp, hb.rank_eq_left hL hδ hsh hne'
      (by rw [add_sub_cancel_right]; exact hnd) u₀ (by rw [add_sub_cancel_right]; exact hu₀),
      hrk, hder]
    simp only [hV.planeCross_neg_iff hL]
  have hbet : ∀ d, (hb.braidWord hV).Touches d p → ∀ l : ℤ,
      L.crossingAngle strand ((hb.letterEquiv hV).symm d) + l ∉
        Ioo (L.turns i s) (L.turns i (s + δ)) := fun d hd l hl => by
    have hu : hb.paramAt i (L.crossingAngle strand ((hb.letterEquiv hV).symm d) + l) ∈
        Ioo s (s + δ) := by
      constructor
      · exact (hb.turns_strictMono i).lt_iff_lt.1 (by rw [hb.turns_paramAt]; exact hl.1)
      · exact (hb.turns_strictMono i).lt_iff_lt.1 (by rw [hb.turns_paramAt]; exact hl.2)
    have := hb.rank_ne_level hV (d := (hb.letterEquiv hV).symm d) (hnd _ hu) (hb.turns_paramAt i _)
    rw [hb.rank_eq_of_no_doublePoint isPreconnected_Ioo hnd hu hu₀, ← hp] at this
    rw [← (hb.letterEquiv hV).apply_symm_apply d, hb.touches_letterEquiv hV] at hd
    omega
  have hnext : (hb.braidWord hV).nextCrossing p (hb.letterEquiv hV c) = hb.letterEquiv hV c' := by
    refine BraidWord.nextCrossing_eq_of_angle (hb.monotone_angle hV)
      (fun x => ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩)
      (fun x y hx hy h => hb.eq_of_touches hV hL hx hy h) ?_ ?_
      (ka := ka) (kb := kb + k * hb.winding i) ?_ ?_ (hb.turns_strictMono i (by linarith)) hbet
    · rw [hb.touches_letterEquiv hV]; rw [h₁]; cases (D.isPositive c != b) <;> simp
    · rw [hb.touches_letterEquiv hV]; rw [h₂]; cases (D.isPositive c' != b') <;> simp
    · simpa using hka
    · simpa using hs'
  have hpR : ∀ d (r : Bool), (p : ℕ) = hb.level strand d + (if r then 1 else 0) →
      decide (p = BraidGroup.right ((hb.braidWord hV).get (hb.letterEquiv hV d)).1) = r :=
    fun d r h => by
    have hg := (hb.get_letterEquiv hV d).1
    cases r <;> simp [BraidGroup.right, Fin.ext_iff] at h hg ⊢ <;> omega
  have hout : D.outSlot c b = BraidWord.slotAt ((hb.braidWord hV).get (hb.letterEquiv hV c)).2 true
      (decide (p = BraidGroup.right ((hb.braidWord hV).get ((hb.letterEquiv hV) c)).1)) := by
    rw [hpR c _ h₁, (hb.get_letterEquiv hV c).2]
    cases b <;> cases hpos : D.isPositive c <;>
      simp [LinkDiagram.outSlot, BraidWord.slotAt, hpos]
  have hin : D.inSlot c' b' = BraidWord.slotAt
      ((hb.braidWord hV).get (hb.letterEquiv hV c')).2 false
      (decide (p = BraidGroup.right ((hb.braidWord hV).get ((hb.letterEquiv hV) c')).1)) := by
    rw [hpR c' (!(D.isPositive c' != b')) (by rw [h₂]; cases (D.isPositive c' != b') <;> simp),
      (hb.get_letterEquiv hV c').2]
    cases b' <;> cases hpos : D.isPositive c' <;>
      simp [LinkDiagram.inSlot, BraidWord.slotAt, hpos]
  have hP : (hb.braidWord hV).slotPos ((hb.letterEquiv hV) c, D.outSlot c b) = p := by
    rw [hout]
    refine (hb.braidWord hV).slotPos_mk ?_ _
    rw [hb.touches_letterEquiv hV, h₁]; cases (D.isPositive c != b) <;> simp
  have hO : (hb.braidWord hV).slotIsOut ((hb.letterEquiv hV) c, D.outSlot c b) = true := by
    rw [hout]; exact (hb.braidWord hV).slotIsOut_mk _ _ _
  show _ = (hb.braidWord hV).closureEdge ((hb.letterEquiv hV) c, D.outSlot c b)
  rw [hc']
  simp only [BraidWord.closureEdge, hO, hP, hnext, if_true, Bool.not_true, Prod.map, id]
  rw [hin]

/-- The components without double points are the positions that no letter touches. -/
lemma card_untouched (hL : L.IsGeneric) :
    (Finset.univ.filter fun p => ∀ c, ¬ (hb.braidWord hV).Touches c p).card =
      Nat.card {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i} := by
  classical
  rw [← Nat.card_eq_finsetCard, eq_comm]
  obtain ⟨φ, hφ⟩ := hb.exists_ray_without_doublePoint hV
  -- the ranks on that ray are distinct and fill all positions
  let pos : hb.Sheet → Fin (Fintype.card hb.Sheet) := fun a =>
    ⟨hb.rank a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ))), hb.rank_lt_card _ _⟩
  have hpos : Function.Injective pos := fun a a' h =>
    hb.rank_pointAt_injective hφ (congrArg Fin.val h)
  let F : {i : Fin L.numComponents // ∀ x, (strand x).1 ≠ i} →
      (Finset.univ.filter fun p => ∀ c, ¬ (hb.braidWord hV).Touches c p) := fun i =>
    ⟨pos (hb.selfSheet i.1), by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      intro x hx
      rw [← (hb.letterEquiv hV).apply_symm_apply x, hb.touches_letterEquiv hV] at hx
      have hfree := hV.not_isDoublePoint_of_forall_ne i.2
      have hout := hb.rank_ne_level hV (k := (0 : ℤ)) (hfree _)
        (hb.turns_paramAt i.1 (L.crossingAngle strand ((hb.letterEquiv hV).symm x) + (0 : ℤ)))
      rw [hb.rank_eq_of_no_doublePoint (v := hb.paramAt i.1 (φ + ((hb.selfSheet i.1).2 : ℕ)))
        isPreconnected_univ (fun u _ => hfree u) (mem_univ _) (mem_univ _)] at hout
      exact hx.elim hout.1 hout.2⟩
  refine Nat.card_congr (Equiv.ofBijective F ⟨fun x y h => ?_, fun p => ?_⟩)
  · exact Subtype.ext (congrArg Sigma.fst (hpos (congrArg Subtype.val h)))
  obtain ⟨p, hp⟩ := p
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  obtain ⟨a, ha⟩ := ((Fintype.bijective_iff_injective_and_card pos).2 ⟨hpos, by simp⟩).2 p
  have hfree : ∀ x, (strand x).1 ≠ a.1 := fun x₀ hx₀ => by
    obtain ⟨x, δ, hδ, hx, ⟨k, hk⟩, hnone⟩ :=
      hV.exists_first_visit hx₀ (hφ a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ)))
        ⟨(a.2 : ℕ), by simp [hb.turns_paramAt]⟩)
    obtain ⟨u, hu⟩ := nonempty_Ioo.2
      (show hb.paramAt a.1 (φ + (a.2 : ℕ)) < hb.paramAt a.1 (φ + (a.2 : ℕ)) + δ by linarith)
    have hp' : (p : ℕ) = hb.rank a.1 u := by
      rw [← ha]
      exact hb.rank_eq_of_no_doublePoint isPreconnected_Ico hnone ⟨le_rfl, by linarith⟩
        (Ioo_subset_Ico_self hu)
    obtain ⟨hr, l, hl⟩ := hb.turns_visit hV x
    have hrank : hb.rank a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ)) + δ) = hb.level strand x.1 := by
      rw [← hb.numOuter_eq_of_turns (φ := L.crossingAngle strand x.1)
        (k := l + k * hb.winding a.1)
        (by rw [hk, hb.turns_add_int, ← hx, hl]; push_cast; ring),
        hk, hb.radius_add_int, ← hx, hr, level]
    have hsh : L.shadow a.1 (hb.paramAt a.1 (φ + (a.2 : ℕ)) + δ) =
        L.shadow (strand (x.1, !x.2)).1 (strand (x.1, !x.2)).2 := by
      rw [hk, L.shadow_add_int, ← hx]
      exact hV.shadow_other x
    have h := hb.rank_eq_left hL hδ hsh
      (fun e => hV.not_sameParam_other x (SameParam.trans ⟨hx, k, hk⟩ e))
      (by rw [add_sub_cancel_right]; exact fun v hv => hnone v (Ioo_subset_Ico_self hv)) u
      (by rw [add_sub_cancel_right]; exact hu)
    rw [← hp', hrank] at h
    refine hp (hb.letterEquiv hV x.1) ((hb.touches_letterEquiv hV _ _).2 ?_)
    rw [h]; split_ifs <;> omega
  refine ⟨⟨a.1, hfree⟩, Subtype.ext ?_⟩
  have hw := hb.winding_eq_one (hV.not_isDoublePoint_of_forall_ne hfree)
  have : hb.selfSheet a.1 = a := by
    obtain ⟨i, j⟩ := a
    refine congrArg (Sigma.mk i) (Fin.ext ?_)
    have := j.isLt
    simp only at hw ⊢; omega
  simp only [F, this, ha]

end Link.IsBraided

/-- The diagram of a braided link in general position is the closure of the word read from it,
with the crossings renamed by their places in the word. -/
theorem Link.IsBraided.map_edge_letterEquiv {L : Link} (hb : L.IsBraided) (hL : L.IsGeneric)
    {D : LinkDiagram} {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hs : D.IsProjectionVia L strand) (x : Fin D.numCrossings × Fin 4) :
    Prod.map (hb.letterEquiv hs.isVisitPlacement) id (D.edge x) =
      (hb.braidWord hs.isVisitPlacement).closureDiagram.edge
        (Prod.map (hb.letterEquiv hs.isVisitPlacement) id x) := by
  obtain ⟨-, -, -, hedge, -⟩ := id hs
  have hV := hs.isVisitPlacement
  have key : ∀ y, D.isOutgoing y = true → Prod.map (hb.letterEquiv hV) id (D.edge y) =
      (hb.braidWord hV).closureDiagram.edge (Prod.map (hb.letterEquiv hV) id y) := fun y hy => by
    rw [LinkDiagram.eq_outSlot_of_isOutgoing hy]
    exact hb.edge_letterEquiv hV hL hedge y.1 (LinkDiagram.isUpper y)
  rcases hx : D.isOutgoing x with _ | _
  · have ho : D.isOutgoing (D.edge x) = true := by
      show ![false, D.isPositive (D.edge x).1, true, !D.isPositive (D.edge x).1] (D.edge x).2 = true
      rw [D.edge_outgoing]
      exact congrArg (fun b => !b) hx
    have h := key _ ho
    rw [D.edge_edge] at h
    exact ((congrArg _ h).trans ((hb.braidWord hV).closureDiagram.edge_edge _)).symm
  · exact key x hx

/-- The closure of the word read from a braided link in general position projects to the link. -/
theorem Link.IsBraided.isProjectionOf_braidWord {L : Link} (hb : L.IsBraided) (hL : L.IsGeneric)
    {D : LinkDiagram} {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}
    (hs : D.IsProjectionVia L strand) :
    (hb.braidWord hs.isVisitPlacement).closureDiagram.IsProjectionOf L :=
  LinkDiagram.IsProjectionOf.of_isIso ⟨hL, strand, hs⟩
    ⟨hs.2.2.2.2.trans (hb.card_untouched hs.isVisitPlacement hL).symm,
      hb.letterEquiv hs.isVisitPlacement, fun c => (hb.get_letterEquiv hs.isVisitPlacement c).2,
      hb.map_edge_letterEquiv hL hs⟩

/-- A braided link in general position projects to the closure of a braid word. -/
theorem Link.IsBraided.exists_closureDiagram_isProjectionOf {L : Link} (hb : L.IsBraided)
    (hL : L.IsGeneric) : ∃ (n : ℕ) (w : BraidWord n), w.closureDiagram.IsProjectionOf L := by
  obtain ⟨D, -, strand, hs⟩ := hL.exists_isProjectionOf
  exact ⟨_, _, hb.isProjectionOf_braidWord hL hs⟩

end Canon
