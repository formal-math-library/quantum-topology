import Canon.Other.Proofs.Lemmas.Braid.BraidedLink.Word
import Canon.Other.Proofs.Lemmas.Braid.Labelled.Closure
import Canon.Other.Proofs.Lemmas.Braid.Word.Rotation

/-!
# The strand along an arc of a braided link

The word of a braided link may be cut along any ray. The visits of an arc that does not pass this
ray lie on one strand of the word.

## Main results

* `Canon.Link.IsBraided.exists_wordCutAt`
* `Canon.Link.IsBraided.slotTop_eq_of_turns`
-/

noncomputable section

open Set
open scoped Real

namespace Canon

/-- Finitely many intervals of the line of length below one, no two of which have points that
differ by an integer, all avoid the translates of one point. -/
theorem exists_forall_translate_avoid {ι : Type*} [Finite ι] (a b : ι → ℝ)
    (hab : ∀ i, a i ≤ b i) (hlen : ∀ i, b i < a i + 1)
    (hsep : ∀ i j, i ≠ j → ∀ x ∈ Icc (a i) (b i), ∀ k : ℤ, x + k ∉ Icc (a j) (b j)) :
    ∃ φ : ℝ, ∀ i, ∃ k : ℤ, φ + k ≤ a i ∧ b i < φ + k + 1 := by
  rcases isEmpty_or_nonempty ι with h | ⟨⟨i₀⟩⟩
  · exact ⟨0, fun i => h.elim i⟩
  -- read from the start of one interval all others end before one turn
  have hend : ∀ i, b i - a i₀ - ⌊a i - a i₀⌋ < 1 := fun i => by
    by_contra hne
    have h₀ := Int.floor_le (a i - a i₀)
    have h₁ := Int.lt_floor_add_one (a i - a i₀)
    have hin : a i₀ + ((⌊a i - a i₀⌋ + 1 : ℤ) : ℝ) ∈ Icc (a i) (b i) := by
      push_cast; exact ⟨by linarith, by linarith [not_lt.1 hne]⟩
    rcases eq_or_ne i₀ i with rfl | hne'
    · simp only [sub_self, Int.floor_zero] at hne
      push_cast at hne
      linarith [hlen i₀, not_lt.1 hne]
    · exact hsep i₀ i hne' _ (left_mem_Icc.2 (hab i₀)) _ hin
  have : Nonempty ι := ⟨i₀⟩
  obtain ⟨i₁, hmax⟩ := Finite.exists_max fun i => b i - a i₀ - ⌊a i - a i₀⌋
  refine ⟨a i₀ + (b i₁ - a i₀ - ⌊a i₁ - a i₀⌋ + 1) / 2, fun i => ⟨⌊a i - a i₀⌋ - 1, ?_, ?_⟩⟩
  · push_cast
    linarith [Int.floor_le (a i - a i₀), hend i₁]
  · push_cast
    linarith [hmax i, hend i₁]

/-- An edge from a crossing down to a lower one stays on one strand. -/
theorem BraidWord.slotTop_eq_of_edge {n : ℕ} {v : BraidWord n} {c c' : Fin v.length} {b b' : Bool}
    (he : v.closureDiagram.edge (c, v.closureDiagram.outSlot c b) =
      (c', v.closureDiagram.inSlot c' b')) (hlt : c < c') :
    v.slotTop (c, v.closureDiagram.inSlot c b) = v.slotTop (c', v.closureDiagram.inSlot c' b') := by
  set p := v.slotPos (c, v.closureDiagram.outSlot c b)
  have hopp := slotTop_opposite (w := v) (c, v.closureDiagram.inSlot c b)
  replace hopp : v.slotTop (c, v.closureDiagram.outSlot c b) =
      v.slotTop (c, v.closureDiagram.inSlot c b) :=
    (congrArg v.slotTop (LinkDiagram.opposite_inSlot (D := v.closureDiagram) c b)).symm.trans hopp
  have hout : v.slotIsOut (c, v.closureDiagram.outSlot c b) = true := by
    show ![false, (v.get c).2, true, !(v.get c).2]
      (if b then (if (v.get c).2 then 1 else 3) else 2) = true
    cases b <;> cases (v.get c).2 <;> rfl
  have ht : v.Touches c p := v.touches_slotPos (c, v.closureDiagram.outSlot c b)
  have hx : (c, v.closureDiagram.outSlot c b) = slotOf v c true p := by
    conv_lhs => rw [← slotOf_slotPos (c, v.closureDiagram.outSlot c b), hout]
  have he' : slotOf v (v.nextCrossing p c) false p = (c', v.closureDiagram.inSlot c' b') :=
    (edge_slotOf_out ht).symm.trans ((congrArg v.closureDiagram.edge hx).symm.trans he)
  obtain rfl : v.nextCrossing p c = c' := congrArg Prod.fst he'
  refine hopp.symm.trans ((congrArg v.slotTop hx).trans (Eq.trans ?_ (congrArg v.slotTop he')))
  rw [slotTop_slotOf ht, slotTop_slotOf (v.touches_nextCrossing ht)]
  simp only [if_true, Bool.false_eq_true, if_false, add_zero]
  rcases nextCrossing_spec ht with ⟨-, hnone⟩ | ⟨hnone, -⟩
  · exact (topOf_eq_of_untouched (Nat.succ_le_of_lt hlt) (Fin.isLt _).le p
      fun j h₁ h₂ => hnone j h₁ h₂).symm
  · exact absurd (v.touches_nextCrossing ht) (hnone _ hlt)

namespace Link.IsBraided

variable {L : Link} (hb : L.IsBraided) {D : LinkDiagram}
  {strand : Fin D.numCrossings × Bool → Fin L.numComponents × ℝ}

include hb in
/-- The shadow in terms of the distance from the origin and the angle in turns. -/
theorem shadow_eq_radius_mul (i : Fin L.numComponents) (t : ℝ) :
    L.shadow i t = (L.radius i t * Real.cos (2 * π * L.turns i t),
      L.radius i t * Real.sin (2 * π * L.turns i t)) := by
  have h := hb.exp_logShadow i t
  have h₁ := congrArg Complex.re h
  have h₂ := congrArg Complex.im h
  rw [Complex.exp_re] at h₁
  rw [Complex.exp_im] at h₂
  have e : 2 * π * L.turns i t = (L.logShadow i t).im := by
    rw [Link.turns]; field_simp
  rw [e, Link.radius, h₁, h₂]
  simp [Link.planePoint]

include hb in
/-- Points whose angles differ by whole turns are seen in one direction. -/
theorem sameRay_shadow {i j : Fin L.numComponents} {s t : ℝ} {k : ℤ}
    (h : L.turns i s = L.turns j t + k) : SameRay ℝ (L.shadow i s) (L.shadow j t) := by
  have e : 2 * π * L.turns i s = 2 * π * L.turns j t + k * (2 * π) := by rw [h]; ring
  refine Or.inr (Or.inr ⟨L.radius j t, L.radius i s, L.radius_pos j t, L.radius_pos i s, ?_⟩)
  rw [hb.shadow_eq_radius_mul, hb.shadow_eq_radius_mul, e, Real.cos_add_int_mul_two_pi,
    Real.sin_add_int_mul_two_pi]
  ext <;> simp only [Prod.smul_mk, smul_eq_mul] <;> ring

include hb in
/-- An arc seen in an open half plane makes less than half a turn. -/
theorem turns_lt_add_half {i : Fin L.numComponents} {s t : ℝ} (hst : s ≤ t)
    {v : ℝ × ℝ} (hv : ∀ u ∈ Icc s t, 0 < v.1 * (L.shadow i u).1 + v.2 * (L.shadow i u).2) :
    L.turns i t < L.turns i s + 1 / 2 := by
  by_contra hne
  obtain ⟨u, hu, hue⟩ := intermediate_value_Icc hst (hb.continuous_turns i).continuousOn
    (show L.turns i s + 1 / 2 ∈ Icc (L.turns i s) (L.turns i t) from
      ⟨by linarith, not_lt.1 hne⟩)
  have h₁ := hv s (left_mem_Icc.2 hst)
  have h₂ := hv u hu
  rw [hb.shadow_eq_radius_mul] at h₁ h₂
  rw [hue, show 2 * π * (L.turns i s + 1 / 2) = 2 * π * L.turns i s + π by ring,
    Real.cos_add_pi, Real.sin_add_pi] at h₂
  have hs := L.radius_pos i s
  have hu' := L.radius_pos i u
  dsimp only at h₁ h₂
  have h₁' : 0 < v.1 * Real.cos (2 * π * L.turns i s) + v.2 * Real.sin (2 * π * L.turns i s) :=
    (mul_pos_iff_of_pos_left hs).1 (by linarith)
  nlinarith [mul_pos hu' h₁']

include hb in
/-- The word of a braided link cut along the ray at the angle `φ`: its closure is the diagram,
and the crossings come in the order in which one turns from the ray. -/
theorem exists_wordCutAt (hL : L.IsGeneric) (hs : D.IsProjectionVia L strand) (φ : ℝ) :
    ∃ (n : ℕ) (v : BraidWord n) (E : Fin D.numCrossings ≃ Fin v.length),
      D.numFreeCircles = v.closureDiagram.numFreeCircles ∧
      (∀ c, v.closureDiagram.isPositive (E c) = D.isPositive c) ∧
      (∀ x, Prod.map E id (D.edge x) = v.closureDiagram.edge (Prod.map E id x)) ∧
      ∀ c c', Int.fract (L.crossingAngle strand c - φ) <
        Int.fract (L.crossingAngle strand c' - φ) → E c < E c' := by
  classical
  set φ₀ := Int.fract φ with hφ₀
  set w := hb.braidWord hs.isVisitPlacement
  set E₀ := hb.letterEquiv hs.isVisitPlacement
  set α : Fin w.length → ℝ := fun x => L.crossingAngle strand (E₀.symm x)
  have hmono : Monotone α := hb.monotone_angle hs.isVisitPlacement
  set S := Finset.univ.filter fun x => α x < φ₀
  have hpre : ∀ x : Fin w.length, α x < φ₀ ↔ (x : ℕ) < S.card := fun x => by
    constructor
    · intro hx
      refine Nat.lt_of_lt_of_le (Nat.lt_succ_self _) ?_
      rw [Nat.succ_eq_add_one, ← Fin.card_Iic x]
      exact Finset.card_le_card fun y hy =>
        Finset.mem_filter.2 ⟨Finset.mem_univ _, (hmono (Finset.mem_Iic.1 hy)).trans_lt hx⟩
    · intro hx
      by_contra hne
      refine hx.not_ge ((Finset.card_le_card (t := Finset.Iio x) fun y hy => ?_).trans
        (Fin.card_Iio x).le)
      exact Finset.mem_Iio.2 (not_le.1 fun h => hne ((hmono h).trans_lt (Finset.mem_filter.1 hy).2))
  have hm : S.card ≤ w.length := (Finset.card_le_univ S).trans (Fintype.card_fin _).le
  obtain ⟨σ, hσ, hsign, hedge, hfree⟩ := w.exists_rotationEquiv hm
  refine ⟨_, _, E₀.trans σ,
    (hs.2.2.2.2.trans (hb.card_untouched hs.isVisitPlacement hL).symm).trans hfree,
    fun c => (hsign (E₀ c)).trans (hb.get_letterEquiv hs.isVisitPlacement c).2, fun x => ?_,
    fun c c' h => ?_⟩
  · exact (congrArg (Prod.map σ id) (hb.map_edge_letterEquiv hL hs x)).trans
      (hedge (Prod.map E₀ id x))
  have hfr : ∀ c, Int.fract (L.crossingAngle strand c - φ) =
      α (E₀ c) - φ₀ + if (E₀ c : ℕ) < S.card then 1 else 0 := fun c => by
    have h₀ := Int.fract_nonneg φ
    have h₁ := Int.fract_lt_one φ
    have h₂ : L.crossingAngle strand c ∈ Ico (0 : ℝ) 1 :=
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
    have hα : α (E₀ c) = L.crossingAngle strand c := by simp [α]
    rw [hα]
    by_cases hc : (E₀ c : ℕ) < S.card
    · have := (hpre _).2 hc
      rw [hα] at this
      rw [if_pos hc, Int.fract_eq_iff]
      refine ⟨by linarith [h₂.1], by linarith, -⌊φ⌋ - 1, ?_⟩
      simp only [hφ₀, Int.fract]; push_cast; ring
    · have := not_lt.1 fun h => hc ((hpre _).1 h)
      rw [hα] at this
      rw [if_neg hc, Int.fract_eq_iff]
      refine ⟨by linarith, by linarith [h₂.2], -⌊φ⌋, ?_⟩
      simp only [hφ₀, Int.fract]; push_cast; ring
  rw [hfr, hfr] at h
  show σ (E₀ c) < σ (E₀ c')
  have hlt : (E₀ c : ℕ) < w.length := (E₀ c).isLt
  have hlt' : (E₀ c' : ℕ) < w.length := (E₀ c').isLt
  rw [Fin.lt_def, hσ, hσ]
  have hmono' : (E₀ c' : ℕ) ≤ E₀ c → α (E₀ c') ≤ α (E₀ c) := fun h => hmono h
  have hb₁ : α (E₀ c) ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  have hb₂ : α (E₀ c') ∈ Ico (0 : ℝ) 1 := ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
  by_cases h₁ : (E₀ c : ℕ) < S.card <;> by_cases h₂ : (E₀ c' : ℕ) < S.card
  · rw [if_pos h₁, if_pos h₂] at h ⊢
    by_contra hne
    linarith [hmono' (by omega)]
  · rw [if_pos h₁, if_neg h₂] at h
    linarith [hb₁.1, hb₂.2]
  · rw [if_neg h₁, if_pos h₂]; omega
  · rw [if_neg h₁, if_neg h₂] at h ⊢
    by_contra hne
    linarith [hmono' (by omega)]

include hb in
/-- At a visit the angle is that of its crossing, up to whole turns. -/
theorem fract_turns_sub (hV : D.IsVisitPlacement L strand) {x : Fin D.numCrossings × Bool}
    {i : Fin L.numComponents} {s : ℝ} (hx : SameParam (strand x) (i, s)) (φ : ℝ) :
    Int.fract (L.turns i s - φ) = Int.fract (L.crossingAngle strand x.1 - φ) := by
  obtain ⟨-, l, hl⟩ := hb.turns_visit hV x
  obtain ⟨hi, k, hk⟩ := hx
  simp only at hi hk
  refine Int.fract_eq_fract.2 ⟨l + k * hb.winding i, ?_⟩
  rw [hk, ← hi, hb.turns_add_int, hl]
  push_cast
  ring

include hb in
/-- Two visits on an arc that does not pass the ray at the angle `φ` lie on one strand of a word
cut along the ray. -/
theorem slotTop_eq_of_turns (hs : D.IsProjectionVia L strand) {n : ℕ} {v : BraidWord n}
    (E : Fin D.numCrossings ≃ Fin v.length)
    (hsign : ∀ c, v.closureDiagram.isPositive (E c) = D.isPositive c)
    (hedge : ∀ x, Prod.map E id (D.edge x) = v.closureDiagram.edge (Prod.map E id x)) {φ : ℝ}
    (hord : ∀ c c', Int.fract (L.crossingAngle strand c - φ) <
      Int.fract (L.crossingAngle strand c' - φ) → E c < E c')
    {x y : Fin D.numCrossings × Bool} {i : Fin L.numComponents} {s t : ℝ}
    (hx : SameParam (strand x) (i, s)) (hy : SameParam (strand y) (i, t)) (hst : s ≤ t) {k : ℤ}
    (hs₀ : φ + k ≤ L.turns i s) (ht₀ : L.turns i t < φ + k + 1) :
    v.slotTop (E x.1, v.closureDiagram.inSlot (E x.1) x.2) =
      v.slotTop (E y.1, v.closureDiagram.inSlot (E y.1) y.2) := by
  classical
  have hV := hs.isVisitPlacement
  suffices H : ∀ N x s, (Finset.univ.filter fun z => (strand z).1 = i ∧
      ∃ l : ℤ, (strand z).2 + l ∈ Ioc s t).card = N → SameParam (strand x) (i, s) → s ≤ t →
      φ + k ≤ L.turns i s → v.slotTop (E x.1, v.closureDiagram.inSlot (E x.1) x.2) =
        v.slotTop (E y.1, v.closureDiagram.inSlot (E y.1) y.2) from H _ x s rfl hx hst hs₀
  intro N
  induction N using Nat.strong_induction_on with | _ N ih => ?_
  intro x s hN hx hst hs₀
  rcases hst.eq_or_lt with rfl | hlt
  · rw [hV.eq_of_sameParam (x := x) (y := y) (SameParam.trans hx (SameParam.symm hy))]
  obtain ⟨c', b', he, hi, δ, hδ, -, ⟨m, hm⟩, hfree⟩ := hs.2.2.2.1 x.1 x.2
  obtain ⟨hxi, l, hl⟩ := id hx
  simp only at hxi hl
  have hle : s + δ ≤ t := by
    by_contra hne
    obtain ⟨hyi, j, hj⟩ := id hy
    simp only at hyi hj
    refine hfree (t - l) ⟨by linarith, by linarith [not_le.1 hne]⟩ ?_
    refine Link.IsDoublePoint.of_eq_add_int (s := (strand y).2) (k := j - l) ?_
      (by push_cast; linarith)
    rw [hxi, ← hyi]
    exact hV.isDoublePoint y
  have hz : SameParam (strand (c', b')) (i, s + δ) :=
    ⟨hi.trans hxi, m + l, by push_cast; linarith⟩
  have hturn : L.turns i s < L.turns i (s + δ) := hb.turns_strictMono i (by linarith)
  have hturn' : L.turns i (s + δ) < φ + k + 1 :=
    ((hb.turns_strictMono i).monotone hle).trans_lt ht₀
  have hfr : ∀ u, φ + k ≤ u → u < φ + k + 1 → Int.fract (u - φ) = u - φ - k := fun u h₁ h₂ =>
    Int.fract_eq_iff.2 ⟨by linarith, by linarith, k, by ring⟩
  have hEE : E x.1 < E c' := hord _ _ (by
    rw [← hb.fract_turns_sub hV hx φ, ← hb.fract_turns_sub hV hz φ,
      hfr _ hs₀ (hturn.trans hturn'), hfr _ (hs₀.trans hturn.le) hturn']
    linarith)
  have hslot : ∀ (c : Fin D.numCrossings) (b : Bool),
      v.closureDiagram.inSlot (E c) b = D.inSlot c b ∧
        v.closureDiagram.outSlot (E c) b = D.outSlot c b := fun c b => by
    constructor <;> simp only [LinkDiagram.inSlot, LinkDiagram.outSlot, hsign c]
  refine (BraidWord.slotTop_eq_of_edge (b' := b') ?_ hEE).trans
    (ih _ ?_ (c', b') (s + δ) rfl hz hle (hs₀.trans hturn.le))
  · have := hedge (x.1, D.outSlot x.1 x.2)
    rw [he] at this
    erw [(hslot x.1 x.2).2, (hslot c' b').1]
    exact this.symm
  · rw [← hN]
    refine Finset.card_lt_card ⟨fun z hz' => ?_, fun hsub => ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz' ⊢
      obtain ⟨h₁, j, h₂⟩ := hz'
      exact ⟨h₁, j, by linarith [h₂.1], h₂.2⟩
    · have := hsub (Finset.mem_filter.2 ⟨Finset.mem_univ (c', b'), hi.trans hxi, m + l,
        by push_cast; linarith, by push_cast; linarith⟩)
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at this
      obtain ⟨-, j, h₂, h₃⟩ := this
      -- the visit would come again a turn later, past the ray
      have hj : ((0 : ℤ) : ℝ) < ((j - (m + l) : ℤ) : ℝ) := by push_cast; linarith
      have hj' : (1 : ℝ) ≤ ((j - (m + l) : ℤ) : ℝ) := by exact_mod_cast Int.cast_lt.1 hj
      have hmono := (hb.turns_strictMono i).monotone (show s + δ + ((1 : ℤ) : ℝ) ≤ t by
        push_cast at hj' ⊢; linarith)
      rw [hb.turns_add_int] at hmono
      have hw : (1 : ℝ) ≤ hb.winding i := by exact_mod_cast hb.winding_pos i
      push_cast at hmono
      linarith

end Link.IsBraided

end Canon

end
