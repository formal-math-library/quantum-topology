/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.TranslateCover
import Mathlib.GroupTheory.FreeGroup.Reduce
import Mathlib.Topology.Homotopy.Lifting

/-!
# The crossing word of a path in a glued space of ideal triangles

A path which runs through the triangles and leaves each of them through a side glued to the next
one has a crossing word: the edges crossed, with the direction of crossing, as a list of letters
of the free group on the edges.  The covering of the glued space by the translates of the
triangles under this free group shows that two paths with the same ends which are homotopic
relative to the ends have the same word in the free group, and so the same crossings when
neither turns back.

## Main definitions and statements

* `Surface.IdealRealization.crossingLetter`, `Surface.IdealRealization.crossingSide`: the letter
  of a crossing, and the labelling of the translates of the triangles.
* `Surface.IdealRealization.IsCrossingChain`: a path cut into pieces in the triangles.
* `Surface.IdealRealization.IsCrossingChain.mk_word_eq_of_homotopicRel`: homotopic paths have
  equal words.
* `Surface.IdealRealization.IsCrossingChain.eq_of_homotopicRel`: if they do not turn back, they
  cross the same sides.
-/

open Set Topology
open scoped unitInterval

noncomputable section

namespace Surface.IdealRealization

variable {F E : Type*} {side : F → Fin 3 → E}

/-- The chosen one of the sides with the label of the side `k` of the triangle `f`. -/
def leadingSide (side : F → Fin 3 → E) (f : F) (k : Fin 3) : F × Fin 3 :=
  @Classical.epsilon _ ⟨(f, k)⟩ fun q => side q.1 q.2 = side f k

/-- The chosen side has the given label. -/
theorem side_leadingSide (f : F) (k : Fin 3) :
    side (leadingSide side f k).1 (leadingSide side f k).2 = side f k :=
  @Classical.epsilon_spec _ (fun q => side q.1 q.2 = side f k) ⟨(f, k), rfl⟩

/-- Sides with one label have one chosen side. -/
theorem leadingSide_congr {f f' : F} {k k' : Fin 3} (h : side f k = side f' k') :
    leadingSide side f k = leadingSide side f' k' := by
  unfold leadingSide
  rw [h]

open scoped Classical in
/-- The letter of the crossing out of the triangle `f` through its side `k`. -/
def crossingLetter (side : F → Fin 3 → E) (f : F) (k : Fin 3) : E × Bool :=
  (side f k, !decide (leadingSide side f k = (f, k)))

open scoped Classical in
/-- The element of the free group on the edges which a side carries. -/
def crossingMark (side : F → Fin 3 → E) (f : F) (k : Fin 3) : FreeGroup E :=
  if leadingSide side f k = (f, k) then 1 else FreeGroup.of (side f k)

/-- The labelling of the translates of the triangles under the free group on the edges. -/
def crossingSide (side : F → Fin 3 → E) (p : FreeGroup E × F) (k : Fin 3) : FreeGroup E × E :=
  (p.1 * crossingMark side p.2 k, side p.2 k)

/-- No two sides have the same letter. -/
theorem crossingLetter_injective (hs : SideLeTwo side) {f f' : F} {k k' : Fin 3}
    (h : crossingLetter side f k = crossingLetter side f' k') : (f, k) = (f', k') := by
  classical
  simp only [crossingLetter, Prod.mk.injEq, Bool.not_inj_iff, decide_eq_decide] at h
  obtain ⟨he, hd⟩ := h
  by_cases hl : leadingSide side f k = (f, k)
  · rw [← hl, ← hd.1 hl, leadingSide_congr he]
  · have hl' := mt hd.2 hl
    rcases hs (leadingSide side f k) (f, k) (f', k') (side_leadingSide f k) he with e | e | e
    · exact absurd e hl
    · exact e
    · exact absurd ((leadingSide_congr he).symm.trans e) hl'

/-- A crossing from a triangle to the next multiplies by its letter. -/
theorem crossingMark_mul_inv (hs : SideLeTwo side) {f f' : F} {k l : Fin 3}
    (hne : (f, k) ≠ (f', l)) (h : side f k = side f' l) :
    crossingMark side f k * (crossingMark side f' l)⁻¹ =
      FreeGroup.mk [crossingLetter side f k] := by
  classical
  unfold crossingMark crossingLetter
  by_cases hl : leadingSide side f k = (f, k)
  · have hl' : leadingSide side f' l ≠ (f', l) := fun e =>
      hne (hl.symm.trans ((leadingSide_congr h).trans e))
    rw [if_pos hl, if_neg hl', one_mul, ← h, decide_eq_true hl]
    rfl
  · have hl' : leadingSide side f' l = (f', l) := by
      rcases hs (leadingSide side f k) (f, k) (f', l) (side_leadingSide f k) h with e | e | e
      · exact absurd e hl
      · exact absurd e hne
      · exact (leadingSide_congr h).symm.trans e
    rw [if_neg hl, if_pos hl', inv_one, mul_one, decide_eq_false hl]
    rfl

/-- The translates of the triangles lie over the triangles. -/
theorem isTranslateCover_crossingSide :
    IsTranslateCover side (crossingSide side) where
  side_eq _ _ _ _ h := congrArg Prod.snd h
  eq_of_side_eq _ _ _ _ h := mul_right_cancel (congrArg Prod.fst h)
  exists_side_eq f f' k l _ h :=
    ⟨crossingMark side f k * (crossingMark side f' l)⁻¹,
      Prod.ext (by simp [crossingSide, mul_assoc]) h⟩

/-- The translations respect the labels of the translates. -/
theorem crossingSide_mul (g : FreeGroup E) (p q : FreeGroup E × F) (k l : Fin 3)
    (h : crossingSide side p k = crossingSide side q l) :
    crossingSide side (g * p.1, p.2) k = crossingSide side (g * q.1, q.2) l := by
  simp only [crossingSide, Prod.mk.injEq] at h ⊢
  exact ⟨by rw [mul_assoc, h.1, ← mul_assoc], h.2⟩

/-- The projection of the translates of the triangles is a covering map. -/
theorem isCoveringMap_crossingSide (hs : SideLeTwo side) :
    IsCoveringMap (isTranslateCover_crossingSide (side := side)).proj :=
  letI := translateAction (side' := crossingSide side) crossingSide_mul
  ((isTranslateCover_crossingSide (side := side)).isQuotientCoveringMap
    (fun _ _ _ => rfl) hs).isCoveringMap

/-- A glued pair of points of two triangles lifts to the translates, the second translate being
the first times the letter of the crossing. -/
theorem mk_crossingSide_eq (hs : SideLeTwo side) {f f' : F} {k l : Fin 3}
    (hne : (f, k) ≠ (f', l)) (hl : side f k = side f' l) {x y : idealTriangle}
    (hx : (x : Fin 3 → ℝ) (k + 2) = 0) (hy : (y : Fin 3 → ℝ) (l + 2) = 0)
    (h : mk side f x = mk side f' y) (g : FreeGroup E) :
    mk (crossingSide side) (g, f) x =
      mk (crossingSide side) (g * FreeGroup.mk [crossingLetter side f k], f') y := by
  rcases (mk_eq_mk_iff hs).1 h with ⟨rfl, rfl⟩ | ⟨k', l', -, -, hxk, hyl, h1, h2⟩
  · exact absurd (by rw [side_unique x.2 hx hy]) hne
  · obtain rfl : k = k' := side_unique x.2 hx hxk
    obtain rfl : l = l' := side_unique y.2 hy hyl
    refine Quot.sound ⟨k, l, fun e => hne ?_, ?_, hx, hy, h1, h2⟩
    · simp only [Prod.mk.injEq] at e ⊢
      exact ⟨e.1.2, e.2⟩
    · refine Prod.ext ?_ hl
      show g * crossingMark side f k =
        g * FreeGroup.mk [crossingLetter side f k] * crossingMark side f' l
      rw [← crossingMark_mul_inv hs hne hl, mul_assoc, inv_mul_cancel_right]

/-- The path `γ` on `[0, 1]` is cut by the times `t 0 ≤ … ≤ t (n + 1)` into the pieces `x i` in
the triangles `f i`, each of which ends on the side `k i` of its triangle and is followed by a
piece which starts on the partner of this side. -/
structure IsCrossingChain (side : F → Fin 3 → E) (γ : ℝ → IdealRealization side) (n : ℕ)
    (t : ℕ → ℝ) (f : ℕ → F) (k : ℕ → Fin 3) (x : ℕ → ℝ → idealTriangle) : Prop where
  start : t 0 = 0
  finish : t (n + 1) = 1
  le : ∀ i ≤ n, t i ≤ t (i + 1)
  continuousOn : ∀ i ≤ n, ContinuousOn (x i) (Icc (t i) (t (i + 1)))
  eq_mk : ∀ i ≤ n, ∀ s ∈ Icc (t i) (t (i + 1)), γ s = mk side (f i) (x i s)
  not_isBoundarySide : ∀ i < n, ¬ IsBoundarySide side (f i) (k i)
  face_eq : ∀ i < n, (partner side (f i) (k i)).1 = f (i + 1)
  exit_eq : ∀ i < n, (x i (t (i + 1)) : Fin 3 → ℝ) (k i + 2) = 0
  enter_eq : ∀ i < n,
    (x (i + 1) (t (i + 1)) : Fin 3 → ℝ) ((partner side (f i) (k i)).2 + 2) = 0

/-- The word of the first `n` crossings. -/
def crossingWord (side : F → Fin 3 → E) (n : ℕ) (f : ℕ → F) (k : ℕ → Fin 3) : List (E × Bool) :=
  (List.range n).map fun i => crossingLetter side (f i) (k i)

/-- The word grows by one letter at a crossing. -/
theorem mk_crossingWord_succ (n : ℕ) (f : ℕ → F) (k : ℕ → Fin 3) :
    FreeGroup.mk (crossingWord side (n + 1) f k) =
      FreeGroup.mk (crossingWord side n f k) *
        FreeGroup.mk [crossingLetter side (f n) (k n)] := by
  rw [FreeGroup.mul_mk, crossingWord, List.range_succ, List.map_append]
  rfl

namespace IsCrossingChain

variable {γ : ℝ → IdealRealization side} {n : ℕ} {t : ℕ → ℝ} {f : ℕ → F} {k : ℕ → Fin 3}
  {x : ℕ → ℝ → idealTriangle}

/-- The times lie in the unit interval, in increasing order. -/
theorem time_mem (h : IsCrossingChain side γ n t f k x) {i : ℕ} (hi : i ≤ n + 1) :
    t i ∈ Icc (0 : ℝ) 1 := by
  constructor
  · induction i with
    | zero => exact h.start.ge
    | succ i ih => exact (ih (by omega)).trans (h.le i (by omega))
  · induction hm : n + 1 - i generalizing i with
    | zero => rw [show i = n + 1 by omega, h.finish]
    | succ m ih =>
      exact (h.le i (by omega)).trans (ih (i := i + 1) (by omega) (by omega))

/-- Without turning back, the word is reduced. -/
theorem isReduced_crossingWord (hs : SideLeTwo side) (h : IsCrossingChain side γ n t f k x)
    (hturn : ∀ i, i + 1 < n → k (i + 1) ≠ (partner side (f i) (k i)).2) :
    FreeGroup.IsReduced (crossingWord side n f k) := by
  rw [FreeGroup.IsReduced, List.isChain_iff_getElem]
  intro i hi he
  have hi' : i + 1 < n := by simpa [crossingWord] using hi
  simp only [crossingWord, List.getElem_map, List.getElem_range] at he ⊢
  -- the second letter would be the inverse of the first
  by_contra hne
  obtain ⟨hpn, hps⟩ := partner_spec (h.not_isBoundarySide i (by omega))
  have hf := h.face_eq i (by omega)
  set p := partner side (f i) (k i) with hp
  have hlp : crossingLetter side p.1 p.2 = crossingLetter side (f (i + 1)) (k (i + 1)) := by
    have hee : side p.1 p.2 = side (f (i + 1)) (k (i + 1)) := hps.trans he
    have hb : (crossingLetter side p.1 p.2).2 ≠ (crossingLetter side (f i) (k i)).2 := fun e =>
      hpn (crossingLetter_injective hs (Prod.ext hps e))
    refine Prod.ext hee ?_
    revert hne hb
    cases (crossingLetter side p.1 p.2).2 <;> cases (crossingLetter side (f i) (k i)).2 <;>
      cases (crossingLetter side (f (i + 1)) (k (i + 1))).2 <;> simp
  exact hturn i hi' (congrArg Prod.snd (crossingLetter_injective hs hlp)).symm

/-- The lift of the path to the translates of the triangles, starting in the first translate,
runs in the translate of index the word of the crossings made. -/
theorem liftPath_eq (hs : SideLeTwo side) (h : IsCrossingChain side γ n t f k x)
    {c : C(I, IdealRealization side)} (hc : ∀ s : I, c s = γ s)
    (h0 : c 0 = (isTranslateCover_crossingSide (side := side)).proj
      (IdealRealization.mk (crossingSide side) (1, f 0) (x 0 0))) :
    (isCoveringMap_crossingSide hs).liftPath c
        (IdealRealization.mk (crossingSide side) (1, f 0) (x 0 0)) h0 1 =
      IdealRealization.mk (crossingSide side) (FreeGroup.mk (crossingWord side n f k), f n)
        (x n 1) := by
  set Γ := (isCoveringMap_crossingSide hs).liftPath c
    (IdealRealization.mk (crossingSide side) (1, f 0) (x 0 0)) h0
  set Γ' : ℝ → IdealRealization (crossingSide side) := fun s => Γ (projIcc 0 1 zero_le_one s)
  have hΓc : Continuous Γ' := Γ.continuous.comp continuous_projIcc
  have hΓp : ∀ s ∈ Icc (0 : ℝ) 1,
      (isTranslateCover_crossingSide (side := side)).proj (Γ' s) = γ s := fun s hs' => by
    have e := congrFun ((isCoveringMap_crossingSide hs).liftPath_lifts c _ h0)
      ⟨s, hs'⟩
    rw [Function.comp_apply, hc] at e
    show (isTranslateCover_crossingSide (side := side)).proj (Γ (projIcc 0 1 zero_le_one s)) = _
    rw [projIcc_of_mem _ hs']
    exact e
  -- along the piece `i`, once the lift starts it in the translate of index `g`
  have step : ∀ i ≤ n, ∀ g : FreeGroup E,
      Γ' (t i) = IdealRealization.mk (crossingSide side) (g, f i) (x i (t i)) →
      Γ' (t (i + 1)) = IdealRealization.mk (crossingSide side) (g, f i) (x i (t (i + 1))) := by
    intro i hi g hg
    have hsub : Icc (t i) (t (i + 1)) ⊆ Icc (0 : ℝ) 1 :=
      Icc_subset_Icc (h.time_mem (by omega)).1 (h.time_mem (by omega)).2
    refine (isCoveringMap_crossingSide hs).eqOn_of_comp_eqOn isPreconnected_Icc hΓc.continuousOn
      ((IdealRealization.continuous_mk _ (g, f i)).comp_continuousOn (h.continuousOn i hi)) ?_
      ⟨le_rfl, h.le i hi⟩ hg ⟨h.le i hi, le_rfl⟩
    intro s hs'
    exact (hΓp s (hsub hs')).trans (h.eq_mk i hi s hs')
  have hstart : ∀ i ≤ n, Γ' (t i) =
      IdealRealization.mk (crossingSide side) (FreeGroup.mk (crossingWord side i f k), f i)
        (x i (t i)) := by
    intro i
    induction i with
    | zero =>
      intro _
      show Γ (projIcc 0 1 zero_le_one (t 0)) = _
      rw [h.start, projIcc_left]
      exact (isCoveringMap_crossingSide hs).liftPath_zero c _ h0
    | succ i ih =>
      intro hi
      have hglue : IdealRealization.mk side (f i) (x i (t (i + 1))) =
          IdealRealization.mk side (f (i + 1)) (x (i + 1) (t (i + 1))) :=
        (h.eq_mk i (by omega) _ ⟨h.le i (by omega), le_rfl⟩).symm.trans
          (h.eq_mk (i + 1) hi _ ⟨le_rfl, h.le (i + 1) hi⟩)
      rw [step i (by omega) _ (ih (by omega)), mk_crossingWord_succ, ← h.face_eq i (by omega)]
      rw [← h.face_eq i (by omega)] at hglue
      obtain ⟨hpn, hps⟩ := partner_spec (h.not_isBoundarySide i (by omega))
      exact mk_crossingSide_eq hs hpn.symm hps.symm (h.exit_eq i (by omega))
        (h.enter_eq i (by omega)) hglue _
  have h1 := step n le_rfl _ (hstart n le_rfl)
  rw [h.finish] at h1
  rw [← h1]
  show Γ 1 = Γ (projIcc 0 1 zero_le_one 1)
  rw [projIcc_right]
  rfl

variable {γ' : ℝ → IdealRealization side} {n' : ℕ} {t' : ℕ → ℝ} {f' : ℕ → F} {k' : ℕ → Fin 3}
  {x' : ℕ → ℝ → idealTriangle}

/-- **Homotopic paths have the same word.**  Two paths which start in one triangle at one point,
end in one triangle at one point and are homotopic relative to the ends have words with the same
value in the free group. -/
theorem mk_word_eq_of_homotopicRel (hs : SideLeTwo side) (h : IsCrossingChain side γ n t f k x)
    (h' : IsCrossingChain side γ' n' t' f' k' x') (hfirst : f' 0 = f 0 ∧ x' 0 0 = x 0 0)
    (hlast : f' n' = f n ∧ x' n' 1 = x n 1) {c c' : C(I, IdealRealization side)}
    (hc : ∀ s : I, c s = γ s) (hc' : ∀ s : I, c' s = γ' s) (hh : c.HomotopicRel c' {0, 1}) :
    FreeGroup.mk (crossingWord side n f k) = FreeGroup.mk (crossingWord side n' f' k') := by
  have hst : t 0 ∈ Icc (t 0) (t (0 + 1)) := ⟨le_rfl, h.le 0 (Nat.zero_le _)⟩
  have hst' : t' 0 ∈ Icc (t' 0) (t' (0 + 1)) := ⟨le_rfl, h'.le 0 (Nat.zero_le _)⟩
  have h0 : c 0 = (isTranslateCover_crossingSide (side := side)).proj
      (IdealRealization.mk (crossingSide side) (1, f 0) (x 0 0)) := by
    rw [hc, IsTranslateCover.proj_mk, ← h.start, ← h.eq_mk 0 (Nat.zero_le _) _ hst, h.start]
    rfl
  have h0' : c' 0 = (isTranslateCover_crossingSide (side := side)).proj
      (IdealRealization.mk (crossingSide side) (1, f' 0) (x' 0 0)) := by
    rw [hc', IsTranslateCover.proj_mk, ← h'.start, ← h'.eq_mk 0 (Nat.zero_le _) _ hst', h'.start]
    rfl
  have e := (isCoveringMap_crossingSide hs).liftPath_apply_one_eq_of_homotopicRel hh
    (IdealRealization.mk (crossingSide side) (1, f 0) (x 0 0)) h0
    (by rw [h0', hfirst.1, hfirst.2])
  rw [h.liftPath_eq hs hc h0] at e
  have e' := h'.liftPath_eq hs hc' h0'
  simp only [hfirst.1, hfirst.2] at e'
  rw [e', hlast.1, hlast.2] at e
  rcases (IdealRealization.mk_eq_mk_iff
      ((isTranslateCover_crossingSide (side := side)).sideLeTwo hs)).1 e with
    ⟨hp, -⟩ | ⟨a, b, -, hab, hxa, hxb, -⟩
  · exact congrArg Prod.fst hp
  · obtain rfl : a = b := side_unique (x n 1).2 hxa hxb
    exact (isTranslateCover_crossingSide (side := side)).eq_of_side_eq _ _ _ _ hab

/-- **Homotopic paths which do not turn back cross the same sides.** -/
theorem eq_of_homotopicRel (hs : SideLeTwo side) (h : IsCrossingChain side γ n t f k x)
    (h' : IsCrossingChain side γ' n' t' f' k' x') (hfirst : f' 0 = f 0 ∧ x' 0 0 = x 0 0)
    (hlast : f' n' = f n ∧ x' n' 1 = x n 1) {c c' : C(I, IdealRealization side)}
    (hc : ∀ s : I, c s = γ s) (hc' : ∀ s : I, c' s = γ' s) (hh : c.HomotopicRel c' {0, 1})
    (hturn : ∀ i, i + 1 < n → k (i + 1) ≠ (partner side (f i) (k i)).2)
    (hturn' : ∀ i, i + 1 < n' → k' (i + 1) ≠ (partner side (f' i) (k' i)).2) :
    n = n' ∧ ∀ i < n, (f i, k i) = (f' i, k' i) := by
  classical
  have hw : crossingWord side n f k = crossingWord side n' f' k' := by
    rw [← (h.isReduced_crossingWord hs hturn).reduce_eq,
      ← (h'.isReduced_crossingWord hs hturn').reduce_eq]
    exact FreeGroup.reduce.sound (h.mk_word_eq_of_homotopicRel hs h' hfirst hlast hc hc' hh)
  have hn : n = n' := by simpa [crossingWord] using congrArg List.length hw
  subst hn
  refine ⟨rfl, fun i hi => crossingLetter_injective hs ?_⟩
  have := congrArg (fun L => L[i]?) hw
  simpa [crossingWord, List.getElem?_range hi] using this

end IsCrossingChain

end Surface.IdealRealization
