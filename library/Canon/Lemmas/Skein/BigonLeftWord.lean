/-
The word of states on the left edge of a tangle of the bigon, and the two words along families
of germs and under the collar.
-/
import Canon.Lemmas.Skein.BigonBox
import Canon.Lemmas.Skein.BigonRightEnds
import Canon.Lemmas.Skein.Wall.ThinEnds

/-!
# The words of the states on the two edges of a tangle of the bigon

The ends of a tangle of the bigon on the left edge `x = 0` have pairwise distinct heights, so
their states form a word, read upwards (`Skein.Bigon.leftWord`), as on the right edge
(`Skein.Bigon.rightWord`).  The list of the ends on an edge is determined by two properties: it
consists of the ends on this edge, and the heights increase strictly along it.  Hence the two
words

* are constant along a family of germs of tangles: an end stays on its edge, and two ends on one
  edge keep the order of their heights;
* are not changed by the collar of a germ, which does not move the end points of the cores;
* depend only on the states of a stated tangle, not on its bands nor on their parametrisation.

## Main definitions

* `Skein.Bigon.IsLeftEnd a e`: the end `e` of the arcs `a` lies on the left edge.

## Main statements

* `Skein.Bigon.eq_leftEnds`, `Skein.Bigon.eq_rightEnds_of_pairwise`: the characterisation of the
  lists of the ends on the two edges.
* `Skein.Bigon.leftWord_eq_of_isTangleGermFamily`: the words along a family of germs.
* `Skein.Bigon.leftWord_eq_of_bandEnds_eq`: the word on the left edge depends only on the
  states.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

open KRel

variable {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {c' : Fin n' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a' : Fin m' → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-! ### The list of the ends on the left edge -/

/-- The end `e` of the arcs `a` lies on the left edge `x = 0` of the bigon. -/
def IsLeftEnd (a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (e : Fin m × Bool) : Prop :=
  ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 0

/-- The list of the ends on the left edge consists of the ends on the left edge. -/
theorem mem_leftEnds {e : Fin m × Bool} : e ∈ leftEnds a ↔ IsLeftEnd a e := by
  obtain ⟨j, b⟩ := e
  unfold leftEnds
  rw [List.mem_mergeSort, List.mem_filter, List.mem_product, decide_eq_true_eq]
  have hb : b ∈ [false, true] := by cases b <;> simp
  exact ⟨fun h => h.2, fun h => ⟨⟨List.mem_finRange j, hb⟩, h⟩⟩

/-- The list of the ends on the left edge has no repetition. -/
theorem nodup_leftEnds : (leftEnds a).Nodup := by
  unfold leftEnds
  refine (List.mergeSort_perm _ _).nodup_iff.2 (List.Nodup.filter _ ?_)
  exact (List.nodup_finRange m).product (by decide)

/-- The heights increase weakly along the list of the ends on the left edge. -/
theorem pairwise_le_leftEnds :
    (leftEnds a).Pairwise fun e e' => endHeight a e ≤ endHeight a e' := by
  unfold leftEnds
  refine (List.pairwise_mergeSort ?_ ?_ _).imp ?_
  · intro x y z hxy hyz
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  · intro x y
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  · intro x y hxy
    exact of_decide_eq_true hxy

/-- The heights increase weakly along the list of the ends on the right edge. -/
theorem pairwise_le_rightEnds :
    (rightEnds a).Pairwise fun e e' => endHeight a e ≤ endHeight a e' := by
  unfold rightEnds
  refine (List.pairwise_mergeSort ?_ ?_ _).imp ?_
  · intro x y z hxy hyz
    simp only [decide_eq_true_eq] at hxy hyz ⊢
    exact hxy.trans hyz
  · intro x y
    simp only [Bool.or_eq_true, decide_eq_true_eq]
    exact le_total _ _
  · intro x y hxy
    exact of_decide_eq_true hxy

/-- If different ends on the left edge have different heights, the heights increase strictly
along the list of the ends on the left edge. -/
theorem pairwise_leftEnds_of_ne
    (hne : ∀ e e', IsLeftEnd a e → IsLeftEnd a e' → e ≠ e' → endHeight a e ≠ endHeight a e') :
    (leftEnds a).Pairwise fun e e' => endHeight a e < endHeight a e' := by
  refine (pairwise_le_leftEnds.and nodup_leftEnds).imp_of_mem ?_
  rintro e e' he he' ⟨hle, hee⟩
  exact lt_of_le_of_ne hle (hne e e' (mem_leftEnds.1 he) (mem_leftEnds.1 he') hee)

/-- If different ends on the right edge have different heights, the heights increase strictly
along the list of the ends on the right edge. -/
theorem pairwise_rightEnds_of_ne
    (hne : ∀ e e', IsRightEnd a e → IsRightEnd a e' → e ≠ e' → endHeight a e ≠ endHeight a e') :
    (rightEnds a).Pairwise fun e e' => endHeight a e < endHeight a e' := by
  refine (pairwise_le_rightEnds.and nodup_rightEnds).imp_of_mem ?_
  rintro e e' he he' ⟨hle, hee⟩
  exact lt_of_le_of_ne hle (hne e e' (mem_rightEnds.1 he) (mem_rightEnds.1 he') hee)

/-- **The list of the ends on the left edge is determined by its two properties**: a list of
the ends on the left edge along which the heights increase strictly is this list. -/
theorem eq_leftEnds {l : List (Fin m × Bool)} (hmem : ∀ e, e ∈ l ↔ IsLeftEnd a e)
    (hl : l.Pairwise fun e e' => endHeight a e < endHeight a e') : l = leftEnds a := by
  have : Std.Symm fun e e' : Fin m × Bool => endHeight a e ≠ endHeight a e' :=
    ⟨fun _ _ h => h.symm⟩
  have hne : ∀ e e', IsLeftEnd a e → IsLeftEnd a e' → e ≠ e' →
      endHeight a e ≠ endHeight a e' := fun e e' he he' hee =>
    (hl.imp (S := fun e e' => endHeight a e ≠ endHeight a e') fun h => ne_of_lt h).forall
      ((hmem e).2 he) ((hmem e').2 he') hee
  have : Std.Irrefl fun e e' : Fin m × Bool => endHeight a e < endHeight a e' :=
    ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun e e' : Fin m × Bool => endHeight a e < endHeight a e' :=
    ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
  exact hl.eq_of_mem_iff (pairwise_leftEnds_of_ne hne) fun e => (hmem e).trans mem_leftEnds.symm

/-- **The list of the ends on the right edge is determined by its two properties**, for arcs of
any kind: a list of the ends on the right edge along which the heights increase strictly is this
list. -/
theorem eq_rightEnds_of_pairwise {l : List (Fin m × Bool)} (hmem : ∀ e, e ∈ l ↔ IsRightEnd a e)
    (hl : l.Pairwise fun e e' => endHeight a e < endHeight a e') : l = rightEnds a := by
  have : Std.Symm fun e e' : Fin m × Bool => endHeight a e ≠ endHeight a e' :=
    ⟨fun _ _ h => h.symm⟩
  have hne : ∀ e e', IsRightEnd a e → IsRightEnd a e' → e ≠ e' →
      endHeight a e ≠ endHeight a e' := fun e e' he he' hee =>
    (hl.imp (S := fun e e' => endHeight a e ≠ endHeight a e') fun h => ne_of_lt h).forall
      ((hmem e).2 he) ((hmem e').2 he') hee
  have : Std.Irrefl fun e e' : Fin m × Bool => endHeight a e < endHeight a e' :=
    ⟨fun _ => lt_irrefl _⟩
  have : Std.Antisymm fun e e' : Fin m × Bool => endHeight a e < endHeight a e' :=
    ⟨fun _ _ h1 h2 => absurd h2 (lt_asymm h1)⟩
  exact hl.eq_of_mem_iff (pairwise_rightEnds_of_ne hne) fun e =>
    (hmem e).trans mem_rightEnds.symm

/-- The points under two ends on the left edge lie in one component of the boundary. -/
theorem IsLeftEnd.connectedComponentIn_eq {e : Fin m × Bool} {e' : Fin m' × Bool}
    (he : IsLeftEnd a e) (he' : IsLeftEnd a' e') :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a e.1 (endParam e.2, 0)).1 =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a' e'.1 (endParam e'.2, 0)).1 := by
  rw [connectedComponentIn_boundary_strip ((mem_boundary_strip_iff _).2 (Or.inl he)),
    connectedComponentIn_boundary_strip ((mem_boundary_strip_iff _).2 (Or.inl he')),
    show ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = 0 from he,
    show ((a' e'.1 (endParam e'.2, 0)).1.1 : ℝ) = 0 from he']

/-- **The heights increase strictly along the list of the ends on the left edge** of a tangle
of the bigon. -/
theorem pairwise_leftEnds (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) :
    (leftEnds a).Pairwise fun e e' => endHeight a e < endHeight a e' :=
  pairwise_leftEnds_of_ne fun e e' he he' hee =>
    h.snd_ne_snd_of_connectedComponentIn_eq hee (he.connectedComponentIn_eq he')
      (endMid_mem a e) (endMid_mem a e')

/-! ### The lists of the ends of arcs with the same end points -/

/-- Arcs with the same end points of the cores have the same list of ends on the left edge. -/
theorem leftEnds_congr {a a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : ∀ j b, a' j (endParam b, 0) = a j (endParam b, 0)) : leftEnds a' = leftEnds a := by
  have key : ∀ e : Fin m × Bool, a' e.1 (cond e.2 1 0, 0) = a e.1 (cond e.2 1 0, 0) :=
    fun e => h e.1 e.2
  unfold leftEnds
  simp only [key]

/-- Arcs with the same end points of the cores have the same list of ends on the right edge. -/
theorem rightEnds_congr {a a' : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : ∀ j b, a' j (endParam b, 0) = a j (endParam b, 0)) : rightEnds a' = rightEnds a := by
  have key : ∀ e : Fin m × Bool, a' e.1 (cond e.2 1 0, 0) = a e.1 (cond e.2 1 0, 0) :=
    fun e => h e.1 e.2
  unfold rightEnds
  simp only [key]

/-! ### The words along a family of germs -/

section Family

variable {C : ℝ → Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {A : ℝ → Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}

/-- **An end stays on its edge.**  Along a family of germs of tangles of the strip the end points
of the cores keep their first coordinate. -/
theorem fst_end_eq_of_isTangleGermFamily
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (e : Fin m × Bool) :
    ((A u e.1 (endParam e.2, 0)).1.1 : ℝ) = ((A 0 e.1 (endParam e.2, 0)).1.1 : ℝ) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hX : ∀ v ∈ Icc (0 : ℝ) 1, (A v e.1 (endParam e.2, 0)).1 ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := fun v hv =>
    ((h.isTangleGerm hv).end_vertical e.1 _ (endParam_mem e.2) 0).2
  have hcc := h.connectedComponentIn_end hu e.1 (endParam_mem e.2)
  rw [connectedComponentIn_boundary_strip (hX u hu),
    connectedComponentIn_boundary_strip (hX 0 h0)] at hcc
  have hmem : (A u e.1 (endParam e.2, 0)).1 ∈
      {z : Icc (0 : ℝ) 1 × ℝ | (z.1 : ℝ) = ((A u e.1 (endParam e.2, 0)).1.1 : ℝ)} := rfl
  rw [hcc] at hmem
  exact hmem

/-- Different ends of a germ of a tangle of the strip on one edge have different heights. -/
theorem endHeight_ne_of_isTangleGerm
    (h : IsTangleGerm ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) {e e' : Fin m × Bool}
    (hx : ((a e.1 (endParam e.2, 0)).1.1 : ℝ) = ((a e'.1 (endParam e'.2, 0)).1.1 : ℝ))
    (hee : e ≠ e') : endHeight a e ≠ endHeight a e' := by
  intro hh
  have hX : ∀ e₀ : Fin m × Bool, (a e₀.1 (endParam e₀.2, 0)).1 ∈
      ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) := fun e₀ =>
    (h.end_vertical e₀.1 _ (endParam_mem e₀.2) 0).2
  have hcc : connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a e.1 (endParam e.2, 0)).1 =
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
        (a e'.1 (endParam e'.2, 0)).1 := by
    rw [connectedComponentIn_boundary_strip (hX e), connectedComponentIn_boundary_strip (hX e'),
      hx]
  obtain ⟨h1, h2⟩ := h.end_height e.1 e'.1 _ (endParam_mem e.2) _ (endParam_mem e'.2)
    hcc hh
  exact hee (Prod.ext h1 (endParam_injective h2))

/-- **Two ends on one edge keep the order of their heights** along a family of germs of tangles
of the strip. -/
theorem endHeight_lt_of_isTangleGermFamily
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) {e e' : Fin m × Bool}
    (hx : ((A 0 e.1 (endParam e.2, 0)).1.1 : ℝ) = ((A 0 e'.1 (endParam e'.2, 0)).1.1 : ℝ))
    (hlt : endHeight (A 0) e < endHeight (A 0) e') : endHeight (A 1) e < endHeight (A 1) e' := by
  by_contra hle
  rw [not_lt] at hle
  have hIcc : ∀ b : Bool, endParam b ∈ Icc (0 : ℝ) 1 := fun b => by
    cases b
    · exact left_mem_Icc.2 zero_le_one
    · exact right_mem_Icc.2 zero_le_one
  have hc : ∀ e₀ : Fin m × Bool, Continuous fun u : ℝ => endHeight (A u) e₀ := fun e₀ =>
    (h.contDiff_height e₀.1 (hIcc e₀.2)).continuous.comp (continuous_id.prodMk continuous_const)
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc zero_le_one ((hc e).sub (hc e')).continuousOn
    (show (0 : ℝ) ∈ Icc (endHeight (A 0) e - endHeight (A 0) e')
      (endHeight (A 1) e - endHeight (A 1) e') from ⟨by linarith, by linarith⟩)
  have hxu : ((A u e.1 (endParam e.2, 0)).1.1 : ℝ) = ((A u e'.1 (endParam e'.2, 0)).1.1 : ℝ) := by
    rw [fst_end_eq_of_isTangleGermFamily h hu e, fst_end_eq_of_isTangleGermFamily h hu e', hx]
  by_cases hee : e = e'
  · subst hee
    exact lt_irrefl _ hlt
  · exact endHeight_ne_of_isTangleGerm (h.isTangleGerm hu) hxu hee (sub_eq_zero.1 hu0)

/-- **The ends on the left edge along a family of germs.**  The list of the ends on the left
edge is the same at the two ends of a family of germs of tangles of the strip. -/
theorem leftEnds_eq_of_isTangleGermFamily
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) :
    leftEnds (A 0) = leftEnds (A 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hiff : ∀ e, IsLeftEnd (A 1) e ↔ IsLeftEnd (A 0) e := fun e => by
    unfold IsLeftEnd
    rw [fst_end_eq_of_isTangleGermFamily h h1 e]
  refine eq_leftEnds (fun e => mem_leftEnds.trans (hiff e).symm) ?_
  refine (pairwise_leftEnds_of_ne fun e e' he he' hee =>
    endHeight_ne_of_isTangleGerm (h.isTangleGerm h0) (he.trans he'.symm) hee).imp_of_mem ?_
  intro e e' he he' hlt
  exact endHeight_lt_of_isTangleGermFamily h
    ((mem_leftEnds.1 he).trans (mem_leftEnds.1 he').symm) hlt

/-- **The ends on the right edge along a family of germs.**  The list of the ends on the right
edge is the same at the two ends of a family of germs of tangles of the strip. -/
theorem rightEnds_eq_of_isTangleGermFamily
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) :
    rightEnds (A 0) = rightEnds (A 1) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hiff : ∀ e, IsRightEnd (A 1) e ↔ IsRightEnd (A 0) e := fun e => by
    unfold IsRightEnd
    rw [fst_end_eq_of_isTangleGermFamily h h1 e]
  refine eq_rightEnds_of_pairwise (fun e => mem_rightEnds.trans (hiff e).symm) ?_
  refine (pairwise_rightEnds_of_ne fun e e' he he' hee =>
    endHeight_ne_of_isTangleGerm (h.isTangleGerm h0) (he.trans he'.symm) hee).imp_of_mem ?_
  intro e e' he he' hlt
  exact endHeight_lt_of_isTangleGermFamily h
    ((mem_rightEnds.1 he).trans (mem_rightEnds.1 he').symm) hlt

/-- The words of the states on the two edges are constant along a family of
germs. -/
theorem leftWord_eq_of_isTangleGermFamily
    (h : IsTangleGermFamily ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) C A) (σ : Fin m → Bool → ℤˣ) :
    leftWord (A 0) σ = leftWord (A 1) σ ∧ rightWord (A 0) σ = rightWord (A 1) σ := by
  unfold leftWord rightWord
  rw [leftEnds_eq_of_isTangleGermFamily h, rightEnds_eq_of_isTangleGermFamily h]
  exact ⟨rfl, rfl⟩

end Family

/-! ### The words of the collar -/

/-- The collar of an arc does not move the end points of its core. -/
theorem collarArc_endParam (δ θ : ℝ) (a : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (b : Bool) :
    collarArc δ θ a (endParam b, 0) = a (endParam b, 0) := by
  have hϑ : 0 ≤ Real.smoothTransition (2 * θ - 1) := Real.smoothTransition.nonneg _
  have hden : 1 + 2 * Real.smoothTransition (2 * θ - 1) ≠ 0 := by positivity
  have hs0 : collarShift 0 = 1 := by
    unfold collarShift
    rw [Real.smoothTransition.zero_of_nonpos (by norm_num)]
    norm_num
  have hs1 : collarShift 1 = 0 := by
    unfold collarShift
    rw [Real.smoothTransition.one_of_one_le (by norm_num)]
    norm_num
  have hp0 : collarParam δ θ 0 = 0 := by
    unfold collarParam collarStep collarCore
    rw [Real.smoothTransition.zero_of_nonpos (x := (8 * 0 - 1) / 6) (by norm_num),
      Real.smoothTransition.zero_of_nonpos (x := 2 * 0 - 1 / 2) (by norm_num)]
    ring
  have hp1 : collarParam δ θ 1 = 1 := by
    unfold collarParam collarStep collarCore
    rw [Real.smoothTransition.one_of_one_le (x := (8 * 1 - 1) / 6) (by norm_num),
      Real.smoothTransition.one_of_one_le (x := 2 * 1 - 1 / 2) (by norm_num)]
    ring
  have hsq : ∀ x : ℝ, squeeze (Real.smoothTransition (2 * θ - 1))
      (x - Real.smoothTransition (2 * θ - 1) * (1 - 2 * x)) = x := by
    intro x
    unfold squeeze
    field_simp
    ring
  cases b
  · change collarArc δ θ a (0, 0) = a (0, 0)
    unfold collarArc
    simp only [hp0, hs0, hs1, sub_zero, one_mul, zero_mul, add_zero, hsq, projIcc_val]
  · change collarArc δ θ a (1, 0) = a (1, 0)
    unfold collarArc
    simp only [hp1, hs0, hs1, sub_self, one_mul, zero_mul, zero_add, hsq, projIcc_val]

/-! ### The word on the left edge depends only on the states -/

/-- Two ends with the same end segment lie on the left edge together. -/
theorem isLeftEnd_iff_of_endSegment_eq (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {e : Fin m × Bool} {e' : Fin m' × Bool} (he : endSegment a' e' = endSegment a e) :
    IsLeftEnd a' e' ↔ IsLeftEnd a e := by
  unfold IsLeftEnd
  rw [← h'.fst_eq_of_mem_endSegment (he ▸ endMid_mem a e)]

/-- The heights of the middle points of two ends on the left edge are in the same order for
two parametrisations with the same end segments. -/
theorem endHeight_lt_iff_of_endSegment_eq_of_isLeftEnd
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {e₁ e₂ : Fin m × Bool} {e₁' e₂' : Fin m' × Bool}
    (he₁ : endSegment a' e₁' = endSegment a e₁) (he₂ : endSegment a' e₂' = endSegment a e₂)
    (hl₁ : IsLeftEnd a e₁) (hl₂ : IsLeftEnd a e₂) :
    endHeight a' e₁' < endHeight a' e₂' ↔ endHeight a e₁ < endHeight a e₂ := by
  have hm₁ : a e₁.1 (endParam e₁.2, 0) ∈ endSegment a' e₁' := he₁ ▸ endMid_mem a e₁
  have hm₂ : a e₂.1 (endParam e₂.2, 0) ∈ endSegment a' e₂' := he₂ ▸ endMid_mem a e₂
  by_cases hee : e₁' = e₂'
  · subst hee
    obtain rfl : e₁ = e₂ :=
      h.eq_of_mem_endSegment (endMid_mem a e₁) ((he₁.symm.trans he₂) ▸ endMid_mem a e₁)
    simp
  · exact (h'.snd_lt_snd_iff_of_connectedComponentIn_eq hee
      (((isLeftEnd_iff_of_endSegment_eq h' he₁).2 hl₁).connectedComponentIn_eq
        ((isLeftEnd_iff_of_endSegment_eq h' he₂).2 hl₂)) hm₁ hm₂).symm

/-- **The ends on the left edge of a tangle with the ends of another tangle.**  If a map `g`
of the ends keeps the end segments and every end of the second tangle on the left edge is in
its range, then the list of the ends on the left edge of the second tangle is the image of the
list of the first. -/
theorem leftEnds_eq_map (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {g : Fin m × Bool → Fin m' × Bool} (hg : ∀ e, endSegment a' (g e) = endSegment a e)
    (hsurj : ∀ e', IsLeftEnd a' e' → ∃ e, g e = e') : leftEnds a' = (leftEnds a).map g := by
  symm
  refine eq_leftEnds (fun e' => ?_) ?_
  · rw [List.mem_map]
    constructor
    · rintro ⟨e, he, rfl⟩
      exact (isLeftEnd_iff_of_endSegment_eq h' (hg e)).2 (mem_leftEnds.1 he)
    · intro he'
      obtain ⟨e, rfl⟩ := hsurj e' he'
      exact ⟨e, mem_leftEnds.2 ((isLeftEnd_iff_of_endSegment_eq h' (hg e)).1 he'), rfl⟩
  · rw [List.pairwise_map]
    refine (pairwise_leftEnds h).imp_of_mem fun {e₁ e₂} h1 h2 hlt => ?_
    exact (endHeight_lt_iff_of_endSegment_eq_of_isLeftEnd h h' (hg e₁) (hg e₂)
      (mem_leftEnds.1 h1) (mem_leftEnds.1 h2)).2 hlt

/-- The word on the left edge depends only on the states, not on the bands nor on
their parametrisation: the left twin of `Skein.Bigon.rightWord_eq_of_bandEnds_eq`. -/
theorem leftWord_eq_of_bandEnds_eq (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (h' : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c' a')
    {σ : Fin m → Bool → ℤˣ} {σ' : Fin m' → Bool → ℤˣ}
    (he : bandEnds a σ = bandEnds a' σ') : leftWord a σ = leftWord a' σ' := by
  obtain ⟨g, hg, hτ⟩ := h.exists_equiv_of_bandEnds_eq h' he
  unfold leftWord
  rw [leftEnds_eq_map h h' hg fun e' _ => g.surjective e', List.map_map]
  exact (List.map_congr_left fun e _ => hτ e).symm

end Bigon

end Skein
