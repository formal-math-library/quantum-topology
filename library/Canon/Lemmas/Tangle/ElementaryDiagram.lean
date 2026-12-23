/-
Lemmas on the plane diagram of a tangle placed between vertical strands: crossings, their signs,
general position, the words of signs and the directed ends; the points and the crossings of a
rescaled tangle.
-/
import Canon.Tangle.Diagram
import Canon.Tangle.Elementary
import Canon.Lemmas.Tangle.Product
import Canon.Lemmas.Tangle.ProductWords
import Canon.Lemmas.Tangle.TensorUnit
import Canon.Lemmas.Tangle.EndRays
import Canon.Lemmas.Tangle.CarrierReparam
import Canon.Lemmas.Tangle.EndInvariants
import Canon.Lemmas.Tangle.GraphDiagram
import Canon.Lemmas.Tangle.MarkedExamples
import Canon.Lemmas.Tangle.ElementaryWords
import Canon.Lemmas.Tangle.Rescale
import Canon.Lemmas.Tangle.TensorCrossings

/-!
# Tangles between vertical strands

A tangle of height `1` can be placed between the vertical strands of two words, one of which or
both may be empty; the words of signs, the crossings and their signs of the result are computed
here, for every tangle with the oriented image of the result.
-/

open Set

namespace TangleB

variable {a c : ℕ}

/-! ### Vertical strands -/

/-- A positive crossing is a crossing. -/
theorem mem_crossings_of_isPositiveCrossing {T : TangleB a c} {x : ℝ × ℝ}
    (h : T.IsPositiveCrossing x) : x ∈ T.crossings := by
  rw [isPositiveCrossing_iff_orientedCarrier] at h
  obtain ⟨q, hq, q', hq', hx, hf, -⟩ := h
  rw [mem_crossings_iff_orientedCarrier]
  refine ⟨q, hq, q', hq', fun e => ?_, hx, hf.1.symm.trans hx⟩
  have := hf.2
  rw [e] at this
  exact lt_irrefl _ this

/-- The diagram of parallel vertical strands has no crossing. -/
theorem crossings_strands_eq_empty (w : List Bool) : (strands w).crossings = ∅ :=
  crossings_eq_empty_of_planar (strands_planar w)

/-- The diagram of parallel vertical strands has no positive crossing. -/
theorem not_isPositiveCrossing_strands_aux (w : List Bool) (x : ℝ × ℝ) :
    ¬ (strands w).IsPositiveCrossing x := by
  intro h
  have := mem_crossings_of_isPositiveCrossing h
  rw [crossings_strands_eq_empty] at this
  exact this

/-- The box of the vertical strands of a nonempty word is as wide as the word is long. -/
theorem strands_width_of_ne_nil {w : List Bool} (hw : w ≠ []) :
    (strands w).width = w.length := by
  have h1 : (1 : ℝ) ≤ w.length := by exact_mod_cast List.length_pos_iff.2 hw
  exact max_eq_right h1

/-! ### A tangle between vertical strands -/

/-- A tangle `P` of height `1` with the vertical strands of a word `l` on its left, the word
being possibly empty: the box, the oriented image, the words of signs, the crossings and their
signs, and general position. -/
theorem exists_strands_left (l : List Bool) {a₀ c₀ : ℕ} (P : TangleB a₀ c₀) (hP : P.height = 1) :
    ∃ (a c : ℕ) (A : TangleB a c), a = l.length + a₀ ∧ c = c₀ ∧
      A.width = l.length + P.width ∧ A.height = 1 ∧
      A.orientedCarrier = (strands l).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ), 0, 0), q.2)) ''
          P.orientedCarrier ∧
      A.topWord = l ++ P.topWord ∧ A.botWord = l ++ P.botWord ∧
      A.crossings = (fun x : ℝ × ℝ => x + ((l.length : ℝ), 0)) '' P.crossings ∧
      (∀ x, A.IsPositiveCrossing x ↔ P.IsPositiveCrossing (x - ((l.length : ℝ), 0))) ∧
      (P.HasGenericProjection → A.HasGenericProjection) := by
  rcases eq_or_ne l [] with rfl | hl
  · have z3 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 := rfl
    have z2 : ((0 : ℝ), (0 : ℝ)) = 0 := rfl
    refine ⟨a₀, c₀, P, by simp, rfl, by simp, hP, ?_, by simp, by simp, ?_, ?_, id⟩
    · rw [orientedCarrier_strands_nil, empty_union]
      simp only [List.length_nil, Nat.cast_zero, z3, add_zero, Prod.mk.eta, image_id']
    · simp only [List.length_nil, Nat.cast_zero, z2, add_zero, image_id']
    · intro x
      simp only [List.length_nil, Nat.cast_zero, z2, sub_zero]
  · have hlw : (strands l).width = l.length := strands_width_of_ne_nil hl
    have hh : (strands l).height = P.height := hP.symm
    have hT := isTensor_tensor (strands l) P hh
    refine ⟨_, _, tensor (strands l) P hh, rfl, Nat.zero_add _, ?_, rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tensor_width, hlw]
    · rw [orientedCarrier_tensor, hlw]
    · rw [hT.topWord_eq, strands_topWord]
    · rw [hT.botWord_eq, strands_botWord]
    · rw [hT.crossings_eq, crossings_strands_eq_empty, empty_union, hlw]
    · intro x
      rw [hT.isPositiveCrossing_iff, hlw]
      exact or_iff_right (not_isPositiveCrossing_strands_aux l x)
    · exact fun hg => hT.hasGenericProjection (hasGenericProjection_strands l) hg

/-- A tangle `A` of height `1` with the vertical strands of a word `r` on its right, the word
being possibly empty: the box, the oriented image, the words of signs, the crossings and their
signs, and general position. -/
theorem exists_strands_right {a₀ c₀ : ℕ} (A : TangleB a₀ c₀) (hA : A.height = 1)
    (r : List Bool) :
    ∃ (a c : ℕ) (T : TangleB a c), a = a₀ + r.length ∧ c = c₀ ∧
      T.width = A.width + r.length ∧ T.height = 1 ∧
      T.orientedCarrier = A.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + (A.width, 0, 0), q.2)) ''
          (strands r).orientedCarrier ∧
      T.topWord = A.topWord ++ r ∧ T.botWord = A.botWord ++ r ∧
      T.crossings = A.crossings ∧
      (∀ x, T.IsPositiveCrossing x ↔ A.IsPositiveCrossing x) ∧
      (A.HasGenericProjection → T.HasGenericProjection) := by
  rcases eq_or_ne r [] with rfl | hr
  · refine ⟨a₀, c₀, A, by simp, rfl, by simp, hA, ?_, by simp, by simp, rfl, fun _ => Iff.rfl, id⟩
    rw [orientedCarrier_strands_nil, image_empty, union_empty]
  · have hrw : (strands r).width = r.length := strands_width_of_ne_nil hr
    have hh : A.height = (strands r).height := hA
    have hT := isTensor_tensor A (strands r) hh
    refine ⟨_, _, tensor A (strands r) hh, rfl, rfl, ?_, hA, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [tensor_width, hrw]
    · rw [orientedCarrier_tensor]
    · rw [hT.topWord_eq, strands_topWord]
    · rw [hT.botWord_eq, strands_botWord]
    · rw [hT.crossings_eq, crossings_strands_eq_empty, image_empty, union_empty]
    · intro x
      rw [hT.isPositiveCrossing_iff]
      exact or_iff_left (not_isPositiveCrossing_strands_aux r _)
    · exact fun hg => hT.hasGenericProjection hg (hasGenericProjection_strands r)

/-- A tangle `P` of height `1` between the vertical strands of two words, each possibly empty:
some tangle has the box and the oriented image of the three pieces side by side, and its words
of signs, its crossings with their signs and its general position are those of `P` with the
strands added. -/
theorem exists_between_strands (l r : List Bool) {a₀ c₀ : ℕ} (P : TangleB a₀ c₀)
    (hP : P.height = 1) :
    ∃ (a c : ℕ) (T : TangleB a c), a = l.length + a₀ + r.length ∧ c = c₀ ∧
      T.width = l.length + P.width + r.length ∧ T.height = 1 ∧
      T.orientedCarrier = (strands l).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ), 0, 0), q.2)) ''
          P.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ) + P.width, 0, 0), q.2)) ''
          (strands r).orientedCarrier ∧
      T.topWord = l ++ P.topWord ++ r ∧ T.botWord = l ++ P.botWord ++ r ∧
      T.crossings = (fun x : ℝ × ℝ => x + ((l.length : ℝ), 0)) '' P.crossings ∧
      (∀ x, T.IsPositiveCrossing x ↔ P.IsPositiveCrossing (x - ((l.length : ℝ), 0))) ∧
      (P.HasGenericProjection → T.HasGenericProjection) := by
  obtain ⟨a₁, c₁, A, rfl, rfl, hAw, hAh, hAo, hAt, hAb, hAc, hAp, hAg⟩ :=
    exists_strands_left l P hP
  obtain ⟨a₂, c₂, T, rfl, rfl, hTw, hTh, hTo, hTt, hTb, hTc, hTp, hTg⟩ :=
    exists_strands_right A hAh r
  exact ⟨_, _, T, rfl, rfl, by rw [hTw, hAw], hTh, by rw [hTo, hAo, hAw], by rw [hTt, hAt],
    by rw [hTb, hAb], by rw [hTc, hAc], fun x => (hTp x).trans (hAp x), fun h => hTg (hAg h)⟩

/-- Every tangle with the box and the oriented image of a tangle `P` of height `1` placed
between the vertical strands of two words has the numbers of components, the words of signs,
the crossings with their signs and the general position of `P` with the strands added. -/
theorem between_strands_invariants {a₀ c₀ : ℕ} {T : TangleB a c} (l r : List Bool) (P : TangleB a₀ c₀)
    (hP : P.height = 1) (hw : T.width = l.length + P.width + r.length) (hh : T.height = 1)
    (ho : T.orientedCarrier = (strands l).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ), 0, 0), q.2)) ''
          P.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ) + P.width, 0, 0), q.2)) ''
          (strands r).orientedCarrier) :
    a = l.length + a₀ + r.length ∧ c = c₀ ∧
      T.topWord = l ++ P.topWord ++ r ∧ T.botWord = l ++ P.botWord ++ r ∧
      T.crossings = (fun x : ℝ × ℝ => x + ((l.length : ℝ), 0)) '' P.crossings ∧
      (∀ x, T.IsPositiveCrossing x ↔ P.IsPositiveCrossing (x - ((l.length : ℝ), 0))) ∧
      (P.HasGenericProjection → T.HasGenericProjection) := by
  obtain ⟨a', c', T₀, ha', hc', h₀w, h₀h, h₀o, h₀t, h₀b, h₀c, h₀p, h₀g⟩ :=
    exists_between_strands l r P hP
  have hoc : T.orientedCarrier = T₀.orientedCarrier := ho.trans h₀o.symm
  have hcar : T.carrier = T₀.carrier := by
    rw [← image_fst_orientedCarrier, ← image_fst_orientedCarrier, hoc]
  obtain ⟨rfl, rfl⟩ := eq_and_eq_of_carrier_eq (hw.trans h₀w.symm) (hh.trans h₀h.symm) hcar
  have hrep : T.IsReparam T₀ :=
    isReparam_of_orientedCarrier_eq (hw.trans h₀w.symm) (hh.trans h₀h.symm) hoc
  exact ⟨ha', hc', hrep.topWord_eq.trans h₀t, hrep.botWord_eq.trans h₀b,
    (crossings_eq_of_orientedCarrier_eq hoc).trans h₀c,
    fun x => (isPositiveCrossing_congr_orientedCarrier hoc x).trans (h₀p x),
    fun h => (hasGenericProjection_congr_orientedCarrier hoc).2 (h₀g h)⟩

/-- A tangle with the box and the oriented image of a tangle `P` of height `1` placed between
the strands of two empty words is `P` up to a change of parametrisation. -/
theorem isReparam_of_between_nil {T P : TangleB a c}
    (hw : T.width = (([] : List Bool).length : ℝ) + P.width + (([] : List Bool).length : ℝ))
    (hh : T.height = 1) (hP : P.height = 1)
    (ho : T.orientedCarrier = (strands []).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
          (q.1 + (((([] : List Bool).length : ℕ) : ℝ), 0, 0), q.2)) '' P.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) =>
          (q.1 + (((([] : List Bool).length : ℕ) : ℝ) + P.width, 0, 0), q.2)) ''
          (strands []).orientedCarrier) :
    T.IsReparam P := by
  have z3 : ((0 : ℝ), (0 : ℝ), (0 : ℝ)) = 0 := rfl
  refine isReparam_of_orientedCarrier_eq ?_ (hh.trans hP.symm) ?_
  · rw [hw]
    simp
  · rw [ho, orientedCarrier_strands_nil, Set.empty_union, Set.image_empty, Set.union_empty]
    simp only [List.length_nil, Nat.cast_zero, z3, add_zero, Prod.mk.eta, Set.image_id']

/-! ### The directed ends of a tangle between vertical strands -/

/-- The directed ends on the bottom line of a tangle moved to the right. -/
theorem mem_image_botRays_iff (S : TangleB a c) (d x : ℝ) (v : ℝ × ℝ × ℝ) :
    (x, v) ∈ (fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1 + d, q.2)) '' S.botRays ↔
      ((x, 0, 0) - (d, 0, 0), v) ∈ S.orientedCarrier := by
  have e : ((x, 0, 0) : ℝ × ℝ × ℝ) - (d, 0, 0) = (x - d, 0, 0) := by
    simp only [Prod.mk_sub_mk, sub_zero]
  rw [e]
  constructor
  · rintro ⟨q, hq, e'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    simpa [botRays] using hq
  · intro h
    exact ⟨(x - d, v), h, by simp⟩

/-- The directed ends on the top line of a tangle moved to the right. -/
theorem mem_image_topRays_iff (S : TangleB a c) (d x : ℝ) (v : ℝ × ℝ × ℝ) :
    (x, v) ∈ (fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1 + d, q.2)) '' S.topRays ↔
      ((x, 0, S.height) - (d, 0, 0), v) ∈ S.orientedCarrier := by
  have e : ((x, 0, S.height) : ℝ × ℝ × ℝ) - (d, 0, 0) = (x - d, 0, S.height) := by
    simp only [Prod.mk_sub_mk, sub_zero]
  rw [e]
  constructor
  · rintro ⟨q, hq, e'⟩
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj e'
    simpa [topRays] using hq
  · intro h
    exact ⟨(x - d, v), h, by simp⟩

/-- The directed ends on the bottom line of a tangle with the oriented image of a tangle `P`
placed between the vertical strands of two words: those of the left word, those of `P` moved to
the right, and those of the right word placed after `P`. -/
theorem botRays_of_between_strands {a₀ c₀ : ℕ} {T : TangleB a c} (l r : List Bool)
    (P : TangleB a₀ c₀)
    (ho : T.orientedCarrier = (strands l).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ), 0, 0), q.2)) ''
          P.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ) + P.width, 0, 0), q.2)) ''
          (strands r).orientedCarrier) :
    T.botRays = wordRays 0 l ∪
      (fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1 + (l.length : ℝ), q.2)) '' P.botRays ∪
      wordRays ((l.length : ℝ) + P.width) r := by
  ext ⟨x, v⟩
  show ((x, 0, 0), v) ∈ T.orientedCarrier ↔ _
  rw [ho, mem_union, mem_union, mem_union, mem_union, mem_image_add_iff, mem_image_add_iff,
    mem_image_botRays_iff, ← zero_add ((l.length : ℝ) + P.width), ← image_wordRays,
    ← botRays_strands, ← botRays_strands, mem_image_botRays_iff, zero_add]
  rfl

/-- The directed ends on the top line of a tangle of height `1` with the oriented image of a
tangle `P` of height `1` placed between the vertical strands of two words. -/
theorem topRays_of_between_strands {a₀ c₀ : ℕ} {T : TangleB a c} (l r : List Bool)
    (P : TangleB a₀ c₀) (hP : P.height = 1) (hh : T.height = 1)
    (ho : T.orientedCarrier = (strands l).orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ), 0, 0), q.2)) ''
          P.orientedCarrier ∪
        (fun q : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) => (q.1 + ((l.length : ℝ) + P.width, 0, 0), q.2)) ''
          (strands r).orientedCarrier) :
    T.topRays = wordRays 0 l ∪
      (fun q : ℝ × (ℝ × ℝ × ℝ) => (q.1 + (l.length : ℝ), q.2)) '' P.topRays ∪
      wordRays ((l.length : ℝ) + P.width) r := by
  have h1 : ∀ w : List Bool, (strands w).height = 1 := fun _ => rfl
  ext ⟨x, v⟩
  show ((x, 0, T.height), v) ∈ T.orientedCarrier ↔ _
  rw [ho, hh, mem_union, mem_union, mem_union, mem_union, mem_image_add_iff, mem_image_add_iff,
    mem_image_topRays_iff, hP, ← zero_add ((l.length : ℝ) + P.width), ← image_wordRays,
    ← topRays_strands, ← topRays_strands, mem_image_topRays_iff, h1, zero_add]
  rfl

/-- The places of the directed ends of two words with a gap of width `2` between them determine
the length of the first word. -/
theorem length_eq_of_wordRays_union_eq {l r l' r' : List Bool}
    (h : wordRays 0 l ∪ wordRays ((l.length : ℝ) + 2) r =
      wordRays 0 l' ∪ wordRays ((l'.length : ℝ) + 2) r') : l.length = l'.length := by
  have key : ∀ {l r l' r' : List Bool},
      wordRays 0 l ∪ wordRays ((l.length : ℝ) + 2) r =
        wordRays 0 l' ∪ wordRays ((l'.length : ℝ) + 2) r' → ¬ l.length < l'.length := by
    intro l r l' r' h hlt
    let i : Fin l'.length := ⟨l.length, hlt⟩
    let q : ℝ × (ℝ × ℝ × ℝ) := (0 + 1 / 2 + (l.length : ℝ), 0, 0, if l'.get i then -1 else 1)
    have hq : q ∈ wordRays 0 l' ∪ wordRays ((l'.length : ℝ) + 2) r' := by
      refine Or.inl ((mem_wordRays_iff 0 l' q).2 ⟨i, rfl, rfl, rfl, ?_⟩)
      show if l'.get i then (if l'.get i then (-1 : ℝ) else 1) < 0
        else 0 < (if l'.get i then (-1 : ℝ) else 1)
      cases l'.get i <;> norm_num
    rw [← h] at hq
    rcases hq with hq | hq
    · obtain ⟨j, hj, -⟩ := (mem_wordRays_iff 0 l q).1 hq
      have hj' : (0 : ℝ) + 1 / 2 + (l.length : ℝ) = 0 + 1 / 2 + ((j : ℕ) : ℝ) := hj
      have : (l.length : ℝ) = ((j : ℕ) : ℝ) := by linarith
      have := Nat.cast_injective this
      omega
    · obtain ⟨j, hj, -⟩ := (mem_wordRays_iff _ r q).1 hq
      have hj' : (0 : ℝ) + 1 / 2 + (l.length : ℝ) = (l.length : ℝ) + 2 + 1 / 2 + ((j : ℕ) : ℝ) := hj
      have : (0 : ℝ) ≤ ((j : ℕ) : ℝ) := Nat.cast_nonneg _
      linarith
  exact le_antisymm (not_lt.1 (key h.symm)) (not_lt.1 (key h))

/-! ### Rescalings -/

/-- The points of a rescaled tangle are the images of the points of the tangle. -/
theorem IsRescalingVia.carrier_eq {T T' : TangleB a c} {f g : ℝ → ℝ}
    (h : T.IsRescalingVia T' f g) :
    T'.carrier = (fun p : ℝ × ℝ × ℝ => (f p.1, p.2.1, g p.2.2)) '' T.carrier := by
  unfold carrier
  rw [Set.image_union, Set.image_iUnion, Set.image_iUnion]
  congr 1
  · refine Set.iUnion_congr fun i => ?_
    rw [Set.image_image]
    exact Set.image_congr fun t _ => h.arc_eq i t
  · refine Set.iUnion_congr fun j => ?_
    rw [← Set.range_comp]
    exact congrArg Set.range (funext fun t => h.circle_eq j t)

/-- The crossings of the diagram of a rescaled tangle are the images of the crossings of the
diagram of the tangle. -/
theorem IsRescalingVia.crossings_eq {T T' : TangleB a c} {f g : ℝ → ℝ}
    (h : T.IsRescalingVia T' f g) :
    T'.crossings = (fun x : ℝ × ℝ => (f x.1, g x.2)) '' T.crossings := by
  have hf := h.diffeo_fst.strictMono.injective
  have hg := h.diffeo_snd.strictMono.injective
  ext x
  constructor
  · rintro ⟨p, hp, q, hq, hne, rfl, hqx⟩
    rw [h.carrier_eq] at hp hq
    obtain ⟨p₀, hp₀, rfl⟩ := hp
    obtain ⟨q₀, hq₀, rfl⟩ := hq
    refine ⟨proj p₀, ⟨p₀, hp₀, q₀, hq₀, fun e => hne (by rw [e]), rfl, ?_⟩, rfl⟩
    have hqx' : ((f q₀.1, g q₀.2.2) : ℝ × ℝ) = (f p₀.1, g p₀.2.2) := hqx
    have e1 : f q₀.1 = f p₀.1 := (Prod.ext_iff.1 hqx').1
    have e2 : g q₀.2.2 = g p₀.2.2 := (Prod.ext_iff.1 hqx').2
    exact Prod.ext (hf e1) (hg e2)
  · rintro ⟨x₀, ⟨p, hp, q, hq, hne, rfl, hqx⟩, rfl⟩
    have hqx' : ((q.1, q.2.2) : ℝ × ℝ) = (p.1, p.2.2) := hqx
    have e1 : q.1 = p.1 := (Prod.ext_iff.1 hqx').1
    have e2 : q.2.2 = p.2.2 := (Prod.ext_iff.1 hqx').2
    refine ⟨(f p.1, p.2.1, g p.2.2), ?_, (f q.1, q.2.1, g q.2.2), ?_, ?_, rfl, ?_⟩
    · rw [h.carrier_eq]
      exact ⟨p, hp, rfl⟩
    · rw [h.carrier_eq]
      exact ⟨q, hq, rfl⟩
    · intro e
      have e' : ((f p.1, p.2.1, g p.2.2) : ℝ × ℝ × ℝ) = (f q.1, q.2.1, g q.2.2) := e
      have e3 : p.2.1 = q.2.1 := (Prod.ext_iff.1 (Prod.ext_iff.1 e').2).1
      exact hne (Prod.ext e1.symm (Prod.ext e3 e2.symm))
    · show (f q.1, g q.2.2) = (f p.1, g p.2.2)
      rw [e1, e2]

end TangleB
