import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.HocolimSplitting
import Canon.Other.Proofs.Lemmas.LinkHomology.Spectrum.PrismRefinement

/-!
# The realisation of a prism is contractible

In the prism on a refinement the two copies `(0, v)` and `(1, v)` of a vertex `v` carry the same
space, joined by the identity. Raising the lower copies one after the other, from the highest
vertices down, moves the realisation into the upper copy, and the upper copy is then pushed to
the added object. All of this is given by one formula for the times.
-/

noncomputable section

namespace Canon.LinkHomology

open scoped unitInterval
open Set Topology

namespace HomotopyCoherentDiagram

variable {P : Type} [PartialOrder P] (E : HomotopyCoherentDiagram P)

open Classical in
/-- The class of the point over `x` with the times `T`, if some chain below `x` contains all
elements below it whose time is not `1`. -/
def pointAt (x : P) (T : P → I) (y : E.space x) : E.Hocolim :=
  if h : ∃ (m : ℕ) (c : Fin m → P), IsListIn (· < x) c ∧ ∀ e, e < x → T e ≠ 1 → e ∈ range c then
    E.cellClass ⟨x, h.choose, h.choose_spec.choose, h.choose_spec.choose_spec.1⟩
      (T ∘ h.choose_spec.choose, y)
  else Hocolim.basePoint E

variable {E}

/-- The point with given times is the cell point of any chain containing all times other than
one. -/
theorem pointAt_eq {x : P} {m : ℕ} {c : Fin m → P} (hc : IsListIn (· < x) c) (T : P → I)
    (hT : ∀ e, e < x → T e ≠ 1 → e ∈ range c) (y : E.space x) :
    E.pointAt x T y = E.cellClass ⟨x, m, c, hc⟩ (T ∘ c, y) := by
  have h : ∃ (m : ℕ) (c : Fin m → P), IsListIn (· < x) c ∧ ∀ e, e < x → T e ≠ 1 → e ∈ range c :=
    ⟨m, c, hc, hT⟩
  rw [pointAt, dif_pos h]
  obtain ⟨hc', hT'⟩ := h.choose_spec.choose_spec
  exact cellClass_eq_of_times hc' hc T (fun i hi => hT _ (hc'.1 i) hi)
    (fun i hi => hT' _ (hc.1 i) hi) y

/-- The point over a base point is the base point. -/
theorem pointAt_base (x : P) (T : P → I) : E.pointAt x T (E.base x) = Hocolim.basePoint E := by
  rw [pointAt]
  split_ifs
  · exact cellClass_base _ _
  · rfl

/-- The point depends only on the times below its object. -/
theorem pointAt_congr {x : P} {T T' : P → I} (h : ∀ e, e < x → T e = T' e) (y : E.space x) :
    E.pointAt x T y = E.pointAt x T' y := by
  by_cases hs : ∃ (m : ℕ) (c : Fin m → P), IsListIn (· < x) c ∧ ∀ e, e < x → T e ≠ 1 → e ∈ range c
  · obtain ⟨m, c, hc, hT⟩ := hs
    rw [pointAt_eq hc T hT, pointAt_eq hc T' fun e he h' => hT e he (by rwa [h e he]),
      show T ∘ c = T' ∘ c from funext fun i => h _ (hc.1 i)]
  · rw [pointAt, pointAt, dif_neg hs, dif_neg]
    rintro ⟨m, c, hc, hT⟩
    exact hs ⟨m, c, hc, fun e he h' => hT e he (by rwa [← h e he])⟩

/-- At an element of time `0` the point is moved there along the diagram. -/
theorem pointAt_zero {x : P} {m : ℕ} {c : Fin m → P} (hc : IsListIn (· < x) c) (T : P → I)
    (hT : ∀ e, e < x → T e ≠ 1 → e ∈ range c) (i : Fin m) (hi : T (c i) = 0) (y : E.space x) :
    E.pointAt x T y = E.pointAt (c i) T
      (E.map (ChainBelow.isChainBetween_take ⟨x, m, c, hc⟩ i)
        (T ∘ c ∘ Fin.castLE i.isLt.le, y)) := by
  let C : ChainBelow P := ⟨x, m, c, hc⟩
  have hc' : IsListIn (· < c i) fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩ :=
    ⟨fun j => (C.drop i).lt_top j, (C.drop i).anti⟩
  refine (pointAt_eq hc T hT y).trans (Eq.trans ?_ (pointAt_eq hc' T (fun e he h => ?_) _).symm)
  · exact Quot.sound (.inr (.inl ⟨C, i, T ∘ c, y, hi, rfl, rfl⟩))
  · obtain ⟨j, rfl⟩ := hT e (he.trans (hc.1 i)) h
    have hij : (i : ℕ) < j := by
      by_contra hij
      rcases (not_lt.1 hij).lt_or_eq with hlt | heq
      · exact lt_asymm he (hc.2 j i hlt)
      · exact he.ne (congrArg c (Fin.ext heq))
    exact ⟨⟨j - (i + 1), by omega⟩, congrArg c (Fin.ext (by simp only; omega))⟩

end HomotopyCoherentDiagram

open HomotopyCoherentDiagram

namespace CubePlus

variable {n : ℕ}

/-- The upper copy of a vertex. -/
def upper (v : CubeVertex n) : CubePlus (n + 1) := vertex (Fin.cons true v)

/-- The lower copy of a vertex. -/
def lower (v : CubeVertex n) : CubePlus (n + 1) := vertex (Fin.cons false v)

/-- An object of the enlarged cube is an upper copy, a lower copy or the added object. -/
theorem exists_upper_or_lower (x : CubePlus (n + 1)) :
    (∃ v, x = upper v) ∨ (∃ v, x = lower v) ∨ x = star := by
  rcases x with - | w
  · exact .inr (.inr rfl)
  · rw [← Fin.cons_self_tail w]
    cases w 0
    · exact .inr (.inl ⟨_, rfl⟩)
    · exact .inl ⟨_, rfl⟩

/-- An object of the enlarged cube is a vertex or the added object. -/
theorem exists_vertex_or_star (x : CubePlus (n + 1)) : (∃ w, x = vertex w) ∨ x = star := by
  rcases x with - | w
  · exact .inr rfl
  · exact .inl ⟨w, rfl⟩

/-- Upper copies are ordered as the vertices. -/
theorem upper_le_upper {a b : CubeVertex n} : upper a ≤ upper b ↔ a ≤ b := by
  rw [upper, upper, vertex_le_vertex, Fin.cons_le_cons]
  simp

/-- Lower copies are ordered as the vertices. -/
theorem lower_le_lower {a b : CubeVertex n} : lower a ≤ lower b ↔ a ≤ b := by
  rw [lower, lower, vertex_le_vertex, Fin.cons_le_cons]
  simp

/-- A lower copy lies below an upper one exactly when the vertices are so ordered. -/
theorem lower_le_upper {a b : CubeVertex n} : lower a ≤ upper b ↔ a ≤ b := by
  rw [lower, upper, vertex_le_vertex, Fin.cons_le_cons]
  simp

/-- No upper copy lies below a lower one. -/
theorem not_upper_le_lower {a b : CubeVertex n} : ¬ upper a ≤ lower b := by
  rw [lower, upper, vertex_le_vertex, Fin.cons_le_cons]
  simp

/-- The added object lies below every upper copy. -/
theorem star_lt_upper (a : CubeVertex n) : (star : CubePlus (n + 1)) < upper a := by
  refine lt_of_le_of_ne (.inr ⟨rfl, fun v hv h => ?_⟩) (fun h => nomatch h)
  cases hv
  simpa using congrFun h 0

/-- Different vertices have different upper copies. -/
theorem upper_injective : Function.Injective (upper : CubeVertex n → _) := fun a b h => by
  simpa using congrArg Fin.tail (Option.some.inj h)

/-- Lower copies differ from upper ones. -/
theorem lower_ne_upper {a b : CubeVertex n} : lower a ≠ upper b := fun h => by
  simpa [lower, upper, vertex] using congrArg (Option.map fun w => w 0) h

/-- The upper copy of the projection of an object. -/
def raise : CubePlus (n + 1) → CubePlus (n + 1)
  | some w => upper (Fin.tail w)
  | none => star

end CubePlus

open CubePlus

namespace Prism

variable {n : ℕ}

/-- The number of ones of a vertex. -/
def ones (v : CubeVertex n) : ℕ := (Finset.univ.filter fun i => v i = true).card

/-- A vertex of the `n`-cube has at most `n` ones. -/
theorem ones_le (v : CubeVertex n) : ones v ≤ n :=
  (Finset.card_filter_le _ _).trans (by simp)

/-- A smaller vertex has fewer ones. -/
theorem ones_lt_ones {a b : CubeVertex n} (h : a < b) : ones a < ones b := by
  obtain ⟨hle, i, hi⟩ := Pi.lt_def.1 h
  refine Finset.card_lt_card (Finset.ssubset_iff_of_subset (fun j hj => ?_) |>.2 ⟨i, ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
    have := hle j
    rw [hj] at this
    exact eq_top_iff.2 this
  · simpa [Bool.lt_iff, and_comm] using hi

/-- How far the stage number `j` has gone at the time `u`. -/
def progress (n : ℕ) (j : ℝ) (u : I) : ℝ :=
  max 0 (min 1 (((n : ℝ) + 2) * (u : ℝ) - j))

/-- The progress of a stage is continuous in time. -/
theorem continuous_progress (n : ℕ) (j : ℝ) : Continuous (progress n j) := by
  unfold progress; fun_prop

/-- No stage has begun at time zero. -/
theorem progress_zero {j : ℝ} (hj : 0 ≤ j) : progress n j 0 = 0 := by
  simp [progress, hj]

/-- Every stage is over at time one. -/
theorem progress_one {j : ℝ} (hj : j ≤ n + 1) : progress n j 1 = 1 := by
  simp only [progress, Set.Icc.coe_one, mul_one]
  rw [min_eq_left (by linarith), max_eq_right zero_le_one]

/-- The progress of the stage of a vertex. -/
def vertexProgress (v : CubeVertex n) (u : I) : ℝ := progress n ((n : ℝ) - ones v) u

/-- A real number as a time. -/
def toTime : ℝ → I := projIcc 0 1 zero_le_one

/-- Non-positive numbers give time zero. -/
theorem toTime_of_nonpos {a : ℝ} (h : a ≤ 0) : toTime a = 0 := projIcc_of_le_left _ h

/-- Numbers at least one give time one. -/
theorem toTime_of_one_le {a : ℝ} (h : 1 ≤ a) : toTime a = 1 := projIcc_of_right_le _ h

/-- Reading a number as a time is continuous. -/
theorem continuous_toTime : Continuous toTime := continuous_projIcc

/-- The raised times. -/
def raiseTimes (u : I) (T : CubePlus (n + 1) → I) : CubePlus (n + 1) → I
  | some w =>
    if w 0 then
      min (T (some w))
        (max (T (lower (Fin.tail w))) (toTime (1 - 2 * vertexProgress (Fin.tail w) u)))
    else max (T (some w)) (toTime (2 * vertexProgress (Fin.tail w) u - 1))
  | none => min (T none) (toTime (1 - progress n ((n : ℝ) + 1) u))

/-- The raised time of an upper copy. -/
theorem raiseTimes_upper (u : I) (T : CubePlus (n + 1) → I) (v : CubeVertex n) :
    raiseTimes u T (upper v) =
      min (T (upper v)) (max (T (lower v)) (toTime (1 - 2 * vertexProgress v u))) :=
  rfl

/-- The raised time of a lower copy. -/
theorem raiseTimes_lower (u : I) (T : CubePlus (n + 1) → I) (v : CubeVertex n) :
    raiseTimes u T (lower v) = max (T (lower v)) (toTime (2 * vertexProgress v u - 1)) :=
  rfl

/-- The raised time of the added object. -/
theorem raiseTimes_star (u : I) (T : CubePlus (n + 1) → I) :
    raiseTimes u T star = min (T star) (toTime (1 - progress n ((n : ℝ) + 1) u)) :=
  rfl

/-- Raised times vary continuously with the parameter and the times. -/
theorem continuous_raiseTimes {X : Type} [TopologicalSpace X] {u : X → I}
    {T : X → CubePlus (n + 1) → I} (hu : Continuous u) (hT : ∀ e, Continuous fun x => T x e)
    (e : CubePlus (n + 1)) : Continuous fun x => raiseTimes (u x) (T x) e := by
  have hp : ∀ j, Continuous fun x => progress n j (u x) := fun j =>
    (continuous_progress n j).comp hu
  rcases exists_upper_or_lower e with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
  · simp only [raiseTimes_upper]
    exact (hT _).min ((hT _).max (continuous_toTime.comp
      (continuous_const.sub (continuous_const.mul (hp _)))))
  · simp only [raiseTimes_lower]
    exact (hT _).max (continuous_toTime.comp ((continuous_const.mul (hp _)).sub continuous_const))
  · simp only [raiseTimes_star]
    exact (hT _).min (continuous_toTime.comp (continuous_const.sub (hp _)))

/-- Of the two copies of a vertex the smaller time is kept. -/
theorem min_raiseTimes (u : I) (T : CubePlus (n + 1) → I) (v : CubeVertex n) :
    min (raiseTimes u T (upper v)) (raiseTimes u T (lower v)) =
      min (T (upper v)) (T (lower v)) := by
  rw [raiseTimes_upper, raiseTimes_lower, min_assoc, ← max_min_distrib_left]
  congr 1
  refine max_eq_left ?_
  rcases le_total (2 * vertexProgress v u) 1 with h | h
  · rw [toTime_of_nonpos (show 2 * vertexProgress v u - 1 ≤ 0 by linarith)]
    exact (min_le_right _ _).trans unitInterval.nonneg'
  · rw [toTime_of_nonpos (show 1 - 2 * vertexProgress v u ≤ 0 by linarith)]
    exact (min_le_left _ _).trans unitInterval.nonneg'

/-- An element of a cell has the least time given to it, its top the time `0`. -/
def cellTimes (x : CubePlus (n + 1)) {m : ℕ} (c : Fin m → CubePlus (n + 1)) (t : Fin m → I)
    (e : CubePlus (n + 1)) : I :=
  haveI := Classical.decEq (CubePlus (n + 1))
  if e = x then 0 else Finset.univ.inf fun i => if c i = e then t i else ⊤

/-- The times of a cell vary continuously with its point. -/
theorem continuous_cellTimes (x : CubePlus (n + 1)) {m : ℕ} (c : Fin m → CubePlus (n + 1))
    (e : CubePlus (n + 1)) : Continuous fun t => cellTimes x c t e := by
  unfold cellTimes
  split_ifs
  · exact continuous_const
  · refine Continuous.finset_inf_apply fun i _ => ?_
    split_ifs
    · exact continuous_apply i
    · exact continuous_const

/-- The top of a cell has time zero. -/
theorem cellTimes_top (x : CubePlus (n + 1)) {m : ℕ} (c : Fin m → CubePlus (n + 1))
    (t : Fin m → I) : cellTimes x c t x = 0 := if_pos rfl

/-- An element of the chain of a cell has its own time. -/
theorem cellTimes_apply {x : CubePlus (n + 1)} {m : ℕ} {c : Fin m → CubePlus (n + 1)}
    (hc : IsListIn (· < x) c) (t : Fin m → I) (i : Fin m) : cellTimes x c t (c i) = t i := by
  classical
  unfold cellTimes
  rw [if_neg (hc.1 i).ne]
  refine le_antisymm ?_ (Finset.le_inf fun j _ => ?_)
  · refine (Finset.inf_le (Finset.mem_univ i)).trans ?_
    rw [if_pos rfl]
  · split_ifs with h
    · rw [hc.injective h]
    · exact le_top

/-- Other elements have time one. -/
theorem cellTimes_of_notMem {x e : CubePlus (n + 1)} {m : ℕ} {c : Fin m → CubePlus (n + 1)}
    (t : Fin m → I) (he : e ≠ x) (hi : ∀ i, c i ≠ e) : cellTimes x c t e = 1 := by
  classical
  unfold cellTimes
  rw [if_neg he]
  refine le_antisymm unitInterval.le_one' (Finset.le_inf fun i _ => ?_)
  rw [if_neg (hi i)]
  exact le_top

/-- The objects that may have a time less than `1` during stage `j`. -/
def InStage (j : ℕ) (x : CubePlus (n + 1)) {m : ℕ} (c : Fin m → CubePlus (n + 1))
    (e : CubePlus (n + 1)) : Prop :=
  e < raise x ∧
    ((∃ v, e = upper v ∧ ((e = x ∨ e ∈ range c) ∨
        ((lower v = x ∨ lower v ∈ range c) ∧ n - ones v ≤ j))) ∨
      (∃ v, e = lower v ∧ (e = x ∨ e ∈ range c) ∧ j ≤ n - ones v) ∨
      (e = star ∧ ((e = x ∨ e ∈ range c) ∨ j = n + 1)))

/-- The objects that can have a time other than one during a stage are comparable. -/
theorem comparable_of_mem {x : CubePlus (n + 1)} {m : ℕ} {c : Fin m → CubePlus (n + 1)}
    (hc : IsListIn (· < x) c) {a b : CubePlus (n + 1)} (ha : a = x ∨ a ∈ range c)
    (hb : b = x ∨ b ∈ range c) : a ≤ b ∨ b ≤ a := by
  rcases ha with rfl | ⟨i, rfl⟩ <;> rcases hb with rfl | ⟨j, rfl⟩
  · exact .inl le_rfl
  · exact .inr (hc.1 j).le
  · exact .inl (hc.1 i).le
  · rcases lt_trichotomy i j with h | rfl | h
    · exact .inr (hc.2 i j h).le
    · exact .inl le_rfl
    · exact .inl (hc.2 j i h).le

/-- During a stage one chain holds all objects whose time can differ from one. -/
theorem exists_stage_list (j : ℕ) {x : CubePlus (n + 1)} {m : ℕ}
    {c : Fin m → CubePlus (n + 1)} (hc : IsListIn (· < x) c) :
    ∃ (m' : ℕ) (c' : Fin m' → CubePlus (n + 1)), IsListIn (· < raise x) c' ∧
      ∀ e, InStage j x c e → e ∈ range c' := by
  classical
  have : Fintype (CubePlus (n + 1)) := inferInstanceAs (Fintype (Option (CubeVertex (n + 1))))
  have hproj : ∀ {a b : CubeVertex n},
      (upper a = x ∨ upper a ∈ range c) ∨ (lower a = x ∨ lower a ∈ range c) →
      (upper b = x ∨ upper b ∈ range c) ∨ (lower b = x ∨ lower b ∈ range c) → a ≤ b ∨ b ≤ a := by
    rintro a b (ha | ha) (hb | hb) <;> rcases comparable_of_mem hc ha hb with h | h
    exacts [.inl (upper_le_upper.1 h), .inr (upper_le_upper.1 h), absurd h not_upper_le_lower,
      .inr (lower_le_upper.1 h), .inl (lower_le_upper.1 h), absurd h not_upper_le_lower,
      .inl (lower_le_lower.1 h), .inr (lower_le_lower.1 h)]
  have hul : ∀ {a b : CubeVertex n},
      ((upper a = x ∨ upper a ∈ range c) ∨
        ((lower a = x ∨ lower a ∈ range c) ∧ n - ones a ≤ j)) →
      (lower b = x ∨ lower b ∈ range c) → j ≤ n - ones b → b ≤ a := by
    rintro a b (ha | ⟨ha, haj⟩) hb hbj
    · exact (comparable_of_mem hc ha hb).elim (fun h => absurd h not_upper_le_lower)
        lower_le_upper.1
    · rcases comparable_of_mem hc ha hb with h | h
      · rcases (lower_le_lower.1 h).lt_or_eq with h' | h'
        · have := ones_lt_ones h'
          have := ones_le b
          omega
        · exact h'.ge
      · exact lower_le_lower.1 h
  have hcomp : ∀ e ∈ Finset.univ.filter (InStage j x c), ∀ f ∈ Finset.univ.filter (InStage j x c),
      e ≤ f ∨ f ≤ e := by
    intro e he f hf
    obtain ⟨-, he⟩ := (Finset.mem_filter.1 he).2
    obtain ⟨-, hf⟩ := (Finset.mem_filter.1 hf).2
    rcases he with ⟨a, rfl, ha⟩ | ⟨a, rfl, ha, haj⟩ | ⟨rfl, ha⟩ <;>
      rcases hf with ⟨b, rfl, hb⟩ | ⟨b, rfl, hb, hbj⟩ | ⟨rfl, hb⟩
    · exact (hproj (ha.imp_right And.left) (hb.imp_right And.left)).imp upper_le_upper.2
        upper_le_upper.2
    · exact .inr (lower_le_upper.2 (hul ha hb hbj))
    · exact .inr (star_lt_upper a).le
    · exact .inl (lower_le_upper.2 (hul hb ha haj))
    · exact comparable_of_mem hc ha hb
    · rcases hb with hb | hb
      · exact comparable_of_mem hc ha hb
      · omega
    · exact .inl (star_lt_upper b).le
    · rcases ha with ha | ha
      · exact comparable_of_mem hc ha hb
      · omega
    · exact .inl le_rfl
  obtain ⟨m', c', hc', hrange⟩ := exists_isListIn (· < raise x)
    (Finset.univ.filter (InStage j x c)) (fun e he => (Finset.mem_filter.1 he).2.1) hcomp
  exact ⟨m', c', hc', fun e he => by rw [hrange]; simp [he]⟩

/-- During stage `j` only its objects have times less than `1`. -/
theorem inStage_of_ne_one {j : ℕ} {u : I} (hj₁ : (j : ℝ) ≤ ((n : ℝ) + 2) * u)
    (hj₂ : ((n : ℝ) + 2) * u ≤ j + 1) (hj : j ≤ n + 1) {x : CubePlus (n + 1)} {m : ℕ}
    {c : Fin m → CubePlus (n + 1)} (t : Fin m → I) {e : CubePlus (n + 1)} (he : e < raise x)
    (h : raiseTimes u (cellTimes x c t) e ≠ 1) : InStage j x c e := by
  have hmem : ∀ {e}, cellTimes x c t e ≠ 1 → e = x ∨ e ∈ range c := fun {e} h => by
    by_contra hn
    push Not at hn
    exact h (cellTimes_of_notMem t hn.1 fun i hi => hn.2 ⟨i, hi⟩)
  refine ⟨he, ?_⟩
  rcases exists_upper_or_lower e with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
  · refine .inl ⟨v, rfl, ?_⟩
    rw [raiseTimes_upper] at h
    by_cases h₁ : cellTimes x c t (upper v) = 1
    · rw [h₁, min_eq_right unitInterval.le_one'] at h
      refine .inr ⟨hmem fun h₂ => h (by rw [h₂, max_eq_left unitInterval.le_one']), ?_⟩
      by_contra hv
      have hcast : (j : ℝ) + 1 ≤ (n : ℝ) - ones v := by
        have : j + 1 + ones v ≤ n := by omega
        have : ((j + 1 + ones v : ℕ) : ℝ) ≤ n := by exact_mod_cast this
        push_cast at this
        linarith
      refine h (le_antisymm unitInterval.le_one' (le_max_of_le_right ?_))
      rw [toTime_of_one_le]
      simp only [vertexProgress, progress]
      rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
      norm_num
    · exact .inl (hmem h₁)
  · refine .inr (.inl ⟨v, rfl, hmem fun h₁ => h ?_, ?_⟩)
    · rw [raiseTimes_lower, h₁, max_eq_left unitInterval.le_one']
    · by_contra hv
      have hcast : (n : ℝ) - ones v + 1 ≤ j := by
        have := ones_le v
        have : n + 1 ≤ j + ones v := by omega
        have : ((n + 1 : ℕ) : ℝ) ≤ ((j + ones v : ℕ) : ℝ) := by exact_mod_cast this
        push_cast at this
        linarith
      refine h ?_
      rw [raiseTimes_lower, toTime_of_one_le, max_eq_right unitInterval.le_one']
      simp only [vertexProgress, progress]
      rw [min_eq_left (by linarith), max_eq_right zero_le_one]
      norm_num
  · refine .inr (.inr ⟨rfl, ?_⟩)
    by_cases h₁ : cellTimes x c t star = 1
    · refine .inr ?_
      by_contra hjn
      refine h ?_
      rw [raiseTimes_star, h₁, min_eq_right unitInterval.le_one', toTime_of_one_le]
      have : (j : ℝ) + 1 ≤ n + 1 := by
        have : j + 1 ≤ n + 1 := by omega
        exact_mod_cast this
      simp only [progress]
      rw [max_eq_left ((min_le_right _ _).trans (by linarith))]
      norm_num
    · exact .inl (hmem h₁)

/-- Every time lies in some stage. -/
theorem exists_stage (u : I) :
    ∃ j : ℕ, j ≤ n + 1 ∧ (j : ℝ) ≤ ((n : ℝ) + 2) * u ∧ ((n : ℝ) + 2) * u ≤ j + 1 := by
  have h0 : 0 ≤ ((n : ℝ) + 2) * u := mul_nonneg (by positivity) u.2.1
  have h1 : ((n : ℝ) + 2) * u ≤ n + 2 := mul_le_of_le_one_right (by positivity) u.2.2
  by_cases h : ((n : ℝ) + 2) * u < n + 1
  · refine ⟨⌊((n : ℝ) + 2) * u⌋₊, ?_, Nat.floor_le h0, (Nat.lt_floor_add_one _).le⟩
    exact Nat.floor_le_of_le (by push_cast; linarith)
  · exact ⟨n + 1, le_rfl, by push_cast; linarith, by push_cast; linarith⟩

variable {k : ℕ} {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k)

/-- The smaller of the times of the two copies of a vertex. -/
def pairTimes (T : CubePlus (n + 1) → I) (v : CubeVertex n) : I := min (T (upper v)) (T (lower v))

/-- The time of a pair of copies is at most that of either copy. -/
theorem pairTimes_le (T : CubePlus (n + 1) → I) (q : CubeVertex (n + 1)) :
    pairTimes T (Fin.tail q) ≤ T (vertex q) := by
  nth_rewrite 2 [← Fin.cons_self_tail q]
  cases q 0
  · exact min_le_right _ _
  · exact min_le_left _ _

/-- Raising keeps the smaller time of each pair of copies. -/
theorem pairTimes_raiseTimes (u : I) (T : CubePlus (n + 1) → I) :
    pairTimes (raiseTimes u T) = pairTimes T :=
  funext (min_raiseTimes u T)

/-- Dropping to an element of time zero keeps the times not above it. -/
theorem cellTimes_drop {x : CubePlus (n + 1)} {m : ℕ} {c : Fin m → CubePlus (n + 1)}
    (hc : IsListIn (· < x) c) (t : Fin m → I) (i : Fin m) (hi : t i = 0) {e : CubePlus (n + 1)}
    (he : ¬ c i < e) :
    cellTimes (c i) (fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩)
      (fun j => t ⟨i + 1 + j, by omega⟩) e = cellTimes x c t e := by
  by_cases hez : e = c i
  · subst hez
    rw [cellTimes_top, cellTimes_apply hc, hi]
  have hex : e ≠ x := fun h => he (h ▸ hc.1 i)
  by_cases hmem : ∃ j, c j = e
  · obtain ⟨j, rfl⟩ := hmem
    have hij : (i : ℕ) < j := by
      by_contra hij
      rcases (not_lt.1 hij).lt_or_eq with hlt | heq
      · exact he (hc.2 j i hlt)
      · exact hez (congrArg c (Fin.ext heq))
    have hc' : IsListIn (· < c i) fun l : Fin (m - (i + 1)) => c ⟨i + 1 + l, by omega⟩ :=
      ⟨fun l => hc.2 i _ (by simp only [Fin.lt_def]; omega),
        fun l l' h => hc.2 _ _ (by simp only [Fin.lt_def] at h ⊢; omega)⟩
    have hl : c ⟨i + 1 + (j - (i + 1)), by omega⟩ = c j :=
      congrArg c (Fin.ext (by simp only; omega))
    rw [cellTimes_apply hc, ← hl,
      cellTimes_apply hc' _ (⟨j - (i + 1), by omega⟩ : Fin (m - (i + 1)))]
    exact congrArg t (Fin.ext (by simp only; omega))
  · push Not at hmem
    rw [cellTimes_of_notMem _ hex hmem, cellTimes_of_notMem _ hez fun l => hmem _]

/-- Dropping to an element of time zero keeps the raised times below its upper copy. -/
theorem raiseTimes_drop {x : CubePlus (n + 1)} {m : ℕ} {c : Fin m → CubePlus (n + 1)}
    (hc : IsListIn (· < x) c) (t : Fin m → I) (i : Fin m) (hi : t i = 0) (u : I)
    {b : CubeVertex n} (hb : c i = upper b ∨ c i = lower b) {e : CubePlus (n + 1)}
    (he : e < upper b) :
    raiseTimes u (cellTimes x c t) e = raiseTimes u (cellTimes (c i)
      (fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩)
      fun j => t ⟨i + 1 + j, by omega⟩) e := by
  rcases exists_upper_or_lower e with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
  · have hvb : v < b := by
      refine lt_of_le_of_ne (upper_le_upper.1 he.le) fun h => he.ne (congrArg upper h)
    have h₁ : ¬ c i < upper v := fun h => by
      rcases hb with hb | hb <;> rw [hb] at h
      · exact hvb.not_ge (upper_le_upper.1 h.le)
      · exact hvb.not_ge (lower_le_upper.1 h.le)
    have h₂ : ¬ c i < lower v := fun h => by
      rcases hb with hb | hb <;> rw [hb] at h
      · exact not_upper_le_lower h.le
      · exact hvb.not_ge (lower_le_lower.1 h.le)
    rw [raiseTimes_upper, raiseTimes_upper, cellTimes_drop hc t i hi h₁,
      cellTimes_drop hc t i hi h₂]
  · have h₂ : ¬ c i < lower v := fun h => by
      have hvb := lower_le_upper.1 he.le
      rcases hb with hb | hb <;> rw [hb] at h
      · exact not_upper_le_lower h.le
      · exact h.ne (congrArg lower (le_antisymm (lower_le_lower.1 h.le) hvb))
    rw [raiseTimes_lower, raiseTimes_lower, cellTimes_drop hc t i hi h₂]
  · rw [raiseTimes_star, raiseTimes_star,
      cellTimes_drop hc t i hi (fun h => CubePlus.not_lt_star h)]

open BurnsideCubeFunctor in
/-- The map from the sphere wedge at `a` to that at `b` given by the times `T`. -/
def edgeMap (T : CubeVertex n → I) (a b : CubeVertex n) :
    SphereWedge k (F.obj a) → SphereWedge k (F.obj b) :=
  SphereWedge.boxMap (s := (DiagramHom.src : DiagramHom F a b → F.obj a)) DiagramHom.tgt
    (r.labelBoxes T a b)

/-- The maps of the prism, the times given on the pairs of copies. -/
theorem map_take {u w : CubeVertex (n + 1)} {m : ℕ} {c : Fin m → CubePlus (n + 1)}
    (hc : IsListIn (· < vertex u) c) (i : Fin m) (hw : c i = vertex w) (T : CubePlus (n + 1) → I)
    (hT : ∀ v, Fin.tail w < v → v < Fin.tail u →
      (T (upper v) ≠ 1 → upper v ∈ range c) ∧ (T (lower v) ≠ 1 → lower v ∈ range c))
    (hb : IsChainBetween (vertex u) (c ∘ Fin.castLE i.isLt.le) (vertex w))
    (y : SphereWedge k (F.obj (Fin.tail u))) :
    r.prism.diagram.map hb (T ∘ c ∘ Fin.castLE i.isLt.le, y) =
      edgeMap r (pairTimes T) (Fin.tail u) (Fin.tail w) y := by
  refine congrArg (fun e => SphereWedge.boxMap (s := (BurnsideCubeFunctor.DiagramHom.src :
      BurnsideCubeFunctor.DiagramHom F (Fin.tail u) (Fin.tail w) → F.obj (Fin.tail u)))
      BurnsideCubeFunctor.DiagramHom.tgt e y)
    (r.labelBoxes_congr (u := Fin.tail u) (w := Fin.tail w) fun v h₁ h₂ => ?_)
  have hvert : ∀ j : Fin (i : ℕ), vertex ((c (Fin.castLE i.isLt.le j)).toVertex
      (CubePlus.ne_star_of_lt (hb.2.2.1 j))) = c (Fin.castLE i.isLt.le j) := fun j =>
    CubePlus.vertex_toVertex _
  have key : ∀ b : Bool, T (vertex (Fin.cons b v)) ≠ 1 → ∃ j : Fin (i : ℕ),
      c (Fin.castLE i.isLt.le j) = vertex (Fin.cons b v) := by
    intro b h
    obtain ⟨j, hj⟩ : vertex (Fin.cons b v) ∈ range c := by
      cases b
      · exact (hT v h₁ h₂).2 h
      · exact (hT v h₁ h₂).1 h
    refine ⟨⟨j, ?_⟩, hj⟩
    by_contra hij
    rcases (not_lt.1 hij).lt_or_eq with hlt | heq
    · have := hc.2 i j hlt
      rw [hj, hw, vertex_lt_vertex] at this
      exact not_le_of_gt h₁ (tail_le_tail this.le)
    · have := (congrArg c (Fin.ext heq)).symm.trans hw
      rw [hj] at this
      exact h₁.ne' (congrArg Fin.tail (Option.some.inj this))
  refine le_antisymm (le_min ?_ ?_) (Finset.le_inf fun j _ => ?_)
  · by_cases h : T (upper v) = 1
    · rw [h]; exact unitInterval.le_one'
    · obtain ⟨j, hj⟩ := key true h
      exact (Finset.inf_le (Finset.mem_univ j)).trans (le_of_eq ((if_pos
        (congrArg Fin.tail (Option.some.inj ((hvert j).trans hj)) : _)).trans (congrArg T hj)))
  · by_cases h : T (lower v) = 1
    · rw [h]; exact unitInterval.le_one'
    · obtain ⟨j, hj⟩ := key false h
      exact (Finset.inf_le (Finset.mem_univ j)).trans (le_of_eq ((if_pos
        (congrArg Fin.tail (Option.some.inj ((hvert j).trans hj)) : _)).trans (congrArg T hj)))
  · split_ifs with h
    · refine le_of_eq_of_le (congrArg (pairTimes T) h).symm ((pairTimes_le T _).trans_eq ?_)
      exact congrArg T (hvert j)
    · exact le_top

/-- The map of a vertex to itself is the identity. -/
theorem edgeMap_self (T : CubeVertex n → I) (a : CubeVertex n)
    (y : SphereWedge k (F.obj a)) :
    edgeMap r T a a y = y := by
  induction y using Quot.ind with
  | mk q =>
    rcases q with ⟨z, p⟩ | _
    · refine (SphereWedge.boxMapAux_of_mem _ _
        (a := BurnsideCubeFunctor.DiagramHom.id rfl z) rfl ?_).trans ?_
      · exact fun l => ⟨(p l).2.1, (p l).2.2⟩
      · refine congrArg (SphereWedge.mk z) (funext fun l => ?_)
        show projIcc 0 1 zero_le_one ((Box.unit k).normalize (fun l => (p l : ℝ)) l) = p l
        rw [show (Box.unit k).normalize (fun l => (p l : ℝ)) l = p l by
          simp [Box.normalize, Box.unit]]
        exact projIcc_val _ _
    · rfl

/-- Dropping to a vertex of time `0`. -/
theorem pointAt_upper_zero {a : CubeVertex n} {w : CubeVertex (n + 1)} (T : CubePlus (n + 1) → I)
    {m : ℕ} {c : Fin m → CubePlus (n + 1)} (hc : IsListIn (· < upper a) c)
    (hT : ∀ e, e < upper a → T e ≠ 1 → e ∈ range c) (hw : vertex w < upper a)
    (h0 : T (vertex w) = 0) (y : SphereWedge k (F.obj a)) :
    r.prism.diagram.pointAt (upper a) T y = r.prism.diagram.pointAt (vertex w) T
      (edgeMap r (pairTimes T) a (Fin.tail w) y) := by
  obtain ⟨i, hi⟩ := hT _ hw (by rw [h0]; exact zero_ne_one)
  refine (pointAt_zero (E := r.prism.diagram) (x := upper a) hc T hT i (by rw [hi, h0]) y).trans ?_
  have hb : IsChainBetween (upper a) (c ∘ Fin.castLE i.isLt.le) (vertex w) := by
    have := ChainBelow.isChainBetween_take ⟨upper a, m, c, hc⟩ i
    rwa [show ChainBelow.vertices ⟨upper a, m, c, hc⟩ i = vertex w from hi] at this
  have key : ∀ (z : CubePlus (n + 1)) (_ : z = vertex w)
      (hb' : IsChainBetween (upper a) (c ∘ Fin.castLE i.isLt.le) z),
      r.prism.diagram.pointAt z T (r.prism.diagram.map hb' (T ∘ c ∘ Fin.castLE i.isLt.le, y)) =
        r.prism.diagram.pointAt (vertex w) T
          (r.prism.diagram.map hb (T ∘ c ∘ Fin.castLE i.isLt.le, y)) := by
    rintro z rfl hb'
    rfl
  refine (key _ hi _).trans (congrArg (r.prism.diagram.pointAt (vertex w) T) ?_)
  refine map_take r hc i hi T (fun v h₁ h₂ => ⟨hT _ ?_, hT _ ?_⟩) hb y
  · refine lt_of_le_of_ne (upper_le_upper.2 h₂.le) fun h => h₂.ne (upper_injective h)
  · exact lt_of_le_of_ne (lower_le_upper.2 h₂.le) lower_ne_upper

/-- The point of the space at an object read at its upper copy. -/
def raisePoint : ∀ x : CubePlus (n + 1),
    C(r.prism.diagram.space x, r.prism.diagram.space (raise x))
  | some w => @ContinuousMap.id _ (r.prism.diagram.topologicalSpace (vertex w))
  | none => @ContinuousMap.id _ (r.prism.diagram.topologicalSpace star)

/-- The raised point of a cell at a time. -/
def raised (C : ChainBelow (CubePlus (n + 1))) (u : I)
    (z : (Fin C.length → I) × r.prism.diagram.space C.top) : r.prism.diagram.Hocolim :=
  r.prism.diagram.pointAt (raise C.top) (raiseTimes u (cellTimes C.top C.vertices z.1))
    (raisePoint r C.top z.2)

/-- Some chain holds all raised times other than one. -/
theorem exists_support (u : I) {x : CubePlus (n + 1)} {m : ℕ} {c : Fin m → CubePlus (n + 1)}
    (hc : IsListIn (· < x) c) (t : Fin m → I) :
    ∃ (m' : ℕ) (c' : Fin m' → CubePlus (n + 1)), IsListIn (· < raise x) c' ∧
      ∀ e, e < raise x → raiseTimes u (cellTimes x c t) e ≠ 1 → e ∈ range c' := by
  obtain ⟨j, hj, hj₁, hj₂⟩ := exists_stage (n := n) u
  obtain ⟨m', c', hc', hsup⟩ := exists_stage_list j hc
  exact ⟨m', c', hc', fun e he h => hsup e (inStage_of_ne_one hj₁ hj₂ hj t he h)⟩

/-- The cell point with raised times is continuous. -/
theorem continuous_cellClass_raiseTimes (E : HomotopyCoherentDiagram (CubePlus (n + 1)))
    {x : CubePlus (n + 1)} {m : ℕ} (c : Fin m → CubePlus (n + 1)) {Y : Type} [TopologicalSpace Y]
    (g : C(Y, E.space (raise x))) {m' : ℕ} (c' : Fin m' → CubePlus (n + 1))
    (hc' : IsListIn (· < raise x) c') :
    Continuous fun q : I × ((Fin m → I) × Y) =>
      E.cellClass ⟨raise x, m', c', hc'⟩ (raiseTimes q.1 (cellTimes x c q.2.1) ∘ c', g q.2.2) := by
  have hT : ∀ e, Continuous fun q : I × ((Fin m → I) × Y) => cellTimes x c q.2.1 e :=
    fun e => Continuous.comp (g := fun t => cellTimes x c t e) (continuous_cellTimes x c e)
      (continuous_fst.comp continuous_snd)
  have h₁ : Continuous fun q : I × ((Fin m → I) × Y) =>
      raiseTimes q.1 (cellTimes x c q.2.1) ∘ c' :=
    continuous_pi fun l => continuous_raiseTimes (T := fun q : I × ((Fin m → I) × Y) =>
      cellTimes x c q.2.1) continuous_fst hT (c' l)
  exact (E.cellClass ⟨raise x, m', c', hc'⟩).continuous.comp
    (h₁.prodMk (g.continuous.comp (continuous_snd.comp continuous_snd)))

/-- The point with raised times is continuous. -/
theorem continuous_pointAt_raiseTimes (E : HomotopyCoherentDiagram (CubePlus (n + 1)))
    {x : CubePlus (n + 1)} {m : ℕ} {c : Fin m → CubePlus (n + 1)} (hc : IsListIn (· < x) c)
    {Y : Type} [TopologicalSpace Y] (g : C(Y, E.space (raise x))) :
    Continuous fun q : I × ((Fin m → I) × Y) =>
      E.pointAt (raise x) (raiseTimes q.1 (cellTimes x c q.2.1)) (g q.2.2) := by
  choose M' c' hc' hsup using fun j : Fin (n + 2) => exists_stage_list (j : ℕ) (c := c) (x := x) hc
  refine (locallyFinite_of_finite fun j : Fin (n + 2) =>
    {q : I × ((Fin m → I) × Y) |
      (j : ℝ) ≤ ((n : ℝ) + 2) * q.1 ∧ ((n : ℝ) + 2) * q.1 ≤ j + 1}).continuous
      (eq_univ_of_forall fun q => ?_) (fun j => ?_) fun j => ?_
  · obtain ⟨j, hj, hj₁, hj₂⟩ := exists_stage (n := n) q.1
    exact mem_iUnion.2 ⟨⟨j, by omega⟩, hj₁, hj₂⟩
  · exact (isClosed_le continuous_const (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst))).inter (isClosed_le (continuous_const.mul
      (continuous_subtype_val.comp continuous_fst)) continuous_const)
  · refine (continuous_cellClass_raiseTimes E c g (c' j) (hc' j)).continuousOn.congr fun q hq => ?_
    exact pointAt_eq (hc' j) _
      (fun e he h => hsup j e (inStage_of_ne_one hq.1 hq.2 (by omega) q.2.1 he h)) _

/-- The raised point of a cell is continuous. -/
theorem continuous_raised (C : ChainBelow (CubePlus (n + 1))) :
    Continuous fun q : I × ((Fin C.length → I) × r.prism.diagram.space C.top) =>
      raised r C q.1 q.2 :=
  continuous_pointAt_raiseTimes r.prism.diagram C.2.2.2 (raisePoint r C.top)

/-- The raised points agree where a time is one. -/
theorem raised_one (u : I) (x : CubePlus (n + 1)) {m : ℕ} (c : Fin (m + 1) → CubePlus (n + 1))
    (hc : IsListIn (· < x) c) (i : Fin (m + 1)) (t : Fin (m + 1) → I) (ht : t i = 1)
    (y : r.prism.diagram.space x) :
    raised r ⟨x, m + 1, c, hc⟩ u (t, y) =
      raised r (ChainBelow.removeNth c hc.1 hc.2 i) u (t ∘ i.succAbove, y) := by
  show r.prism.diagram.pointAt _ (raiseTimes u (cellTimes x c t)) _ =
    r.prism.diagram.pointAt _ (raiseTimes u (cellTimes x (c ∘ i.succAbove) (t ∘ i.succAbove))) _
  suffices cellTimes x c t = cellTimes x (c ∘ i.succAbove) (t ∘ i.succAbove) by rw [this]; rfl
  funext e
  by_cases hex : e = x
  · subst hex; rw [cellTimes_top, cellTimes_top]
  by_cases hmem : ∃ j, c (i.succAbove j) = e
  · obtain ⟨j, rfl⟩ := hmem
    rw [cellTimes_apply hc]
    exact (cellTimes_apply (hc.removeNth i) (t ∘ i.succAbove) j).symm
  push Not at hmem
  rw [cellTimes_of_notMem (c := c ∘ i.succAbove) _ hex hmem]
  by_cases hei : c i = e
  · subst hei; rw [cellTimes_apply hc, ht]
  · refine cellTimes_of_notMem _ hex fun j => ?_
    rcases eq_or_ne j i with rfl | hj
    · exact hei
    · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hj
      exact hmem l

/-- The raised points agree where a time is zero. -/
theorem raised_zero (u : I) (C : ChainBelow (CubePlus (n + 1))) (i : Fin C.length)
    (t : Fin C.length → I) (ht : t i = 0) (y : r.prism.diagram.space C.top) :
    raised r C u (t, y) = raised r (C.drop i) u
      ((fun j : Fin (C.length - (i + 1)) => t ⟨i + 1 + j, by omega⟩),
        r.prism.diagram.map (C.isChainBetween_take i) (t ∘ Fin.castLE i.isLt.le, y)) := by
  obtain ⟨x, m, c, hc⟩ := C
  change Fin m at i
  change Fin m → I at t
  rcases exists_vertex_or_star x with ⟨a₀, rfl⟩ | rfl
  swap
  · exact absurd (hc.1 i) CubePlus.not_lt_star
  obtain ⟨mx, cx, hcx, hsx⟩ := exists_support u hc t
  change r.prism.diagram.space (vertex a₀) at y
  have htake : IsChainBetween (vertex a₀) (c ∘ Fin.castLE i.isLt.le) (c i) :=
    ChainBelow.isChainBetween_take ⟨vertex a₀, m, c, hc⟩ i
  have hti : t ∘ Fin.castLE i.isLt.le =
      cellTimes (vertex a₀) c t ∘ c ∘ Fin.castLE i.isLt.le :=
    funext fun j => (cellTimes_apply hc t _).symm
  -- the dropped point
  show r.prism.diagram.pointAt (upper (Fin.tail a₀)) (raiseTimes u (cellTimes (vertex a₀) c t)) y =
    r.prism.diagram.pointAt (raise (c i)) (raiseTimes u (cellTimes (c i)
      (fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩) fun j => t ⟨i + 1 + j, by omega⟩))
      (raisePoint r (c i) (r.prism.diagram.map htake (t ∘ Fin.castLE i.isLt.le, y)))
  generalize hT : cellTimes (vertex a₀) c t = T at hsx hti
  generalize hT2 : cellTimes (c i) (fun j : Fin (m - (i + 1)) => c ⟨i + 1 + j, by omega⟩)
    (fun j => t ⟨i + 1 + j, by omega⟩) = T2
  have hTi : T (c i) = 0 := by rw [← hT, cellTimes_apply hc, ht]
  have hT2i : T2 (c i) = 0 := by rw [← hT2, cellTimes_top]
  have hdrop : ∀ {b : CubeVertex n}, c i = upper b ∨ c i = lower b → ∀ e, e < upper b →
      raiseTimes u T e = raiseTimes u T2 e := fun hb e he => by
    rw [← hT, ← hT2]
    exact raiseTimes_drop hc t i ht u hb he
  have hsupp : ∀ v, ∀ b : Bool, T (vertex (Fin.cons b v)) ≠ 1 → v ≠ Fin.tail a₀ →
      vertex (Fin.cons b v) ∈ range c := fun v b h hv => by
    by_contra hn
    refine h (hT ▸ cellTimes_of_notMem t (fun he => hv ?_) fun j hj => hn ⟨j, hj⟩)
    simpa using congrArg Fin.tail (Option.some.inj (he : vertex (Fin.cons b v) = vertex a₀))
  have hd' : IsListIn (· < c i) fun l : Fin (m - (i + 1)) => c ⟨i + 1 + l, by omega⟩ :=
    ⟨fun l => hc.2 i _ (by simp only [Fin.lt_def]; omega),
      fun l l' h => hc.2 _ _ (by simp only [Fin.lt_def] at h ⊢; omega)⟩
  obtain ⟨md, cd, hcd, hsd⟩ := exists_support u hd' fun j => t ⟨i + 1 + j, by omega⟩
  rw [hT2] at hsd
  generalize hz : c i = z at htake hTi hT2i hdrop hcd hsd
  rcases exists_vertex_or_star z with ⟨w, rfl⟩ | rfl
  swap
  · -- towards the added object
    refine Eq.trans ?_ (pointAt_base (E := r.prism.diagram) star _).symm
    have h0 : raiseTimes u T star = 0 := by
      rw [raiseTimes_star, show T star = 0 from hTi]
      exact min_eq_left unitInterval.nonneg'
    obtain ⟨l, hl⟩ := hsx star (star_lt_upper _) (by rw [h0]; exact zero_ne_one)
    refine (pointAt_zero (E := r.prism.diagram) hcx (raiseTimes u T) hsx l
      (by rw [hl]; exact h0) y).trans ?_
    generalize ChainBelow.isChainBetween_take ⟨upper (Fin.tail a₀), mx, cx, hcx⟩ l = hl'
    revert hl'
    show ∀ hl' : IsChainBetween (upper (Fin.tail a₀)) (cx ∘ Fin.castLE l.isLt.le) (cx l),
      r.prism.diagram.pointAt (cx l) _ (r.prism.diagram.map hl' (_, y)) = _
    rw [hl]
    exact fun _ => pointAt_base star _
  have hzb : vertex w = upper (Fin.tail w) ∨ vertex w = lower (Fin.tail w) := by
    cases h : w 0
    · exact .inr (congrArg vertex (by rw [← h, Fin.cons_self_tail]))
    · exact .inl (congrArg vertex (by rw [← h, Fin.cons_self_tail]))
  have hba : Fin.tail w ≤ Fin.tail a₀ := tail_le_tail (vertex_le_vertex.1 (hz ▸ (hc.1 i).le))
  have hy : r.prism.diagram.map htake (t ∘ Fin.castLE i.isLt.le, y) =
      edgeMap r (pairTimes T) (Fin.tail a₀) (Fin.tail w) y := by
    rw [hti]
    exact map_take r hc i hz T (fun v _ h₂ => ⟨fun h => hsupp v true h h₂.ne,
      fun h => hsupp v false h h₂.ne⟩) htake y
  show _ = r.prism.diagram.pointAt (upper (Fin.tail w)) (raiseTimes u T2)
    (r.prism.diagram.map htake (t ∘ Fin.castLE i.isLt.le, y))
  rw [hy]
  clear hy
  rcases hba.eq_or_lt with hab | hab
  · -- the two copies of one vertex
    change SphereWedge k (F.obj (Fin.tail a₀)) at y
    revert y
    rw [← hab]
    intro y
    exact (pointAt_congr (hdrop hzb) y).trans
      (congrArg (r.prism.diagram.pointAt (upper (Fin.tail w)) _) (edgeMap_self r _ _ y).symm)
  have hlt : ∀ e, e = upper (Fin.tail w) ∨ e = lower (Fin.tail w) → e < upper (Fin.tail a₀) := by
    rintro e (rfl | rfl)
    · exact lt_of_le_of_ne (upper_le_upper.2 hab.le) fun h => hab.ne (upper_injective h)
    · exact lt_of_le_of_ne (lower_le_upper.2 hab.le) lower_ne_upper
  by_cases hup : raiseTimes u T (upper (Fin.tail w)) = 0
  · refine (pointAt_upper_zero r _ hcx hsx (hlt _ (.inl rfl)) hup y).trans ?_
    rw [pairTimes_raiseTimes]
    exact pointAt_congr (hdrop hzb) _
  rcases hzb with hzb | hzb
  · exact absurd (le_antisymm ((raiseTimes_upper u T _).le.trans
      ((min_le_left _ _).trans_eq ((congrArg T hzb).symm.trans hTi))) unitInterval.nonneg') hup
  have hlow0 : toTime (2 * vertexProgress (Fin.tail w) u - 1) = 0 := by
    refine toTime_of_nonpos ?_
    by_contra hle
    refine hup (le_antisymm ((raiseTimes_upper u T _).le.trans ((min_le_right _ _).trans ?_))
      unitInterval.nonneg')
    rw [(congrArg T hzb).symm.trans hTi, toTime_of_nonpos (by linarith)]
    exact max_le le_rfl le_rfl
  have hlow : ∀ S : CubePlus (n + 1) → I, S (lower (Fin.tail w)) = 0 →
      raiseTimes u S (lower (Fin.tail w)) = 0 := fun S hS => by
    rw [raiseTimes_lower, hS, hlow0, max_self]
  refine (pointAt_upper_zero r _ hcx hsx (hlt _ (.inr rfl))
    (hlow T ((congrArg T hzb).symm.trans hTi)) y).trans ?_
  rw [hzb] at hcd hsd
  refine Eq.trans ?_ (pointAt_upper_zero r _ hcd hsd
    (lt_of_le_of_ne (lower_le_upper.2 le_rfl) lower_ne_upper)
    (hlow T2 ((congrArg T2 hzb).symm.trans hT2i)) _).symm
  rw [pairTimes_raiseTimes]
  exact (pointAt_congr (x := lower (Fin.tail w)) (fun e he => hdrop (.inr hzb) e
    (he.trans_le (lower_le_upper.2 le_rfl))) _).trans
    (congrArg (r.prism.diagram.pointAt (lower (Fin.tail w)) _) (edgeMap_self r _ _ _).symm)

/-- At time zero nothing is raised. -/
theorem raised_start (C : ChainBelow (CubePlus (n + 1)))
    (z : (Fin C.length → I) × r.prism.diagram.space C.top) :
    raised r C 0 z = r.prism.diagram.cellClass C z := by
  obtain ⟨x, m, c, hc⟩ := C
  obtain ⟨t, y⟩ := z
  change Fin m → I at t
  have hid : ∀ T : CubePlus (n + 1) → I, raiseTimes 0 T = T := fun T => by
    funext e
    rcases exists_upper_or_lower e with ⟨v, rfl⟩ | ⟨v, rfl⟩ | rfl
    · rw [raiseTimes_upper, vertexProgress,
        progress_zero (by have := ones_le v; rify at this; linarith),
        toTime_of_one_le (by norm_num), max_eq_right unitInterval.le_one',
        min_eq_left unitInterval.le_one']
    · rw [raiseTimes_lower, vertexProgress,
        progress_zero (by have := ones_le v; rify at this; linarith),
        toTime_of_nonpos (by norm_num), max_eq_left unitInterval.nonneg']
    · rw [raiseTimes_star, progress_zero (by positivity), toTime_of_one_le (by norm_num),
        min_eq_left unitInterval.le_one']
  have hcell : r.prism.diagram.pointAt x (cellTimes x c t) y =
      r.prism.diagram.cellClass ⟨x, m, c, hc⟩ (t, y) := by
    rw [pointAt_eq hc _ fun e he h => ?_,
      show cellTimes x c t ∘ c = t from funext (cellTimes_apply hc t)]
    by_contra hn
    exact h (cellTimes_of_notMem t he.ne fun j hj => hn ⟨j, hj⟩)
  show r.prism.diagram.pointAt (raise x) (raiseTimes 0 (cellTimes x c t)) (raisePoint r x y) = _
  refine Eq.trans ?_ hcell
  rw [hid]
  rcases exists_vertex_or_star x with ⟨w, rfl⟩ | rfl
  swap
  · rfl
  obtain ⟨b, v, rfl⟩ : ∃ b v, Fin.cons b v = w := ⟨w 0, Fin.tail w, Fin.cons_self_tail w⟩
  cases b
  swap
  · rfl
  obtain ⟨m', c', hc', hs'⟩ := exists_support 0 hc t
  rw [hid] at hs'
  refine (pointAt_upper_zero r _ hc' hs' (lt_of_le_of_ne (lower_le_upper.2 le_rfl) lower_ne_upper)
    (cellTimes_top _ c t) y).trans ?_
  exact congrArg (r.prism.diagram.pointAt (lower v) _) (edgeMap_self r _ _ y)

/-- At time one every point is at the base point. -/
theorem raised_end (C : ChainBelow (CubePlus (n + 1)))
    (z : (Fin C.length → I) × r.prism.diagram.space C.top) :
    raised r C 1 z = Hocolim.basePoint r.prism.diagram := by
  obtain ⟨x, m, c, hc⟩ := C
  obtain ⟨t, y⟩ := z
  rcases exists_vertex_or_star x with ⟨w, rfl⟩ | rfl
  swap
  · exact pointAt_base star _
  obtain ⟨m', c', hc', hs'⟩ := exists_support 1 hc t
  have h0 : raiseTimes 1 (cellTimes (vertex w) c t) star = 0 := by
    rw [raiseTimes_star, progress_one le_rfl, sub_self, toTime_of_nonpos le_rfl]
    exact min_eq_right unitInterval.nonneg'
  obtain ⟨l, hl⟩ := hs' star (star_lt_upper _) (by rw [h0]; exact zero_ne_one)
  refine (pointAt_zero (E := r.prism.diagram) hc' _ hs' l (by rw [hl]; exact h0)
    (raisePoint r (vertex w) y)).trans ?_
  generalize ChainBelow.isChainBetween_take ⟨raise (vertex w), m', c', hc'⟩ l = hl'
  revert hl'
  show ∀ hl' : IsChainBetween (raise (vertex w)) (c' ∘ Fin.castLE l.isLt.le) (c' l),
    r.prism.diagram.pointAt (c' l) _ (r.prism.diagram.map hl' (_, y)) = _
  rw [hl]
  exact fun _ => pointAt_base star _

/-- Base points stay at the base point. -/
theorem raised_base (C : ChainBelow (CubePlus (n + 1))) (u : I) (t : Fin C.length → I) :
    raised r C u (t, r.prism.diagram.base C.top) = Hocolim.basePoint r.prism.diagram := by
  obtain ⟨x, m, c, hc⟩ := C
  rcases exists_vertex_or_star x with ⟨w, rfl⟩ | rfl
  · exact pointAt_base (E := r.prism.diagram) (upper (Fin.tail w)) _
  · exact pointAt_base (E := r.prism.diagram) star _

end Prism

/-- The realisation of the prism on a refinement is based contractible. -/
theorem SpatialRefinement.isBasedContractible_prism_realization {n k : ℕ}
    {F : BurnsideCubeFunctor n} (r : SpatialRefinement F k) :
    IsBasedContractible (Hocolim.basePoint r.prism.diagram) := by
  let Φ : CellFun r.prism.diagram C(I, r.prism.diagram.Hocolim) := fun C =>
    ContinuousMap.curry ⟨fun q => Prism.raised r C q.2 q.1,
      (Prism.continuous_raised r C).comp (continuous_snd.prodMk continuous_fst)⟩
  have hglue : ∀ M, IsGluedBelow Φ M := fun M =>
    ⟨fun x m c h₁ h₂ i t y _ ht => ContinuousMap.ext fun u =>
      Prism.raised_one r u x c ⟨h₁, h₂⟩ i t ht y,
    fun C i t y _ ht => ContinuousMap.ext fun u => Prism.raised_zero r u C i t ht y⟩
  obtain ⟨ψ, hψ, hψ₀⟩ := exists_lift hglue (.const I (Hocolim.basePoint r.prism.diagram))
    fun C t => ContinuousMap.ext fun u => Prism.raised_base r C u t
  refine homotopicRel_of_paths ψ
    (congrFun (ext_cellClass (f := fun x => ψ x 0) (g := id) (fun C z => ?_) ?_))
    (congrFun (ext_cellClass (f := fun x => ψ x 1)
      (g := fun _ => Hocolim.basePoint r.prism.diagram) (fun C z => ?_) ?_)) ?_
  · show ψ (r.prism.diagram.cellClass C z) 0 = _
    rw [hψ]
    exact Prism.raised_start r C z
  · show ψ (Hocolim.basePoint _) 0 = _
    rw [hψ₀]
    rfl
  · show ψ (r.prism.diagram.cellClass C z) 1 = _
    rw [hψ]
    exact Prism.raised_end r C z
  · show ψ (Hocolim.basePoint _) 1 = _
    rw [hψ₀]
    rfl
  · intro u
    rw [hψ₀]
    rfl

end Canon.LinkHomology

end
