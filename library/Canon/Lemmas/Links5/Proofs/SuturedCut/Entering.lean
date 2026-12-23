/-
The part above the new sutures is entered by flows that rise across them.
-/
import Canon.Lemmas.Links5.Proofs.SuturedCut.Matching
import Canon.Lemmas.Links5.Proofs.SuturedCut.Picture
import Mathlib.Topology.Order.IntermediateValue

/-!
# Flows that enter the part above the new sutures

A flow on the edge of a cut enters the part that becomes `R₊` if the function along the sutures
rises at its boundary and the sheet is crossed in the positive direction.

## Main definitions

* `Links5.SuturedCut.IsRising`: a function that rises along a flow at a point.
* `Links5.SuturedCut.closedUpper`: the closure of the part that becomes `R₊`.

## Main results

* `Links5.SuturedCut.isEntered_upper`
-/

open Set Function Filter Topology

noncomputable section

namespace Links5.SuturedCut

variable {X : Type*} [TopologicalSpace X] {Φ : Flow ℝ X} {A U : Set X} {f s u g : X → ℝ} {x x' : X}
  {a c ε δ : ℝ}

/-- The function `f` rises along the flow at the point `x`. -/
def IsRising (Φ : Flow ℝ X) (f : X → ℝ) (x : X) : Prop :=
  (∀ᶠ t in 𝓝[>] (0 : ℝ), f x < f (Φ t x)) ∧ ∀ᶠ t in 𝓝[<] (0 : ℝ), f (Φ t x) < f x

theorem tendsto_flow (Φ : Flow ℝ X) (x : X) : Tendsto (fun t => Φ t x) (𝓝 0) (𝓝 x) := by
  have := (Φ.continuous continuous_id (continuous_const (y := x))).tendsto (0 : ℝ)
  rwa [id, Flow.map_zero_apply] at this

/-- A function that rises at a level passes it upwards. -/
theorem eventually_level (hf : Continuous f) (h : f x = c → IsRising Φ f x) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), c ≤ f x → c < f (Φ t x)) ∧
      ∀ᶠ t in 𝓝[<] (0 : ℝ), c ≤ f (Φ t x) → c < f x := by
  have ht : Tendsto (fun t => f (Φ t x)) (𝓝 0) (𝓝 (f x)) := (hf.tendsto x).comp (tendsto_flow Φ x)
  rcases lt_trichotomy (f x) c with h1 | h1 | h1
  · exact ⟨.of_forall fun t h2 => absurd h2 h1.not_ge,
      ((ht.eventually (gt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds).mono
        fun t h2 h3 => absurd h3 h2.not_ge⟩
  · exact ⟨(h h1).1.mono fun t h2 _ => h1 ▸ h2, (h h1).2.mono fun t h2 h3 => h3.trans_lt h2⟩
  · exact ⟨((ht.eventually (lt_mem_nhds h1)).filter_mono nhdsWithin_le_nhds).mono fun t h2 _ => h2,
      .of_forall fun t _ => h1⟩

/-- A set is entered if no orbit leaves it and none comes from it at the points off its open
part. -/
theorem IsEntered.of_eventually (hA : IsClosed A) (hU : IsOpen U) (hUA : U ⊆ A)
    (h1 : ∀ x ∈ A, ∀ᶠ t in 𝓝[>] (0 : ℝ), Φ t x ∈ A)
    (h2 : ∀ x ∉ U, ∀ᶠ t in 𝓝[<] (0 : ℝ), Φ t x ∉ A) : IsEntered Φ A U := by
  have h3 : ∀ x ∈ A, ∀ t ≥ 0, Φ t x ∈ A := fun x hx t ht => by
    refine IsClosed.Icc_subset_of_forall_mem_nhdsWithin (s := {r | Φ r x ∈ A}) (a := 0)
      ((hA.preimage (Φ.continuous continuous_id continuous_const)).inter isClosed_Icc)
      (by simpa using hx) (fun r hr => ?_) (right_mem_Icc.2 ht)
    have h4 : Tendsto (fun r' => r' - r) (𝓝[>] r) (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.2 ⟨tendsto_nhdsWithin_of_tendsto_nhds (by
        simpa using (continuous_sub_right r).tendsto r), by
        filter_upwards [self_mem_nhdsWithin] with r' hr' using sub_pos.2 (mem_Ioi.1 hr')⟩
    filter_upwards [h4.eventually (h1 _ hr.1)] with r' hr'
    rwa [← Flow.map_add, sub_add_cancel] at hr'
  refine ⟨hA, hU, hUA, fun x hx t ht => ?_⟩
  by_contra hn
  have h4 : ∀ᶠ r in 𝓝[<] (0 : ℝ), -t < r :=
    (lt_mem_nhds (neg_lt_zero.2 ht)).filter_mono nhdsWithin_le_nhds
  obtain ⟨r, hr, hr'⟩ := ((h2 _ hn).and h4).exists
  refine hr ?_
  rw [← Flow.map_add]
  exact h3 x hx _ (by linarith)

/-- The part above a level is entered if the function rises at the level. -/
theorem isEntered_level (hf : Continuous f) (h : ∀ x, f x = c → IsRising Φ f x) :
    IsEntered Φ {x | c ≤ f x} {x | c < f x} :=
  .of_eventually (isClosed_le continuous_const hf) (isOpen_lt continuous_const hf)
    (fun _ (hx : c < _) => hx.le)
    (fun x hx => (eventually_level hf (h x)).1.mono fun _ ht => (ht hx).le)
    fun x hx => (eventually_level hf (h x)).2.mono fun _ ht ht' => hx (ht ht')

/-- If a function rises along the flow, then its negative rises along the reversed flow. -/
theorem IsRising.reverse (h : IsRising Φ f x) : IsRising Φ.reverse (fun y => -f y) x := by
  have h1 : Tendsto (fun t : ℝ => -t) (𝓝[>] 0) (𝓝[<] 0) := by
    simpa using tendsto_neg_nhdsGT (a := (0 : ℝ))
  have h2 : Tendsto (fun t : ℝ => -t) (𝓝[<] 0) (𝓝[>] 0) := by
    simpa using tendsto_neg_nhdsLT (a := (0 : ℝ))
  exact ⟨(h1.eventually h.2).mono fun _ ht => neg_lt_neg ht,
    (h2.eventually h.1).mono fun _ ht => neg_lt_neg ht⟩

/-- For the reversed flow the complements are entered. -/
theorem IsEntered.compl (h : IsEntered Φ.reverse A U) : IsEntered Φ Uᶜ Aᶜ where
  isClosed := h.isOpen.isClosed_compl
  isOpen := h.isClosed.isOpen_compl
  subset := compl_subset_compl.2 h.subset
  flow_mem x hx t ht hxA := hx <| by
    have := h.flow_mem _ hxA t ht
    rwa [Flow.reverse_apply, ← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at this

/-- With the height `s` along the sutures, the side `u` of the sheet and the gauge `g`, the closure
of the part of the edge that becomes `R₊`. -/
def closedUpper (s u g : X → ℝ) (a ε δ : ℝ) : Set X :=
  {x | δ ≤ s x ∧ (u x ≤ 0 ∨ 4 * ε ≤ a * g x) ∨
    u x ≤ 0 ∧ a * g x ≤ ε ∧ (-δ ≤ s x ∨ 4 * a * g x ≤ ε)}

/-- The point `x'` is above the point `x`: past the levels that bound the part `R₊`. -/
def IsAbove (s u g : X → ℝ) (a ε δ : ℝ) (x x' : X) : Prop :=
  (δ ≤ s x → δ < s x') ∧ (-δ ≤ s x → -δ < s x') ∧
    (u x < 0 ∧ u x' < 0 ∧ (a * g x ≤ ε → a * g x' < ε) ∧ (4 * a * g x ≤ ε → 4 * a * g x' < ε) ∨
      0 < u x ∧ 0 < u x' ∧ (4 * ε ≤ a * g x → 4 * ε < a * g x') ∨
      4 * ε < a * g x ∧ 4 * ε < a * g x')

omit [TopologicalSpace X] in
/-- Points above those of the closure are in the open part. -/
theorem IsAbove.mem_upper (h : IsAbove s u g a ε δ x x') (hε : 0 < ε)
    (hx : x ∈ closedUpper s u g a ε δ) : x' ∈ upper s u g a ε δ := by
  obtain ⟨h1, h2, h3⟩ := h
  rcases h3 with ⟨h3, h4, h5, h6⟩ | ⟨h3, h4, h5⟩ | ⟨h3, h4⟩ <;>
    rcases hx with ⟨h7, h8⟩ | ⟨h7, h8, h9⟩
  · exact Or.inl ⟨h1 h7, fun h => h.1.not_gt h4⟩
  · exact Or.inr ⟨h4, h5 h8, h9.imp h2 h6⟩
  · exact Or.inl ⟨h1 h7, fun h => h.2.not_gt (h5 (h8.resolve_left h3.not_ge))⟩
  · exact absurd h7 h3.not_ge
  · exact Or.inl ⟨h1 h7, fun h => h.2.not_gt h4⟩
  · linarith

/-- Away from the top of the sheet the orbits go up. -/
theorem eventually_isAbove (hs : Continuous s) (hu : Continuous u) (hg : Continuous g)
    (hε : 0 < ε) (hδ : 0 < δ) (h0 : u x = 0 → 4 * ε < a * g x) (hsr : |s x| = δ → IsRising Φ s x)
    (hur : a * g x ≤ 4 * ε →
      (u x < 0 → IsRising Φ (fun y => -(a * g y)) x) ∧
        (0 < u x → IsRising Φ (fun y => a * g y) x)) :
    (∀ᶠ t in 𝓝[>] (0 : ℝ), IsAbove s u g a ε δ x (Φ t x)) ∧
      ∀ᶠ t in 𝓝[<] (0 : ℝ), IsAbove s u g a ε δ (Φ t x) x := by
  have hq : Continuous fun x => a * g x := continuous_const.mul hg
  have hev : ∀ {p : X → Prop}, (∀ᶠ y in 𝓝 x, p y) →
      (∀ᶠ t in 𝓝[>] (0 : ℝ), p (Φ t x)) ∧ ∀ᶠ t in 𝓝[<] (0 : ℝ), p (Φ t x) := fun h =>
    ⟨((tendsto_flow Φ x).eventually h).filter_mono nhdsWithin_le_nhds,
      ((tendsto_flow Φ x).eventually h).filter_mono nhdsWithin_le_nhds⟩
  have h1 := eventually_level (c := δ) hs fun h => hsr (by rw [h, abs_of_pos hδ])
  have h2 := eventually_level (c := -δ) hs fun h => hsr (by rw [h, abs_neg, abs_of_pos hδ])
  rcases lt_trichotomy (u x) 0 with h | h | h
  · have h3 := hev (hu.continuousAt.eventually (gt_mem_nhds h))
    have h4 := eventually_level (f := fun y => -(a * g y)) (c := -ε) hq.neg
      fun h' => (hur (by linarith)).1 h
    have h5 := eventually_level (f := fun y => -(a * g y)) (c := -(ε / 4)) hq.neg
      fun h' => (hur (by linarith)).1 h
    constructor
    · filter_upwards [h1.1, h2.1, h3.1, h4.1, h5.1] with t t1 t2 t3 t4 t5
      exact ⟨t1, t2, Or.inl ⟨h, t3, fun h' => by linarith [t4 (by linarith)],
        fun h' => by linarith [t5 (by linarith)]⟩⟩
    · filter_upwards [h1.2, h2.2, h3.2, h4.2, h5.2] with t t1 t2 t3 t4 t5
      exact ⟨t1, t2, Or.inl ⟨t3, h, fun h' => by linarith [t4 (by linarith)],
        fun h' => by linarith [t5 (by linarith)]⟩⟩
  · have h3 := hev (hq.continuousAt.eventually (lt_mem_nhds (h0 h)))
    constructor
    · filter_upwards [h1.1, h2.1, h3.1] with t t1 t2 t3
      exact ⟨t1, t2, Or.inr (Or.inr ⟨h0 h, t3⟩)⟩
    · filter_upwards [h1.2, h2.2, h3.2] with t t1 t2 t3
      exact ⟨t1, t2, Or.inr (Or.inr ⟨t3, h0 h⟩)⟩
  · have h3 := hev (hu.continuousAt.eventually (lt_mem_nhds h))
    have h4 := eventually_level (c := 4 * ε) hq fun h' => (hur h'.le).2 h
    constructor
    · filter_upwards [h1.1, h2.1, h3.1, h4.1] with t t1 t2 t3 t4
      exact ⟨t1, t2, Or.inr (Or.inl ⟨h, t3, t4⟩)⟩
    · filter_upwards [h1.2, h2.2, h3.2, h4.2] with t t1 t2 t3 t4
      exact ⟨t1, t2, Or.inr (Or.inl ⟨t3, h, t4⟩)⟩

/-- **The part `R₊` is entered** by a flow along which, away from the top of the sheet, the function
`s` rises at the levels `±δ` and the sheet is crossed upwards. -/
theorem isEntered_upper (hs : Continuous s) (hu : Continuous u) (hg : Continuous g) (hε : 0 < ε)
    (hδ : 0 < δ) (h0 : ∀ x, u x = 0 → 4 * ε < a * g x)
    (hsr : ∀ x, ε ≤ 4 * a * g x → |s x| = δ → IsRising Φ s x)
    (hur : ∀ x, ε ≤ 4 * a * g x → a * g x ≤ 4 * ε →
      (u x < 0 → IsRising Φ (fun y => -(a * g y)) x) ∧
        (0 < u x → IsRising Φ (fun y => a * g y) x)) :
    IsEntered Φ (closedUpper s u g a ε δ) (upper s u g a ε δ) := by
  have hq : Continuous fun x => a * g x := continuous_const.mul hg
  have hq' : Continuous fun x => 4 * a * g x := continuous_const.mul hg
  have hA : IsClosed (closedUpper s u g a ε δ) :=
    ((isClosed_le continuous_const hs).inter ((isClosed_le hu continuous_const).union
      (isClosed_le continuous_const hq))).union ((isClosed_le hu continuous_const).inter
        ((isClosed_le hq continuous_const).inter ((isClosed_le continuous_const hs).union
          (isClosed_le hq' continuous_const))))
  have hU : IsOpen (upper s u g a ε δ) := by
    have h1 : upper s u g a ε δ = {x | δ < s x ∧ (u x < 0 ∨ 4 * ε < a * g x) ∨
        u x < 0 ∧ a * g x < ε ∧ (-δ < s x ∨ 4 * a * g x < ε)} := by
      ext x
      refine or_congr (and_congr_right fun _ => ?_) .rfl
      rw [not_and_or, not_lt, not_le]
      refine ⟨fun h => ?_, fun h => h.imp_left le_of_lt⟩
      rcases h with h | h
      · exact h.lt_or_eq.imp_right (h0 x)
      · exact Or.inr h
    rw [h1]
    exact ((isOpen_lt continuous_const hs).inter ((isOpen_lt hu continuous_const).union
      (isOpen_lt continuous_const hq))).union ((isOpen_lt hu continuous_const).inter
        ((isOpen_lt hq continuous_const).inter ((isOpen_lt continuous_const hs).union
          (isOpen_lt hq' continuous_const))))
  have hUA : upper s u g a ε δ ⊆ closedUpper s u g a ε δ := fun x hx => by
    refine hx.imp (fun h => ⟨h.1.le, ?_⟩) fun h => ⟨h.1.le, h.2.1.le, h.2.2.imp le_of_lt le_of_lt⟩
    rw [← not_lt, ← not_lt, ← not_and_or]
    exact fun h' => h.2 ⟨h'.1, h'.2.le⟩
  have hhigh : ∀ x, ¬ ε ≤ 4 * a * g x → x ∈ upper s u g a ε δ ∨ x ∉ closedUpper s u g a ε δ := by
    intro x hx
    rcases lt_trichotomy (u x) 0 with h | h | h
    · exact Or.inl (Or.inr ⟨h, by linarith, Or.inr (not_le.1 hx)⟩)
    · linarith [h0 x h]
    · refine Or.inr ?_
      rintro (⟨-, h1 | h1⟩ | h1)
      exacts [h1.not_gt h, by linarith, h1.1.not_gt h]
  refine .of_eventually hA hU hUA (fun x hx => ?_) fun x hx => ?_
  · by_cases h : ε ≤ 4 * a * g x
    · exact (eventually_isAbove hs hu hg hε hδ (h0 x) (hsr x h) (hur x h)).1.mono fun t ht =>
        hUA (ht.mem_upper hε hx)
    · exact ((tendsto_flow Φ x).eventually (hU.mem_nhds ((hhigh x h).resolve_right
        (not_not.2 hx)))).filter_mono nhdsWithin_le_nhds |>.mono fun t ht => hUA ht
  · by_cases h : ε ≤ 4 * a * g x
    · exact (eventually_isAbove hs hu hg hε hδ (h0 x) (hsr x h) (hur x h)).2.mono fun t ht ht' =>
        hx (ht.mem_upper hε ht')
    · exact ((tendsto_flow Φ x).eventually (hA.isOpen_compl.mem_nhds ((hhigh x h).resolve_left
        hx))).filter_mono nhdsWithin_le_nhds

omit [TopologicalSpace X] in
/-- The closures of the two parts `R₊` and `R₋` are disjoint. -/
theorem closedUpper_disjoint (hε : 0 < ε) (hδ : 0 < δ) (h0 : ∀ x, u x = 0 → 4 * ε < a * g x) :
    Disjoint (closedUpper s u g a ε δ)
      (closedUpper (fun x => -s x) (fun x => -u x) g a ε δ) := by
  refine disjoint_left.2 fun x hx hx' => ?_
  have h1 : u x = 0 → 4 * ε < a * g x := h0 x
  rcases hx with ⟨h2, h3⟩ | ⟨h2, h3, -⟩ <;> rcases hx' with ⟨h4, h5⟩ | ⟨h4, h5, -⟩
  · linarith
  · rcases h3 with h3 | h3 <;> linarith [h1 (by linarith)]
  · rcases h5 with h5 | h5 <;> linarith [h1 (by linarith)]
  · linarith [h1 (by linarith)]

end Links5.SuturedCut

end
