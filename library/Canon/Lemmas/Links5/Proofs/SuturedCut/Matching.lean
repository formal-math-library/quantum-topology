/-
Isotopies along the orbits of a flow that match sets which it enters.
-/
import Mathlib.Dynamics.Flow
import Mathlib.Topology.UnitInterval

/-!
# Matching sets that a flow enters

A flow enters a closed set when no orbit leaves it and none stays on its frontier.  Two nested pairs
of such sets are matched by an isotopy along the orbits, if the orbits pass from the larger sets
into the smaller ones in bounded time.

The orbits that enter one of the four sets enter all of them, and the times of entry are continuous
functions.  Along each of these orbits the isotopy is a piecewise linear change of time, which
carries the times of entry into the first pair to those into the second.

## Main definitions

* `Links5.SuturedCut.IsEntered`
* `Links5.SuturedCut.entry`: the time of entry.

## Main results

* `Links5.SuturedCut.exists_matching`
-/

open Set Function Filter Topology

noncomputable section

namespace Links5.SuturedCut

section Stretch

/-- The part of the interval from `0` to `L` before `p`. -/
def clamp (L p : ℝ) : ℝ := max 0 (min p L)

theorem clamp_of_nonpos {L p : ℝ} (h : p ≤ 0) : clamp L p = 0 :=
  max_eq_left ((min_le_left _ _).trans h)

theorem clamp_of_le {L p : ℝ} (h : 0 ≤ p) (h' : p ≤ L) : clamp L p = p := by
  rw [clamp, min_eq_left h', max_eq_right h]

theorem clamp_of_ge {L p : ℝ} (h : 0 ≤ L) (h' : L ≤ p) : clamp L p = L := by
  rw [clamp, min_eq_right h', max_eq_right h]

theorem monotone_clamp (L : ℝ) : Monotone (clamp L) := fun _ _ h =>
  max_le_max le_rfl (min_le_min_right _ h)

theorem monotone_sub_clamp {L : ℝ} : Monotone fun p => p - clamp L p := fun p q h => by
  show p - clamp L p ≤ q - clamp L q
  have h1 : clamp L q ≤ clamp L p + (q - p) := by
    refine max_le (add_nonneg (le_max_left _ _) (sub_nonneg.2 h)) ?_
    have h2 : min q L ≤ min p L + (q - p) := by
      rcases le_total p L with hp | hp
      · rw [min_eq_left hp]; linarith [min_le_left q L]
      · rw [min_eq_right hp]; linarith [min_le_right q L]
    linarith [le_max_right 0 (min p L), show clamp L p = max 0 (min p L) from rfl]
  linarith

/-- The piecewise linear function that carries `0`, `β`, `α`, `R` to `0`, `β'`, `α'`, `R` and rests
outside. -/
def stretch (R β α β' α' p : ℝ) : ℝ :=
  p - clamp R p + β' / β * clamp β p + (α' - β') / (α - β) * clamp (α - β) (p - β) +
    (R - α') / (R - α) * clamp (R - α) (p - α)

variable {R β α β' α' p : ℝ}

theorem clamp_add (h0 : 0 < β) (h1 : β < α) (h2 : α < R) (p : ℝ) :
    clamp β p + clamp (α - β) (p - β) + clamp (R - α) (p - α) = clamp R p := by
  rcases le_total p β with h | h
  · rw [clamp_of_nonpos (sub_nonpos.2 h), clamp_of_nonpos (by linarith : p - α ≤ 0), add_zero,
      add_zero]
    rcases le_total p 0 with h' | h'
    · rw [clamp_of_nonpos h', clamp_of_nonpos h']
    · rw [clamp_of_le h' h, clamp_of_le h' (by linarith)]
  rw [clamp_of_ge h0.le h]
  rcases le_total p α with h' | h'
  · rw [clamp_of_nonpos (sub_nonpos.2 h'), clamp_of_le (sub_nonneg.2 h) (by linarith),
      clamp_of_le (h0.le.trans h) (by linarith)]
    ring
  rw [clamp_of_ge (by linarith) (by linarith : α - β ≤ p - β)]
  rcases le_total p R with h'' | h''
  · rw [clamp_of_le (sub_nonneg.2 h') (by linarith), clamp_of_le (h0.le.trans h) h'']
    ring
  · rw [clamp_of_ge (by linarith) (by linarith : R - α ≤ p - α), clamp_of_ge (by linarith) h'']
    ring

theorem stretch_of_nonpos (h0 : 0 < β) (h1 : β < α) (hp : p ≤ 0) :
    stretch R β α β' α' p = p := by
  rw [stretch, clamp_of_nonpos hp, clamp_of_nonpos hp, clamp_of_nonpos (by linarith),
    clamp_of_nonpos (by linarith)]
  ring

theorem stretch_of_ge (h0 : 0 < β) (h1 : β < α) (h2 : α < R) (hp : R ≤ p) :
    stretch R β α β' α' p = p := by
  have h3 : α - β ≠ 0 := by linarith
  have h4 : R - α ≠ 0 := by linarith
  rw [stretch, clamp_of_ge (by linarith) hp, clamp_of_ge h0.le (by linarith),
    clamp_of_ge (by linarith) (by linarith), clamp_of_ge (by linarith) (by linarith)]
  field_simp
  ring

theorem stretch_left (h0 : 0 < β) (h1 : β < α) (h2 : α < R) : stretch R β α β' α' β = β' := by
  rw [stretch, clamp_of_le h0.le (by linarith), clamp_of_le h0.le le_rfl,
    clamp_of_nonpos (by linarith), clamp_of_nonpos (by linarith)]
  field_simp
  ring

theorem stretch_right (h0 : 0 < β) (h1 : β < α) (h2 : α < R) : stretch R β α β' α' α = α' := by
  have h3 : α - β ≠ 0 := by linarith
  rw [stretch, clamp_of_le (by linarith) h2.le, clamp_of_ge h0.le h1.le,
    clamp_of_le (by linarith) le_rfl, clamp_of_nonpos (by linarith)]
  field_simp
  ring

theorem strictMono_stretch (h0 : 0 < β) (h1 : β < α) (h2 : α < R) (h0' : 0 < β') (h1' : β' < α')
    (h2' : α' < R) : StrictMono (stretch R β α β' α') := by
  intro p q h
  have e0 := monotone_sub_clamp (L := R) h.le
  have e1 := monotone_clamp β h.le
  have e2 := monotone_clamp (α - β) (sub_le_sub_right h.le β)
  have e3 := monotone_clamp (R - α) (sub_le_sub_right h.le α)
  have c1 : 0 < β' / β := div_pos h0' h0
  have c2 : 0 < (α' - β') / (α - β) := div_pos (sub_pos.2 h1') (sub_pos.2 h1)
  have c3 : 0 < (R - α') / (R - α) := div_pos (sub_pos.2 h2') (sub_pos.2 h2)
  have hp := clamp_add h0 h1 h2 p
  have hq := clamp_add h0 h1 h2 q
  by_contra hn
  simp only [stretch, not_lt] at hn e0
  have k1 := mul_nonneg c1.le (sub_nonneg.2 e1)
  have k2 := mul_nonneg c2.le (sub_nonneg.2 e2)
  have k3 := mul_nonneg c3.le (sub_nonneg.2 e3)
  have z1 : β' / β * (clamp β q - clamp β p) = 0 := by linarith
  have z2 : (α' - β') / (α - β) * (clamp (α - β) (q - β) - clamp (α - β) (p - β)) = 0 := by linarith
  have z3 : (R - α') / (R - α) * (clamp (R - α) (q - α) - clamp (R - α) (p - α)) = 0 := by linarith
  have y1 := (mul_eq_zero.1 z1).resolve_left c1.ne'
  have y2 := (mul_eq_zero.1 z2).resolve_left c2.ne'
  have y3 := (mul_eq_zero.1 z3).resolve_left c3.ne'
  linarith

theorem continuousAt_clamp {X : Type*} [TopologicalSpace X] {L f : X → ℝ} {x : X}
    (hL : ContinuousAt L x) (hf : ContinuousAt f x) : ContinuousAt (fun y => clamp (L y) (f y)) x :=
  continuousAt_const.max (hf.min hL)

theorem continuousAt_stretch {X : Type*} [TopologicalSpace X] {β α β' α' f : X → ℝ} {x : X}
    (hβ : ContinuousAt β x) (hα : ContinuousAt α x) (hβ' : ContinuousAt β' x)
    (hα' : ContinuousAt α' x) (hf : ContinuousAt f x) (h0 : 0 < β x) (h1 : β x < α x)
    (h2 : α x < R) :
    ContinuousAt (fun y => stretch R (β y) (α y) (β' y) (α' y) (f y)) x :=
  (((hf.sub (continuousAt_clamp continuousAt_const hf)).add
    ((hβ'.div₀ hβ h0.ne').mul (continuousAt_clamp hβ hf))).add
    (((hα'.sub hβ').div₀ (hα.sub hβ) (sub_pos.2 h1).ne').mul
      (continuousAt_clamp (hα.sub hβ) (hf.sub hβ)))).add
    (((continuousAt_const.sub hα').div₀ (continuousAt_const.sub hα) (sub_pos.2 h2).ne').mul
      (continuousAt_clamp (continuousAt_const.sub hα) (hf.sub hα)))

end Stretch

variable {X : Type*} [TopologicalSpace X]

/-- The flow enters the closed set `A`, of which `U` is an open part: it carries `A` into `U` at
once. -/
structure IsEntered (Φ : Flow ℝ X) (A U : Set X) : Prop where
  isClosed : IsClosed A
  isOpen : IsOpen U
  subset : U ⊆ A
  flow_mem : ∀ x ∈ A, ∀ t > 0, Φ t x ∈ U

/-- The orbit of `x` is outside `A` at some time, and in `A` at another. -/
def Crosses (Φ : Flow ℝ X) (A : Set X) (x : X) : Prop :=
  (∃ t, Φ t x ∈ A) ∧ ∃ t, Φ t x ∉ A

/-- The time at which the orbit of `x` enters `A`. -/
def entry (Φ : Flow ℝ X) (A : Set X) (x : X) : ℝ := sInf {t | Φ t x ∈ A}

variable {Φ : Flow ℝ X} {A U B V : Set X} {x : X} {s t T : ℝ}

theorem crosses_flow_iff : Crosses Φ A (Φ s x) ↔ Crosses Φ A x := by
  simp only [Crosses, ← Flow.map_add]
  exact and_congr ⟨fun ⟨t, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - s, by rwa [sub_add_cancel]⟩⟩
    ⟨fun ⟨t, h⟩ => ⟨_, h⟩, fun ⟨t, h⟩ => ⟨t - s, by rwa [sub_add_cancel]⟩⟩

/-- An orbit that crosses a set crosses every other one, if the orbits pass between the two sets in
bounded time. -/
theorem Crosses.of_flow_mem (h : Crosses Φ A x) (hAB : ∀ x ∈ A, Φ T x ∈ B)
    (hBA : ∀ x ∈ B, Φ T x ∈ A) : Crosses Φ B x := by
  obtain ⟨⟨a, ha⟩, b, hb⟩ := h
  refine ⟨⟨T + a, ?_⟩, b - T, fun h => hb ?_⟩
  · rw [Flow.map_add]
    exact hAB _ ha
  · rw [show b = T + (b - T) by ring, Flow.map_add]
    exact hBA _ h

namespace IsEntered

theorem mem_of_lt (h : IsEntered Φ A U) (hs : Φ s x ∈ A) (hst : s < t) : Φ t x ∈ U := by
  have := h.flow_mem _ hs (t - s) (sub_pos.2 hst)
  rwa [← Flow.map_add, sub_add_cancel] at this

theorem entry_le_iff (h : IsEntered Φ A U) (hx : Crosses Φ A x) : entry Φ A x ≤ t ↔ Φ t x ∈ A := by
  obtain ⟨ha, b, hb⟩ := hx
  have hbdd : BddBelow {t | Φ t x ∈ A} :=
    ⟨b, fun t ht => not_lt.1 fun hlt => hb (h.subset (h.mem_of_lt ht hlt))⟩
  have hmem : Φ (entry Φ A x) x ∈ A :=
    (h.isClosed.preimage (Φ.continuous continuous_id continuous_const)).csInf_mem ha hbdd
  refine ⟨fun hle => ?_, fun ht => csInf_le hbdd ht⟩
  rcases hle.eq_or_lt with rfl | hlt
  exacts [hmem, h.subset (h.mem_of_lt hmem hlt)]

theorem entry_lt_iff (h : IsEntered Φ A U) (hx : Crosses Φ A x) : entry Φ A x < t ↔ Φ t x ∈ U := by
  refine ⟨h.mem_of_lt ((h.entry_le_iff hx).1 le_rfl), fun ht => ?_⟩
  have hev : ∀ᶠ s in 𝓝 t, Φ s x ∈ U :=
    (h.isOpen.preimage (Φ.continuous continuous_id continuous_const)).mem_nhds ht
  obtain ⟨s, hs, hst⟩ :=
    ((hev.filter_mono nhdsWithin_le_nhds).and (self_mem_nhdsWithin (s := Iio t))).exists
  exact ((h.entry_le_iff hx).2 (h.subset hs)).trans_lt hst

theorem entry_flow (h : IsEntered Φ A U) (hx : Crosses Φ A x) (s : ℝ) :
    entry Φ A (Φ s x) = entry Φ A x - s :=
  eq_of_forall_ge_iff fun t => by
    rw [h.entry_le_iff (crosses_flow_iff.2 hx), ← Flow.map_add, ← h.entry_le_iff hx,
      sub_le_iff_le_add]

theorem isOpen_crosses (h : IsEntered Φ A U) : IsOpen {x | Crosses Φ A x} := by
  have e : {x | Crosses Φ A x} = (⋃ t, Φ t ⁻¹' U) ∩ ⋃ t, Φ t ⁻¹' Aᶜ := by
    ext x
    simp only [Crosses, mem_ofPred_eq, mem_inter_iff, mem_iUnion, mem_preimage, mem_compl_iff]
    exact and_congr_left fun _ => ⟨fun ⟨t, ht⟩ => ⟨t + 1, h.mem_of_lt ht (lt_add_one t)⟩,
      fun ⟨t, ht⟩ => ⟨t, h.subset ht⟩⟩
  rw [e]
  exact (isOpen_iUnion fun t => h.isOpen.preimage (Φ.continuous_toFun t)).inter
    (isOpen_iUnion fun t => h.isClosed.isOpen_compl.preimage (Φ.continuous_toFun t))

theorem continuousAt_entry (h : IsEntered Φ A U) (hx : Crosses Φ A x) :
    ContinuousAt (entry Φ A) x := by
  have hev := h.isOpen_crosses.mem_nhds hx
  refine tendsto_order.2 ⟨fun a ha => ?_, fun a ha => ?_⟩
  · filter_upwards [hev, (h.isClosed.isOpen_compl.preimage (Φ.continuous_toFun a)).mem_nhds
      fun hm => ha.not_ge ((h.entry_le_iff hx).2 hm)] with y hy hy'
    exact not_le.1 fun hle => hy' ((h.entry_le_iff hy).1 hle)
  · filter_upwards [hev, (h.isOpen.preimage (Φ.continuous_toFun a)).mem_nhds
      ((h.entry_lt_iff hx).1 ha)] with y hy hy'
    exact (h.entry_lt_iff hy).2 hy'

end IsEntered

/-- An orbit that does not cross a set lies in it and in its open part, or in neither. -/
theorem IsEntered.mem_iff_exists (h : IsEntered Φ A U) (hx : ¬ Crosses Φ A x) :
    (x ∈ A ↔ ∃ t, Φ t x ∈ A) ∧ (x ∈ U ↔ ∃ t, Φ t x ∈ A) := by
  have h1 : (∃ t, Φ t x ∈ A) → x ∈ U := fun ht => by
    have h2 : Φ (-1) x ∈ A := by
      by_contra hn
      exact hx ⟨ht, -1, hn⟩
    simpa using h.mem_of_lt h2 neg_one_lt_zero
  exact ⟨⟨fun hA => ⟨0, by simpa using hA⟩, fun ht => h.subset (h1 ht)⟩,
    fun hU => ⟨0, by simpa using h.subset hU⟩, h1⟩

/-- If the orbits pass between two entered sets in bounded time, then those that do not cross them
are in both or in neither. -/
theorem IsEntered.mem_iff_of_not_crosses (hA : IsEntered Φ A U) (hB : IsEntered Φ B V)
    (hAB : ∀ x ∈ A, Φ T x ∈ B) (hBA : ∀ x ∈ B, Φ T x ∈ A) (hx : ¬ Crosses Φ A x) :
    (x ∈ B ↔ x ∈ A) ∧ (x ∈ V ↔ x ∈ U) := by
  have h1 := hA.mem_iff_exists hx
  have h2 := hB.mem_iff_exists fun h => hx (h.of_flow_mem hBA hAB)
  have e : (∃ t, Φ t x ∈ B) ↔ ∃ t, Φ t x ∈ A :=
    ⟨fun ⟨t, ht⟩ => ⟨T + t, Flow.map_add Φ T t x ▸ hBA _ ht⟩,
      fun ⟨t, ht⟩ => ⟨T + t, Flow.map_add Φ T t x ▸ hAB _ ht⟩⟩
  exact ⟨h2.1.trans (e.trans h1.1.symm), h2.2.trans (e.trans h1.2.symm)⟩

/-- The flow enters the sets `B 0` and `B 1`, and passes from them in the time `T` into the sets
`A 0` and `A 1`, which it enters later. -/
structure IsNested (Φ : Flow ℝ X) (A U B V : Fin 2 → Set X) (T : ℝ) : Prop where
  isEntered : ∀ i, IsEntered Φ (A i) (U i)
  isEntered_large : ∀ i, IsEntered Φ (B i) (V i)
  subset : ∀ i, A i ⊆ V i
  flow_mem : ∀ i j, ∀ x ∈ B i, Φ T x ∈ A j

/-- The time since one unit before the first entry into `B 0` or `B 1`. -/
def clock (Φ : Flow ℝ X) (B : Fin 2 → Set X) (x : X) : ℝ :=
  1 - min (entry Φ (B 0) x) (entry Φ (B 1) x)

/-- The change of time along the orbit of `x` that carries the entries into `B 0` and `A 0` to those
into `B 1` and `A 1`. -/
def retime (Φ : Flow ℝ X) (A B : Fin 2 → Set X) (T : ℝ) (x : X) : ℝ → ℝ :=
  stretch (T + 2) (entry Φ (B 0) x + clock Φ B x) (entry Φ (A 0) x + clock Φ B x)
    (entry Φ (B 1) x + clock Φ B x) (entry Φ (A 1) x + clock Φ B x)

open Classical in
/-- The time by which a point moves. -/
def delay (Φ : Flow ℝ X) (A B : Fin 2 → Set X) (T : ℝ) (x : X) : ℝ :=
  if Crosses Φ (A 0) x then retime Φ A B T x (clock Φ B x) - clock Φ B x else 0

namespace IsNested

variable {A U B V : Fin 2 → Set X} (h : IsNested Φ A U B V T)
include h

theorem subset_large (i : Fin 2) : A i ⊆ B i := (h.subset i).trans (h.isEntered_large i).subset

theorem crosses (hx : Crosses Φ (A 0) x) (i : Fin 2) : Crosses Φ (A i) x :=
  hx.of_flow_mem (fun x hx => h.flow_mem 0 i x (h.subset_large 0 hx))
    fun x hx => h.flow_mem i 0 x (h.subset_large i hx)

theorem crosses_large (hx : Crosses Φ (A 0) x) (i : Fin 2) : Crosses Φ (B i) x :=
  hx.of_flow_mem (fun x hx => h.subset_large i (h.flow_mem 0 i x (h.subset_large 0 hx)))
    fun x hx => h.flow_mem i 0 x hx

theorem entry_lt (hx : Crosses Φ (A 0) x) (i : Fin 2) : entry Φ (B i) x < entry Φ (A i) x :=
  ((h.isEntered_large i).entry_lt_iff (h.crosses_large hx i)).2
    (h.subset i (((h.isEntered i).entry_le_iff (h.crosses hx i)).1 le_rfl))

theorem entry_le (hx : Crosses Φ (A 0) x) (i j : Fin 2) :
    entry Φ (A j) x ≤ entry Φ (B i) x + T := by
  rw [(h.isEntered j).entry_le_iff (h.crosses hx j), add_comm, Flow.map_add]
  exact h.flow_mem i j _ (((h.isEntered_large i).entry_le_iff (h.crosses_large hx i)).1 le_rfl)

/-- On the clock the entries are in order between `0` and `T + 2`. -/
theorem entry_add_clock (hx : Crosses Φ (A 0) x) (i : Fin 2) :
    0 < entry Φ (B i) x + clock Φ B x ∧
      entry Φ (B i) x + clock Φ B x < entry Φ (A i) x + clock Φ B x ∧
      entry Φ (A i) x + clock Φ B x < T + 2 := by
  have hm : ∀ i, min (entry Φ (B 0) x) (entry Φ (B 1) x) ≤ entry Φ (B i) x :=
    Fin.forall_fin_two.2 ⟨min_le_left _ _, min_le_right _ _⟩
  refine ⟨?_, by linarith [h.entry_lt hx i], ?_⟩ <;> rw [clock]
  · linarith [hm i]
  · rcases min_choice (entry Φ (B 0) x) (entry Φ (B 1) x) with e | e <;> rw [e]
    exacts [by linarith [h.entry_le hx 0 i], by linarith [h.entry_le hx 1 i]]

theorem strictMono_retime (hx : Crosses Φ (A 0) x) : StrictMono (retime Φ A B T x) :=
  strictMono_stretch (h.entry_add_clock hx 0).1 (h.entry_add_clock hx 0).2.1
    (h.entry_add_clock hx 0).2.2 (h.entry_add_clock hx 1).1 (h.entry_add_clock hx 1).2.1
    (h.entry_add_clock hx 1).2.2

theorem retime_of_nonpos (hx : Crosses Φ (A 0) x) {q : ℝ} (hq : q ≤ 0) :
    retime Φ A B T x q = q :=
  stretch_of_nonpos (h.entry_add_clock hx 0).1 (h.entry_add_clock hx 0).2.1 hq

theorem retime_of_ge (hx : Crosses Φ (A 0) x) {q : ℝ} (hq : T + 2 ≤ q) :
    retime Φ A B T x q = q :=
  stretch_of_ge (h.entry_add_clock hx 0).1 (h.entry_add_clock hx 0).2.1
    (h.entry_add_clock hx 0).2.2 hq

/-- The clock runs along the orbits. -/
theorem clock_flow (hx : Crosses Φ (A 0) x) (r : ℝ) : clock Φ B (Φ r x) = clock Φ B x + r := by
  have e := fun i => (h.isEntered_large i).entry_flow (h.crosses_large hx i) r
  rw [clock, clock, e, e, min_sub_sub_right]
  ring

/-- The change of time is that of the orbit. -/
theorem retime_flow (hx : Crosses Φ (A 0) x) (r : ℝ) :
    retime Φ A B T (Φ r x) = retime Φ A B T x := by
  have e := fun i => (h.isEntered_large i).entry_flow (h.crosses_large hx i) r
  have e' := fun i => (h.isEntered i).entry_flow (h.crosses hx i) r
  simp only [retime, e, e', h.clock_flow hx, sub_add_add_cancel]

/-- Points move continuously. -/
theorem continuous_delay : Continuous (delay Φ A B T) := by
  refine continuous_iff_continuousAt.2 fun x => ?_
  by_cases hx : Crosses Φ (A 0) x
  · have hev : ∀ᶠ y in 𝓝 x, Crosses Φ (A 0) y := (h.isEntered 0).isOpen_crosses.mem_nhds hx
    have ha := fun i => (h.isEntered i).continuousAt_entry (h.crosses hx i)
    have hb := fun i => (h.isEntered_large i).continuousAt_entry (h.crosses_large hx i)
    have hc : ContinuousAt (clock Φ B) x := continuousAt_const.sub ((hb 0).min (hb 1))
    have h0 := h.entry_add_clock hx 0
    refine ((continuousAt_stretch ((hb 0).add hc) ((ha 0).add hc) ((hb 1).add hc) ((ha 1).add hc)
      hc h0.1 h0.2.1 h0.2.2).sub hc).congr (hev.mono fun y hy => (if_pos hy).symm)
  -- near the other orbits the entries are far away
  · suffices hev : ∀ᶠ y in 𝓝 x, delay Φ A B T y = 0 from
      (continuousAt_const (y := (0 : ℝ))).congr (hev.mono fun _ hy => hy.symm)
    have hz : ∀ y, (Crosses Φ (A 0) y → clock Φ B y ≤ 0 ∨ T + 2 ≤ clock Φ B y) →
        delay Φ A B T y = 0 := fun y hy => by
      rw [delay]
      split_ifs with hy'
      · rcases hy hy' with e | e
        · rw [h.retime_of_nonpos hy' e, sub_self]
        · rw [h.retime_of_ge hy' e, sub_self]
      · rfl
    by_cases hin : ∃ t, Φ t x ∈ A 0
    · have hU : Φ (-(T + 2)) x ∈ U 0 := by
        refine (h.isEntered 0).mem_of_lt (s := -(T + 2) - 1) ?_ (by linarith)
        by_contra hn
        exact hx ⟨hin, _, hn⟩
      filter_upwards [((h.isEntered 0).isOpen.preimage (Φ.continuous_toFun _)).mem_nhds hU]
        with y hy
      refine hz y fun hy' => Or.inr ?_
      have h1 := ((h.isEntered 0).entry_lt_iff (h.crosses hy' 0)).2 hy
      rw [clock]
      linarith [h.entry_lt hy' 0, min_le_left (entry Φ (B 0) y) (entry Φ (B 1) y)]
    · filter_upwards [((h.isEntered 0).isClosed.isOpen_compl.preimage
        (Φ.continuous_toFun (T + 1))).mem_nhds fun hn => hin ⟨_, hn⟩] with y hy
      refine hz y fun hy' => Or.inl ?_
      have h1 : T + 1 < entry Φ (A 0) y :=
        not_le.1 fun hle => hy (((h.isEntered 0).entry_le_iff (h.crosses hy' 0)).1 hle)
      rw [clock]
      rcases min_choice (entry Φ (B 0) y) (entry Φ (B 1) y) with e | e <;> rw [e]
      exacts [by linarith [h.entry_le hy' 0 0], by linarith [h.entry_le hy' 1 0]]

/-- The moved points of an orbit, on the clock. -/
theorem flow_delay (hx : Crosses Φ (A 0) x) (s r : ℝ) :
    Φ (s * delay Φ A B T (Φ r x)) (Φ r x) =
      Φ ((1 - s) * (clock Φ B x + r) + s * retime Φ A B T x (clock Φ B x + r) - clock Φ B x) x := by
  rw [delay, if_pos (crosses_flow_iff.2 hx), h.retime_flow hx, h.clock_flow hx, ← Flow.map_add]
  congr 1
  ring

/-- An orbit that enters a set passes each point once. -/
theorem eq_of_flow_eq (hx : Crosses Φ (A 0) x) {r t : ℝ} (e : Φ r x = Φ t x) : r = t := by
  have h1 := (h.isEntered 0).entry_flow hx r
  rw [e, (h.isEntered 0).entry_flow hx t] at h1
  linarith

/-- The change of time part of the way is increasing and onto. -/
theorem strictMono_and_surjective (hx : Crosses Φ (A 0) x) (s : unitInterval) :
    StrictMono (fun q => (1 - (s : ℝ)) * q + s * retime Φ A B T x q) ∧
      Surjective fun q => (1 - (s : ℝ)) * q + s * retime Φ A B T x q := by
  refine ⟨fun q r hqr => ?_, fun c => ?_⟩
  · have h1 := h.strictMono_retime hx hqr
    show _ < _
    rcases s.2.1.eq_or_lt with e | e
    · simpa [← e] using hqr
    · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left hqr.le (sub_nonneg.2 s.2.2))
        (mul_lt_mul_of_pos_left h1 e)
  · have h0 := h.entry_add_clock hx 0
    have hc : Continuous (retime Φ A B T x) := continuous_iff_continuousAt.2 fun q =>
      continuousAt_stretch continuousAt_const continuousAt_const continuousAt_const
        continuousAt_const continuousAt_id h0.1 h0.2.1 h0.2.2
    refine mem_range_of_exists_le_of_exists_ge (by fun_prop) ⟨min 0 c, ?_⟩ ⟨max (T + 2) c, ?_⟩
    · rw [h.retime_of_nonpos hx (min_le_left 0 c)]
      linarith [min_le_right 0 c]
    · rw [h.retime_of_ge hx (le_max_left (T + 2) c)]
      linarith [le_max_right (T + 2) c]

end IsNested

/-- **Matching of entered sets.**  If the orbits pass from the two larger sets `B 0`, `B 1` into the
two smaller ones `A 0`, `A 1` in bounded time, then an isotopy along the orbits carries `B 0` onto
`B 1` and `A 0` onto `A 1`. -/
theorem exists_matching (Φ : Flow ℝ X) {A U B V : Fin 2 → Set X}
    (hA : ∀ i, IsEntered Φ (A i) (U i)) (hB : ∀ i, IsEntered Φ (B i) (V i))
    (hAV : ∀ i, A i ⊆ V i) {T : ℝ} (hT : ∀ i j, ∀ x ∈ B i, Φ T x ∈ A j) :
    ∃ G : unitInterval → X → X, Continuous (fun p : unitInterval × X => G p.1 p.2) ∧
      (∀ s, Bijective (G s)) ∧ (∀ x, G 0 x = x) ∧
      ∀ x, (G 1 x ∈ A 1 ↔ x ∈ A 0) ∧ (G 1 x ∈ U 1 ↔ x ∈ U 0) ∧
        (G 1 x ∈ B 1 ↔ x ∈ B 0) ∧ (G 1 x ∈ V 1 ↔ x ∈ V 0) := by
  have h : IsNested Φ A U B V T := ⟨hA, hB, hAV, hT⟩
  refine ⟨fun s x => Φ (s * delay Φ A B T x) x,
    Φ.continuous ((continuous_subtype_val.comp continuous_fst).mul
      (h.continuous_delay.comp continuous_snd)) continuous_snd,
    fun s => ⟨fun x y e => ?_, fun y => ?_⟩, fun x => by simp, fun x => ?_⟩
  · have hy : y = Φ (s * delay Φ A B T x - s * delay Φ A B T y) x := by
      have e' := congrArg (Φ (-(s * delay Φ A B T y))) e
      simp only [← Flow.map_add, neg_add_cancel, Flow.map_zero_apply] at e'
      rw [sub_eq_neg_add, e']
    generalize s * delay Φ A B T x - s * delay Φ A B T y = r at hy
    subst hy
    by_cases hx : Crosses Φ (A 0) x
    · have h0 := h.flow_delay hx s 0
      rw [Flow.map_zero_apply, add_zero] at h0
      have h1 := h.eq_of_flow_eq hx (h0.symm.trans (e.trans (h.flow_delay hx s r)))
      have h2 := (h.strictMono_and_surjective hx s).1.injective (sub_left_injective h1)
      rw [left_eq_add.1 h2, Flow.map_zero_apply]
    · simpa [delay, hx, crosses_flow_iff] using e
  · by_cases hy : Crosses Φ (A 0) y
    · obtain ⟨q, hq⟩ := (h.strictMono_and_surjective hy s).2 (clock Φ B y)
      refine ⟨Φ (q - clock Φ B y) y, (h.flow_delay hy s _).trans ?_⟩
      rw [add_sub_cancel, show (1 - (s : ℝ)) * q + s * retime Φ A B T y q = clock Φ B y from hq,
        sub_self, Flow.map_zero_apply]
    · exact ⟨y, by simp [delay, hy]⟩
  by_cases hx : Crosses Φ (A 0) x
  · have h0 := h.entry_add_clock hx 0
    have hm := h.strictMono_retime hx
    have hb : retime Φ A B T x (entry Φ (B 0) x + clock Φ B x) = entry Φ (B 1) x + clock Φ B x :=
      stretch_left h0.1 h0.2.1 h0.2.2
    have ha : retime Φ A B T x (entry Φ (A 0) x + clock Φ B x) = entry Φ (A 1) x + clock Φ B x :=
      stretch_right h0.1 h0.2.1 h0.2.2
    have hd : ((1 : unitInterval) : ℝ) * delay Φ A B T x =
        retime Φ A B T x (clock Φ B x) - clock Φ B x := by simp [delay, hx]
    have e : ∀ C : Set X, x ∈ C ↔ Φ 0 x ∈ C := fun C => by rw [Flow.map_zero_apply]
    simp only [hd, e (A 0), e (B 0), e (U 0), e (V 0)]
    simp only [← (hA _).entry_le_iff (h.crosses hx _), ← (hA _).entry_lt_iff (h.crosses hx _),
      ← (hB _).entry_le_iff (h.crosses_large hx _), ← (hB _).entry_lt_iff (h.crosses_large hx _),
      le_sub_iff_add_le, lt_sub_iff_add_lt, ← ha, ← hb, hm.lt_iff_lt, hm.le_iff_le,
      add_le_iff_nonpos_left, add_lt_iff_neg_right, and_self]
  · have hx' : ¬ Crosses Φ (B 0) x := fun h' => hx <| h'.of_flow_mem (fun x hx => hT 0 0 x hx)
      fun x hx => h.subset_large 0 (hT 0 0 x (h.subset_large 0 hx))
    have h1 := (hA 0).mem_iff_of_not_crosses (hA 1) (fun x hx => hT 0 1 x (h.subset_large 0 hx))
      (fun x hx => hT 1 0 x (h.subset_large 1 hx)) hx
    have h2 := (hB 0).mem_iff_of_not_crosses (hB 1) (fun x hx => h.subset_large 1 (hT 0 1 x hx))
      (fun x hx => h.subset_large 0 (hT 1 0 x hx)) hx'
    simp [delay, hx, h1, h2]

end Links5.SuturedCut

end
