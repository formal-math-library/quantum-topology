/-
Sublevel sets of a height that increases along a flow.
-/
import Canon.Lemmas.HandleCalculus.Euler.Gluing
import Mathlib.Dynamics.Flow
import Mathlib.Topology.Order.IntermediateValue

/-!
# Descent along a flow to a sublevel set

A height increases along a flow when it increases strictly along every orbit that is not a fixed
point.  An orbit cannot stay backwards in a compact set without fixed points.  So a set that is
invariant backwards, and whose orbits all come below a level, deforms onto the sublevel set: each
point runs back until it reaches the level.

## Main definitions

* `Flow.Increases φ f`: the height `f` increases along the flow `φ`.

## Main results

* `Flow.Increases.exists_flow_notMem`: backwards every orbit leaves a compact set without fixed
  points.
* `Flow.Increases.deformsTo_sublevel`: the deformation onto the sublevel set.
* `Flow.Increases.deformsTo_of_band`: the same when a band below has no fixed point.
-/

open Set Function HandleCalculus
open scoped unitInterval

noncomputable section

namespace Flow

variable {X : Type} [TopologicalSpace X] {φ : Flow ℝ X} {f : X → ℝ}

/-- The height increases strictly along every orbit that is not a fixed point. -/
def Increases (φ : Flow ℝ X) (f : X → ℝ) : Prop :=
  ∀ x, (∀ t, φ t x = x) ∨ StrictMono fun t => f (φ t x)

variable (hφ : Increases φ f)
include hφ

/-- The height never decreases along an orbit. -/
theorem Increases.monotone (x : X) : Monotone fun t => f (φ t x) := by
  rcases hφ x with h | h
  · intro s t _; simp [h]
  · exact h.monotone

/-- The height of a point is at least that of the earlier points of its orbit. -/
theorem Increases.le_self {t : ℝ} (ht : t ≤ 0) (x : X) : f (φ t x) ≤ f x := by
  simpa using hφ.monotone x ht

/-- The height of a point is at most that of the later points of its orbit. -/
theorem Increases.self_le {t : ℝ} (ht : 0 ≤ t) (x : X) : f x ≤ f (φ t x) := by
  simpa using hφ.monotone x ht

/-- Backwards every orbit leaves a compact set without fixed points. -/
theorem Increases.exists_flow_notMem (hf : Continuous f) {K : Set X} (hK : IsCompact K)
    (hfix : ∀ z ∈ K, ¬ ∀ t, φ t z = z) (x : X) : ∃ t, 0 ≤ t ∧ φ (-t) x ∉ K := by
  by_contra hc
  push Not at hc
  have hne : K.Nonempty := ⟨x, by simpa using hc 0 le_rfl⟩
  have hg : Continuous fun z => f z - f (φ (-1) z) := by fun_prop
  obtain ⟨z₀, hz₀, hmin⟩ := hK.exists_isMinOn hne hg.continuousOn
  obtain ⟨z₁, -, hlow⟩ := hK.exists_isMinOn hne hf.continuousOn
  have hpos : 0 < f z₀ - f (φ (-1) z₀) := by
    have := (hφ z₀).resolve_left (hfix z₀ hz₀) (show (-1 : ℝ) < 0 by norm_num)
    simp at this
    linarith
  have hstep : ∀ n : ℕ, f (φ (-n) x) ≤ f x - n * (f z₀ - f (φ (-1) z₀)) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : f z₀ - f (φ (-1) z₀) ≤ f (φ (-n) x) - f (φ (-1) (φ (-n) x)) :=
        hmin (hc n n.cast_nonneg)
      have h2 : φ (-1) (φ (-n) x) = φ (-((n + 1 : ℕ) : ℝ)) x := by
        rw [← φ.map_add]; push_cast; ring_nf
      rw [h2] at h1
      push_cast at h1 ⊢
      linarith
  obtain ⟨n, hn⟩ := exists_nat_gt ((f x - f z₁) / (f z₀ - f (φ (-1) z₀)))
  rw [div_lt_iff₀ hpos] at hn
  linarith [hstep n, show f z₁ ≤ f (φ (-n) x) from hlow (hc n n.cast_nonneg)]

/-- A set that is invariant backwards, contains the sublevel set and whose orbits all come below
the level deforms onto the sublevel set. -/
theorem Increases.deformsTo_sublevel (hf : Continuous f) {S : Set X} {a : ℝ}
    (hsub : {x | f x ≤ a} ⊆ S) (hS : ∀ x ∈ S, ∀ t, 0 ≤ t → φ (-t) x ∈ S)
    (hreach : ∀ x ∈ S, a ≤ f x → ∃ t, 0 ≤ t ∧ f (φ (-t) x) < a) :
    DeformsTo S {x | f x ≤ a} := by
  have hanti : ∀ x : S, a ≤ f x → StrictAnti fun t => f (φ (-t) (x : X)) := by
    intro x hx
    rcases hφ x with hfix | hmono
    · obtain ⟨t, -, ht⟩ := hreach x x.2 hx
      rw [hfix] at ht
      linarith
    · exact fun s t hst => hmono (neg_lt_neg hst)
  have hex : ∀ x : S, ∃ τ : ℝ, 0 ≤ τ ∧ (f x ≤ a → τ = 0) ∧
      (a ≤ f x → f (φ (-τ) (x : X)) = a) := by
    intro x
    rcases lt_or_ge (f x) a with hlt | hge
    · exact ⟨0, le_rfl, fun _ => rfl, fun h => absurd hlt (not_lt.2 h)⟩
    rcases eq_or_lt_of_le hge with heq | hgt
    · exact ⟨0, le_rfl, fun _ => rfl, fun _ => by simp [heq]⟩
    obtain ⟨t, ht, hta⟩ := hreach x x.2 hge
    obtain ⟨τ, hτ, hτa⟩ := intermediate_value_Icc' ht
      (f := fun s => f (φ (-s) (x : X))) (by fun_prop)
      (show a ∈ Icc (f (φ (-t) (x : X))) (f (φ (-0) (x : X))) from ⟨hta.le, by simp [hge]⟩)
    exact ⟨τ, hτ.1, fun h => absurd hgt (not_lt.2 h), fun _ => hτa⟩
  choose τ hτ0 hτle hτge using hex
  have hlt : ∀ (x : S) (r : ℝ), 0 < r → (τ x < r ↔ f (φ (-r) (x : X)) < a) := by
    intro x r hr
    rcases lt_or_ge (f x) a with h | h
    · exact ⟨fun _ => (hφ.le_self (by linarith) _).trans_lt h, fun _ => by rw [hτle x h.le]; exact hr⟩
    · refine ⟨fun hr' => ?_, fun hr' => ?_⟩
      · exact (hanti x h hr').trans_eq (hτge x h)
      · by_contra hle
        have := (hanti x h).antitone (not_lt.1 hle)
        rw [hτge x h] at this
        linarith
  have hgt : ∀ (x : S) (r : ℝ), 0 ≤ r → (r < τ x ↔ a < f (φ (-r) (x : X))) := by
    intro x r hr
    rcases lt_or_ge (f x) a with h | h
    · have := (hφ.le_self (show -r ≤ 0 by linarith) (x : X)).trans_lt h
      exact ⟨fun h' => by rw [hτle x h.le] at h'; linarith, fun h' => by linarith⟩
    · refine ⟨fun hr' => (hτge x h).symm.trans_lt (hanti x h hr'), fun hr' => ?_⟩
      by_contra hle
      have := (hanti x h).antitone (not_lt.1 hle)
      rw [hτge x h] at this
      linarith
  have hτc : Continuous τ := by
    refine continuous_iff_continuousAt.2 fun x => tendsto_order.2 ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rcases lt_or_ge r 0 with hr0 | hr0
      · exact .of_forall fun y => hr0.trans_le (hτ0 y)
      · have hc : Continuous fun y : S => f (φ (-r) (y : X)) := by fun_prop
        filter_upwards [(isOpen_Ioi.preimage hc).mem_nhds ((hgt x r hr0).1 hr)] with y hy
        exact (hgt y r hr0).2 hy
    · have hr0 : 0 < r := (hτ0 x).trans_lt hr
      have hc : Continuous fun y : S => f (φ (-r) (y : X)) := by fun_prop
      filter_upwards [(isOpen_Iio.preimage hc).mem_nhds ((hlt x r hr0).1 hr)] with y hy
      exact (hlt y r hr0).2 hy
  refine ⟨hsub, ⟨fun p => ⟨φ (-((p.2 : ℝ) * τ p.1)) p.1,
    hS _ p.1.2 _ (mul_nonneg p.2.2.1 (hτ0 _))⟩, ?_⟩, fun x => ?_, fun x => ?_, fun x hx t => ?_⟩
  · exact Continuous.subtype_mk (by fun_prop) _
  · exact Subtype.ext (by simp)
  · show f (φ (-(((1 : I) : ℝ) * τ x)) x) ≤ a
    rcases le_total (f x) a with h | h
    · rw [hτle x h]; simpa using h
    · simp [hτge x h]
  · exact Subtype.ext (by simp [hτle x hx])

/-- On a compact space a set that is invariant backwards and lies below the upper level of a band
without fixed points deforms onto the sublevel set of the lower level. -/
theorem Increases.deformsTo_of_band [CompactSpace X] (hf : Continuous f) {a b : ℝ} {S : Set X}
    (hsub : {x | f x ≤ a} ⊆ S) (hle : S ⊆ {x | f x ≤ b})
    (hS : ∀ x ∈ S, ∀ t, 0 ≤ t → φ (-t) x ∈ S)
    (hfix : ∀ z, (∀ t, φ t z = z) → f z ∉ Icc a b) :
    DeformsTo S {x | f x ≤ a} := by
  refine hφ.deformsTo_sublevel hf hsub hS fun x hx _ => ?_
  obtain ⟨t, ht, hout⟩ := hφ.exists_flow_notMem hf ((isClosed_Icc.preimage hf).isCompact)
    (fun z hz h => hfix z h hz) x
  exact ⟨t, ht, not_le.1 fun h => hout ⟨h, (hφ.le_self (by linarith) x).trans (hle hx)⟩⟩

end Flow

end
