/-
Paths lift through a map as soon as short paths do.
-/
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.ContinuousMap.Basic

/-!
# From local to global lifting of paths

Let `R` be a relation between the points of two spaces `P` and `B`, read as "the point of `P`
lies over the point of `B`"; the main case is `π q = b` for a map `π : P → B`.  Let `γ` be a
path in `B` such that every point of `γ` has an open neighbourhood `U` over which paths lift
with a prescribed value at a prescribed time: for every path `δ` in `U`, every time `s₀` and
every point `q` over `δ s₀` there is a path `m` in `P` over `δ` with `m s₀ = q`.  Then `γ` lifts
to a path in `P` with a prescribed starting point.

## Main statements

* `ContinuousMap.exists_lift_of_forall_local_rel`: the statement above.
* `ContinuousMap.exists_lift_of_forall_local`: the case of a map `π : P → B` all of whose points
  have such a neighbourhood.
-/

open Set unitInterval

namespace ContinuousMap

variable {P B : Type*} [TopologicalSpace P] [TopologicalSpace B]

/-- Let `R q b` say that the point `q` of `P` lies over the point `b` of `B`.  If paths lift
over a neighbourhood of every point of the path `γ` in `B`, with a prescribed value at a
prescribed time, then `γ` lifts, with a prescribed starting point `p` over `γ 0`: cut `γ` into
finitely many pieces, each in one of the neighbourhoods, and lift the pieces one after the
other. -/
theorem exists_lift_of_forall_local_rel (R : P → B → Prop) (γ : C(I, B))
    (h : ∀ t : I, ∃ U : Set B, IsOpen U ∧ γ t ∈ U ∧ ∀ δ : C(I, B), (∀ s, δ s ∈ U) →
      ∀ (s₀ : I) (q : P), R q (δ s₀) → ∃ m : C(I, P), m s₀ = q ∧ ∀ s, R (m s) (δ s))
    (p : P) (hp : R p (γ 0)) :
    ∃ ℓ : C(I, P), ℓ 0 = p ∧ ∀ s, R (ℓ s) (γ s) := by
  choose U hUo hbU hU using h
  obtain ⟨t, ht0, htm, ⟨N, hN⟩, ht⟩ :=
    exists_monotone_Icc_subset_open_cover_unitInterval (c := fun b => γ ⁻¹' U b)
      (fun b => (hUo b).preimage γ.continuous)
      (fun s _ => mem_iUnion.2 ⟨s, hbU s⟩)
  have key : ∀ n, ∃ ℓ : C(I, P), ℓ 0 = p ∧ ∀ s, R (ℓ s) (γ (min s (t n))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨ContinuousMap.const I p, rfl, fun s => ?_⟩
      rw [ht0, min_eq_right unitInterval.nonneg']
      exact hp
    | succ n ih =>
      obtain ⟨ℓ, hℓ0, hℓ⟩ := ih
      obtain ⟨b, hb⟩ := ht n
      have hle : t n ≤ t (n + 1) := htm n.le_succ
      let δ : C(I, B) := ⟨fun s => γ (max (t n) (min s (t (n + 1)))),
        γ.continuous.comp (continuous_const.max (continuous_id.min continuous_const))⟩
      have hδU : ∀ s, δ s ∈ U b := fun s =>
        hb ⟨le_max_left _ _, max_le hle (min_le_right _ _)⟩
      have hδn : δ (t n) = γ (t n) := by
        change γ (max (t n) (min (t n) (t (n + 1)))) = γ (t n)
        rw [min_eq_left hle, max_self]
      have hq : R (ℓ (t n)) (δ (t n)) := by
        have h1 := hℓ (t n)
        rwa [min_self, ← hδn] at h1
      obtain ⟨m, hm0, hm⟩ := hU b δ hδU (t n) (ℓ (t n)) hq
      refine ⟨⟨fun s => if s ≤ t n then ℓ s else m s,
        Continuous.if_le ℓ.continuous m.continuous continuous_id continuous_const
          (fun s hs => by rw [hs, hm0])⟩, ?_, fun s => ?_⟩
      · change (if (0 : I) ≤ t n then ℓ 0 else m 0) = p
        rw [if_pos unitInterval.nonneg', hℓ0]
      · change R (if s ≤ t n then ℓ s else m s) _
        split_ifs with hs
        · rw [min_eq_left (hs.trans hle)]
          have h1 := hℓ s
          rwa [min_eq_left hs] at h1
        · have h1 := hm s
          change R (m s) (γ (max (t n) (min s (t (n + 1))))) at h1
          rwa [max_eq_right (le_min (le_of_not_ge hs) hle)] at h1
  obtain ⟨ℓ, hℓ0, hℓ⟩ := key N
  refine ⟨ℓ, hℓ0, fun s => ?_⟩
  have h1 := hℓ s
  rwa [hN N le_rfl, min_eq_left unitInterval.le_one'] at h1

/-- If paths lift through `π : P → B` over a neighbourhood of every point, with a prescribed
value at a prescribed time, then every path `γ` in `B` lifts through `π`, with a prescribed
starting point `p` over `γ 0`. -/
theorem exists_lift_of_forall_local {π : P → B}
    (h : ∀ b : B, ∃ U : Set B, IsOpen U ∧ b ∈ U ∧ ∀ δ : C(I, B), (∀ s, δ s ∈ U) →
      ∀ (s₀ : I) (q : P), π q = δ s₀ → ∃ m : C(I, P), m s₀ = q ∧ ∀ s, π (m s) = δ s)
    (γ : C(I, B)) (p : P) (hp : π p = γ 0) :
    ∃ ℓ : C(I, P), ℓ 0 = p ∧ ∀ s, π (ℓ s) = γ s :=
  exists_lift_of_forall_local_rel (fun q b => π q = b) γ (fun t => h (γ t)) p hp

end ContinuousMap
