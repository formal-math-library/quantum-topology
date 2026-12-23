/-
A state of a code whose carrier is a sphere has no arrow number.
-/
import Canon.Lemmas.Virtual.Arrow.StateBound
import Canon.Lemmas.CombinatorialMap.Surgery

/-!
# States on a carrier of genus zero

The carrier of a code with virtual crossings is the surface of the map that turns about the
classical crossings and goes straight on through the virtual ones, where two bands pass each
other.  If this map has genus zero, the two flows of a state meet with total intersection number
zero, and the virtual crossings add nothing to it; so all loop sums of the state vanish, whatever
the number of virtual crossings.

## Main results

* `Virtual.Arrow.loopSums_sum_eq_zero_of_hasPotentials`: the loop sums vanish when the map of the
  carrier has face potentials.
* `Virtual.Arrow.loopSums_sum_eq_zero_of_euler`: the same from Euler's formula for that map.
-/

open Diagram Finset CombinatorialMapB

namespace Virtual.Arrow

variable {D : PD}

/-- **No arrow number on a sphere.**  Let `σ` turn about the crossings outside `V` and go straight
on at those in `V`.  If the map of `σ` and the arcs has face potentials, every state that is
straight at `V` has all its loop sums equal to zero. -/
theorem loopSums_sum_eq_zero_of_hasPotentials (o : D.Orientation) (V : Finset D.Crossing)
    (σ : Equiv.Perm D.Dart) (hσV : ∀ d : D.Dart, d.1 ∈ V → σ d = D.opp d)
    (hσ : ∀ d : D.Dart, d.1 ∉ V → σ d = D.rot d) (hpot : HasPotentials σ D.edgePerm)
    (δ : Equiv.Perm D.Dart) (w : D.Dart → ℤ) (h : StateSplice o V δ w) :
    (loopSums D.edgePerm δ w).sum = 0 := by
  obtain ⟨p, hp, hpV, hPc, hT⟩ := h.exists_flows
  set P : D.Dart → ℤ := o.part p with hP
  set N : D.Dart → ℤ := o.part fun e => !p e with hN
  have hNP : ∀ d, N d * P d = 0 := fun d => by rw [mul_comm]; exact o.part_mul_part_not p d
  -- both flows are balanced on each strand through a virtual crossing
  have hstraight : ∀ (q : D.Dart → Bool) (d : D.Dart), q (D.opp d) = q d →
      o.part q (D.opp d) = -o.part q d := fun q d hq => by
    simp only [PD.Orientation.part, hq, o.out_opp]
    cases q d <;> cases o.out d <;> rfl
  obtain ⟨g, hface, hjump⟩ := hpot (fun d => (P d : ℚ))
    (fun d => by
      show ((P (D.edge d) : ℤ) : ℚ) = -(P d : ℚ)
      rw [hP, o.part_edge hp d, Int.cast_neg])
    (fun u hu => by
      rw [Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun c _ => ?_
      by_cases hc : c ∈ V
      · have e : ∀ i, u (c, i + 2) = u (c, i) ∧ P (c, i + 2) = -P (c, i) := fun i => by
          have h1 := hu (c, i)
          rw [hσV (c, i) hc] at h1
          exact ⟨h1, hstraight p (c, i) (hpV (c, i) hc)⟩
        obtain ⟨e0, e0'⟩ := e 0
        obtain ⟨e1, e1'⟩ := e 1
        simp only [zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at e0 e0' e1 e1'
        rw [PD.sum_zmod_four, e0, e0', e1, e1']
        push_cast
        ring
      · have e : ∀ i, u (c, i + 1) = u (c, i) := fun i => by
          have h1 := hu (c, i)
          rwa [hσ (c, i) hc] at h1
        have h4 : ((∑ i : ZMod 4, P (c, i) : ℤ) : ℚ) = 0 := by rw [hPc c, Int.cast_zero]
        rw [PD.sum_zmod_four] at h4 ⊢
        have e1 : u (c, 1) = u (c, 0) := e 0
        have e2 : u (c, 2) = u (c, 1) := e 1
        have e3 : u (c, 3) = u (c, 2) := e 2
        rw [e3, e2, e1]
        push_cast at h4
        linear_combination u (c, 0) * h4)
  have hnext : ∀ d, g (σ d) = g d - (P d : ℚ) := fun d => by
    have h1 := hface (D.edge d)
    rw [show D.edgePerm (D.edge d) = d from D.edge_edge d] at h1
    rw [h1, hjump d]
    show g (D.edge d) = g d - (g d - g (D.edge d))
    ring
  have htotal : ∑ d, (N d : ℚ) * g d = 0 := by
    have h1 : ∑ d, (N (D.edge d) : ℚ) * g (D.edge d) = ∑ d, (N d : ℚ) * g d :=
      Equiv.sum_comp D.edgePerm fun d => (N d : ℚ) * g d
    have h2 : ∀ d, (N (D.edge d) : ℚ) * g (D.edge d) = -((N d : ℚ) * g d) := fun d => by
      have h0 : (N d : ℚ) * (P d : ℚ) = 0 := by exact_mod_cast hNP d
      have h3 : g d - g (D.edge d) = (P d : ℚ) := (hjump d).symm
      rw [hN, o.part_edge (fun d => by rw [hp d]) d, ← hN]
      push_cast
      linear_combination h0 + (N d : ℚ) * h3
    simp only [h2, Finset.sum_neg_distrib] at h1
    linarith
  have hlocal : ∀ c, ∑ i : ZMod 4, (N (c, i) : ℚ) * g (c, i) = if c ∈ V then 0 else
      -((PD.flowMeet (fun i => N (c, i)) (fun i => P (c, i)) : ℤ) : ℚ) := fun c => by
    rw [PD.sum_zmod_four]
    by_cases hc : c ∈ V
    · rw [if_pos hc]
      have e : ∀ i, g (c, i + 2) = g (c, i) - (P (c, i) : ℚ) ∧ N (c, i + 2) = -N (c, i) ∧
          (N (c, i) : ℚ) * (P (c, i) : ℚ) = 0 := fun i => by
        have h1 := hnext (c, i)
        rw [hσV (c, i) hc] at h1
        refine ⟨h1, hstraight _ (c, i) ?_, by exact_mod_cast hNP (c, i)⟩
        rw [hpV (c, i) hc]
      obtain ⟨e0, e0', e0''⟩ := e 0
      obtain ⟨e1, e1', e1''⟩ := e 1
      simp only [zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at e0 e0' e1 e1'
      rw [e0, e0', e1, e1']
      push_cast
      linear_combination e0'' + e1''
    · rw [if_neg hc]
      have key : ∀ i, g (c, i + 1) = g (c, i) - (P (c, i) : ℚ) := fun i => by
        have h1 := hnext (c, i)
        rwa [hσ (c, i) hc] at h1
      have h1 : g (c, 1) = g (c, 0) - (P (c, 0) : ℚ) := key 0
      have h2 : g (c, 2) = g (c, 1) - (P (c, 1) : ℚ) := key 1
      have h3 : g (c, 3) = g (c, 2) - (P (c, 2) : ℚ) := key 2
      have h4 : ((∑ i : ZMod 4, N (c, i) : ℤ) : ℚ) = 0 := by
        rw [hN, o.sum_part_not (hPc c), Int.cast_zero]
      rw [PD.sum_zmod_four] at h4
      simp only [PD.flowMeet]
      push_cast at h4 ⊢
      linear_combination g (c, 0) * h4 + (N (c, 1) : ℚ) * h1 + (N (c, 2) : ℚ) * (h1 + h2) +
        (N (c, 3) : ℚ) * (h1 + h2 + h3)
  rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun c _ => hlocal c,
    ← Finset.sum_filter_add_sum_filter_not univ (· ∈ V),
    Finset.sum_eq_zero (s := univ.filter (· ∈ V)) fun c hc => if_pos (mem_filter.1 hc).2, zero_add,
    Finset.sum_congr rfl fun c hc => if_neg (mem_filter.1 hc).2, Finset.sum_neg_distrib,
    neg_eq_zero, show univ.filter (fun c => c ∉ V) = Vᶜ by ext; simp, ← Int.cast_sum,
    Int.cast_eq_zero] at htotal
  rw [htotal, mul_zero] at hT
  exact_mod_cast hT

/-- **No arrow number when the carrier is a union of spheres**, told by Euler's formula for the map
of the carrier, in which a virtual crossing is two vertices with two ends each. -/
theorem loopSums_sum_eq_zero_of_euler (o : D.Orientation) (V : Finset D.Crossing)
    (σ : Equiv.Perm D.Dart) (hσV : ∀ d : D.Dart, d.1 ∈ V → σ d = D.opp d)
    (hσ : ∀ d : D.Dart, d.1 ∉ V → σ d = D.rot d)
    (euler : numOrbits ({σ} : Set (Equiv.Perm D.Dart)) +
        numOrbits ({σ * D.edgePerm} : Set (Equiv.Perm D.Dart)) =
      numOrbits ({D.edgePerm} : Set (Equiv.Perm D.Dart)) +
        2 * numOrbits ({σ, D.edgePerm} : Set (Equiv.Perm D.Dart)))
    (δ : Equiv.Perm D.Dart) (w : D.Dart → ℤ) (h : StateSplice o V δ w) :
    (loopSums D.edgePerm δ w).sum = 0 :=
  loopSums_sum_eq_zero_of_hasPotentials o V σ hσV hσ
    (hasPotentials_of_euler σ D.edgePerm D.edge_edge D.edge_ne euler) δ w h

end Virtual.Arrow
