/-
The loop sums of a state of a planar code with virtual crossings are bounded by their number.
-/
import Canon.Lemmas.Virtual.Arrow.LoopSides
import Canon.Lemmas.Virtual.FlowIntersection
import Mathlib.Data.Fintype.Pi

/-!
# The arrow numbers of a state and the virtual crossings

Let a code in the plane have some of its crossings virtual.  In a state each other crossing is
spliced, either along the orientation or against it, and a splice against the orientation carries
the weights of its two cusps.  Choose directions of the loops.  The edges along which the chosen
direction is the orientation and the other edges form two flows, their intersection number is
zero, and at every disoriented splice its local part is half the weight collected there.  So the
total of the absolute loop sums is at most four times the number of virtual crossings.

## Main results

* `Virtual.Arrow.StateSplice`: the hypotheses on the splices and weights of a state.
* `Virtual.Arrow.StateSplice.exists_flows`: the two flows of a state.
* `Virtual.Arrow.loopSums_sum_le`: the bound.
-/

open Diagram Finset

namespace Virtual.Arrow

variable {D : PD}

/-- The weight of a splice against the orientation, left along the dart `d`: the sign of the
crossing, with opposite signs on the two strands and on incoming and outgoing darts. -/
def cuspWeight (D : PD) (o : D.Orientation) (d : D.Dart) : ℤ :=
  D.sign o d.1 * ((bif D.isOver d then 1 else -1) * (bif o.out d then -1 else 1))

/-- `δ` and `w` are the splices and weights of a state of the code whose crossings in `V` are
virtual: straight and weightless at a virtual crossing; at any other one either joining an incoming
dart with an outgoing neighbour without weight, or the two incoming and the two outgoing darts with
their cusp weights. -/
def StateSplice (o : D.Orientation) (V : Finset D.Crossing) (δ : Equiv.Perm D.Dart)
    (w : D.Dart → ℤ) : Prop :=
  (∀ d, δ (δ d) = d) ∧ (∀ d, (δ d).1 = d.1) ∧
    (∀ d, d.1 ∈ V → δ d = D.opp d ∧ w d = 0) ∧
    ∀ c, c ∉ V →
      (∀ i, o.out (δ (c, i)) = (!o.out (c, i)) ∧ δ (c, i) ≠ D.opp (c, i) ∧ w (c, i) = 0) ∨
      ∀ i, o.out (δ (c, i)) = o.out (c, i) ∧ δ (c, i) ≠ (c, i) ∧
        w (c, i) = cuspWeight D o (c, i)

/-- The splices of a state fix no dart. -/
theorem StateSplice.apply_ne {o : D.Orientation} {V : Finset D.Crossing} {δ : Equiv.Perm D.Dart}
    {w : D.Dart → ℤ} (h : StateSplice o V δ w) (d : D.Dart) : δ d ≠ d := by
  intro he
  by_cases hd : d.1 ∈ V
  · have h1 := (h.2.2.1 d hd).1
    rw [he] at h1
    have key : ∀ i : ZMod 4, i ≠ i + 2 := by decide
    exact key d.2 (congrArg Prod.snd h1)
  · rcases h.2.2.2 d.1 hd with hc | hc
    · have h1 := (hc d.2).1
      rw [show ((d.1, d.2) : D.Dart) = d from rfl, he] at h1
      exact Bool.eq_not_self _ |>.mp h1
    · exact (hc d.2).2.1 he

/-- The weights of a state change sign with the direction of the splice. -/
theorem StateSplice.weight_apply {o : D.Orientation} {V : Finset D.Crossing}
    {δ : Equiv.Perm D.Dart} {w : D.Dart → ℤ} (h : StateSplice o V δ w) (d : D.Dart) :
    w (δ d) = -w d := by
  obtain ⟨c, i⟩ := d
  have hfst : (δ (c, i)).1 = c := h.2.1 (c, i)
  obtain ⟨j, hj⟩ : ∃ j, δ (c, i) = (c, j) := ⟨(δ (c, i)).2, Prod.ext hfst rfl⟩
  by_cases hd : c ∈ V
  · rw [(h.2.2.1 (c, i) hd).2, (h.2.2.1 (δ (c, i)) (by rw [hj]; exact hd)).2, neg_zero]
  · rcases h.2.2.2 c hd with hc | hc
    · rw [hj, (hc i).2.2, (hc j).2.2, neg_zero]
    · obtain ⟨ho, hne, hwi⟩ := hc i
      rw [hj] at ho hne ⊢
      rw [(hc j).2.2, hwi]
      have hij : j ≠ i := fun e => hne (by rw [e])
      have h2 : j ≠ i + 2 := fun e => by
        have h3 := o.out_opp (c, i)
        rw [e] at ho
        rw [show D.opp (c, i) = (c, i + 2) from rfl, ho] at h3
        exact Bool.eq_not_self _ |>.mp h3
      have key : ∀ i j : ZMod 4, j ≠ i → j ≠ i + 2 → j = i + 1 ∨ j = i - 1 := by decide
      have hover : D.isOver (c, j) = !D.isOver (c, i) := by
        rcases key i j hij h2 with rfl | rfl
        · exact D.isOver_rot c i
        · exact D.isOver_sub_one c i
      simp only [cuspWeight, ho, hover]
      cases D.isOver (c, i) <;> cases o.out (c, i) <;> simp

set_option synthInstance.maxSize 4000 in
/-- The local identities at one crossing, on all the finitely many cases: at a splice along the
orientation the two flows touch; at a splice against it the collected weight is twice their local
intersection number. -/
private theorem local_cases : ∀ out t ov : ZMod 4 → Bool,
    (out 2 = !out 0 ∧ out 3 = !out 1 ∧ ∀ i, ov i = (decide (i = 1 ∨ i = 3) == ov 1)) →
    ((∀ i j, out j = (!out i) → j ≠ i + 2 → t j = !t i) →
      (∑ i : ZMod 4, bif t i != out i then (bif out i then (1 : ℤ) else -1) else 0) = 0 ∧
        PD.flowMeet (fun i => bif !(t i != out i) then (bif out i then 1 else -1) else 0)
          (fun i => bif t i != out i then (bif out i then 1 else -1) else 0) = 0) ∧
    ((∀ i j, out j = out i → j ≠ i → t j = !t i) →
      (∑ i : ZMod 4, bif t i != out i then (bif out i then (1 : ℤ) else -1) else 0) = 0 ∧
        (∑ i : ZMod 4, if t i then (if (out 0 == out 1) != ov 1 then 1 else -1) *
            ((bif ov i then 1 else -1) * (bif out i then -1 else 1)) else (0 : ℤ)) =
          2 * PD.flowMeet (fun i => bif !(t i != out i) then (bif out i then 1 else -1) else 0)
            (fun i => bif t i != out i then (bif out i then 1 else -1) else 0)) := by
  decide +kernel

set_option synthInstance.maxSize 4000 in
/-- Around a crossing the partner of a dart is determined by its direction and by its not being
opposite, or equal, to it. -/
private theorem partner_cases : ∀ out : ZMod 4 → Bool, out 2 = (!out 0) → out 3 = (!out 1) →
    ∀ i j k, (out j = (!out i) → out k = (!out i) → j ≠ i + 2 → k ≠ i + 2 → j = k) ∧
      (out j = out i → out k = out i → j ≠ i → k ≠ i → j = k) := by
  decide

/-- **The two flows of a state.**  For a state of a code there is a colouring `p` of the edges,
constant through the virtual crossings, whose two classes are balanced at every crossing and whose
intersection numbers away from the virtual crossings give the total of the loop sums. -/
theorem StateSplice.exists_flows {o : D.Orientation} {V : Finset D.Crossing}
    {δ : Equiv.Perm D.Dart} {w : D.Dart → ℤ} (h : StateSplice o V δ w) :
    ∃ p : D.Dart → Bool, (∀ d, p (D.edge d) = p d) ∧ (∀ d, d.1 ∈ V → p (D.opp d) = p d) ∧
      (∀ c, ∑ i : ZMod 4, o.part p (c, i) = 0) ∧
      (((loopSums D.edgePerm δ w).sum : ℕ) : ℤ) = 4 * ∑ c ∈ Vᶜ,
        PD.flowMeet (fun i => o.part (fun e => !p e) (c, i)) (fun i => o.part p (c, i)) := by
  obtain ⟨T, hTα, hTδ, hT⟩ := exists_sides_loopSums (α := D.edgePerm) (δ := δ) D.edge_edge
    D.edge_ne h.1 h.apply_ne w h.weight_apply
  let p : D.Dart → Bool := fun d => T d != o.out d
  have hp : ∀ d, p (D.edge d) = p d := fun d => by
    have h1 : T (D.edge d) = !T d := hTα d
    simp only [p, h1, o.out_edge]
    cases T d <;> cases o.out d <;> rfl
  let P := o.part p
  let N := o.part fun e => !p e
  -- everything that happens at one crossing
  have hloc : ∀ c, (∑ i : ZMod 4, P (c, i) = 0) ∧
      (∑ i : ZMod 4, if T (c, i) then w (c, i) else 0) =
        if c ∈ V then 0 else 2 * PD.flowMeet (fun i => N (c, i)) (fun i => P (c, i)) := by
    intro c
    by_cases hc : c ∈ V
    · refine ⟨o.sum_part_of_straight fun i => ?_, ?_⟩
      · have h1 := hTδ (c, i)
        rw [(h.2.2.1 (c, i) hc).1] at h1
        have h2 := o.out_opp (c, i)
        simp only [PD.opp] at h1 h2
        simp only [p, h1, h2]
        cases T (c, i) <;> cases o.out (c, i) <;> rfl
      · rw [if_pos hc]
        exact Finset.sum_eq_zero fun i _ => by rw [(h.2.2.1 (c, i) hc).2, ite_self]
    · rw [if_neg hc]
      have h0 := o.out_opp (c, 0)
      have h1 := o.out_opp (c, 1)
      simp only [PD.opp, zero_add, show (1 : ZMod 4) + 2 = 3 by decide] at h0 h1
      have key := local_cases (fun i => o.out (c, i)) (fun i => T (c, i))
        (fun i => D.isOver (c, i)) ⟨h0, h1, fun i => D.isOver_eq c i⟩
      have hfst : ∀ i, δ (c, i) = (c, (δ (c, i)).2) := fun i => Prod.ext (h.2.1 (c, i)) rfl
      have hTp : ∀ i, T (c, (δ (c, i)).2) = !T (c, i) := fun i => by rw [← hfst i, hTδ]
      have hk := partner_cases (fun i => o.out (c, i)) h0 h1
      rcases h.2.2.2 c hc with hkind | hkind
      · obtain ⟨hb, hm⟩ := key.1 fun i j hj hne => by
          obtain ⟨ho, hd, -⟩ := hkind i
          rw [hfst i] at ho hd
          rw [(hk i j (δ (c, i)).2).1 hj ho hne fun e => hd (by rw [e]; rfl)]
          exact hTp i
        refine ⟨hb, ?_⟩
        rw [Finset.sum_eq_zero fun i _ => by rw [(hkind i).2.2, ite_self]]
        exact (mul_eq_zero_of_right 2 hm).symm
      · obtain ⟨hb, hm⟩ := key.2 fun i j hj hne => by
          obtain ⟨ho, hd, -⟩ := hkind i
          rw [hfst i] at ho hd
          rw [(hk i j (δ (c, i)).2).2 hj ho hne fun e => hd (by rw [e])]
          exact hTp i
        refine ⟨hb, ?_⟩
        simp only [(hkind _).2.2]
        exact hm
  have hPc : ∀ c, ∑ i : ZMod 4, P (c, i) = 0 := fun c => (hloc c).1
  refine ⟨p, hp, fun d hd => ?_, hPc, ?_⟩
  · have h1 := hTδ d
    rw [(h.2.2.1 d hd).1] at h1
    simp only [p, h1, o.out_opp]
    cases T d <;> cases o.out d <;> rfl
  · rw [Fintype.sum_prod_type, Finset.sum_congr rfl fun c _ => (hloc c).2,
      ← Finset.sum_filter_add_sum_filter_not univ (· ∈ V)] at hT
    rw [Finset.sum_eq_zero (s := univ.filter (· ∈ V)) fun c hc => if_pos (mem_filter.1 hc).2,
      zero_add, Finset.sum_congr rfl fun c hc => if_neg (mem_filter.1 hc).2, ← Finset.mul_sum,
      show univ.filter (fun c => c ∉ V) = Vᶜ by ext; simp] at hT
    rw [hT]
    ring

/-- **The bound by the virtual crossings.**  The absolute sums of the weights over all loops of a
state of a planar code, both directions counted, total at most four times the number of virtual
crossings: the arrow numbers, half the absolute sums of one direction each, total at most that
number. -/
theorem loopSums_sum_le (hD : D.IsPlanar) (o : D.Orientation) (V : Finset D.Crossing)
    (δ : Equiv.Perm D.Dart) (w : D.Dart → ℤ) (h : StateSplice o V δ w) :
    (loopSums D.edgePerm δ w).sum ≤ 4 * V.card := by
  obtain ⟨p, hp, -, hPc, hT⟩ := h.exists_flows
  have hbound := hD.abs_sum_flowMeet_le_card _ _ (o.part_edge fun d => by rw [hp d])
    (fun c => o.sum_part_not (hPc c)) (o.part_edge hp) hPc
    (fun d => by rw [mul_comm]; exact o.part_mul_part_not p d) V
    (fun c _ => o.abs_flowMeet_part_le_one (hPc c))
  have := le_abs_self (∑ c ∈ Vᶜ, PD.flowMeet (fun i => o.part (fun e => !p e) (c, i))
    fun i => o.part p (c, i))
  omega

end Virtual.Arrow
