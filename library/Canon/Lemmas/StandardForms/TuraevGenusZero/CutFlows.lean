/-
Flows across a two-cut, and planarity of the code with one side turned over.
-/
import Canon.Lemmas.StandardForms.TuraevGenusZero.Cut
import Canon.Lemmas.Diagram.Component
import Canon.Lemmas.Diagram.Orientable
import Canon.Lemmas.Diagram.Raw.Flows
import Canon.Lemmas.Diagram.Realization.Sweep
import Mathlib.Tactic.LinearCombination

/-!
# Flows across a two-cut

The two boundary arcs of a two-cut of a planar code carry opposite amounts of every flow and lie
on one component, and the two faces on either side of them are common to both arcs.  So each side,
with the two arcs going to one further vertex, is again planar: it can be swept
(`Diagram.Realization.Sweepable`), and turning it over keeps the code planar.

* `StandardForms.TuraevGenusZero.IsTwoCut.potential_left`, `potential_right`: the common faces.
* `StandardForms.TuraevGenusZero.IsTwoCut.isPlanarPairing_flipEdge`: the code turned over is
  planar.
* `StandardForms.TuraevGenusZero.IsTwoCut.sweepable`: a side of a two-cut can be swept.
-/

open Diagram

namespace StandardForms.TuraevGenusZero

variable {D : PD} {S : D.Crossing → Bool} {p q : D.Dart}

/-- A function on darts that changes sign along the arcs inside a side and sums to zero at its
crossings takes opposite values at the inner ends of the two boundary arcs. -/
theorem IsTwoCut.apply_edge_add (h : IsTwoCut D S p q) (z : D.Dart → ℤ)
    (hz : ∀ d : D.Dart, S d.1 = true → S (D.edge d).1 = true → z (D.edge d) = -z d)
    (hc : ∀ c, S c = true → ∑ i : ZMod 4, z (c, i) = 0) :
    z (D.edge p) + z (D.edge q) = 0 := by
  classical
  have htot : ∑ d ∈ Finset.univ.filter (fun d : D.Dart => S d.1 = true), z d = 0 := by
    have e : (Finset.univ.filter fun d : D.Dart => S d.1 = true) =
        (Finset.univ.filter fun c => S c = true) ×ˢ Finset.univ := by
      ext d
      simp
    rw [e, Finset.sum_product]
    exact Finset.sum_eq_zero fun c hc' => hc c (Finset.mem_filter.1 hc').2
  rw [← Finset.sum_filter_add_sum_filter_not _ (fun d : D.Dart => S (D.edge d).1 = true)] at htot
  have hin : ∑ d ∈ (Finset.univ.filter fun d : D.Dart => S d.1 = true).filter
      (fun d => S (D.edge d).1 = true), z d = 0 := by
    refine Finset.sum_involution (fun d _ => D.edge d) (fun d hd => ?_) (fun d _ _ => D.edge_ne d)
      (fun d hd => ?_) (fun d _ => D.edge_edge d)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd
      rw [hz d hd.1 hd.2, add_neg_cancel]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hd ⊢
      exact ⟨hd.2, by rw [D.edge_edge]; exact hd.1⟩
  have hout : (Finset.univ.filter fun d : D.Dart => S d.1 = true).filter
      (fun d => ¬S (D.edge d).1 = true) = {D.edge p, D.edge q} := by
    ext d
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Bool.not_eq_true]
    constructor
    · rintro ⟨h₁, h₂⟩
      rcases h.boundary (D.edge d) h₂ (by rw [D.edge_edge]; exact h₁) with e | e
      · exact Or.inl (by rw [← e, D.edge_edge])
      · exact Or.inr (by rw [← e, D.edge_edge])
    · rintro (rfl | rfl) <;>
        simp [D.edge_edge, h.inside_left, h.inside_right, h.outside_left, h.outside_right]
  rw [hin, zero_add, hout, Finset.sum_pair] at htot
  · exact htot
  · exact fun e => h.ne (by simpa [D.edge_edge] using congrArg D.edge e)

/-- The flow that runs once along the component of the dart `p`, with the directions `o`. -/
def componentFlow (o : D.Orientation) (p : D.Dart) (d : D.Dart) : ℤ :=
  if D.componentOf d = D.componentOf p then (if o.out d then 1 else -1) else 0

/-- The flow along a component changes sign along every arc. -/
theorem componentFlow_edge (o : D.Orientation) (p d : D.Dart) :
    componentFlow o p (D.edge d) = -componentFlow o p d := by
  simp only [componentFlow, PD.componentOf_edge, o.out_edge]
  cases o.out d <;> split_ifs <;> simp_all

/-- The flow along a component sums to zero at every crossing. -/
theorem sum_componentFlow (o : D.Orientation) (p : D.Dart) (c : D.Crossing) :
    ∑ i : ZMod 4, componentFlow o p (c, i) = 0 := by
  have hopp : ∀ d, componentFlow o p (D.opp d) = -componentFlow o p d := by
    intro d
    simp only [componentFlow, PD.componentOf_opp, o.out_opp]
    cases o.out d <;> split_ifs <;> simp_all
  have h0 : componentFlow o p (c, 0 + 2) = -componentFlow o p (c, 0) := hopp (c, 0)
  have h1 : componentFlow o p (c, 0 + 3) = -componentFlow o p (c, 0 + 1) := by
    have e : ((c, 0 + 3) : D.Dart) = D.opp (c, 0 + 1) :=
      Prod.ext rfl ((by decide : (0 + 3 : ZMod 4) = 0 + 1 + 2))
    rw [e, hopp]
  rw [Realization.sum_zmod4 (fun i => componentFlow o p (c, i)) 0]
  rw [h0, h1]
  ring

/-- The flow along the component of `p` does not vanish at `p`. -/
theorem componentFlow_self_ne_zero (o : D.Orientation) (p : D.Dart) :
    componentFlow o p p ≠ 0 := by
  simp only [componentFlow, if_true]
  cases o.out p <;> simp

/-- The flow along the component of one boundary arc runs back along the other. -/
theorem IsTwoCut.componentFlow_right (h : IsTwoCut D S p q) (o : D.Orientation) :
    componentFlow o p q = -componentFlow o p p := by
  have := h.apply_edge_add (componentFlow o p) (fun d _ _ => componentFlow_edge o p d)
    fun c _ => sum_componentFlow o p c
  rw [componentFlow_edge, componentFlow_edge] at this
  omega

/-- A function constant around the faces is constant along the powers of the permutation that
follows an arc and turns to the next dart counterclockwise. -/
theorem apply_pow_facePerm {β : Type*} (g : D.Dart → β)
    (hg : ∀ d, g (D.rot (D.edge d)) = g d) (n : ℕ) (d : D.Dart) :
    g (((D.rotPerm * D.edgePerm) ^ n) d) = g d := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (hg _).trans ih

/-- **The face on one side of the first boundary arc reaches the second one.**  A potential takes
at `p` the value that it takes at the inner end of the arc from `q`. -/
theorem IsTwoCut.potential_left (h : IsTwoCut D S p q) {g : D.Dart → ℚ}
    (hg : ∀ d, g (D.rot (D.edge d)) = g d) : g p = g (D.edge q) := by
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨g₀, hg₀, hz₀⟩ := exists_flow_potential D.edge D.edge_edge D.edge_ne
    ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) (componentFlow o p)
    (componentFlow_edge o p) (sum_componentFlow o p)
  set F : Equiv.Perm D.Dart := D.rotPerm * D.edgePerm with hF
  have h1 : S ((F ^ 1) p).1 = true := by
    rw [pow_one]
    exact h.inside_left
  have hex : ∃ n, 0 < n ∧ S ((F ^ n) p).1 = false :=
    ⟨orderOf F, orderOf_pos F, by rw [pow_orderOf_eq_one]; exact h.outside_left⟩
  obtain ⟨hpos, hout⟩ := Nat.find_spec hex
  obtain ⟨n, hn⟩ : ∃ n, Nat.find hex = n + 1 := ⟨Nat.find hex - 1, by omega⟩
  have hn0 : n ≠ 0 := by
    rintro rfl
    rw [hn, h1] at hout
    simp at hout
  have hin : S ((F ^ n) p).1 = true := by
    have := Nat.find_min hex (m := n) (by omega)
    simpa [Nat.pos_of_ne_zero hn0] using this
  rw [hn, pow_succ', Equiv.Perm.mul_apply] at hout
  have hout' : S (D.edge ((F ^ n) p)).1 = false := hout
  rcases h.boundary (D.edge ((F ^ n) p)) hout' (by rw [D.edge_edge]; exact hin) with e | e
  · exfalso
    have e' : (F ^ n) p = D.edge p := (D.edge_edge _).symm.trans (congrArg D.edge e)
    have h3 := apply_pow_facePerm g₀ (fun d => hg₀ d) n p
    rw [← hF, e'] at h3
    have h4 := hz₀ p
    rw [h3, sub_self] at h4
    exact componentFlow_self_ne_zero o p (by exact_mod_cast h4)
  · have e' : (F ^ n) p = D.edge q := (D.edge_edge _).symm.trans (congrArg D.edge e)
    have h3 := apply_pow_facePerm g hg n p
    rw [← hF, e'] at h3
    exact h3.symm

/-- A potential takes at `q` the value that it takes at the inner end of the arc from `p`. -/
theorem IsTwoCut.potential_right (h : IsTwoCut D S p q) {g : D.Dart → ℚ}
    (hg : ∀ d, g (D.rot (D.edge d)) = g d) : g q = g (D.edge p) :=
  h.symm.potential_left hg

/-- Turning a crossing over reverses the order of its darts. -/
theorem flipDart_add_one (X : D.Crossing → Bool) (d : D.Dart) (hd : X d.1 = true) :
    D.rot (flipDart X (D.rot d)) = flipDart X d := by
  obtain ⟨c, i⟩ := d
  have hd' : X c = true := hd
  simp [flipDart, PD.rot, hd']

/-- **One side of a two-cut may be turned over in the plane.**  The arcs after turning over
satisfy Euler's formula. -/
theorem IsTwoCut.isPlanarPairing_flipEdge (h : IsTwoCut D S p q) :
    IsPlanarPairing (flipEdge D S) := by
  refine (isPlanarPairing_iff (flipEdge_flipEdge S)).2
    (faceCount_eq_of_flows _ _ (flipEdge_ne S) fun z hz hc => ?_)
  obtain ⟨g, hg, hgz⟩ := exists_flow_potential D.edge D.edge_edge D.edge_ne
    ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) (fun d => z (flipDart S d))
    (fun d => by
      have := hz (flipDart S d)
      rwa [flipEdge, flipDart_flipDart] at this)
    (fun c => by
      cases hS : S c
      · simpa [flipDart, hS] using hc c
      · rw [← hc c]
        refine Fintype.sum_equiv (Equiv.neg (ZMod 4)) _ _ fun i => ?_
        simp [flipDart, hS])
  have hg' : ∀ d, g (D.rot (D.edge d)) = g d := hg
  have hgr : ∀ d, g (D.rot d) = g (D.edge d) := fun d => by
    have := hg' (D.edge d)
    rwa [D.edge_edge] at this
  have hp := h.potential_left hg'
  have hq := h.potential_right hg'
  obtain ⟨C, hC⟩ : ∃ C, C = g p + g (D.edge p) := ⟨_, rfl⟩
  have hfix : ∀ d : D.Dart, S d.1 = false → flipDart S d = d := fun d hd => by simp [flipDart, hd]
  have hCb : ∀ d : D.Dart, S d.1 = false → S (D.edge d).1 = true → C = g d + g (D.edge d) := by
    intro d h₁ h₂
    rcases h.boundary d h₁ h₂ with rfl | rfl
    · exact hC
    · rw [hC, hp, ← hq]
      ring
  refine ⟨fun d => if S d.1 then C - g (D.edge (flipDart S d)) else g d, fun d => ?_, fun d => ?_⟩
  · have key : ∀ x : D.Dart,
        (if S x.1 then C - g (D.edge (flipDart S (D.rot x))) else g (D.rot x)) =
          if S (flipEdge D S x).1 then C - g (D.edge (flipDart S (flipEdge D S x)))
          else g (flipEdge D S x) := by
      intro x
      have hfe : flipDart S (flipEdge D S x) = D.edge (flipDart S x) := flipDart_flipDart S _
      rw [hfe, D.edge_edge]
      show _ = if S (D.edge (flipDart S x)).1 then _ else _
      cases hx : S x.1
      · rw [hfix x hx]
        cases he : S (D.edge x).1
        · simp only [Bool.false_eq_true, if_false, flipEdge, hfix x hx, hfix _ he]
          exact hgr x
        · simp only [Bool.false_eq_true, if_false, if_true]
          rw [hgr x, hCb x hx he]
          ring
      · have h1 : g (D.edge (flipDart S (D.rot x))) = g (flipDart S x) := by
          rw [← hgr, flipDart_add_one S x hx]
        simp only [if_true, h1]
        cases he : S (D.edge (flipDart S x)).1
        · simp only [Bool.false_eq_true, if_false, flipEdge, hfix _ he]
          rw [hCb _ he (by rw [D.edge_edge]; exact hx), D.edge_edge]
          ring
        · simp
    have := key (flipEdge D S d)
    rw [flipEdge_flipEdge] at this
    exact this
  · rw [show z d = (fun d => z (flipDart S d)) (flipDart S d) by simp [flipDart_flipDart],
      hgz (flipDart S d)]
    have hfe : flipDart S (flipEdge D S d) = D.edge (flipDart S d) := flipDart_flipDart S _
    simp only [hfe, D.edge_edge]
    show _ = _ - if S (D.edge (flipDart S d)).1 then _ else g (flipEdge D S d)
    cases hd : S d.1
    · rw [hfix d hd]
      cases he : S (D.edge d).1
      · simp [flipEdge, hfix d hd, hfix _ he]
      · simp only [Bool.false_eq_true, if_false, if_true]
        rw [hCb d hd he]
        ring
    · cases he : S (D.edge (flipDart S d)).1
      · simp only [Bool.false_eq_true, if_false, if_true, flipEdge, hfix _ he]
        rw [hCb _ he (by rw [D.edge_edge]; exact hd), D.edge_edge]
        ring
      · simp only [if_true]
        ring

/-- A side of a two-cut, with its two boundary arcs cut by a line, is a state of the sweep. -/
theorem IsTwoCut.isState (h : IsTwoCut D S p q) :
    Realization.IsState D.edge (Finset.univ.filter fun c => S c = true) [p, q] where
  nodup := by simp [h.ne]
  notMem d hd := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
    rcases hd with rfl | rfl <;> simp [h.outside_left, h.outside_right]
  active_edge d hd := by
    simp only [Realization.Active, Finset.mem_filter, Finset.mem_univ, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at hd ⊢
    rcases hd with hd | rfl | rfl
    · cases he : S (D.edge d).1
      · exact Or.inr (h.boundary _ he (by rw [D.edge_edge]; exact hd))
      · exact Or.inl rfl
    · exact Or.inl h.inside_left
    · exact Or.inl h.inside_right

/-- The flows of a side of a two-cut have potentials: they extend to flows of the whole code along
the component through the boundary arcs. -/
theorem IsTwoCut.hasPotentials (h : IsTwoCut D S p q) :
    Realization.HasPotentials D.edge (Finset.univ.filter fun c => S c = true) [p, q] := by
  intro z hz hk
  obtain ⟨o⟩ := D.nonempty_orientation
  obtain ⟨t, ht⟩ : ∃ t, t = componentFlow o p := ⟨_, rfl⟩
  have hA : ∀ d : D.Dart, S d.1 = true →
      Realization.Active (Finset.univ.filter fun c => S c = true) [p, q] d := fun d hd =>
    Or.inl (by simp [hd])
  have htp : t p * t p = 1 := by
    simp only [ht, componentFlow, if_true]
    cases o.out p <;> simp
  have hsum : z (D.edge p) + z (D.edge q) = 0 :=
    h.apply_edge_add z (fun d hd _ => hz d (hA d hd)) fun c hc => hk c (by simp [hc])
  have hzp : z (D.edge p) = -z p := hz p (Or.inr (by simp))
  have hzq : z (D.edge q) = -z q := hz q (Or.inr (by simp))
  have htq : t q = -t p := by rw [ht]; exact h.componentFlow_right o
  obtain ⟨z', hz'⟩ : ∃ z' : D.Dart → ℤ,
      z' = fun d => if S d.1 then z d else z p * t p * t d := ⟨_, rfl⟩
  have hte : ∀ d, t (D.edge d) = -t d := by rw [ht]; exact componentFlow_edge o p
  have hz'q : z' q = z q := by
    simp only [hz', h.outside_right, Bool.false_eq_true, if_false, htq]
    linear_combination (-z p) * htp + hsum - hzp - hzq
  have hz'p : z' p = z p := by
    simp only [hz', h.outside_left, Bool.false_eq_true, if_false]
    linear_combination (z p) * htp
  have hbd : ∀ d : D.Dart, S d.1 = false → S (D.edge d).1 = true →
      z' (D.edge d) = -z' d := by
    intro d h₁ h₂
    have e : z' (D.edge d) = z (D.edge d) := by simp [hz', h₂]
    rcases h.boundary d h₁ h₂ with rfl | rfl
    · rw [e, hz'p, hzp]
    · rw [e, hz'q, hzq]
  obtain ⟨g, hg, hgz⟩ := exists_flow_potential D.edge D.edge_edge D.edge_ne
    ((isPlanarPairing_iff D.edge_edge).1 D.planar.out) z'
    (fun d => by
      cases h₁ : S d.1 <;> cases h₂ : S (D.edge d).1
      · simp [hz', h₁, h₂, hte]
      · exact hbd d h₁ h₂
      · have := hbd (D.edge d) h₂ (by rw [D.edge_edge]; exact h₁)
        rw [D.edge_edge] at this
        omega
      · simp [hz', h₁, h₂, hz d (hA d h₁)])
    (fun c => by
      cases hS : S c
      · simp only [hz', hS, Bool.false_eq_true, if_false, ← Finset.mul_sum, ht,
          sum_componentFlow, mul_zero]
      · simpa [hz', hS] using hk c (by simp [hS]))
  refine ⟨g, fun d _ => ?_, ?_, fun d hd => ?_⟩
  · have := hg (D.edge d)
    rwa [D.edge_edge] at this
  · rw [Cycle.chain_coe_cons]
    simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
      and_true]
    exact ⟨h.potential_right hg, h.potential_left hg⟩
  · rw [← hgz d]
    rcases hd with hd | hd
    · rw [show z' d = z d by simp [hz', (Finset.mem_filter.1 hd).2]]
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
      rcases hd with rfl | rfl
      · rw [hz'p]
      · rw [hz'q]

/-- A side of a two-cut can be taken apart from the outside. -/
theorem IsTwoCut.sweepable (h : IsTwoCut D S p q) :
    Realization.Sweepable D.edge (Finset.univ.filter fun c => S c = true) [p, q] :=
  Realization.sweepable_of_hasPotentials D.edge_edge D.edge_ne _ _ _ le_rfl h.isState
    h.hasPotentials

end StandardForms.TuraevGenusZero
