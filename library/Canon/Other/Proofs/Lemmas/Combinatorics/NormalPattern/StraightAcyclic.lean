import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.LayerCycles

/-!
# Two layers glued straight are acyclic

A cycle of the glued pattern splits into one chain in each layer, with the same ends at the two
sides of every gap. Completed along the flow these are cycles of the layers, which bound.

## Main results

* `Canon.TetraComplex.Pattern.Layering.IsStraight.isAcyclic`: the glued pattern is acyclic.
-/

namespace Canon.TetraComplex.Pattern.Layering

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {L : P.Layering}
  {F : Finset V} {x y : Finset V × ℤ} {g : (Finset V × ℤ) × (Finset V × ℤ)}

/-- The glued copies of each layer carry its arcs. -/
theorem IsStraight.isCarried (hS : L.IsStraight) (c : ZMod 2) :
    L.IsCarried c (L.straight hS) (L.glued c) where
  fst_eq := L.glued_fst c
  inj _ _ h := L.glued_inj h
  mem _ hx := (L.glued_eq_pos hx).2
  partner _ _ hi hin := hS.straightPartner_glued hi hin

/-- A point of the second layer glued to a copy of the first is a lift point, glued to its twin. -/
theorem exists_node_of_glued_eq (h : L.glued 1 y = L.pos 0 x) :
    ∃ g ∈ P.nodes L.flow, y = L.node 1 g ∧ x = L.node 0 g := by
  rw [glued, if_neg one_ne_zero] at h
  by_cases hn : ∃ g ∈ P.nodes L.flow, L.node 1 g = y
  · obtain ⟨g, hg, rfl⟩ := hn
    rw [L.glue_node hg] at h
    exact ⟨g, hg, rfl, (L.pos_inj h).2.symm⟩
  · rw [L.glue_of_not_node fun g hg e => hn ⟨g, hg, e⟩] at h
    exact absurd (L.pos_inj h).1 (by decide)

/-- The glued pattern is acyclic, provided that a circuit is the frontier of one of the regions. -/
theorem IsStraight.isAcyclic (hS : L.IsStraight) (hP : P.IsAcyclic)
    (hcl : L.IsCircuit → ∃ c, P.frontier (L.region c) = P.pushFlow L.lift c L.flow) :
    (L.straight hS).IsAcyclic := by
  classical
  intro z hz
  have hone : ∀ t : ZMod 2, t ≠ 0 → t = 1 := by decide
  have hzf := L.isMinimalFlow.1
  have hflow : ∀ c g, g ∈ P.nodes L.flow → ∀ F,
      P.pushFlow L.lift c L.flow F (L.node c g) = L.flow F g := fun c g hg F =>
    pushFlow_apply L.isMinimalFlow L.isReduced L.isCoorientation L.isLift (fun _ _ h => h) hg F
  let u : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if P.IsIncidence F x ∧ L.IsIn 0 F x then z F (L.glued 0 x) else 0
  let v : Finset V → Finset V × ℤ → ZMod 2 := fun F x =>
    if P.IsIncidence F x ∧ L.IsIn 1 F x ∧ P.pushFlow L.lift 1 L.flow F x = 0 then z F (L.glued 1 x)
    else 0
  have hu : ∀ F x, u F x ≠ 0 → L.IsIn 0 F x := fun F x h => by
    by_contra hn
    exact h (if_neg fun e => hn e.2)
  have hv : ∀ F x, v F x ≠ 0 → L.IsIn 1 F x := fun F x h => by
    by_contra hn
    exact h (if_neg fun e => hn e.2.1)
  have hp := pushFlow_mem_chains L.isMinimalFlow L.isReduced L.isLift (fun _ _ h => h)
    (fun F g h => hzf.2.1 F g (isStrip_of_ne_zero hzf h).1) 1
  have huc : u ∈ P.chains := by
    refine ⟨fun F x h => if_neg fun e => h e.1, fun F x hi => ?_⟩
    by_cases h : L.IsIn 0 F x
    · simp only [u, if_pos (⟨hi, h⟩ : _ ∧ _), if_pos (⟨hi.partner, (L.isIn_partner hi).2 h⟩ : _ ∧
        _)]
      rw [← hS.straightPartner_glued hi h]
      exact hz.1.2 F _ ((hS.isCarried 0).incidence hi h)
    · simp [u, h, L.isIn_partner hi]
  have hvc : v ∈ P.chains := by
    refine ⟨fun F x h => if_neg fun e => h e.1, fun F x hi => ?_⟩
    by_cases h : L.IsIn 1 F x ∧ P.pushFlow L.lift 1 L.flow F x = 0
    · simp only [v, if_pos (⟨hi, h⟩ : _ ∧ _), if_pos (⟨hi.partner, (L.isIn_partner hi).2 h.1,
        (hp.2 F x hi).trans h.2⟩ : _ ∧ _ ∧ _)]
      rw [← hS.straightPartner_glued hi h.1]
      exact hz.1.2 F _ ((hS.isCarried 1).incidence hi h.1)
    · simp only [v]
      rw [if_neg fun e => h ⟨(L.isIn_partner hi).1 e.2.1, (hp.2 F x hi).symm.trans e.2.2⟩,
        if_neg fun e => h e.2]
  -- the cycle is the sum of its parts in the layers
  have hsum : z = P.moved (L.glued 0) u + P.moved (L.glued 1) v := by
    funext F q
    by_cases hi : (L.straight hS).IsIncidence F q
    swap
    · have hout := add_mem ((hS.isCarried 0).moved_mem_chains huc hu)
        ((hS.isCarried 1).moved_mem_chains hvc hv)
      rw [hz.1.1 F q hi, hout.1 F q hi]
    obtain ⟨c, x, hix, hin, rfl⟩ := hS.exists_glued hi.2.1 hi.1 hi.2.2
    rw [Pi.add_apply, Pi.add_apply]
    rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) c with rfl | rfl
    · rw [moved_apply (fun _ _ h => L.glued_inj h) u F hix.2.1]
      simp only [u, if_pos (⟨hix, hin⟩ : _ ∧ _)]
      refine (add_eq_left.2 <| by_contra fun h => ?_).symm
      obtain ⟨y, -, hy, hne⟩ := exists_of_moved_ne_zero h
      obtain ⟨g, hg, rfl, rfl⟩ := exists_node_of_glued_eq (hy.trans (if_pos rfl))
      simp only [v, ne_eq, ite_eq_right_iff, not_forall] at hne
      obtain ⟨⟨hiy, hny, h0⟩, -⟩ := hne
      exact (hS.isIn_iff hg (Finset.mem_filter.2 ⟨hi.1,
        (liftPoint_spec (Finset.mem_filter.1 hg).1 0).2 ▸ hix.2.2⟩)
        ((hflow 1 g hg F).symm.trans h0)).1 hin hny
    · rw [moved_apply (fun _ _ h => L.glued_inj h) v F hix.2.1]
      by_cases hn : ∃ g ∈ P.nodes L.flow, L.node 1 g = x
      · obtain ⟨g, hg, rfl⟩ := hn
        have e : L.glued 1 (L.node 1 g) = L.glued 0 (L.node 0 g) := by
          simp [glued, L.glue_node hg]
        have hF : F ∈ K.trianglesAt g.1.1 := Finset.mem_filter.2 ⟨hi.1,
          (liftPoint_spec (Finset.mem_filter.1 hg).1 1).2 ▸ hix.2.2⟩
        rw [e, moved_apply (fun _ _ h => L.glued_inj h) u F (L.incidence_node hg hF).2.1]
        simp only [u, v, hflow 1 g hg F, e]
        by_cases h0 : L.flow F g = 0
        · rw [if_neg fun h => (hS.isIn_iff hg hF h0).1 h.2 hin, if_pos ⟨hix, hin, h0⟩, zero_add]
        · rw [if_pos ⟨L.incidence_node hg hF, L.isIn_node h0⟩, if_neg fun h => h0 h.2.2, add_zero]
      · push Not at hn
        have h1 : P.pushFlow L.lift 1 L.flow F x = 0 :=
          pushFlow_eq_zero L.isMinimalFlow (fun _ _ h => h) hn F
        simp only [v, if_pos (⟨hix, hin, h1⟩ : _ ∧ _ ∧ _)]
        refine (add_eq_right.2 <| by_contra fun h => ?_).symm
        obtain ⟨y, -, hy, -⟩ := exists_of_moved_ne_zero h
        obtain ⟨g, hg, hxg, -⟩ := exists_node_of_glued_eq (hy.symm.trans (if_pos rfl))
        exact hn g hg hxg.symm
  -- their boundaries sit at the lift points and agree
  have hbd : ∀ q, boundary (K := K) (P.moved (L.glued 0) u) q +
      boundary (K := K) (P.moved (L.glued 1) v) q = 0 := fun q => by
    rw [← Pi.add_apply (boundary (K := K) (P.moved (L.glued 0) u)), ← map_add, ← hsum]
    exact congrFun (LinearMap.mem_ker.1 hz.2) q
  have hfib : ∀ c, ∀ w : Finset V → Finset V × ℤ → ZMod 2, ∀ x ∈ P.pts,
      boundary (K := K) (P.moved (L.glued c) w) (L.glued c x) = boundary (K := K) w x :=
    fun c w x hx => by
      rw [boundary_moved (L.glued_fst c)]
      exact Finset.sum_eq_single_of_mem x (Finset.mem_filter.2 ⟨hx, rfl⟩)
        fun y hy hne => absurd (L.glued_inj (Finset.mem_filter.1 hy).2) hne
  have hnone : ∀ c, ∀ w : Finset V → Finset V × ℤ → ZMod 2, ∀ q, (∀ x, L.glued c x ≠ q) →
      boundary (K := K) (P.moved (L.glued c) w) q = 0 := fun c w q hq => by
    rw [boundary_moved (L.glued_fst c)]
    exact Finset.sum_eq_zero fun x hx => absurd (Finset.mem_filter.1 hx).2 (hq x)
  have bu : ∀ x ∈ P.pts, (∀ g ∈ P.nodes L.flow, L.node 0 g ≠ x) →
      boundary (K := K) u x = 0 := fun x hx hn => by
    have h := hbd (L.glued 0 x)
    rw [hfib 0 u x hx, hnone 1 v _ fun y hy => ?_, add_zero] at h
    · exact h
    · obtain ⟨g, hg, -, hxg⟩ := exists_node_of_glued_eq (hy.trans (if_pos rfl))
      exact hn g hg hxg.symm
  have bv : ∀ x ∈ P.pts, (∀ g ∈ P.nodes L.flow, L.node 1 g ≠ x) →
      boundary (K := K) v x = 0 := fun x hx hn => by
    have h := hbd (L.glued 1 x)
    rw [hfib 1 v x hx, hnone 0 u _ fun y hy => ?_, zero_add] at h
    · exact h
    · obtain ⟨g, hg, hxg, -⟩ := exists_node_of_glued_eq (hy.symm.trans (if_pos rfl))
      exact hn g hg hxg.symm
  have buv : ∀ g ∈ P.nodes L.flow,
      boundary (K := K) v (L.node 1 g) = boundary (K := K) u (L.node 0 g) := fun g hg => by
    have hp := fun c => (liftPoint_spec (u := L.lift) (Finset.mem_filter.1 hg).1 c).1
    have h := hbd (L.glued 0 (L.node 0 g))
    rw [hfib 0 u _ (hp 0), show L.glued 0 (L.node 0 g) = L.glued 1 (L.node 1 g) by
      simp [glued, L.glue_node hg], hfib 1 v _ (hp 1)] at h
    exact (CharTwo.add_eq_zero.1 h).symm
  obtain ⟨w, hw0, hwm, hwe⟩ := L.exists_weight (fun g => boundary (K := K) u (L.node 0 g)) (by
    refine ((Finset.sum_image (f := boundary (K := K) u) (g := L.node 0)
      fun g hg h hh e => L.node_inj hg hh e).symm.trans ?_).trans (sum_boundary_eq_zero huc)
    refine Finset.sum_subset (fun x hx => ?_) fun x hx hn => bu x hx fun g hg e =>
      hn (Finset.mem_image.2 ⟨g, hg, e⟩)
    obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
    exact (liftPoint_spec (Finset.mem_filter.1 hg).1 0).1)
  have hpush : ∀ F q, P.moved (L.glued 0) (P.pushFlow L.lift 0 w) F q =
      P.moved (L.glued 1) (P.pushFlow L.lift 1 w) F q := fun F q => by
    rw [L.moved_pushFlow, L.moved_pushFlow, Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun g hg => ?_
    by_cases h : w F g = 0
    · simp [h]
    · rw [show L.glued 1 (L.node 1 g) = L.glued 0 (L.node 0 g) by
        simp [glued, L.glue_node ((mem_nodes hzf).2 ⟨F, fun e => h (hw0 F g e)⟩)]]
  have hcyc : ∀ (c : ZMod 2) (a : Finset V → Finset V × ℤ → ZMod 2), a ∈ P.chains →
      (∀ x ∈ P.pts, (∀ g ∈ P.nodes L.flow, L.node c g ≠ x) → boundary (K := K) a x = 0) →
      (∀ g ∈ P.nodes L.flow, boundary (K := K) a (L.node c g) =
        boundary (K := K) u (L.node 0 g)) →
      a + P.pushFlow L.lift c w ∈ P.cycles := fun c a ha h₁ h₂ => by
    refine ⟨add_mem ha (pushFlow_mem_chains L.isMinimalFlow L.isReduced L.isLift hw0 hwm c),
      LinearMap.mem_ker.2 (funext fun x => ?_)⟩
    rw [map_add, Pi.add_apply, Pi.zero_apply]
    by_cases hn : ∃ g ∈ P.nodes L.flow, L.node c g = x
    · obtain ⟨g, hg, rfl⟩ := hn
      rw [h₂ g hg, L.boundary_pushFlow_node hw0 hg, hwe g hg]
      exact CharTwo.add_self_eq_zero _
    · push Not at hn
      rw [L.boundary_pushFlow_eq_zero hw0 hn, add_zero]
      by_cases hx : x ∈ P.pts
      · exact h₁ x hx hn
      · exact boundary_eq_zero_of_notMem ha hx
  have hbound : ∀ c, L.IsCircuit →
      P.moved (L.glued c) (P.pushFlow L.lift c L.flow) ∈ (L.straight hS).boundaries := by
    intro c hc
    have hsame : ∀ a b : ZMod 2, P.moved (L.glued a) (P.pushFlow L.lift a L.flow) =
        P.moved (L.glued b) (P.pushFlow L.lift b L.flow) := by
      have e : P.moved (L.glued 0) (P.pushFlow L.lift 0 L.flow) =
          P.moved (L.glued 1) (P.pushFlow L.lift 1 L.flow) := funext fun F => funext fun q => by
        rw [L.moved_pushFlow, L.moved_pushFlow, Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun g hg => ?_
        by_cases h : L.flow F g = 0
        · simp [h]
        · rw [show L.glued 1 (L.node 1 g) = L.glued 0 (L.node 0 g) by
            simp [glued, L.glue_node ((mem_nodes hzf).2 ⟨F, h⟩)]]
      intro a b
      rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) a with rfl | rfl <;>
        rcases (by decide : ∀ a : ZMod 2, a = 0 ∨ a = 1) b with rfl | rfl
      exacts [rfl, e, e.symm, rfl]
    obtain ⟨d, hd⟩ := hcl hc
    rw [hsame c d, ← hd]
    exact (hS.isCarried d).moved_frontier_mem L.region_mem fun _ _ h => h
  have hin : ∀ c (a : Finset V → Finset V × ℤ → ZMod 2), (∀ F x, a F x ≠ 0 → L.IsIn c F x) →
      ∀ F x, (a + P.pushFlow L.lift c w) F x ≠ 0 → L.IsIn c F x := fun c a ha F x h => by
    by_cases h' : a F x = 0
    · exact L.isIn_of_pushFlow_ne_zero hw0 fun e => h (by simp [h', e])
    · exact ha F x h'
  have key : z = P.moved (L.glued 0) (u + P.pushFlow L.lift 0 w) +
      P.moved (L.glued 1) (v + P.pushFlow L.lift 1 w) := funext fun F => funext fun q => by
    simp only [hsum, map_add, Pi.add_apply, hpush]
    exact (by decide : ∀ a b k : ZMod 2, a + b = a + k + (b + k)) _ _ _
  rw [key]
  exact add_mem
    ((hS.isCarried 0).moved_mem_boundaries hP (hcyc 0 u huc bu fun _ _ => rfl) (hin 0 u hu)
      (hbound 0))
    ((hS.isCarried 1).moved_mem_boundaries hP (hcyc 1 v hvc bv buv) (hin 1 v hv) (hbound 1))

end Canon.TetraComplex.Pattern.Layering
