import Canon.Other.Proofs.Lemmas.Combinatorics.NormalPattern.FoldBand

/-!
# A fold is acyclic

A cycle of a fold splits into cycles of the two layers and a cycle on the band, once weights on
the strips carry off the ends that the turns leave in each layer. All three bound.
-/

namespace Canon.TetraComplex.Pattern.Layering

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {P : K.Pattern} {L : P.Layering}
  {F : Finset V} {x : Finset V × ℤ} {c : ZMod 2}

/-- The copies of a layer carry its arcs into the fold. -/
theorem IsFold.isCarried (hS : L.IsFold) (c : ZMod 2) : L.IsCarried c (L.fold hS) (L.pos c) where
  fst_eq _ := rfl
  inj _ _ h := (L.pos_inj h).2
  mem x hx := L.mem_foldPts.2 ⟨c, x, hx, rfl⟩
  partner _ _ _ hin := L.foldPartner_of_isIn hin

/-- A chain carried to the copies of one layer, read at a copy. -/
theorem moved_pos {z : Finset V → Finset V × ℤ → ZMod 2} (hz : z ∈ P.chains) (d : ZMod 2)
    (F : Finset V) (x : Finset V × ℤ) :
    P.moved (L.pos c) z F (L.pos d x) = if c = d then z F x else 0 := by
  by_cases hx : x ∈ P.pts ∧ c = d
  · obtain ⟨hx, rfl⟩ := hx
    rw [if_pos rfl, moved_apply (fun _ _ h => (L.pos_inj h).2) z F hx]
  refine (by_contra fun h => ?_ : P.moved (L.pos c) z F (L.pos d x) = 0).trans ?_
  · obtain ⟨y, hy, e, -⟩ := exists_of_moved_ne_zero h
    obtain ⟨rfl, rfl⟩ := L.pos_inj e
    exact hx ⟨hy, rfl⟩
  · split_ifs with h
    · exact (hz.1 F x fun hi => hx ⟨hi.2.1, h⟩).symm
    · rfl

/-- A fold of an acyclic pattern is acyclic, if the lift of a circuit is the frontier of its
region in one of the layers and each gap on the boundary has a single strip. -/
theorem IsFold.isAcyclic_fold (hS : L.IsFold) (hP : P.IsAcyclic)
    (hcl : L.IsCircuit → ∃ c, P.frontier (L.region c) = P.pushFlow L.lift c L.flow)
    (hnode : L.HasSimpleEnds) : (L.fold hS).IsAcyclic := by
  classical
  set Q := L.fold hS
  have hzm := L.isMinimalFlow
  have h01 : ∀ a : ZMod 2, a = 0 ∨ a = 1 := by decide
  have hfst : ∀ {g}, g ∈ P.nodes L.flow → ∀ c, (L.node c g).1 = g.1.1 := fun hg c =>
    (liftPoint_spec (Finset.mem_filter.1 hg).1 c).2
  have hle : Q.boundaries ≤ Q.cycles := iSup₂_le fun s _ _ h => h.1
  -- the lifts of a circuit bound
  have hlift : L.IsCircuit →
      ∀ c, P.moved (L.pos c) (P.pushFlow L.lift c L.flow) ∈ Q.boundaries := by
    intro hcirc
    obtain ⟨d, hd⟩ := hcl hcirc
    have hchain : ∀ c, P.pushFlow L.lift c L.flow ∈ P.chains := fun c =>
      pushFlow_mem_chains hzm L.isReduced L.isLift (fun _ _ h => h)
        (fun F g h => hzm.1.2.1 F g (isStrip_of_ne_zero hzm.1 h).1) c
    have hcyc : ∀ c, P.moved (L.pos c) (P.pushFlow L.lift c L.flow) ∈ Q.cycles := fun c =>
      (hS.isCarried c).moved_mem_cycles ⟨hchain c, LinearMap.mem_ker.2 (funext fun y => by
        rw [boundary_pushFlow]
        exact Finset.sum_eq_zero fun g hg => hcirc g (Finset.mem_filter.1 hg).1)⟩
        fun F x h => L.isIn_of_pushFlow_ne_zero (fun _ _ h => h) h
    set D := P.moved (L.pos 0) (P.pushFlow L.lift 0 L.flow) +
      P.moved (L.pos 1) (P.pushFlow L.lift 1 L.flow) with hDdef
    have hDv : ∀ F c x, D F (L.pos c x) = P.pushFlow L.lift c L.flow F x := fun F c x => by
      simp only [hDdef, Pi.add_apply, moved_pos (hchain _)]
      rcases h01 c with rfl | rfl <;> simp
    have hDn : ∀ g ∈ P.nodes L.flow, ∀ F c, D F (L.pos c (L.node c g)) = L.flow F g :=
      fun g hg F c => by
        rw [hDv, pushFlow_apply hzm L.isReduced L.isCoorientation L.isLift (fun _ _ h => h) hg]
    have hD : L.IsBand D := by
      refine ⟨fun F q h => by_contra fun hne => ?_, fun g hg F c => by rw [hDn g hg, hDn g hg],
        fun g hg F h => ?_⟩
      · obtain ⟨c, x, rfl⟩ : ∃ c x, L.pos c x = q := by
          by_contra hq
          refine hne ?_
          have e : ∀ c, P.moved (L.pos c) (P.pushFlow L.lift c L.flow) F q = 0 := fun c =>
            by_contra fun h => let ⟨y, _, e, _⟩ := exists_of_moved_ne_zero h; hq ⟨c, y, e⟩
          simp [hDdef, e]
        exact hne ((hDv F c x).trans (pushFlow_eq_zero hzm (fun _ _ h => h)
          (fun g hg e => h c g hg (by rw [← e])) F))
      · rw [hDn g hg] at h
        have hF := mem_trianglesAt_of_ne_zero hzm.1 h
        obtain ⟨hst, hb⟩ := isStrip_of_ne_zero hzm.1 h
        obtain ⟨u, w, huw, hp⟩ := Finset.card_eq_two.1
          (L.isPseudoManifold.card_tetsAt_eq hst.2.1.1 hb)
        refine ⟨hF, ?_⟩
        by_cases h0 : L.region 0 u (L.node 0 g) = 0
        · exact ⟨u, by simp [hp], h0⟩
        · exact ⟨w, by simp [hp], (by decide : ∀ a b c : ZMod 2, a + b = c → c ≠ 0 → a ≠ 0 → b = 0)
            _ _ _ (region_add_of_ne hg hF (by simp [hp]) (by simp [hp]) huw) h h0⟩
    have hone : P.moved (L.pos d) (P.pushFlow L.lift d L.flow) ∈ Q.boundaries :=
      hd ▸ (hS.isCarried d).moved_frontier_mem L.region_mem fun s x h => h
    have hboth : D ∈ Q.boundaries := hD.mem_boundaries hnode (add_mem (hcyc 0) (hcyc 1))
    intro c
    rcases eq_or_ne c d with rfl | hne
    · exact hone
    have hsum : P.moved (L.pos c) (P.pushFlow L.lift c L.flow) +
        P.moved (L.pos d) (P.pushFlow L.lift d L.flow) = D := by
      rcases h01 c with rfl | rfl <;> rcases h01 d with rfl | rfl
      exacts [absurd rfl hne, hDdef.symm, (add_comm _ _).trans hDdef.symm, absurd rfl hne]
    have e : P.moved (L.pos c) (P.pushFlow L.lift c L.flow) =
        D + P.moved (L.pos d) (P.pushFlow L.lift d L.flow) := by
      rw [← hsum, add_assoc, ZModModule.add_self, add_zero]
    rw [e]
    exact add_mem hboth hone
  intro C hC
  -- the part in each layer
  let p : ZMod 2 → Finset V → Finset V × ℤ → ZMod 2 := fun k F x =>
    if P.IsIncidence F x ∧ L.IsIn k F x then C F (L.pos k x) else 0
  have hp : ∀ k, p k ∈ P.chains := fun k => by
    refine ⟨fun F x h => if_neg fun h' => h h'.1, fun F x hi => ?_⟩
    by_cases hin : L.IsIn k F x
    · have h := hC.1.2 F _ ((hS.isCarried k).incidence hi hin)
      rw [(hS.isCarried k).partner F x hi hin] at h
      simp only [p, hi, hi.partner, (L.isIn_partner hi).2 hin, hin, and_self, if_true]
      exact h
    · simp [p, hi, hin, (L.isIn_partner hi).not.2 hin]
  let e : (Finset V × ℤ) × (Finset V × ℤ) → ZMod 2 := fun g =>
    ∑ F ∈ K.trianglesAt g.1.1 with ¬ L.IsIn 0 F (L.node 0 g), C F (L.pos 0 (L.node 0 g))
  have hisIn : ∀ g ∈ P.nodes L.flow, ∀ F ∈ K.trianglesAt g.1.1, ∀ k,
      L.IsIn k F (L.node k g) ↔ L.IsIn 0 F (L.node 0 g) := fun g hg F hF k => by
    by_cases h0 : L.flow F g = 0
    · exact hS.isIn_iff hg hF h0 k
    · exact iff_of_true (L.isIn_node h0) (L.isIn_node h0)
  have hsym : ∀ g ∈ P.nodes L.flow, ∀ F ∈ K.trianglesAt g.1.1, ¬ L.IsIn 0 F (L.node 0 g) →
      ∀ k, C F (L.pos k (L.node k g)) = C F (L.pos 0 (L.node 0 g)) := fun g hg F hF hn k => by
    rcases h01 k with rfl | rfl
    · rfl
    have hi : Q.IsIncidence F (L.pos 0 (L.node 0 g)) := isIncidence_of_mem_trianglesAt
      (L.mem_foldPts.2 ⟨0, _, L.node_mem_supp hg, rfl⟩) ((hfst hg 0).symm ▸ hF)
    have h := hC.1.2 F _ hi
    rwa [show Q.partner F (L.pos 0 (L.node 0 g)) = L.pos 1 (L.node 1 g) from
      L.foldPartner_node hg hn] at h
  have hCb : ∀ k x, ∑ F ∈ K.trianglesAt x.1, C F (L.pos k x) = 0 := fun k x =>
    congrFun (LinearMap.mem_ker.1 hC.2) (L.pos k x)
  have hbd : ∀ k, (∀ g ∈ P.nodes L.flow, boundary (K := K) (p k) (L.node k g) = e g) ∧
      ∀ x, (∀ g ∈ P.nodes L.flow, L.node k g ≠ x) → boundary (K := K) (p k) x = 0 := by
    intro k
    refine ⟨fun g hg => ?_, fun x hx => ?_⟩
    · show ∑ F ∈ K.trianglesAt (L.node k g).1, p k F (L.node k g) = e g
      rw [hfst hg k, Finset.sum_congr rfl fun F hF => show p k F (L.node k g) =
        if L.IsIn 0 F (L.node 0 g) then C F (L.pos k (L.node k g)) else 0 from
          if_congr ((and_iff_right (L.incidence_node hg hF)).trans (hisIn g hg F hF k)) rfl rfl,
        ← Finset.sum_filter]
      have h := hCb k (L.node k g)
      rw [hfst hg k, ← Finset.sum_filter_add_sum_filter_not _
        (fun F => L.IsIn 0 F (L.node 0 g))] at h
      refine (CharTwo.add_eq_zero.1 h).trans (Finset.sum_congr rfl fun F hF => ?_)
      exact hsym g hg F (Finset.mem_filter.1 hF).1 (Finset.mem_filter.1 hF).2 k
    · show ∑ F ∈ K.trianglesAt x.1, p k F x = 0
      by_cases hxs : x ∈ L.supp k
      · rw [← hCb k x]
        refine Finset.sum_congr rfl fun F hF => ?_
        have hi := isIncidence_of_mem_trianglesAt (Finset.mem_filter.1 hxs).1 hF
        exact if_pos ⟨hi, L.isIn_of_mem_supp hxs hx hi⟩
      · exact Finset.sum_eq_zero fun F _ => if_neg fun h => hxs (L.mem_supp_of_isIn h.1 h.2)
  have he : ∑ g ∈ P.nodes L.flow, e g = 0 := by
    rw [← sum_boundary_eq_zero (hp 0), Finset.sum_congr rfl fun g hg => ((hbd 0).1 g hg).symm,
      ← Finset.sum_image (f := fun x => boundary (K := K) (p 0) x) fun g hg h hh he =>
        L.node_inj hg hh he]
    refine Finset.sum_subset (fun x hx => ?_) fun x _ hx => (hbd 0).2 x fun g hg e => hx ?_
    · obtain ⟨g, hg, rfl⟩ := Finset.mem_image.1 hx
      exact (Finset.mem_filter.1 (L.node_mem_supp hg)).1
    · exact Finset.mem_image.2 ⟨g, hg, e⟩
  obtain ⟨w, hw0, hwm, hwt⟩ := L.exists_weight e he
  let z : ZMod 2 → Finset V → Finset V × ℤ → ZMod 2 := fun k => p k + P.pushFlow L.lift k w
  have hzc : ∀ k, z k ∈ P.chains := fun k =>
    add_mem (hp k) (pushFlow_mem_chains hzm L.isReduced L.isLift hw0 hwm k)
  have hz : ∀ k, z k ∈ P.cycles := fun k => by
    refine ⟨hzc k, LinearMap.mem_ker.2 (funext fun x => ?_)⟩
    rw [map_add, Pi.add_apply]
    by_cases hx : ∃ g ∈ P.nodes L.flow, L.node k g = x
    · obtain ⟨g, hg, rfl⟩ := hx
      rw [(hbd k).1 g hg, L.boundary_pushFlow_node hw0 hg, hwt g hg]
      exact CharTwo.add_self_eq_zero _
    · have hx' : ∀ g ∈ P.nodes L.flow, L.node k g ≠ x := fun g hg e => hx ⟨g, hg, e⟩
      rw [(hbd k).2 x hx', L.boundary_pushFlow_eq_zero hw0 hx', add_zero]
      rfl
  have hzin : ∀ k F x, z k F x ≠ 0 → L.IsIn k F x := fun k F x h => by
    by_cases h' : P.pushFlow L.lift k w F x = 0
    · exact (ite_ne_right_iff.1 (show p k F x ≠ 0 from fun e => h (by simp [z, e, h']))).1.2
    · exact L.isIn_of_pushFlow_ne_zero hw0 h'
  have hmz : ∀ k, P.moved (L.pos k) (z k) ∈ Q.boundaries := fun k =>
    (hS.isCarried k).moved_mem_boundaries hP (hz k) (hzin k) fun h => hlift h k
  set D := C + P.moved (L.pos 0) (z 0) + P.moved (L.pos 1) (z 1) with hDdef
  suffices h : D ∈ Q.boundaries by
    have e : C = D + P.moved (L.pos 0) (z 0) + P.moved (L.pos 1) (z 1) := funext fun F =>
      funext fun q => (by decide : ∀ a b c : ZMod 2, a = a + b + c + b + c) _ _ _
    rw [e]
    exact add_mem (add_mem h (hmz 0)) (hmz 1)
  have hDv : ∀ F k x, D F (L.pos k x) = C F (L.pos k x) + z k F x := fun F k x => by
    simp only [hDdef, Pi.add_apply, moved_pos (hzc _)]
    rcases h01 k with rfl | rfl <;> simp
  have hDn : ∀ g ∈ P.nodes L.flow, ∀ F ∈ K.trianglesAt g.1.1, ∀ k, D F (L.pos k (L.node k g)) =
      (if L.IsIn 0 F (L.node 0 g) then 0 else C F (L.pos 0 (L.node 0 g))) + w F g := by
    intro g hg F hF k
    rw [hDv, show z k F (L.node k g) = p k F (L.node k g) + w F g by
      simp only [z, Pi.add_apply, pushFlow_apply hzm L.isReduced L.isCoorientation L.isLift hw0 hg]]
    simp only [p, L.incidence_node hg hF, true_and, hisIn g hg F hF k]
    split_ifs with h
    · exact (by decide : ∀ a b : ZMod 2, a + (a + b) = 0 + b) _ _
    · rw [hsym g hg F hF h k, zero_add]
  have hDo : ∀ g ∈ P.nodes L.flow, ∀ F, F ∉ K.trianglesAt g.1.1 → ∀ k,
      D F (L.pos k (L.node k g)) = 0 := fun g hg F hF k => by
    have hn : ¬ Q.IsIncidence F (L.pos k (L.node k g)) := fun hi =>
      hF (Finset.mem_filter.2 ⟨hi.1, (hfst hg k) ▸ hi.2.2⟩)
    have hn' : ¬ P.IsIncidence F (L.node k g) := fun hi =>
      hF (Finset.mem_filter.2 ⟨hi.1, (hfst hg k) ▸ hi.2.2⟩)
    rw [hDv, hC.1.1 F _ hn, (hzc k).1 F _ hn', add_zero]
  have hcycD : D ∈ Q.cycles := add_mem (add_mem hC (hle (hmz 0))) (hle (hmz 1))
  refine IsBand.mem_boundaries hnode ⟨fun F q h => ?_, fun g hg F k => ?_, fun g hg F h => ?_⟩ hcycD
  · by_cases hi : Q.IsIncidence F q
    · obtain ⟨k, x, hx, rfl⟩ := L.mem_foldPts.1 hi.2.1
      have hn : ∀ g ∈ P.nodes L.flow, L.node k g ≠ x := fun g hg e => h k g hg (by rw [← e])
      have hiP : P.IsIncidence F x := ⟨hi.1, (Finset.mem_filter.1 hx).1, hi.2.2⟩
      rw [hDv, show z k F x = p k F x + P.pushFlow L.lift k w F x from rfl,
        pushFlow_eq_zero hzm hw0 hn, add_zero]
      simp only [p, hiP, L.isIn_of_mem_supp hx hn hiP, and_self, if_true]
      exact CharTwo.add_self_eq_zero _
    · exact hcycD.1.1 F q hi
  · by_cases hF : F ∈ K.trianglesAt g.1.1
    · rw [hDn g hg F hF, hDn g hg F hF]
    · rw [hDo g hg F hF, hDo g hg F hF]
  · have hF : F ∈ K.trianglesAt g.1.1 := by_contra fun hF => h (hDo g hg F hF 0)
    refine ⟨hF, ?_⟩
    rw [hDn g hg F hF] at h
    by_cases h0 : L.flow F g = 0
    · rw [hw0 F g h0, add_zero, ite_ne_left_iff] at h
      obtain ⟨v, hv⟩ := tetsAt_nonempty (Finset.mem_filter.1 hF).1
      exact ⟨v, hv, by_contra fun hne => h.1 ⟨v, hv, hne⟩⟩
    · obtain ⟨hst, hb⟩ := isStrip_of_ne_zero hzm.1 h0
      obtain ⟨u, v, huv, hp'⟩ := Finset.card_eq_two.1
        (L.isPseudoManifold.card_tetsAt_eq hst.2.1.1 hb)
      by_cases hu : L.region 0 u (L.node 0 g) = 0
      · exact ⟨u, by simp [hp'], hu⟩
      · exact ⟨v, by simp [hp'], (by decide : ∀ a b c : ZMod 2, a + b = c → c ≠ 0 → a ≠ 0 → b = 0)
          _ _ _ (region_add_of_ne hg hF (by simp [hp']) (by simp [hp']) huv) h0 hu⟩

end Canon.TetraComplex.Pattern.Layering
