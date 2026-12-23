import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.PairingDiagram
import Canon.Other.Proofs.FiniteType.ConnectSumAt

/-!
# The diagram of a pairing with chords on a short arc

When some chords of a pairing have both ends on an arc of one component that holds no end of the
other chords, the diagram of the pairing is the connected sum, at that component, of the diagram
of the other chords and the diagram on the circle of the chords on the arc.
-/

noncomputable section

open Set

namespace Canon.Kontsevich

open FiniteType ChordWord

variable {n k l : ℕ} {P : Fin (k + l) → (Fin n × ℝ) × (Fin n × ℝ)}

/-- A chord between two points of one component, read on a single circle. -/
def onCircle (c : (Fin n × ℝ) × (Fin n × ℝ)) : (Fin 1 × ℝ) × (Fin 1 × ℝ) :=
  ((0, c.1.2), (0, c.2.2))

/-- The ends of chords read on a single circle keep their parameters. -/
lemma endpoints_onCircle {j : ℕ} (Q : Fin j → (Fin n × ℝ) × (Fin n × ℝ)) (x : Fin j × Bool) :
    endpoints (onCircle ∘ Q) x = (0, (endpoints Q x).2) := by
  obtain ⟨a, c⟩ := x; cases c <;> rfl

/-- A part of a pairing has the ends that it has in the whole. -/
lemma endpoints_comp {j : ℕ} (f : Fin j → Fin (k + l)) (x : Fin j × Bool) :
    endpoints (P ∘ f) x = endpoints P (f x.1, x.2) := rfl

/-- A part of a pairing with distinct ends has distinct ends. -/
lemma endpoints_comp_injective (hP : Function.Injective (endpoints P)) {j : ℕ}
    {f : Fin j → Fin (k + l)} (hf : Function.Injective f) :
    Function.Injective (endpoints (P ∘ f)) := fun x y h => by
  rw [endpoints_comp, endpoints_comp] at h
  have := hP h
  simp only [Prod.mk.injEq] at this
  exact Prod.ext (hf this.1) this.2

/-- If the chords named on the right by `e` have their ends on the component `i` in `(a, b)` and
the others none on that component in `[a, b]`, then the diagram of the pairing is the connected
sum at `i` of the two partial diagrams. -/
theorem ofDiagram_pairingDiagram_eq_connectSumAt (e : Fin k ⊕ Fin l ≃ Fin (k + l)) {i : Fin n}
    {a b : ℝ} (hab : a ≤ b) (hP : Function.Injective (endpoints P))
    (hi : ∀ (j : Fin l) c, (endpoints P (e (.inr j), c)).1 = i)
    (hin : ∀ (j : Fin l) c, (endpoints P (e (.inr j), c)).2 ∈ Ioo a b)
    (hout : ∀ (j : Fin k) c, (endpoints P (e (.inl j), c)).1 = i →
      (endpoints P (e (.inl j), c)).2 ∉ Icc a b) :
    ChordSpace.ofDiagram ℂ (pairingDiagram P) =
      ChordSpace.connectSumAt (.inl i) rfl
        (ChordSpace.ofDiagram ℂ (pairingDiagram (P ∘ e ∘ .inl)))
        (ChordSpace.ofDiagram ℂ (pairingDiagram (onCircle ∘ P ∘ e ∘ .inr))) := by
  classical
  set Po := P ∘ e ∘ Sum.inl
  set Pi := onCircle ∘ P ∘ e ∘ Sum.inr
  have hPo : Function.Injective (endpoints Po) :=
    endpoints_comp_injective hP (e.injective.comp Sum.inl_injective)
  have hPi : Function.Injective (endpoints Pi) := fun x y h => by
    rw [endpoints_onCircle, endpoints_onCircle] at h
    have h2 : (endpoints P (e (.inr x.1), x.2)).2 = (endpoints P (e (.inr y.1), y.2)).2 :=
      (Prod.ext_iff.1 h).2
    exact endpoints_comp_injective hP (e.injective.comp Sum.inr_injective)
      (Prod.ext ((hi x.1 x.2).trans (hi y.1 y.2).symm) h2)
  set x : (Skeleton.circles n).Component := .inl i with hx
  set g : ∀ {j}, (Fin j → Fin (k + l)) → Fin j × Bool → Fin (k + l) × Bool :=
    fun f y => (f y.1, y.2)
  -- the outer ends on the component before and after the arc
  set L1 := (sortedEnds Po x).filter fun y => decide ((endpoints Po y).2 < a)
  set L2 := (sortedEnds Po x).filter fun y => decide (b < (endpoints Po y).2)
  have hside : ∀ y ∈ sortedEnds Po x, (endpoints Po y).2 < a ∨ b < (endpoints Po y).2 := by
    intro y hy
    have h := hout y.1 y.2 (Sum.inl_injective ((mem_sortedEnds (P := Po)).1 hy))
    simp only [mem_Icc, not_and, not_le] at h
    exact (lt_or_ge _ a).imp id h
  have hL : ∀ y ∈ L1, ∀ z ∈ L2, (endpoints Po y).2 < (endpoints Po z).2 := fun y hy z hz =>
    ((of_decide_eq_true (List.mem_filter.1 hy).2 : (endpoints Po y).2 < a).trans_le
      hab).trans (of_decide_eq_true (List.mem_filter.1 hz).2)
  have hsplit : sortedEnds Po x = L1 ++ L2 := by
    refine sortedEnds_eq hPo x (fun y => ⟨fun hy => ?_, fun hy => ?_⟩)
      (List.pairwise_append.2 ⟨(pairwise_sortedEnds hPo x).filter _,
        (pairwise_sortedEnds hPo x).filter _, hL⟩)
    · rcases List.mem_append.1 hy with h | h <;>
        exact mem_sortedEnds.1 (List.mem_filter.1 h).1
    · have hy' := mem_sortedEnds.2 hy
      rcases hside y hy' with h | h
      · exact List.mem_append_left _ (List.mem_filter.2 ⟨hy', by simp [h]⟩)
      · exact List.mem_append_right _ (List.mem_filter.2 ⟨hy', by simp [h]⟩)
  have hcirc : ∀ y, y ∈ sortedEnds Pi (.inl 0) := fun y =>
    mem_sortedEnds.2 (congrArg Sum.inl (Subsingleton.elim _ _))
  have hsorted : sortedEnds P x =
      L1.map (g (e ∘ .inl)) ++ (sortedEnds Pi (.inl 0)).map (g (e ∘ .inr)) ++
        L2.map (g (e ∘ .inl)) := by
    refine sortedEnds_eq hP x (fun y => ?_) ?_
    · obtain ⟨q, c⟩ := y
      obtain ⟨j | j, rfl⟩ := e.surjective q
      · rw [List.mem_append, List.mem_append, List.mem_map, List.mem_map, List.mem_map]
        constructor
        · rintro ((⟨y, hy, he⟩ | ⟨y, -, he⟩) | ⟨y, hy, he⟩) <;> simp [g, Prod.ext_iff] at he
          all_goals
            obtain ⟨rfl, rfl⟩ := he
            exact (mem_sortedEnds (P := Po)).1 (List.mem_filter.1 hy).1
        · intro hc
          have hc' : (j, c) ∈ sortedEnds Po x := mem_sortedEnds.2 hc
          rw [hsplit] at hc'
          rcases List.mem_append.1 hc' with h | h
          · exact .inl (.inl ⟨_, h, rfl⟩)
          · exact .inr ⟨_, h, rfl⟩
      · exact iff_of_true (List.mem_append_left _ (List.mem_append_right _
          (List.mem_map.2 ⟨(j, c), hcirc _, rfl⟩))) (congrArg Sum.inl (hi j c))
    · have hb1 : ∀ y ∈ L1, (endpoints Po y).2 < a := fun y hy =>
        of_decide_eq_true (List.mem_filter.1 hy).2
      have hb2 : ∀ y ∈ L2, b < (endpoints Po y).2 := fun y hy =>
        of_decide_eq_true (List.mem_filter.1 hy).2
      refine List.pairwise_append.2 ⟨List.pairwise_append.2 ⟨?_, ?_, ?_⟩, ?_, ?_⟩
      · exact List.pairwise_map.2 ((pairwise_sortedEnds hPo x).filter _)
      · refine List.pairwise_map.2 ((pairwise_sortedEnds hPi (.inl 0)).imp fun {y z} h => ?_)
        simpa [Pi, g, endpoints_onCircle, endpoints_comp] using h
      · intro p hp q hq
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
        obtain ⟨z, -, rfl⟩ := List.mem_map.1 hq
        exact (hb1 y hy).trans (hin z.1 z.2).1
      · exact List.pairwise_map.2 ((pairwise_sortedEnds hPo x).filter _)
      · intro p hp q hq
        obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hq
        rcases List.mem_append.1 hp with hp | hp
        · obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hp
          exact hL y hy z hz
        · obtain ⟨y, -, rfl⟩ := List.mem_map.1 hp
          exact (hin y.1 y.2).2.trans (hb2 z hz)
  have hother : ∀ c, c ≠ i → sortedEnds P (.inl c) =
      (sortedEnds Po (.inl c)).map (g (e ∘ .inl)) := by
    intro c hc
    refine sortedEnds_eq hP _ (fun y => ?_)
      (List.pairwise_map.2 (pairwise_sortedEnds hPo _))
    obtain ⟨q, d⟩ := y
    obtain ⟨j | j, rfl⟩ := e.surjective q
    · constructor
      · intro h
        obtain ⟨y, hy, he⟩ := List.mem_map.1 h
        simp [g, Prod.ext_iff] at he
        obtain ⟨rfl, rfl⟩ := he
        exact (mem_sortedEnds (P := Po)).1 hy
      · exact fun h => List.mem_map.2 ⟨(j, d), mem_sortedEnds.2 h, rfl⟩
    · refine iff_of_false (fun h => ?_) fun h => hc ?_
      · obtain ⟨y, -, he⟩ := List.mem_map.1 h
        simp [g, Prod.ext_iff] at he
      · exact (Sum.inl_injective h).symm.trans (hi j d)
  -- the outer chords on the component, read from the far end of the arc
  let wo : ChordWord (Skeleton.circles n) (Fin k) :=
    ⟨fun d => if d = x then (L2 ++ L1).map Prod.fst else (pairingWord Po).word d, fun q => by
      refine (Finset.sum_congr rfl fun d _ => ?_).trans ((pairingWord Po).count_eq_two q)
      split_ifs with hd
      · subst hd
        rw [pairingWord_word, hsplit]
        exact (List.perm_append_comm.map _).count_eq _
      · rfl⟩
  have hwo : pairingDiagram Po = ChordDiagram.mk wo := by
    refine ChordDiagram.mk_eq_mk.2 ⟨Equiv.refl _, fun d => ?_⟩
    rcases d with c | c
    · show List.IsRotated _ _
      simp only [Equiv.coe_refl, List.map_id, wo]
      split_ifs with hd
      · rw [hd, pairingWord_word, hsplit, List.map_append, List.map_append]
        exact List.isRotated_append
      · rfl
    · exact c.elim0
  rw [hwo, pairingDiagram, pairingDiagram, ← ChordSpace.ofFramed_ofDiagram,
    ← ChordSpace.ofFramed_ofDiagram, ← ChordSpace.ofFramed_ofDiagram,
    ChordSpace.connectSumAt_ofFramed, FramedChordSpace.connectSumAt_mk, ← classOf_word_fin]
  refine congrArg _ (classOf_congr e.symm fun d => ?_)
  rcases d with c | c
  · show List.IsRotated _ _
    rw [pairingWord_word, spliceWord]
    by_cases hc : c = i
    · subst hc
      rw [hsorted]
      simp only [wo, hx, if_true, pairingWord_word, List.map_append, List.map_map,
        Function.comp_def, g, Equiv.symm_apply_apply, List.append_assoc]
      rw [← List.append_assoc (List.map _ L1)]
      exact List.isRotated_append
    · rw [hother c hc, if_neg (by simp [hx, hc]), List.map_nil, List.append_nil]
      simp only [wo, hx, Sum.inl.injEq, hc, if_false, pairingWord_word, List.map_map,
        Function.comp_def, g, Equiv.symm_apply_apply]
      rfl
  · exact c.elim0

end Canon.Kontsevich
