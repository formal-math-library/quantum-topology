import Canon.Other.Proofs.Lemmas.FiniteType.LMO.Forest
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.PartialPairing
import Canon.Other.Proofs.Lemmas.FiniteType.Legged.Vertices
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Forests paired with chords

`T^n_{2n}` paired with `n` edges is `∏_{i<n} (c + 2i)` for a circle worth `c`, which is
`(-1)^n 2^n n!` for `c = -2n`.
-/

noncomputable section

namespace Canon.FiniteType

open LeggedGraph

variable {R : Type} [CommRing R]

namespace LeggedGraph

/-- A disjoint empty graph only renames the legs. -/
theorem unionCls_emptyLegged {A : Type} [Fintype A] (x : LeggedSpace R A) :
    unionCls R x (cls R emptyLegged) = mapLegsCls R (Equiv.sumEmpty A Empty).symm x := by
  conv_rhs => rw [← unionCls_empty x, mapLegsCls_trans, Equiv.self_trans_symm, mapLegsCls_refl]

variable {V L : Type} [Fintype V] [Fintype L]

omit [Fintype V] [Fintype L] in
open scoped Classical in
/-- Joining two legs gives one circle exactly if an edge joins them. -/
theorem numJoinCircles_swap_two (G : LeggedGraph V (Fin 2 ⊕ L)) :
    numJoinCircles G (Equiv.swap (0 : Fin 2) 1) =
      if G.mate (.inr (.inl 0)) = .inr (.inl 1) then 1 else 0 := by
  set σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
  set C := ClosedComponent G.mate (legGluing (V := V) (L := L) σ)
  have hleg : ∀ c : C, ∃ j, Quot.mk _ (Sum.inr (Sum.inl j)) = c.1 := by
    rintro ⟨⟨p⟩, hc⟩
    rcases p with v | j | l
    · exact absurd rfl (hc _ rfl)
    · exact ⟨j, rfl⟩
    · exact absurd rfl (hc _ rfl)
  split_ifs with h
  · have h01 : ∀ j, Quot.mk (ArcStep G.mate (legGluing (V := V) (L := L) σ)) (Sum.inr (Sum.inl j)) =
        Quot.mk _ (Sum.inr (Sum.inl (0 : Fin 2))) :=
      Fin.forall_fin_two.2 ⟨rfl, by rw [← h, mk_arc]⟩
    have : Subsingleton C := ⟨fun c d => by
      obtain ⟨i, hi⟩ := hleg c
      obtain ⟨j, hj⟩ := hleg d
      exact Subtype.ext (by rw [← hi, ← hj, h01 i, h01 j])⟩
    have : Nonempty C := ⟨⟨Quot.mk _ (.inr (.inl 0)), fun p hp => by
      rcases mem_of_mk_eq G.mate_mate (legGluing_involutive swap_two_involutive)
        (S := {q | q = .inr (.inl 0) ∨ q = .inr (.inl 1)})
        (by rintro q (rfl | rfl); exacts [Or.inr h, Or.inl (by rw [← h, G.mate_mate])])
        (by rintro q (rfl | rfl) <;> simp [legGluing])
        (Or.inl rfl) hp with rfl | rfl <;> simp [legGluing, σ]⟩⟩
    exact Nat.card_unique
  · have : IsEmpty C := ⟨fun c => by
      obtain ⟨j, hj⟩ := hleg c
      have hne : G.mate (.inr (.inl j)) ≠ .inr (.inl (σ j)) := by
        revert j
        refine Fin.forall_fin_two.2 ⟨fun _ => by simpa [σ] using h, fun _ hh => h ?_⟩
        rw [show σ 1 = 0 from rfl] at hh
        rw [← hh, G.mate_mate]
      rcases hm : G.mate (.inr (.inl j)) with v | i | l
      · refine c.2 (.inl v) ?_ rfl
        rw [← hj, ← hm, mk_arc]
      · rcases eq_or_ne i j with rfl | hij
        · exact G.mate_ne _ hm
        · have : i = σ j :=
            (by decide : ∀ a b : Fin 2, a ≠ b → a = Equiv.swap (0 : Fin 2) 1 b) i j hij
          exact hne (this ▸ hm)
      · refine c.2 (.inr (.inr l)) ?_ rfl
        rw [← hj, ← hm, mk_arc]⟩
    exact Nat.card_of_isEmpty

end LeggedGraph

namespace LMO

variable [Algebra ℚ R] {n : ℕ}

/-- The tree on two legs is an edge. -/
theorem treeOn_two : treeOn R 2 = cls R strut := by
  rw [show treeOn R 2 = combTree R 0 from rfl, combTree, Fintype.sum_unique]
  have h : fixEnds (default : Equiv.Perm (Fin 0)) = Equiv.refl _ := by decide
  rw [h, mapLegsCls_refl]
  simp [combWeight, comb, descents]

omit [Algebra ℚ R] in
/-- Pairing the empty graph with one without vertices and legs gives the empty graph. -/
theorem pairCls_emptyLegged {V : Type} [IsEmpty V] [Fintype V] (c : R) (G : LeggedGraph V Empty) :
    pairCls c (cls R G) (cls R emptyLegged) = cls R emptyLegged := by
  rw [pairCls_cls, joinValue]
  have h : numJoinCircles (pairGraph G emptyLegged) (Equiv.sumComm Empty Empty) = 0 := by
    have : IsEmpty (ClosedComponent (pairGraph G emptyLegged).mate
        (legGluing (L := Empty) (Equiv.sumComm Empty Empty))) :=
      ⟨fun c => Quot.inductionOn c.1 fun p => by
        rcases p with ⟨v | v, _⟩ | (l | l) | l <;> exact isEmptyElim (α := _) (by assumption)⟩
    exact Nat.card_of_isEmpty
  rw [h, pow_zero, one_smul, cls_eq_cls_emptyLegged]

/-- An involution without fixed points divides a finite set into half as many blocks of two. -/
theorem card_closedBlocks {X : Type} [Fintype X] [DecidableEq X] (f : X → X)
    (hff : ∀ a, f (f a) = a) (hfne : ∀ a, f a ≠ a) :
    (Finset.univ.filter fun S : Finset X => S.card = 2 ∧ ∀ a ∈ S, f a ∈ S) =
        (Finset.univ : Finset X).image (fun a => ({a, f a} : Finset X)) ∧
      2 * (Finset.univ.filter fun S : Finset X => S.card = 2 ∧ ∀ a ∈ S, f a ∈ S).card =
        Fintype.card X := by
  have hset : (Finset.univ.filter fun S : Finset X => S.card = 2 ∧ ∀ a ∈ S, f a ∈ S) =
      (Finset.univ : Finset X).image (fun a => ({a, f a} : Finset X)) := by
    ext S
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hS, h⟩
      obtain ⟨a, ha⟩ := Finset.card_pos.1 (by omega : 0 < S.card)
      refine ⟨a, Finset.eq_of_subset_of_card_le ?_ ?_⟩
      · rw [Finset.insert_subset_iff, Finset.singleton_subset_iff]
        exact ⟨ha, h a ha⟩
      · rw [hS, Finset.card_pair (hfne a).symm]
    · rintro ⟨a, rfl⟩
      refine ⟨Finset.card_pair (hfne a).symm, fun x hx => ?_⟩
      rcases Finset.mem_insert.1 hx with rfl | hx
      · simp
      · rw [Finset.mem_singleton.1 hx, hff]
        simp
  refine ⟨hset, ?_⟩
  rw [hset]
  have h := Finset.card_eq_sum_card_image (fun a => ({a, f a} : Finset _)) (Finset.univ : Finset X)
  rw [Finset.sum_congr rfl (g := fun _ => 2) fun S hS => ?_, Finset.sum_const, Finset.card_univ,
    smul_eq_mul] at h
  · omega
  obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hS
  rw [show (Finset.univ.filter fun x => ({x, f x} : Finset _) = {a, f a}) = {a, f a} from ?_,
    Finset.card_pair (hfne a).symm]
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun h => h ▸ Finset.mem_insert_self x _, fun h => ?_⟩
  rcases Finset.mem_insert.1 h with rfl | h
  · rfl
  · rw [Finset.mem_singleton.1 h, hff, Finset.pair_comm]

omit [Algebra ℚ R] in
/-- The sum of the values of the blocks of two points of a graph of edges: one block in each
edge. -/
theorem sum_blocks_two {V : Type} [IsEmpty V] [Fintype V]
    (G : LeggedGraph V (Fin (2 * (n + 1)))) (c : R) :
    (∑ S : Finset (Fin (2 * (n + 1))), if S.card = 2 then
        (if ∀ a ∈ S, ∃ b ∈ S, G.mate (.inr a) = .inr b then c else 1) else 0) =
      ((n + 1 : ℕ) : R) * (c + 2 * n) := by
  classical
  have hf : ∀ a, ∃ b, G.mate (.inr a) = .inr b := fun a => by
    rcases h : G.mate (.inr a) with ⟨v, _⟩ | b
    · exact (IsEmpty.false v).elim
    · exact ⟨b, rfl⟩
  choose f hf using hf
  have hff : ∀ a, f (f a) = a := fun a => Sum.inr_injective (by rw [← hf, ← hf, G.mate_mate])
  have hfne : ∀ a, f a ≠ a := fun a h => G.mate_ne (.inr a) (by rw [hf, h])
  have hcard := (card_closedBlocks f hff hfne).2
  rw [Fintype.card_fin] at hcard
  set T := (Finset.univ.filter fun S : Finset (Fin (2 * (n + 1))) =>
    S.card = 2 ∧ ∀ a ∈ S, f a ∈ S)
  have hclosed : ∀ S : Finset (Fin (2 * (n + 1))), S.card = 2 →
      ((∀ a ∈ S, ∃ b ∈ S, G.mate (.inr a) = .inr b) ↔ S ∈ T) := by
    intro S hS
    simp [T, hS, hf]
  have hTcard : T.card = n + 1 := by
    have h2 : 2 * T.card = 2 * (n + 1) := by convert hcard
    omega
  have hT : T ⊆ Finset.powersetCard 2 Finset.univ := fun S hS =>
    Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, (Finset.mem_filter.1 hS).2.1⟩
  have hrest : ((Finset.powersetCard 2 (Finset.univ : Finset (Fin (2 * (n + 1))))) \ T).card =
      (n + 1) * (2 * n) := by
    rw [Finset.card_sdiff_of_subset hT, hTcard, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, Nat.choose_two_right,
      show 2 * (n + 1) * (2 * (n + 1) - 1) = 2 * ((n + 1) * (2 * n + 1)) by
        rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega]; ring,
      Nat.mul_div_cancel_left _ two_pos]
    exact Nat.sub_eq_of_eq_add (by ring)
  rw [← Finset.sum_filter, show Finset.univ.filter (fun S : Finset (Fin (2 * (n + 1))) =>
      S.card = 2) = Finset.powersetCard 2 Finset.univ from by ext; simp,
    ← Finset.sum_sdiff hT,
    Finset.sum_congr (g := fun _ => (1 : R)) rfl fun S hS => if_neg fun h => ?_,
    Finset.sum_congr (g := fun _ => c) rfl fun S hS => if_pos ?_,
    Finset.sum_const, Finset.sum_const, hrest, hTcard, nsmul_eq_mul, nsmul_eq_mul]
  · push_cast
    ring
  · exact (hclosed S (Finset.mem_powersetCard.1 (hT hS)).2).2 hS
  · obtain ⟨hS, hS'⟩ := Finset.mem_sdiff.1 hS
    exact hS' ((hclosed S (Finset.mem_powersetCard.1 hS).2).1 h)

/-- `T^n_{2n}` paired with `n` edges: a circle worth `c` gives `∏_{i<n} (c + 2i)`. -/
theorem pairCls_cls_forest_two_mul (c : R) : ∀ (n : ℕ) {V : Type} [IsEmpty V] [Fintype V]
    (G : LeggedGraph V (Fin (2 * n))),
    pairCls c (cls R G) (forest R n (2 * n)) =
      (∏ i ∈ Finset.range n, (c + 2 * i)) • cls R emptyLegged
  | 0, V, _, _, G => by
    show pairCls c (cls R G) (forest R 0 0) = _
    rw [Finset.prod_range_zero, one_smul, forest,
      show Equiv.equivOfIsEmpty Empty (Fin 0) = (Equiv.equivOfIsEmpty (Fin 0) Empty).symm from
        Equiv.ext fun e => e.elim,
      ← pairCls_mapLegsCls_left, mapLegsCls_cls]
    exact pairCls_emptyLegged c _
  | n + 1, V, _, _, G => by
    classical
    set K := ∏ i ∈ Finset.range n, (c + 2 * i)
    have hterm : ∀ S : Finset (Fin (2 * (n + 1))),
        pairCls c (cls R G) (forestTerm R n S) =
          (if S.card = 2 then (if ∀ a ∈ S, ∃ b ∈ S, G.mate (.inr a) = .inr b then c else 1)
            else 0) • K • cls R emptyLegged := by
      intro S
      have hcard : S.card + Sᶜ.card = 2 * (n + 1) := by simp
      split_ifs with h2 hcl
      rotate_left 2
      · rcases lt_or_gt_of_ne h2 with h | h
        · simp [forestTerm, blockTerm, treeOn_eq_zero (R := R) h]
        · simp [forestTerm, blockTerm, forest_eq_zero (R := R) (show Sᶜ.card < 2 * n by omega)]
      all_goals
        have hc : Sᶜ.card = 2 * n := by omega
        set E := finSumEquivOfFinset (s := S) h2 hc
        have hmem := finSumEquivOfFinset_mem S h2 hc
        rw [forestTerm_eq n S E (fun a b h => by simpa [E] using h)
            (fun a b h => by simpa [E] using h) hmem,
          show E = E.symm.symm from rfl, ← pairCls_mapLegsCls_left, mapLegsCls_cls, treeOn_two,
          pairCls_unionCls, partialPairCls_strut, joinLegsCls_cls, joinValue, map_smul,
          LinearMap.smul_apply, pairCls_cls_forest_two_mul c n, numJoinCircles_swap_two]
        have hiff : (G.mapLegs E.symm).mate (.inr (.inl 0)) = .inr (.inl 1) ↔
            ∀ a ∈ S, ∃ b ∈ S, G.mate (.inr a) = .inr b := by
          have hg : ∀ x, (G.mapLegs E.symm).mate (.inr x) =
              (Equiv.refl _).sumCongr E.symm (G.mate (.inr (E x))) := fun x => by
            rw [mapLegs, map_mate_apply]
            rfl
          rw [hg]
          constructor
          · intro h a ha
            have h01 : G.mate (.inr (E (.inl 0))) = .inr (E (.inl 1)) :=
              ((Equiv.refl _).sumCongr E.symm).injective (h.trans (by simp))
            obtain ⟨x | x, rfl⟩ := E.surjective a
            · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
              · exact ⟨_, (hmem _).2 rfl, h01⟩
              · exact ⟨E (.inl 0), (hmem _).2 rfl, by rw [← h01, G.mate_mate]⟩
            · simpa using (hmem _).1 ha
          · intro h
            obtain ⟨b, hb, hab⟩ := h _ ((hmem (.inl 0)).2 rfl)
            obtain ⟨x | x, rfl⟩ := E.surjective b
            · obtain rfl | rfl : x = 0 ∨ x = 1 := by omega
              · exact absurd hab (G.mate_ne _)
              · rw [hab]; simp
            · simpa using (hmem _).1 hb
      · rw [if_pos (hiff.2 hcl), pow_one]
      · rw [if_neg (mt hiff.1 hcl), pow_zero]
    rw [forest_succ, map_smul, map_sum, Finset.sum_congr rfl fun S _ => hterm S,
      ← Finset.sum_smul, sum_blocks_two, smul_smul, smul_smul, Finset.prod_range_succ]
    congr 1
    rw [← map_natCast (algebraMap ℚ R) (n + 1), ← mul_assoc (algebraMap ℚ R _), ← map_mul,
      show (1 / ((n : ℚ) + 1)) * ((n + 1 : ℕ) : ℚ) = 1 by push_cast; field_simp, map_one]
    ring

omit [Algebra ℚ R] in
/-- With a circle worth `-2n` the product is `(-1)^n 2^n n!`. -/
theorem prod_neg_two_mul_add (n : ℕ) :
    ∏ i ∈ Finset.range n, (-(2 * n : R) + 2 * i) = (-2) ^ n * (n.factorial : R) := by
  rw [← Finset.prod_range_reflect, Finset.prod_congr rfl (g := fun i => (-2 : R) * (i + 1 : ℕ))
    fun i hi => ?_, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
    ← Nat.cast_prod, Finset.prod_range_add_one_eq_factorial]
  have hi' := Finset.mem_range.1 hi
  rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
  push_cast
  ring

end LMO

end Canon.FiniteType
