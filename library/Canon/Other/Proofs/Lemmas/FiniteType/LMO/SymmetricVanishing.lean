import Canon.Other.Proofs.Lemmas.FiniteType.LMO.AllPairings
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# Reducing the number of points on a solid circle

Le, Murakami and Ohtsuki's Lemma 3.1: modulo the relation `P_{n+1}` and fewer points, a solid
circle with more than `2n` points is zero. Dually, a linear functional of graphs with more than
`2n` interchangeable legs that kills every sum over all pairings of `2n + 2` legs is zero.
-/

noncomputable section

namespace Canon.FiniteType.LeggedGraph

attribute [local instance] LeggedGraph.LegPairing.fintype

variable {V A B L : Type}

/-! ### Pairings of finite sets -/

/-- A pairing is a product of transpositions. -/
theorem cycleType_pairing {X : Type} [Fintype X] [DecidableEq X] (σ : LegPairing X) :
    σ.1.cycleType = Multiset.replicate (Fintype.card X / 2) 2 := by
  have hsq : σ.1 ^ 2 = 1 := Equiv.ext fun x => by simp [pow_two, σ.2.1 x]
  have h2 : ∀ k ∈ σ.1.cycleType, k = 2 := fun k hk =>
    le_antisymm (Nat.le_of_dvd two_pos ((Equiv.Perm.dvd_of_mem_cycleType hk).trans
      (orderOf_dvd_of_pow_eq_one hsq))) (Equiv.Perm.two_le_of_mem_cycleType hk)
  have hsum := Equiv.Perm.sum_cycleType σ.1
  rw [Multiset.eq_replicate_card.2 h2, Multiset.sum_replicate, smul_eq_mul,
    show σ.1.support = Finset.univ from
      Finset.eq_univ_iff_forall.2 fun x => Equiv.Perm.mem_support.2 (σ.2.2 x),
    Finset.card_univ] at hsum
  exact (Multiset.eq_replicate_card.2 h2).trans
    (congrArg (Multiset.replicate · 2) (by omega))

/-- A pairing has an even number of points. -/
theorem even_card_of_pairing {X : Type} [Fintype X] (σ : LegPairing X) :
    Even (Fintype.card X) := by
  classical
  have hsum := Equiv.Perm.sum_cycleType σ.1
  rw [cycleType_pairing σ, Multiset.sum_replicate, smul_eq_mul,
    show σ.1.support = Finset.univ from
      Finset.eq_univ_iff_forall.2 fun x => Equiv.Perm.mem_support.2 (σ.2.2 x),
    Finset.card_univ] at hsum
  exact ⟨Fintype.card X / 2, by omega⟩

/-- Two pairings of the same number of points are carried to one another by a bijection. -/
theorem exists_equiv_of_pairings {X Y : Type} [Fintype X] [Fintype Y] (σ : LegPairing X)
    (τ : LegPairing Y) (h : Fintype.card X = Fintype.card Y) :
    ∃ e : X ≃ Y, ∀ x, e (σ.1 x) = τ.1 (e x) := by
  classical
  obtain ⟨f⟩ : Nonempty (X ≃ Y) := Fintype.card_eq.1 h
  set σ' := f.permCongr σ.1
  have hσi : Function.Involutive σ' := fun y => by simp [σ', Equiv.permCongr_apply, σ.2.1 _]
  have hσn : ∀ y, σ' y ≠ y := fun y hy => σ.2.2 (f.symm y) (by
    simpa [σ', Equiv.permCongr_apply, Equiv.eq_symm_apply] using hy)
  obtain ⟨c, hc⟩ := isConj_iff.1 (Equiv.Perm.isConj_iff_cycleType_eq.2
    ((cycleType_pairing ⟨σ', hσi, hσn⟩).trans (cycleType_pairing τ).symm))
  refine ⟨f.trans c, fun x => ?_⟩
  have := congrArg (fun ρ : Equiv.Perm Y => ρ (c (f x))) hc
  simpa [σ', Equiv.permCongr_apply] using this

/-! ### Points and struts -/

/-- An end which is one of the interchangeable legs. -/
def IsPoint (p : LeggedPort V (A ⊕ L)) : Prop := ∃ a, p = .inr (.inl a)

open scoped Classical in
/-- The interchangeable legs joined to one another by an edge. -/
def strutEnds [Fintype A] (G : LeggedGraph V (A ⊕ L)) : Finset A :=
  Finset.univ.filter fun a => IsPoint (G.mate (.inr (.inl a)))

/-- Membership in the ends of struts. -/
theorem mem_strutEnds [Fintype A] {G : LeggedGraph V (A ⊕ L)} {a : A} :
    a ∈ strutEnds G ↔ IsPoint (G.mate (.inr (.inl a))) := by
  simp [strutEnds]

/-- Two graphs that differ only in how the interchangeable legs are attached differ by a
permutation of them. -/
theorem exists_eq_mapLegs [Fintype A] {G G' : LeggedGraph V (A ⊕ L)}
    (hmate : ∀ p, ¬IsPoint p → G'.mate p = G.mate p ∨ IsPoint (G.mate p) ∧ IsPoint (G'.mate p))
    (hcard : (strutEnds G').card = (strutEnds G).card) :
    ∃ π : Equiv.Perm A, G' = G.mapLegs (π.sumCongr (Equiv.refl L)) := by
  classical
  let pt : A → LeggedPort V (A ⊕ L) := fun a => .inr (.inl a)
  have hpt : ∀ a, IsPoint (pt a) := fun a => ⟨a, rfl⟩
  have hiff : ∀ p, ¬IsPoint p → (IsPoint (G'.mate p) ↔ IsPoint (G.mate p)) := fun p hp => by
    rcases hmate p hp with h | ⟨h, h'⟩
    · rw [h]
    · simp [h, h']
  -- a leg attached to a free end goes to the leg attached to the same end
  have hfree : ∀ a, a ∉ strutEnds G → ∃ b, G'.mate (G.mate (pt a)) = pt b ∧ b ∉ strutEnds G' := by
    intro a ha
    rw [mem_strutEnds] at ha
    obtain ⟨b, hb⟩ := (hiff _ ha).2 (by rw [G.mate_mate]; exact hpt a)
    exact ⟨b, hb, fun hb' => ha (by rwa [mem_strutEnds, ← hb, G'.mate_mate] at hb')⟩
  choose g hg hg' using hfree
  have hpair : ∀ H : LeggedGraph V (A ⊕ L), ∃ σ : LegPairing (strutEnds H),
      ∀ a, H.mate (pt a.1) = pt (σ.1 a).1 := fun H => by
    have hf : ∀ a : strutEnds H, ∃ b : strutEnds H, H.mate (pt a.1) = pt b.1 := fun ⟨a, ha⟩ => by
      obtain ⟨b, hb⟩ := mem_strutEnds.1 ha
      exact ⟨⟨b, mem_strutEnds.2 (by rw [← hb, H.mate_mate]; exact hpt a)⟩, hb⟩
    choose f hf using hf
    have hinv : Function.Involutive f := fun a => Subtype.ext (by
      have := hf (f a)
      rw [← hf a, H.mate_mate] at this
      simpa [pt] using this.symm)
    exact ⟨⟨hinv.toPerm f, hinv, fun a h => H.mate_ne (pt a.1) (by
      rw [hf a]
      exact congrArg (fun x => pt x.1) h)⟩, hf⟩
  obtain ⟨σ, hσ⟩ := hpair G
  obtain ⟨σ', hσ'⟩ := hpair G'
  obtain ⟨β, hβ⟩ := exists_equiv_of_pairings σ σ' (by simp [hcard])
  let f : A → A := fun a => if h : a ∈ strutEnds G then (β ⟨a, h⟩).1 else g a h
  have hf : Function.Injective f := fun a b hab => by
    simp only [f] at hab
    split_ifs at hab with ha hb hb
    · simpa using β.injective (Subtype.ext hab)
    · exact absurd (hab ▸ (β ⟨a, ha⟩).2) (hg' b hb)
    · exact absurd (hab.symm ▸ (β ⟨b, hb⟩).2) (hg' a ha)
    · have := hg a ha
      rw [hab, ← hg b hb] at this
      simpa [pt] using G.mate.injective (G'.mate.injective this)
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf), eq_of_mate fun p => ?_⟩
  set π := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf)
  obtain ⟨p, rfl⟩ := ((Equiv.refl (V × Fin 3)).sumCongr
    (π.sumCongr (Equiv.refl L))).surjective p
  rw [mapLegs, map_mate]
  have hnp : ∀ p, ¬IsPoint p →
      (Equiv.refl (V × Fin 3)).sumCongr (π.sumCongr (Equiv.refl L)) p = p := by
    rintro (x | a | l) h
    · rfl
    · exact absurd (hpt a) h
    · rfl
  have hp : ∀ a, (Equiv.refl (V × Fin 3)).sumCongr (π.sumCongr (Equiv.refl L)) (pt a) =
      pt (f a) := fun a => rfl
  by_cases hP : IsPoint p
  · obtain ⟨a, rfl⟩ := hP
    rw [hp a]
    by_cases ha : a ∈ strutEnds G
    · rw [hσ ⟨a, ha⟩, hp]
      simp only [f, dif_pos ha, dif_pos (σ.1 ⟨a, ha⟩).2, Subtype.coe_eta, hβ]
      exact hσ' _
    · rw [hnp _ (fun h => ha (mem_strutEnds.2 h))]
      simp only [f, dif_neg ha]
      rw [← hg a ha, G'.mate_mate]
  · rw [hnp p hP]
    rcases hmate p hP with h | ⟨h, -⟩
    · rw [h]
      by_cases hq : IsPoint (G.mate p)
      · obtain ⟨a, ha⟩ := hq
        have hna : a ∉ strutEnds G := fun ha' => hP (by
          have : IsPoint (G.mate (pt a)) := mem_strutEnds.1 ha'
          rwa [show pt a = _ from ha.symm, G.mate_mate] at this)
        rw [ha, hp a]
        simp only [f, dif_neg hna]
        rw [← hg a hna, show pt a = G.mate p from ha.symm, G.mate_mate, h, ha]
      · rw [hnp _ hq]
    · obtain ⟨a, ha⟩ := h
      have hna : a ∉ strutEnds G := fun ha' => hP (by
        have : IsPoint (G.mate (pt a)) := mem_strutEnds.1 ha'
        rwa [show pt a = _ from ha.symm, G.mate_mate] at this)
      rw [ha, hp a]
      simp only [f, dif_neg hna]
      rw [← hg a hna, show pt a = G.mate p from ha.symm, G.mate_mate]

/-! ### Repairing a set of ends -/

variable (G : LeggedGraph V B) (Q : Finset (LeggedPort V B))

/-- The graph with the ends in `Q`, a union of edges, paired anew by `σ`. -/
def reglue (hQ : ∀ p, G.mate p ∈ Q ↔ p ∈ Q) (σ : LegPairing Q) : LeggedGraph V B where
  mate := by
    classical
    exact Equiv.Perm.subtypeCongr σ.1 (G.mate.subtypePerm fun p => not_congr (hQ p))
  mate_mate p := by
    by_cases hp : p ∈ Q
    · simp [hp, σ.2.1 ⟨p, hp⟩]
    · simp [hp, hQ p, G.mate_mate]
  mate_ne p := by
    by_cases hp : p ∈ Q
    · simp only [Equiv.Perm.subtypeCongr.apply, hp, dite_true]
      exact fun h => σ.2.2 ⟨p, hp⟩ (Subtype.ext h)
    · simp [hp, G.mate_ne]

/-- Repairing, on an end in the set. -/
theorem reglue_mate_mem (hQ : ∀ p, G.mate p ∈ Q ↔ p ∈ Q) (σ : LegPairing Q) (p : Q) :
    (reglue G Q hQ σ).mate p = σ.1 p := by
  simp [reglue, p.2]

/-- Repairing, on another end. -/
theorem reglue_mate_of_notMem (hQ : ∀ p, G.mate p ∈ Q ↔ p ∈ Q) (σ : LegPairing Q)
    {p : LeggedPort V B} (hp : p ∉ Q) : (reglue G Q hQ σ).mate p = G.mate p := by
  simp [reglue, hp]

variable [Fintype V] [Fintype B]

/-- Opened edges, joined by a pairing, are repaired by it. -/
theorem exists_opened (hQ : ∀ p, G.mate p ∈ Q ↔ p ∈ Q) :
    ∃ O : LeggedGraph V (Q ⊕ B), ∀ σ : LegPairing Q,
      joinLegs O σ.1 σ.2.1 σ.2.2 = reglue G Q hQ σ ∧ numJoinCircles O σ.1 = 0 := by
  classical
  let m : LeggedPort V (Q ⊕ B) → LeggedPort V (Q ⊕ B) := fun
    | .inr (.inl k) => freePort k.1
    | .inr (.inr b) =>
      if h : Sum.inr b ∈ Q then .inr (.inl ⟨_, h⟩) else freePort (G.mate (.inr b))
    | .inl x => if h : Sum.inl x ∈ Q then .inr (.inl ⟨_, h⟩) else freePort (G.mate (.inl x))
  have hm : ∀ p, m (freePort p) =
      if h : p ∈ Q then .inr (.inl ⟨p, h⟩) else freePort (G.mate p) := by
    rintro (x | b) <;> rfl
  have hcases : ∀ x : LeggedPort V (Q ⊕ B),
      (∃ k, x = .inr (.inl k)) ∨ ∃ p, x = freePort p := by
    rintro (x | k | b)
    exacts [.inr ⟨.inl x, rfl⟩, .inl ⟨k, rfl⟩, .inr ⟨.inr b, rfl⟩]
  have hinj : Function.Injective (freePort : LeggedPort V B → LeggedPort V (Q ⊕ B)) :=
    Sum.map_injective.2 ⟨Function.injective_id, Sum.inr_injective⟩
  have hfk : ∀ (p : LeggedPort V B) (k : Q), freePort p ≠ .inr (.inl k) := by
    rintro (x | b) k <;> simp
  have hmm : Function.Involutive m := fun x => by
    rcases hcases x with ⟨k, rfl⟩ | ⟨p, rfl⟩
    · show m (freePort k.1) = _
      rw [hm, dif_pos k.2]
    · rw [hm]
      split_ifs with h
      · rfl
      · rw [hm, dif_neg (by rwa [hQ]), G.mate_mate]
  have hne : ∀ x, m x ≠ x := fun x => by
    rcases hcases x with ⟨k, rfl⟩ | ⟨p, rfl⟩
    · exact hfk _ _
    · rw [hm]
      split_ifs with h
      · exact (hfk _ _).symm
      · exact fun e => G.mate_ne p (hinj e)
  refine ⟨⟨hmm.toPerm m, hmm, hne⟩, fun σ => ?_⟩
  set O : LeggedGraph V (Q ⊕ B) := ⟨hmm.toPerm m, hmm, hne⟩
  constructor
  · refine eq_of_mate fun p => joinLegs_mate_eq O σ.1 σ.2.1 σ.2.2 ?_
      ((reglue G Q hQ σ).mate_ne p)
    by_cases hp : p ∈ Q
    · rw [reglue_mate_mem G Q hQ σ ⟨p, hp⟩, ← mk_arc (freePort (σ.1 ⟨p, hp⟩).1),
        ← mk_arc (freePort p)]
      show Quot.mk _ (m (freePort _)) = Quot.mk _ (m (freePort p))
      rw [hm, hm, dif_pos hp, dif_pos (σ.1 ⟨p, hp⟩).2]
      exact mk_glue (g := legGluing σ.1) (.inr (.inl ⟨p, hp⟩))
    · rw [reglue_mate_of_notMem G Q hQ σ hp, ← mk_arc (freePort p)]
      show _ = Quot.mk _ (m (freePort p))
      rw [hm, dif_neg hp]
  · have : IsEmpty (ClosedComponent O.mate (legGluing (V := V) (L := B) σ.1)) := ⟨fun c => by
      obtain ⟨c, hc⟩ := c
      induction c using Quot.ind with
      | _ x =>
        rcases hcases x with ⟨k, rfl⟩ | ⟨p, rfl⟩
        · exact hc (freePort k.1) (mk_arc (ι := O.mate) (.inr (.inl k)))
            (legGluing_freePort _ _)
        · exact hc (freePort p) rfl (legGluing_freePort _ _)⟩
    exact Nat.card_of_isEmpty

end Canon.FiniteType.LeggedGraph

namespace Canon.FiniteType.LeggedGraph

variable {V A L : Type}

/-! ### The edges at some legs -/

variable (V A L) in
/-- The interchangeable legs, as ends. -/
def pointEnd : A ↪ LeggedPort V (A ⊕ L) :=
  ⟨fun a => .inr (.inl a), fun a b h => by simpa using h⟩

variable [Fintype A] {G : LeggedGraph V (A ⊕ L)} {S : Finset A}

open scoped Classical in
/-- The edges at the legs in `S`, as sets of ends. -/
def pointEdges (G : LeggedGraph V (A ⊕ L)) (S : Finset A) : Finset (LeggedPort V (A ⊕ L)) :=
  S.map (pointEnd V A L) ∪ (S.map (pointEnd V A L)).image G.mate

omit [Fintype A] in
/-- The edges at some legs are a union of edges. -/
theorem mate_mem_pointEdges (G : LeggedGraph V (A ⊕ L)) (S : Finset A) (p : LeggedPort V (A ⊕ L)) :
    G.mate p ∈ pointEdges G S ↔ p ∈ pointEdges G S := by
  classical
  rw [pointEdges]
  generalize S.map (pointEnd V A L) = P
  have h : ∀ p ∈ P ∪ P.image G.mate, G.mate p ∈ P ∪ P.image G.mate := fun p hp => by
    simp only [Finset.mem_union, Finset.mem_image] at hp ⊢
    rcases hp with hp | ⟨q, hq, rfl⟩
    · exact Or.inr ⟨p, hp, rfl⟩
    · exact Or.inl (by rwa [G.mate_mate])
  exact ⟨fun hp => by simpa [G.mate_mate] using h _ hp, h p⟩

open scoped Classical in
/-- The number of ends of the edges at some legs that take their struts with them. -/
theorem card_pointEdges
    (hS : ∀ a ∈ S, ∀ b, G.mate (pointEnd V A L a) = pointEnd V A L b → b ∈ S) :
    (pointEdges G S).card + (S ∩ strutEnds G).card = 2 * S.card := by
  classical
  rw [pointEdges]
  set pt := pointEnd V A L
  have h1 : S.map pt ∩ (S.map pt).image G.mate = (S ∩ strutEnds G).map pt := by
    ext p
    simp only [Finset.mem_inter, Finset.mem_map, Finset.mem_image, mem_strutEnds]
    constructor
    · rintro ⟨⟨a, ha, rfl⟩, ⟨_, ⟨b, hb, rfl⟩, hba⟩⟩
      exact ⟨a, ⟨ha, ⟨b, by
        show G.mate (pt a) = pt b
        rw [← hba, G.mate_mate]⟩⟩, rfl⟩
    · rintro ⟨a, ⟨ha, ⟨b, hb⟩⟩, rfl⟩
      exact ⟨⟨a, ha, rfl⟩, pt b, ⟨b, hS a ha b hb, rfl⟩, by
        rw [← show G.mate (pt a) = pt b from hb, G.mate_mate]⟩
  have := Finset.card_union_add_card_inter (S.map pt) ((S.map pt).image G.mate)
  rw [h1, Finset.card_map, Finset.card_image_of_injective _ G.mate.injective,
    Finset.card_map] at this
  omega

/-- With more than `2n` legs some of them have just `2n + 2` ends of edges: `n + 1` struts, or
all struts and some other legs. -/
theorem exists_pointEdges_card (G : LeggedGraph V (A ⊕ L)) {n : ℕ}
    (hA : 2 * n < Fintype.card A) :
    ∃ S : Finset A, (∀ a ∈ S, ∀ b, G.mate (pointEnd V A L a) = pointEnd V A L b → b ∈ S) ∧
      (pointEdges G S).card = 2 * n + 2 := by
  classical
  set pt := pointEnd V A L
  set T := strutEnds G with hT
  have hTcard : T.card ≤ Fintype.card A := Finset.card_le_univ _
  by_cases hbig : 2 * n + 2 ≤ T.card
  · -- `n + 1` of the struts
    have hgrow : ∀ k, 2 * k ≤ T.card → ∃ S ⊆ T,
        (∀ a ∈ S, ∀ b, G.mate (pt a) = pt b → b ∈ S) ∧ S.card = 2 * k := by
      intro k
      induction k with
      | zero => exact fun _ => ⟨∅, by simp, by simp, rfl⟩
      | succ k ihk =>
        intro hk
        obtain ⟨S, hST, hS, hc⟩ := ihk (by omega)
        obtain ⟨a, haT, haS⟩ := Finset.exists_mem_notMem_of_card_lt_card
          (show S.card < T.card by omega)
        obtain ⟨b, hb⟩ := mem_strutEnds.1 (hT ▸ haT)
        replace hb : G.mate (pt a) = pt b := hb
        have hba : G.mate (pt b) = pt a := by rw [← hb, G.mate_mate]
        have hbS : b ∉ S := fun h => haS (hS b h a hba)
        have hab : a ≠ b := fun h => G.mate_ne (pt a) (by rw [hb, h])
        refine ⟨insert a (insert b S), ?_, ?_, ?_⟩
        · exact Finset.insert_subset haT
            (Finset.insert_subset (mem_strutEnds.2 ⟨a, hba⟩) hST)
        · intro x hx y hxy
          simp only [Finset.mem_insert] at hx ⊢
          rcases hx with rfl | rfl | hx
          · exact Or.inr (Or.inl (pt.injective (hxy.symm.trans hb)))
          · exact Or.inl (pt.injective (hxy.symm.trans hba))
          · exact Or.inr (Or.inr (hS x hx y hxy))
        · rw [Finset.card_insert_of_notMem (by simp [hab, haS]),
            Finset.card_insert_of_notMem hbS, hc]
          omega
    obtain ⟨S, hST, hS, hc⟩ := hgrow (n + 1) (by omega)
    refine ⟨S, hS, ?_⟩
    have := card_pointEdges hS
    rw [Finset.inter_eq_left.2 hST] at this
    omega
  · -- all struts and enough of the other legs
    have heven : Even T.card := by
      have hf : ∀ a : T, ∃ b : T, G.mate (pt a.1) = pt b.1 := fun ⟨a, ha⟩ => by
        obtain ⟨b, hb⟩ := mem_strutEnds.1 ha
        exact ⟨⟨b, mem_strutEnds.2 ⟨a, by rw [← hb, G.mate_mate]⟩⟩, hb⟩
      choose f hf using hf
      have hinv : Function.Involutive f := fun a => Subtype.ext (pt.injective (by
        have := hf (f a)
        rwa [← hf a, G.mate_mate, eq_comm] at this))
      have := even_card_of_pairing ⟨hinv.toPerm f, hinv, fun a h =>
        G.mate_ne (pt a.1) (by rw [hf a]; exact congrArg (fun x => pt x.1) h)⟩
      simpa using this
    obtain ⟨t, ht⟩ := heven
    obtain ⟨E, hE, hEcard⟩ := Finset.exists_subset_card_eq
      (show n + 1 - t ≤ Tᶜ.card by rw [Finset.card_compl]; omega)
    have hdisj : Disjoint T E := Finset.disjoint_right.2 fun x hx =>
      Finset.mem_compl.1 (hE hx)
    have hSc : ∀ a ∈ T ∪ E, ∀ b, G.mate (pt a) = pt b → b ∈ T ∪ E := fun a _ b hb =>
      Finset.mem_union_left _ (mem_strutEnds.2 ⟨a, by
        show G.mate (pt b) = pt a
        rw [← hb, G.mate_mate]⟩)
    refine ⟨T ∪ E, hSc, ?_⟩
    have := card_pointEdges hSc
    rw [Finset.union_inter_cancel_left, Finset.card_union_of_disjoint hdisj, hEcard] at this
    omega

/-- Pairing anew the edges at some legs makes more struts or permutes the legs. -/
theorem lt_strutEnds_or_exists_eq_mapLegs
    (hS : ∀ a ∈ S, ∀ b, G.mate (pointEnd V A L a) = pointEnd V A L b → b ∈ S)
    (σ : LegPairing (pointEdges G S)) :
    (strutEnds G).card <
        (strutEnds (reglue G (pointEdges G S) (mate_mem_pointEdges G S) σ)).card ∨
      ∃ π : Equiv.Perm A, reglue G (pointEdges G S) (mate_mem_pointEdges G S) σ =
        G.mapLegs (π.sumCongr (Equiv.refl L)) := by
  classical
  set pt := pointEnd V A L
  have hQS := card_pointEdges hS
  set T := strutEnds G with hT
  have hQdef : pointEdges G S = S.map pt ∪ (S.map pt).image G.mate := by rw [pointEdges]
  set hQ := mate_mem_pointEdges G S
  have hQpt : ∀ a, pt a ∈ pointEdges G S → a ∈ S := fun a ha => by
    simp only [hQdef, Finset.mem_union, Finset.mem_image, Finset.mem_map'] at ha
    rcases ha with ha | ⟨q, hq, hqa⟩
    · exact ha
    · obtain ⟨b, hb, rfl⟩ := Finset.mem_map.1 hq
      exact hS b hb a hqa
  set G' := reglue G (pointEdges G S) hQ σ
  rcases lt_or_ge T.card (strutEnds G').card with hlt | hle
  · exact Or.inl hlt
  refine Or.inr ?_
  -- the legs of `S` absorb the ends attached to them
  have hcountQ : ((pointEdges G S).filter fun p => ¬IsPoint p).card + S.card =
      (pointEdges G S).card := by
    have : (pointEdges G S).filter IsPoint = S.map pt := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_map]
      constructor
      · rintro ⟨hp, a, rfl⟩
        exact ⟨a, hQpt a hp, rfl⟩
      · rintro ⟨a, ha, rfl⟩
        exact ⟨hQdef ▸ Finset.mem_union_left _ (Finset.mem_map_of_mem pt ha), a, rfl⟩
    have h := Finset.card_filter_add_card_filter_not (s := (pointEdges G S)) IsPoint
    rw [this, Finset.card_map] at h
    omega
  have hout : ∀ a, a ∉ S → G'.mate (pt a) = G.mate (pt a) := fun a ha =>
    reglue_mate_of_notMem G (pointEdges G S) hQ σ fun h => ha (hQpt a h)
  set W := (pointEdges G S).filter fun p => ¬IsPoint p
  set W₁ := W.filter fun p => IsPoint (G'.mate p)
  have hW₁ : ((S.filter fun a => ¬IsPoint (G'.mate (pt a))).card) = W₁.card := by
    refine Finset.card_bij (fun a _ => G'.mate (pt a)) (fun a ha => ?_) (fun a _ b _ h => ?_)
      fun p hp => ?_
    · simp only [Finset.mem_filter] at ha
      have haQ : pt a ∈ pointEdges G S :=
        hQdef ▸ Finset.mem_union_left _ (Finset.mem_map_of_mem pt ha.1)
      simp only [W₁, W, Finset.mem_filter, ha.2, not_false_iff, and_true, G'.mate_mate]
      refine ⟨?_, a, rfl⟩
      rw [show G'.mate (pt a) = (σ.1 ⟨pt a, haQ⟩).1 from
        reglue_mate_mem G (pointEdges G S) hQ σ ⟨_, haQ⟩]
      exact (σ.1 _).2
    · exact pt.injective (G'.mate.injective h)
    · simp only [W₁, W, Finset.mem_filter] at hp
      obtain ⟨⟨hpQ, hpn⟩, a, ha⟩ := hp
      replace ha : G'.mate p = pt a := ha
      refine ⟨a, Finset.mem_filter.2 ⟨hQpt a ?_, by rw [← ha, G'.mate_mate]; exact hpn⟩,
        by rw [← ha, G'.mate_mate]⟩
      rw [← ha, show G'.mate p = (σ.1 ⟨p, hpQ⟩).1 from
        reglue_mate_mem G (pointEdges G S) hQ σ ⟨p, hpQ⟩]
      exact (σ.1 _).2
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    fun a => IsPoint (G'.mate (pt a))
  have hstrut : (strutEnds G').card = (S.filter fun a => IsPoint (G'.mate (pt a))).card +
      (T \ S).card := by
    rw [← Finset.card_union_of_disjoint]
    · congr 1
      ext a
      by_cases ha : a ∈ S
      · simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, ha, mem_strutEnds,
          true_and, not_true_eq_false, and_false, or_false]
        exact Iff.rfl
      · have := hout a ha
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_sdiff, ha, mem_strutEnds,
          hT, false_and, false_or, not_false_iff, and_true]
        rw [show (Sum.inr (Sum.inl a) : LeggedPort V (A ⊕ L)) = pt a from rfl, this]
    · exact Finset.disjoint_left.2 fun a ha hb =>
        (Finset.mem_sdiff.1 hb).2 (Finset.mem_filter.1 ha).1
  have hGW : ∀ p ∈ W, IsPoint (G.mate p) := fun p hp => by
    obtain ⟨hpQ, hpn⟩ := Finset.mem_filter.1 hp
    simp only [hQdef, Finset.mem_union, Finset.mem_image, Finset.mem_map] at hpQ
    rcases hpQ with ⟨a, -, rfl⟩ | ⟨_, ⟨a, -, rfl⟩, rfl⟩
    · exact absurd ⟨a, rfl⟩ hpn
    · rw [G.mate_mate]; exact ⟨a, rfl⟩
  have hWle : W₁.card ≤ W.card := Finset.card_filter_le _ _
  have hTS : T.card = (S ∩ T).card + (T \ S).card := by
    rw [Finset.inter_comm, add_comm]
    exact (Finset.card_sdiff_add_card_inter T S).symm
  have hWW : W₁ = W := Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by omega)
  obtain ⟨π, hπ⟩ := exists_eq_mapLegs (G := G) (G' := G') (fun p hp => by
    by_cases hpQ : p ∈ (pointEdges G S)
    · have hpW : p ∈ W := Finset.mem_filter.2 ⟨hpQ, hp⟩
      exact Or.inr ⟨hGW p hpW, (Finset.mem_filter.1 (hWW.symm ▸ hpW : p ∈ W₁)).2⟩
    · exact Or.inl (reglue_mate_of_notMem G (pointEdges G S) hQ σ hpQ)) (by
      show (strutEnds G').card = T.card
      omega)
  exact ⟨π, hπ⟩

end Canon.FiniteType.LeggedGraph

namespace Canon.FiniteType.LeggedGraph

variable {R : Type} [CommRing R] [Algebra ℚ R] {A L : Type} [Fintype A] [Fintype L]
  {M : Type*} [AddCommGroup M] [Module R M]

/-- A linear functional of graphs with more than `2n` interchangeable legs is zero if it does not
see their names and kills every sum over all pairings of `2n + 2` legs. -/
theorem eq_zero_of_symmetric (n : ℕ) (c : R) (hA : 2 * n < Fintype.card A)
    (Ψ : LeggedSpace R (A ⊕ L) →ₗ[R] M)
    (hsymm : ∀ (π : Equiv.Perm A) (u : LeggedSpace R (A ⊕ L)),
      Ψ (mapLegsCls R (π.sumCongr (Equiv.refl L)) u) = Ψ u)
    (hP : ∀ u : LeggedSpace R (Fin (2 * n + 2) ⊕ (A ⊕ L)),
      Ψ (joinAllPairings R (Fin (2 * n + 2)) (A ⊕ L) c u) = 0) : Ψ = 0 := by
  classical
  refine hom_ext fun v G => ?_
  rw [LinearMap.zero_apply]
  suffices key : ∀ d, ∀ G : LeggedGraph (Fin v) (A ⊕ L),
      Fintype.card A - (strutEnds G).card < d → Ψ (cls R G) = 0 from
    key _ G (Nat.lt_succ_self _)
  intro d
  induction d with
  | zero => intro G h; omega
  | succ d ih =>
    intro G hG
    obtain ⟨S, hS, hcard⟩ := exists_pointEdges_card G hA
    set Q := pointEdges G S
    set hQ := mate_mem_pointEdges G S
    have hterm : ∀ σ : LegPairing Q, Ψ (cls R (reglue G Q hQ σ)) = 0 ∨
        Ψ (cls R (reglue G Q hQ σ)) = Ψ (cls R G) := fun σ => by
      rcases lt_strutEnds_or_exists_eq_mapLegs hS σ with hlt | ⟨π, hπ⟩
      · exact Or.inl (ih _ (by
          have := Finset.card_le_univ (strutEnds (reglue G Q hQ σ))
          replace hlt : (strutEnds G).card < (strutEnds (reglue G Q hQ σ)).card := hlt
          omega))
      · exact Or.inr (by rw [hπ, ← mapLegsCls_cls, hsymm])
    -- the sum of all repairings is zero
    obtain ⟨O, hO⟩ := exists_opened G Q hQ
    let e : Q ≃ Fin (2 * n + 2) := Fintype.equivFinOfCardEq (by simpa using hcard)
    have hsum : ∑ σ : LegPairing Q, Ψ (cls R (reglue G Q hQ σ)) = 0 := by
      have h := hP (mapLegsCls R (e.sumCongr (Equiv.refl (A ⊕ L))) (cls R O))
      rw [joinAllPairings_mapLegsCls, mapLegsCls_refl, joinAllPairings_apply, map_sum] at h
      rw [← h]
      refine Finset.sum_congr (by ext; simp) fun σ _ => ?_
      rw [joinLegsCls_cls, joinValue, (hO σ).1, (hO σ).2, pow_zero, one_smul]
    let σ₀ : LegPairing Q := ⟨G.mate.subtypePerm hQ, fun p => Subtype.ext (G.mate_mate _),
      fun p h => G.mate_ne _ (congrArg Subtype.val h)⟩
    have hσ₀ : reglue G Q hQ σ₀ = G := eq_of_mate fun p => by
      by_cases hp : p ∈ Q
      · exact reglue_mate_mem G Q hQ σ₀ ⟨p, hp⟩
      · exact reglue_mate_of_notMem G Q hQ σ₀ hp
    set good := Finset.univ.filter fun σ : LegPairing Q =>
      Ψ (cls R (reglue G Q hQ σ)) = Ψ (cls R G)
    rw [← Finset.sum_subset (Finset.subset_univ good) (fun σ _ hσ =>
        (hterm σ).resolve_right fun h => hσ (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)),
      Finset.sum_congr rfl fun σ hσ => (Finset.mem_filter.1 hσ).2, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul R] at hsum
    have hpos : good.card ≠ 0 := Finset.card_ne_zero.2
      ⟨σ₀, Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [hσ₀]⟩⟩
    have hu : IsUnit (good.card : R) := by
      rw [← map_natCast (algebraMap ℚ R)]
      exact (IsUnit.mk0 _ (Nat.cast_ne_zero.2 hpos)).map _
    exact hu.smul_eq_zero.1 hsum

end Canon.FiniteType.LeggedGraph
