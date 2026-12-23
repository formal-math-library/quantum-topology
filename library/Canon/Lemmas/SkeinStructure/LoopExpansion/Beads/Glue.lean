/-
Gluing two legs of a graph with beads.
-/
import Canon.Lemmas.Jacobi.GlueMap
import Canon.Jacobi.Contract
import Canon.Lemmas.Jacobi.GlueLegCount
import Canon.Lemmas.SkeinStructure.LoopExpansion.Beads.Diagram
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Fintype.Pi

/-!
# Gluing two legs under beads

Two different legs `a`, `b` of a graph `G`, not joined by an edge, are glued. When no beads
follow `a` and none follow the other half of the edge at `b`, the beads along the new edge are
those of the two old edges in one row, so gluing commutes with attaching the legs of the beads.

## Main definitions

* `SkeinStructure.LoopExpansion.Beads.glueCount`: the numbers of beads of the glued graph.
* `SkeinStructure.LoopExpansion.Beads.backEquiv`: the half-edges of the glued graph with its beads.

## Main results

* `SkeinStructure.LoopExpansion.Beads.eq_attachGraph`: edges that determine the beaded graph.
* `SkeinStructure.LoopExpansion.Beads.glue_attachGraph`: gluing commutes with attaching.
* `SkeinStructure.LoopExpansion.Beads.contract_attachGraph`: the same for contraction.
* `SkeinStructure.LoopExpansion.Beads.sum_glueCount`: the mark of the new edge is the product.
-/

noncomputable section

open Jacobi Jacobi.Diagram

namespace SkeinStructure.LoopExpansion.Beads

variable {V L : Type*}

/-- A graph on the beaded half-edges with the edges to the legs of the beads, those between
neighbouring beads, those entered from the old half-edges and those beyond the last beads is the
graph with the beads attached. -/
theorem eq_attachGraph (G : Diagram V L) (n : HalfEdge V L → ℕ)
    (E : Diagram (V ⊕ Bead n) (L ⊕ Bead n))
    (hleg : ∀ β, E.pair (Sum.inl (Sum.inr β, 0)) = Sum.inr (Sum.inr β))
    (hstep : ∀ h (i : ℕ) (hi : i + 1 < n h),
      E.pair (Sum.inl (Sum.inr ⟨h, ⟨i, by omega⟩⟩, 1)) =
        Sum.inl (Sum.inr ⟨h, ⟨i + 1, hi⟩⟩, 2))
    (henter : ∀ h, E.pair (oldHalf n h) = enter G n h)
    (hlast : ∀ h (hh : 0 < n h),
      E.pair (Sum.inl (Sum.inr ⟨h, ⟨n h - 1, Nat.sub_lt hh Nat.one_pos⟩⟩, 1)) = beyond G n h) :
    E = attachGraph G n := by
  refine Diagram.ext fun x => ?_
  rw [attachGraph_pair]
  have hprev : ∀ h (i : ℕ) (hi : i + 1 < n h), E.pair (Sum.inl (Sum.inr ⟨h, ⟨i + 1, hi⟩⟩, 2)) =
      Sum.inl (Sum.inr ⟨h, ⟨i, by omega⟩⟩, 1) := fun h i hi => by
    rw [← hstep h i hi, E.pair_pair]
  have hback : ∀ h, E.pair (enter G n h) = oldHalf n h := fun h => by
    rw [← henter, E.pair_pair]
  rcases x with ⟨v | ⟨h, i⟩, j⟩ | l | β
  · exact henter (Sum.inl (v, j))
  · fin_cases j
    · exact hleg _
    · by_cases hi : i.1 + 1 < n h
      · exact (hstep h i.1 hi).trans (by simp [attachFun, hi])
      · have e : i = ⟨n h - 1, Nat.sub_lt i.pos Nat.one_pos⟩ :=
          Fin.ext (show i.1 = n h - 1 by omega)
        rw [e]
        exact (hlast h i.pos).trans (attachFun_last G n i.pos).symm
    · by_cases hi : 0 < i.1
      · obtain ⟨i, hlt⟩ := i
        change 0 < i at hi
        obtain ⟨i, rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        exact (hprev h i hlt).trans (by simp [attachFun])
      · have e : i = ⟨0, i.pos⟩ := Fin.ext (show i.1 = 0 by omega)
        rw [e]
        refine Eq.trans ?_ (attachFun_first G n i.pos).symm
        have h2 := hback h
        rwa [enter, dif_pos i.pos] at h2
  · exact henter (Sum.inr l)
  · have h2 := congrArg E.pair (hleg β)
    rw [E.pair_pair] at h2
    exact h2.symm

section Glue

variable [DecidableEq V] [DecidableEq L] [Fintype L] (G : Diagram V L) (a b : L)

/-- The chain through two glued legs that are not joined by an edge: one step. -/
theorem glueEnd_swap (hab : a ≠ b) (hadj : G.pair (Sum.inr a) ≠ Sum.inr b) {x : HalfEdge V L} :
    G.glueEnd (Equiv.swap a b) x =
      if G.pair x = Sum.inr a then G.pair (Sum.inr b)
      else if G.pair x = Sum.inr b then G.pair (Sum.inr a) else G.pair x := by
  have hfix : ∀ y : HalfEdge V L, y ≠ Sum.inr a → y ≠ Sum.inr b →
      legMap (Equiv.swap a b) y = y := by
    rintro (y | l) hya hyb
    · rfl
    · exact congrArg Sum.inr (Equiv.swap_apply_of_ne_of_ne (fun e => hya (by rw [e]))
        fun e => hyb (by rw [e]))
  have hadj' : G.pair (Sum.inr b) ≠ Sum.inr a := fun e => hadj (by rw [← e, G.pair_pair])
  obtain ⟨c, hc⟩ : ∃ c, Fintype.card L = c + 1 :=
    ⟨_, (Nat.succ_pred_eq_of_pos (Fintype.card_pos_iff.2 ⟨a⟩)).symm⟩
  rw [glueEnd, hc]
  split_ifs with h1 h2
  · have hne : legMap (Equiv.swap a b) (G.pair x) ≠ G.pair x := by
      rw [h1, legMap_inr, Equiv.swap_apply_left]
      simpa using hab.symm
    rw [chase_succ_of_ne _ _ _ hne, h1, legMap_inr, Equiv.swap_apply_left,
      chase_of_fixed _ _ _ (hfix _ hadj' (G.pair_ne _))]
  · have hne : legMap (Equiv.swap a b) (G.pair x) ≠ G.pair x := by
      rw [h2, legMap_inr, Equiv.swap_apply_right]
      simpa using hab
    rw [chase_succ_of_ne _ _ _ hne, h2, legMap_inr, Equiv.swap_apply_right,
      chase_of_fixed _ _ _ (hfix _ (G.pair_ne _) hadj)]
  · exact chase_of_fixed _ _ _ (hfix _ h1 h2)

/-- The numbers of beads of the graph glued at `a` and `b`: those of `b` follow those of the
other half of the edge at `a`. -/
def glueCount (n : HalfEdge V L → ℕ) (h : HalfEdge V {l : L // Equiv.swap a b l = l}) : ℕ :=
  n (glueIncl (Equiv.swap a b) h) +
    if glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) then n (Sum.inr b) else 0

variable {G a b}

omit [DecidableEq V] [Fintype L] in
/-- A half-edge of the glued graph is neither of the two legs. -/
theorem glueIncl_ne (hab : a ≠ b) (h : HalfEdge V {l : L // Equiv.swap a b l = l}) :
    glueIncl (Equiv.swap a b) h ≠ Sum.inr a ∧ glueIncl (Equiv.swap a b) h ≠ Sum.inr b := by
  have key := legMap_glueIncl (Equiv.swap a b) h
  constructor <;> intro e <;> rw [e, legMap_inr] at key <;> simp only [Equiv.swap_apply_left,
    Equiv.swap_apply_right, Sum.inr.injEq] at key
  · exact hab key.symm
  · exact hab key

omit [DecidableEq V] [Fintype L] in
/-- Every other half-edge is a half-edge of the glued graph. -/
theorem exists_glueIncl {h : HalfEdge V L} (ha : h ≠ Sum.inr a) (hb : h ≠ Sum.inr b) :
    ∃ h', glueIncl (Equiv.swap a b) h' = h := by
  refine ⟨glueRestrict _ h ?_, glueIncl_glueRestrict _ _ _⟩
  rcases h with v | l
  · rfl
  · exact congrArg Sum.inr (Equiv.swap_apply_of_ne_of_ne (fun e => ha (by rw [e]))
      fun e => hb (by rw [e]))

variable (n : HalfEdge V L → ℕ)

/-- A bead of the glued graph among those of the graph. -/
def backBead (β : Bead (glueCount G a b n)) : Bead n :=
  if hi : β.2.1 < n (glueIncl (Equiv.swap a b) β.1) then
    ⟨glueIncl (Equiv.swap a b) β.1, ⟨β.2.1, hi⟩⟩
  else
    ⟨Sum.inr b, ⟨β.2.1 - n (glueIncl (Equiv.swap a b) β.1), by
      have h := β.2.2
      unfold glueCount at h
      split_ifs at h <;> omega⟩⟩

omit [DecidableEq V] [DecidableEq L] [Fintype L] in
/-- Two beads with the same half-edge and number are equal. -/
theorem bead_ext {m : HalfEdge V L → ℕ} {β γ : Bead m} (h1 : β.1 = γ.1) (h2 : β.2.1 = γ.2.1) :
    β = γ := by
  obtain ⟨x, i, hi⟩ := β
  obtain ⟨y, j, hj⟩ := γ
  subst h1
  subst h2
  rfl

variable (hab : a ≠ b) (hadj : G.pair (Sum.inr a) ≠ Sum.inr b) (hna : n (Sum.inr a) = 0)

omit [Fintype L] in
include hab hadj hna in
/-- The beads of the glued graph are those of the graph. -/
theorem bijective_backBead : Function.Bijective (backBead (G := G) (a := a) (b := b) n) := by
  constructor
  · rintro ⟨h, i⟩ ⟨h', i'⟩ e
    unfold backBead at e
    split_ifs at e with h1 h2 h2
    · obtain rfl := glueIncl_injective _ (congrArg Sigma.fst e)
      exact congrArg (Sigma.mk h) (Fin.ext (congrArg (fun β : Bead n => (β.2 : ℕ)) e :))
    · exact absurd (congrArg Sigma.fst e) (glueIncl_ne hab h).2
    · exact absurd (congrArg Sigma.fst e).symm (glueIncl_ne hab h').2
    · have hi := i.2
      have hi' := i'.2
      have ea : glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) := by
        by_contra hc
        exact h1 (Nat.lt_of_lt_of_le hi (by simp [glueCount, hc]))
      have ea' : glueIncl (Equiv.swap a b) h' = G.pair (Sum.inr a) := by
        by_contra hc
        exact h2 (Nat.lt_of_lt_of_le hi' (by simp [glueCount, hc]))
      obtain rfl := glueIncl_injective _ (ea.trans ea'.symm)
      have := congrArg (fun β : Bead n => (β.2 : ℕ)) e
      simp only at this h1 h2
      exact congrArg (Sigma.mk h) (Fin.ext (by omega))
  · rintro ⟨h, i⟩
    by_cases hb : h = Sum.inr b
    · subst hb
      obtain ⟨h', e⟩ := exists_glueIncl (a := a) (b := b) (G.pair_ne (Sum.inr a)) hadj
      refine ⟨⟨h', ⟨n (G.pair (Sum.inr a)) + i.1, ?_⟩⟩, ?_⟩
      · rw [glueCount, if_pos e, e]
        omega
      · rw [backBead, dif_neg (by simp only [e]; omega)]
        exact bead_ext rfl (by simp [e])
    · have ha : h ≠ Sum.inr a := by
        rintro rfl
        exact absurd i.2 (by omega)
      obtain ⟨h', rfl⟩ := exists_glueIncl ha hb
      refine ⟨⟨h', ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.le_add_right _ _)⟩⟩, ?_⟩
      rw [backBead, dif_pos i.2]

/-- The vertices of the glued graph with beads as those of the graph. -/
def backVertex : V ⊕ Bead (glueCount G a b n) ≃ V ⊕ Bead n :=
  Equiv.sumCongr (Equiv.refl V) (Equiv.ofBijective _ (bijective_backBead n hab hadj hna))

/-- The legs of the glued graph with beads as the legs left by gluing in the beaded graph. -/
def backLeg : {l : L // Equiv.swap a b l = l} ⊕ Bead (glueCount G a b n) →
    {x : L ⊕ Bead n // Equiv.swap (Sum.inl a) (Sum.inl b) x = x}
  | Sum.inl l => ⟨Sum.inl l.1, by
      rw [← Sum.inl_injective.map_swap (f := (Sum.inl : L → L ⊕ Bead n)), l.2]⟩
  | Sum.inr β => ⟨Sum.inr (backBead n β),
      Equiv.swap_apply_of_ne_of_ne (by simp) (by simp)⟩

omit [Fintype L] in
include hab hadj hna in
/-- The legs correspond one to one. -/
theorem bijective_backLeg :
    Function.Bijective (backLeg (G := G) (a := a) (b := b) n) := by
  have hB := bijective_backBead n hab hadj hna
  constructor
  · rintro (l | β) (l' | β') e
    · exact congrArg Sum.inl (Subtype.ext (Sum.inl_injective (congrArg Subtype.val e)))
    · simp [backLeg] at e
    · simp [backLeg] at e
    · exact congrArg Sum.inr (hB.1 (Sum.inr_injective (congrArg Subtype.val e)))
  · rintro ⟨l | β, hx⟩
    · exact ⟨Sum.inl ⟨l, Sum.inl_injective (by
        rwa [← Sum.inl_injective.map_swap (f := (Sum.inl : L → L ⊕ Bead n))] at hx)⟩, rfl⟩
    · obtain ⟨β', rfl⟩ := hB.2 β
      exact ⟨Sum.inr β', rfl⟩

/-- The identification of the half-edges. -/
def backEquiv : BeadedHalfEdge (glueCount G a b n) ≃
    HalfEdge (V ⊕ Bead n) {x : L ⊕ Bead n // Equiv.swap (Sum.inl a) (Sum.inl b) x = x} :=
  Equiv.sumCongr (Equiv.prodCongr (backVertex n hab hadj hna) (Equiv.refl _))
    (Equiv.ofBijective _ (bijective_backLeg n hab hadj hna))

omit [Fintype L] in
/-- An old half-edge of the glued graph among the beaded half-edges of the graph. -/
theorem glueIncl_backEquiv_oldHalf (h : HalfEdge V {l : L // Equiv.swap a b l = l}) :
    glueIncl _ (backEquiv n hab hadj hna (oldHalf (glueCount G a b n) h)) =
      oldHalf n (glueIncl (Equiv.swap a b) h) := by
  rcases h with ⟨v, i⟩ | l <;> rfl

include hab hadj hna in
/-- **Gluing two legs commutes with attaching the legs of the beads.** No beads follow the leg
`a`, and none follow the other half of the edge at `b`. -/
theorem glue_attachGraph [Fintype V] (hnb : n (G.pair (Sum.inr b)) = 0)
    (hv : (attachGraph G n).GlueValid (Equiv.swap (Sum.inl a) (Sum.inl b)))
    (hv' : G.GlueValid (Equiv.swap a b)) :
    ((attachGraph G n).glue (Equiv.swap (Sum.inl a) (Sum.inl b)) hv).map
        (backEquiv n hab hadj hna).symm =
      attachGraph (G.glue (Equiv.swap a b) hv') (glueCount G a b n) := by
  let : DecidableEq (BeadedHalfEdge n) := instDecidableEqSum
  set G' := G.glue (Equiv.swap a b) hv' with hG'
  set m := glueCount G a b n with hm
  have hab' : (Sum.inl a : L ⊕ Bead n) ≠ Sum.inl b := fun e => hab (Sum.inl_injective e)
  have hpa : n (G.pair (G.pair (Sum.inr a))) = 0 := by rw [G.pair_pair, hna]
  have hpb : n (G.pair (G.pair (Sum.inr b))) = n (Sum.inr b) := by rw [G.pair_pair]
  have hbn : G.pair (Sum.inr b) ≠ G.pair (Sum.inr a) := fun e =>
    hab (Sum.inr_injective (G.pair_injective e)).symm
  have hadj₂ : (attachGraph G n).pair (Sum.inr (Sum.inl a)) ≠ Sum.inr (Sum.inl b) := by
    rw [attachGraph_pair]
    change enter G n (Sum.inr a) ≠ oldHalf n (Sum.inr b)
    unfold enter
    split_ifs
    · simp [oldHalf]
    · simp [oldHalf]
    · exact fun e => hadj (oldHalf_injective n e)
  -- the edge of `x` in the glued beaded graph ends at `y`
  have key : ∀ x y : BeadedHalfEdge m,
      (if attachFun G n (glueIncl _ (backEquiv n hab hadj hna x)) = oldHalf n (Sum.inr a)
        then attachFun G n (oldHalf n (Sum.inr b))
        else if attachFun G n (glueIncl _ (backEquiv n hab hadj hna x)) = oldHalf n (Sum.inr b)
          then attachFun G n (oldHalf n (Sum.inr a))
          else attachFun G n (glueIncl _ (backEquiv n hab hadj hna x))) =
        glueIncl _ (backEquiv n hab hadj hna y) →
      (((attachGraph G n).glue _ hv).map (backEquiv n hab hadj hna).symm).pair x = y := by
    intro x y hxy
    rw [map_pair, Equiv.symm_symm, Equiv.symm_apply_eq]
    apply glueIncl_injective
    rw [glueIncl_glue_pair, glueEnd_swap (attachGraph G n) _ _ hab' hadj₂, ← hxy]
    rfl
  -- the edge of an old half-edge of the glued graph
  have hG'pair : ∀ h, glueIncl (Equiv.swap a b) (G'.pair h) =
      if G.pair (glueIncl (Equiv.swap a b) h) = Sum.inr a then G.pair (Sum.inr b)
      else if G.pair (glueIncl (Equiv.swap a b) h) = Sum.inr b then G.pair (Sum.inr a)
      else G.pair (glueIncl (Equiv.swap a b) h) := fun h => by
    rw [hG', glueIncl_glue_pair, glueEnd_swap G a b hab hadj]
  have hmval : ∀ h, m h = n (glueIncl (Equiv.swap a b) h) +
      if glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) then n (Sum.inr b) else 0 :=
    fun h => rfl
  have hbead : ∀ (h : HalfEdge V {l : L // Equiv.swap a b l = l}) (i : Fin (m h)) (j : Fin 3),
      glueIncl _ (backEquiv n hab hadj hna (Sum.inl (Sum.inr ⟨h, i⟩, j))) =
        Sum.inl (Sum.inr (backBead n ⟨h, i⟩), j) := fun h i j => rfl
  have hlow : ∀ (h : HalfEdge V {l : L // Equiv.swap a b l = l}) (i : Fin (m h))
      (hi : i.1 < n (glueIncl (Equiv.swap a b) h)),
      backBead n ⟨h, i⟩ = ⟨glueIncl (Equiv.swap a b) h, ⟨i.1, hi⟩⟩ := fun h i hi => dif_pos hi
  have hhigh : ∀ (h : HalfEdge V {l : L // Equiv.swap a b l = l}) (i : Fin (m h)) (k : ℕ)
      (hk : k < n (Sum.inr b)), i.1 = n (glueIncl (Equiv.swap a b) h) + k →
      backBead n ⟨h, i⟩ = ⟨Sum.inr b, ⟨k, hk⟩⟩ := fun h i k hk e => by
    unfold backBead
    rw [dif_neg (by simp only; omega)]
    exact bead_ext rfl (by simp only; omega)
  refine eq_attachGraph G' m _ (fun β => key _ _ ?_) (fun h i hi => key _ _ ?_)
    (fun h => key _ _ ?_) (fun h hh => key _ _ ?_)
  · -- the leg of a bead
    obtain ⟨h, i⟩ := β
    rw [hbead]
    have e : attachFun G n (Sum.inl (Sum.inr (backBead n ⟨h, i⟩), 0)) =
        Sum.inr (Sum.inr (backBead n ⟨h, i⟩)) := rfl
    rw [e, if_neg (by simp [oldHalf]), if_neg (by simp [oldHalf])]
    rfl
  · -- neighbouring beads
    rw [hbead, hbead]
    have hm' := hmval h
    by_cases h1 : i + 1 < n (glueIncl (Equiv.swap a b) h)
    · rw [hlow h ⟨i, by omega⟩ (by simp only; omega), hlow h ⟨i + 1, hi⟩ h1]
      simp [attachFun, h1, oldHalf]
    · obtain ⟨ea, hnb'⟩ : glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) ∧
          i + 1 < n (glueIncl (Equiv.swap a b) h) + n (Sum.inr b) := by
        split_ifs at hm' with ea <;> refine ⟨?_, ?_⟩ <;> first | exact ea | omega
      by_cases h2 : i < n (glueIncl (Equiv.swap a b) h)
      · rw [hlow h ⟨i, by omega⟩ h2, hhigh h ⟨i + 1, hi⟩ 0 (by omega) (by simp only; omega)]
        have hn0 : 0 < n (glueIncl (Equiv.swap a b) h) := by omega
        have e : (⟨i, h2⟩ : Fin (n (glueIncl (Equiv.swap a b) h))) =
            ⟨n (glueIncl (Equiv.swap a b) h) - 1, Nat.sub_lt hn0 Nat.one_pos⟩ :=
          Fin.ext (show i = _ - 1 by omega)
        rw [e, attachFun_last G n hn0, beyond, dif_neg (by rw [ea, hpa]; omega),
          if_pos (by rw [ea, G.pair_pair]), attachFun_oldHalf, enter, dif_pos (by omega)]
      · rw [hhigh h ⟨i, by omega⟩ (i - n (glueIncl (Equiv.swap a b) h)) (by omega)
            (by simp only; omega),
          hhigh h ⟨i + 1, hi⟩ (i - n (glueIncl (Equiv.swap a b) h) + 1) (by omega)
            (by simp only; omega)]
        have h3 : i - n (glueIncl (Equiv.swap a b) h) + 1 < n (Sum.inr b) := by omega
        simp [attachFun, h3, oldHalf]
  · -- entering from an old half-edge
    rw [glueIncl_backEquiv_oldHalf, attachFun_oldHalf]
    have hx := glueIncl_ne hab h
    have hp := hG'pair h
    have hm' := hmval h
    have hmp := hmval (G'.pair h)
    set x := glueIncl (Equiv.swap a b) h with hxdef
    have hxn : n (glueIncl (Equiv.swap a b) h) = n x := rfl
    by_cases ea : x = G.pair (Sum.inr a)
    · rw [if_pos (by rw [ea, G.pair_pair])] at hp
      rw [if_pos ea] at hm'
      rw [hp, hnb, if_neg hbn] at hmp
      by_cases h1 : 0 < n x
      · rw [enter, dif_pos h1, if_neg (by simp [oldHalf]), if_neg (by simp [oldHalf]), enter,
          dif_pos (by omega), hbead, hlow h _ h1]
      · rw [enter, dif_neg h1, dif_neg (by rw [ea, hpa]; omega),
          if_pos (by rw [ea, G.pair_pair]), attachFun_oldHalf, enter]
        by_cases h2 : 0 < n (Sum.inr b)
        · rw [dif_pos h2, enter, dif_pos (by omega), hbead, hhigh h _ 0 h2 (by simp only; omega)]
        · rw [dif_neg h2, dif_neg (by omega), enter, dif_neg (by omega), dif_neg (by omega),
            glueIncl_backEquiv_oldHalf, hp]
    · have hpx : G.pair x ≠ Sum.inr a := fun e => ea (by rw [← e, G.pair_pair])
      rw [if_neg hpx] at hp
      rw [if_neg ea] at hm'
      by_cases eb : x = G.pair (Sum.inr b)
      · rw [if_pos (by rw [eb, G.pair_pair])] at hp
        rw [hp, if_pos rfl] at hmp
        have h1 : ¬ 0 < n x := by rw [eb, hnb]; omega
        rw [enter, dif_neg h1, enter, dif_neg (c := 0 < m h) (by omega)]
        by_cases h2 : 0 < n (Sum.inr b)
        · have h2' : 0 < n (G.pair x) := by rwa [eb, hpb]
          rw [dif_pos h2', if_neg (by simp [oldHalf]), if_neg (by simp [oldHalf]),
            dif_pos (by omega), hbead, hhigh _ _ (n (Sum.inr b) - 1) (by omega)
              (by simp only; rw [hp]; omega)]
          exact lastBead_congr n (by rw [eb, G.pair_pair]) h2' h2
        · rw [dif_neg (by rw [eb, hpb]; exact h2), if_neg (fun e => hpx (oldHalf_injective n e)),
            if_pos (by rw [eb, G.pair_pair]), attachFun_oldHalf, enter]
          rw [dif_neg (by omega)]
          by_cases h3 : 0 < n (G.pair (Sum.inr a))
          · rw [dif_pos h3, dif_pos (by omega), hbead, hlow _ _ (by simp only; rw [hp]; omega)]
            exact congrArg (fun β : Bead n => (Sum.inl (Sum.inr β, (1 : Fin 3)) :
              BeadedHalfEdge n)) (bead_ext hp.symm (by simp only; omega))
          · rw [dif_neg h3, dif_neg (by omega), glueIncl_backEquiv_oldHalf, hp]
      · have hpx' : G.pair x ≠ Sum.inr b := fun e => eb (by rw [← e, G.pair_pair])
        rw [if_neg hpx'] at hp
        have hne : G.pair x ≠ G.pair (Sum.inr a) := fun e => hx.1 (G.pair_injective e)
        rw [hp, if_neg hne] at hmp
        rw [enter, enter]
        by_cases h1 : 0 < n x
        · rw [dif_pos h1, if_neg (by simp [oldHalf]), if_neg (by simp [oldHalf]),
            dif_pos (by omega), hbead, hlow h _ h1]
        · rw [dif_neg h1, dif_neg (c := 0 < m h) (by omega)]
          by_cases h2 : 0 < n (G.pair x)
          · rw [dif_pos h2, if_neg (by simp [oldHalf]), if_neg (by simp [oldHalf]),
              dif_pos (by omega), hbead, hlow _ _ (by simp only; rw [hp]; omega)]
            exact congrArg (fun β : Bead n => (Sum.inl (Sum.inr β, (1 : Fin 3)) :
              BeadedHalfEdge n)) (bead_ext hp.symm (by simp only; omega))
          · rw [dif_neg h2, if_neg (fun e => hpx (oldHalf_injective n e)),
              if_neg (fun e => hpx' (oldHalf_injective n e)), dif_neg (by omega),
              glueIncl_backEquiv_oldHalf, hp]
  · -- beyond the last bead
    rw [hbead]
    have hx := glueIncl_ne hab h
    have hp := hG'pair h
    have hm' := hmval h
    have hmp := hmval (G'.pair h)
    set x := glueIncl (Equiv.swap a b) h with hxdef
    have hxn : n (glueIncl (Equiv.swap a b) h) = n x := rfl
    by_cases ea : x = G.pair (Sum.inr a)
    · rw [if_pos (by rw [ea, G.pair_pair])] at hp
      rw [if_pos ea] at hm'
      rw [hp, hnb, if_neg hbn] at hmp
      have hgoal : glueIncl _ (backEquiv n hab hadj hna (beyond G' m h)) =
          oldHalf n (G.pair (Sum.inr b)) := by
        rw [beyond, dif_neg (by omega), glueIncl_backEquiv_oldHalf, hp]
      rw [hgoal]
      by_cases h2 : 0 < n (Sum.inr b)
      · rw [hhigh h _ (n (Sum.inr b) - 1) (by omega) (by simp only; omega),
          attachFun_last G n h2, beyond, dif_neg (by omega),
          if_neg (fun e => hadj (by
            rw [← oldHalf_injective n e, G.pair_pair])),
          if_neg (fun e => G.pair_ne _ (oldHalf_injective n e))]
      · have h1 : 0 < n x := by omega
        have e : backBead n ⟨h, ⟨m h - 1, Nat.sub_lt hh Nat.one_pos⟩⟩ =
            ⟨x, ⟨n x - 1, Nat.sub_lt h1 Nat.one_pos⟩⟩ :=
          (hlow h _ (by simp only; omega)).trans (bead_ext rfl (by simp only; omega))
        rw [e, attachFun_last G n h1, beyond, dif_neg (by rw [ea, hpa]; omega),
          if_pos (by rw [ea, G.pair_pair]), attachFun_oldHalf, enter, dif_neg h2,
          dif_neg (by omega)]
    · have hpx : G.pair x ≠ Sum.inr a := fun e => ea (by rw [← e, G.pair_pair])
      rw [if_neg ea] at hm'
      have h1 : 0 < n x := by omega
      have hpx' : G.pair x ≠ Sum.inr b := fun e => by
        rw [show x = G.pair (Sum.inr b) by rw [← e, G.pair_pair], hnb] at h1
        omega
      rw [if_neg hpx, if_neg hpx'] at hp
      have hne : G.pair x ≠ G.pair (Sum.inr a) := fun e => hx.1 (G.pair_injective e)
      rw [hp, if_neg hne] at hmp
      have e : backBead n ⟨h, ⟨m h - 1, Nat.sub_lt hh Nat.one_pos⟩⟩ =
          ⟨x, ⟨n x - 1, Nat.sub_lt h1 Nat.one_pos⟩⟩ :=
        (hlow h _ (by simp only; omega)).trans (bead_ext rfl (by simp only; omega))
      rw [e, attachFun_last G n h1, beyond, beyond]
      by_cases h2 : 0 < n (G.pair x)
      · rw [dif_pos h2, if_neg (by simp [oldHalf]), if_neg (by simp [oldHalf]),
          dif_pos (by omega), hbead, hlow _ _ (by simp only; rw [hp]; omega)]
        exact congrArg (fun β : Bead n => (Sum.inl (Sum.inr β, (1 : Fin 3)) :
          BeadedHalfEdge n)) (bead_ext hp.symm (by simp only; omega))
      · rw [dif_neg h2, if_neg (fun e => hpx (oldHalf_injective n e)),
          if_neg (fun e => hpx' (oldHalf_injective n e)), dif_neg (by omega),
          glueIncl_backEquiv_oldHalf, hp]

include hab hadj in
/-- No circle arises from gluing two legs that are not joined by an edge. -/
theorem glueProper_swap : G.GlueProper (Equiv.swap a b) := by
  intro l
  have h := glueEnd_swap G a b hab hadj (x := G.pair (Sum.inr l))
  rw [glueEnd, G.pair_pair] at h
  have hfix : ∀ y : HalfEdge V L, y ≠ Sum.inr a → y ≠ Sum.inr b →
      legMap (Equiv.swap a b) y = y := by
    rintro (y | l) hya hyb
    · rfl
    · exact congrArg Sum.inr (Equiv.swap_apply_of_ne_of_ne (fun e => hya (by rw [e]))
        fun e => hyb (by rw [e]))
  have hadj' : G.pair (Sum.inr b) ≠ Sum.inr a := fun e => hadj (by rw [← e, G.pair_pair])
  rw [h]
  split_ifs with h1 h2
  · exact hfix _ hadj' (G.pair_ne _)
  · exact hfix _ (G.pair_ne _) hadj
  · exact hfix _ h1 h2

include hab hadj hna in
/-- **Contraction of two legs commutes with attaching the legs of the beads.** -/
theorem contract_attachGraph {k : Type*} [CommRing k] [Fintype V]
    (hnb : n (G.pair (Sum.inr b)) = 0) :
    Space.relabelLegs k (Equiv.ofBijective _ (bijective_backLeg n hab hadj hna)).symm
        (Space.contract k 0 (Equiv.swap (Sum.inl a) (Sum.inl b) : L ⊕ Bead n → L ⊕ Bead n)
          (fun l => Equiv.swap_apply_self _ _ l) ((attachGraph G n).cls k)) =
      (attachGraph (G.glue (Equiv.swap a b)
        (G.glueValid_of_involutive fun l => Equiv.swap_apply_self _ _ l))
        (glueCount G a b n)).cls k := by
  have hadj₂ : (attachGraph G n).pair (Sum.inr (Sum.inl a)) ≠ Sum.inr (Sum.inl b) := by
    rw [attachGraph_pair]
    change enter G n (Sum.inr a) ≠ oldHalf n (Sum.inr b)
    unfold enter
    split_ifs
    · simp [oldHalf]
    · simp [oldHalf]
    · exact fun e => hadj (oldHalf_injective n e)
  rw [Space.contract_cls, Diagram.glueLoops_eq_zero_of_glueProper
    (glueProper_swap (fun e => hab (Sum.inl_injective e)) hadj₂), pow_zero, one_smul,
    Space.relabelLegs_cls, ← glue_attachGraph n hab hadj hna hnb
      ((attachGraph G n).glueValid_of_involutive fun l => Equiv.swap_apply_self _ _ l),
    ← Diagram.cls_relabel _ (backVertex n hab hadj hna).symm]
  refine congrArg (Diagram.cls k) ?_
  rw [Diagram.relabel, Diagram.relabelLegs, Diagram.map_map]
  congr 1
  ext x
  rcases x with ⟨v, i⟩ | l <;> rfl

/-- The half-edges of the graph are those of the glued graph and the two glued legs. -/
def halfEdgeSplit (hab : a ≠ b) :
    HalfEdge V {l : L // Equiv.swap a b l = l} ⊕ Bool ≃ HalfEdge V L :=
  Equiv.ofBijective (Sum.elim (glueIncl (Equiv.swap a b))
      fun c => if c then Sum.inr b else Sum.inr a) <| by
    refine ⟨?_, fun h => ?_⟩
    · rintro (h | c) (h' | c') e <;> simp only [Sum.elim_inl, Sum.elim_inr] at e
      · exact congrArg Sum.inl (glueIncl_injective _ e)
      · split_ifs at e
        · exact absurd e (glueIncl_ne hab h).2
        · exact absurd e (glueIncl_ne hab h).1
      · split_ifs at e
        · exact absurd e.symm (glueIncl_ne hab h').2
        · exact absurd e.symm (glueIncl_ne hab h').1
      · cases c <;> cases c' <;> simp_all
    · by_cases ha : h = Sum.inr a
      · exact ⟨Sum.inr false, by simp [ha]⟩
      · by_cases hb : h = Sum.inr b
        · exact ⟨Sum.inr true, by simp [hb]⟩
        · obtain ⟨h', e⟩ := exists_glueIncl ha hb
          exact ⟨Sum.inl h', e⟩

include hab hadj in
/-- **The mark of the new edge is the product.** Without mark on the leg `a` the sum over the
numbers of beads with a given glued number has the coefficient of the glued marks. -/
theorem sum_glueCount {k : Type*} [CommRing k] [Fintype V] {f : HalfEdge V L → PowerSeries k}
    (hfa : f (Sum.inr a) = 1) {W : Type*} [AddCommGroup W] [Module k W]
    (φ : (HalfEdge V {l : L // Equiv.swap a b l = l} → ℕ) → W) (d : ℕ) :
    ∑ n ∈ (Fintype.piFinset fun _ : HalfEdge V L => Finset.range (d + 1)) with ∑ h, n h = d,
        (∏ h, PowerSeries.coeff (n h) (f h)) • φ (glueCount G a b n) =
      ∑ m ∈ (Fintype.piFinset fun _ : HalfEdge V {l : L // Equiv.swap a b l = l} =>
          Finset.range (d + 1)) with ∑ h, m h = d,
        (∏ h, PowerSeries.coeff (m h) (f (glueIncl (Equiv.swap a b) h) *
          if glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) then f (Sum.inr b) else 1)) •
          φ m := by
  classical
  obtain ⟨h₀, hh₀⟩ := exists_glueIncl (a := a) (b := b) (G.pair_ne (Sum.inr a)) hadj
  have hiff : ∀ h, glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) ↔ h = h₀ := fun h =>
    ⟨fun e => glueIncl_injective _ (e.trans hh₀.symm), fun e => e ▸ hh₀⟩
  let e := halfEdgeSplit (V := V) hab
  have he : ∀ h, e (Sum.inl h) = glueIncl (Equiv.swap a b) h := fun h => rfl
  have hea : e (Sum.inr false) = Sum.inr a := rfl
  have heb : e (Sum.inr true) = Sum.inr b := rfl
  have hsum : ∀ n : HalfEdge V L → ℕ,
      ∑ h, n h = (∑ h, n (glueIncl (Equiv.swap a b) h)) + (n (Sum.inr b) + n (Sum.inr a)) :=
    fun n => by
    rw [← e.sum_comp n, Fintype.sum_sum_type, Fintype.sum_bool]
    rfl
  have hprod : ∀ n : HalfEdge V L → ℕ, ∏ h, PowerSeries.coeff (n h) (f h) =
      (∏ h, PowerSeries.coeff (n (glueIncl (Equiv.swap a b) h))
        (f (glueIncl (Equiv.swap a b) h))) * (PowerSeries.coeff (n (Sum.inr b)) (f (Sum.inr b)) *
          PowerSeries.coeff (n (Sum.inr a)) (1 : PowerSeries k)) := fun n => by
    rw [← e.prod_comp fun h => PowerSeries.coeff (n h) (f h), Fintype.prod_sum_type,
      Fintype.prod_bool, hea, heb, hfa]
    rfl
  have hgsum : ∀ n : HalfEdge V L → ℕ, ∑ h, glueCount G a b n h =
      (∑ h, n (glueIncl (Equiv.swap a b) h)) + n (Sum.inr b) := fun n => by
    simp only [glueCount, Finset.sum_add_distrib, hiff]
    rw [Finset.sum_ite_eq' _ h₀, if_pos (Finset.mem_univ _)]
  -- numbers of beads from the numbers of the glued graph and the split of the new edge
  let build : (HalfEdge V {l : L // Equiv.swap a b l = l} → ℕ) → ℕ × ℕ →
      HalfEdge V L → ℕ := fun m x h =>
    Sum.elim (fun h' => if h' = h₀ then x.1 else m h') (fun c => if c then x.2 else 0) (e.symm h)
  have hbuild : ∀ m x, (∀ h, build m x (glueIncl (Equiv.swap a b) h) =
      if h = h₀ then x.1 else m h) ∧ build m x (Sum.inr b) = x.2 ∧
        build m x (Sum.inr a) = 0 := fun m x =>
    ⟨fun h => by rw [← he]; simp [build], by rw [← heb]; simp [build],
      by rw [← hea]; simp [build]⟩
  rw [← Finset.sum_filter_of_ne (p := fun n : HalfEdge V L → ℕ => n (Sum.inr a) = 0)
    fun n _ hn => by
      by_contra hna'
      refine hn ?_
      rw [hprod, PowerSeries.coeff_one, if_neg hna', mul_zero, mul_zero, zero_smul]]
  have hR : ∀ m : HalfEdge V {l : L // Equiv.swap a b l = l} → ℕ,
      (∏ h, PowerSeries.coeff (m h) (f (glueIncl (Equiv.swap a b) h) *
          if glueIncl (Equiv.swap a b) h = G.pair (Sum.inr a) then f (Sum.inr b) else 1)) •
          φ m = ∑ x ∈ Finset.antidiagonal (m h₀),
        (∏ h, PowerSeries.coeff (build m x h) (f h)) • φ m := fun m => by
    rw [← Finset.sum_smul]
    refine congrArg (· • φ m) ?_
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ h₀), if_pos ((hiff h₀).2 rfl),
      PowerSeries.coeff_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    obtain ⟨hx1, hxb, hxa⟩ := hbuild m x
    rw [hprod, hxb, hxa, PowerSeries.coeff_one, if_pos rfl, mul_one,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ h₀), hx1, if_pos rfl, mul_right_comm]
    congr 2
    refine Finset.prod_congr (M := k) rfl fun h hh => ?_
    have hne := Finset.ne_of_mem_erase hh
    rw [hx1, if_neg hne, if_neg fun e => hne ((hiff h).1 e), mul_one]
  rw [Finset.sum_congr rfl fun m _ => hR m, Finset.sum_sigma']
  refine Finset.sum_bij' (fun n _ => ⟨glueCount G a b n,
      (n (glueIncl (Equiv.swap a b) h₀), n (Sum.inr b))⟩) (fun mx _ => build mx.1 mx.2)
    ?_ ?_ ?_ ?_ ?_
  · intro n hn
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range] at hn
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_antidiagonal]
    have h1 := hsum n
    have h2 := hgsum n
    refine ⟨⟨fun h => ?_, by omega⟩, ?_⟩
    · have := Finset.single_le_sum (fun i _ => Nat.zero_le (glueCount G a b n i))
        (Finset.mem_univ h)
      omega
    · rw [glueCount, if_pos ((hiff h₀).2 rfl)]
  · rintro ⟨m, x⟩ hmx
    simp only [Finset.mem_sigma, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range,
      Finset.mem_antidiagonal] at hmx
    obtain ⟨hx1, hxb, hxa⟩ := hbuild m x
    simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_range]
    have hs : ∑ h, build m x h = d := by
      rw [hsum, hxb, hxa, Finset.sum_congr rfl fun h _ => hx1 h, ← hmx.1.2,
        ← Finset.add_sum_erase _ _ (Finset.mem_univ h₀),
        ← Finset.add_sum_erase _ (fun h => m h) (Finset.mem_univ h₀), if_pos rfl,
        Finset.sum_congr rfl (fun h hh => if_neg (Finset.ne_of_mem_erase hh) :
          ∀ h ∈ Finset.univ.erase h₀, (if h = h₀ then x.1 else m h) = m h)]
      have e1 : (Finset.univ.erase h₀).sum m = ∑ y ∈ Finset.univ.erase h₀, m y := rfl
      omega
    refine ⟨⟨fun h => ?_, hs⟩, hxa⟩
    have := Finset.single_le_sum (fun i _ => Nat.zero_le (build m x i)) (Finset.mem_univ h)
    omega
  · intro n hn
    simp only [Finset.mem_filter] at hn
    funext h
    obtain ⟨y, rfl⟩ := e.surjective h
    simp only [build, Equiv.symm_apply_apply]
    rcases y with h' | c
    · simp only [Sum.elim_inl]
      split_ifs with h1
      · rw [h1, he]
      · rw [he, glueCount, if_neg fun e => h1 ((hiff h').1 e), add_zero]
    · cases c
      · simp [hea, hn.2]
      · simp [heb]
  · rintro ⟨m, x⟩ hmx
    simp only [Finset.mem_sigma, Finset.mem_antidiagonal] at hmx
    obtain ⟨hx1, hxb, hxa⟩ := hbuild m x
    refine Sigma.ext ?_ (heq_of_eq (Prod.ext ?_ hxb))
    · funext h
      simp only [glueCount, hxb, hiff, hx1]
      split_ifs with h1
      · rw [h1]
        exact hmx.2
      · exact add_zero _
    · simp [hx1]
  · intro n hn
    simp only [Finset.mem_filter] at hn
    refine congrArg (· • φ (glueCount G a b n)) (Finset.prod_congr rfl fun h _ => ?_)
    refine congrArg (fun i => PowerSeries.coeff i (f h)) ?_
    obtain ⟨y, rfl⟩ := e.surjective h
    simp only [build, Equiv.symm_apply_apply]
    rcases y with h' | c
    · simp only [Sum.elim_inl]
      split_ifs with h1
      · rw [h1, he]
      · rw [he, glueCount, if_neg fun e => h1 ((hiff h').1 e), add_zero]
    · cases c
      · simp [hea, hn.2]
      · simp [heb]

end Glue

end SkeinStructure.LoopExpansion.Beads

end
