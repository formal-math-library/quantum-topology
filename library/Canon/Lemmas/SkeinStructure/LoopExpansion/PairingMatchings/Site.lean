import Canon.Lemmas.Jacobi.GaussianParts.ColouredDiffOp
import Canon.Lemmas.Jacobi.GaussianParts.StrutPower
import Canon.Lemmas.Jacobi.Wheeling.WheeledColours
import Canon.Lemmas.Jacobi.WheelsPairing.SelfGlue
import Canon.Lemmas.SkeinStructure.LoopExpansion.BlowDown.Kernel
import Canon.Lemmas.SkeinStructure.LoopExpansion.Closed.Stage

/-!
# Struts glued at one colour as pairings of its legs

Gluing `n` struts to the legs of one colour and keeping what has no further leg of this colour
is the sum over the pairings of exactly these legs of the contracted graph, circles counting
zero, each pairing being reached `2 ^ n * n!` times.

## Main results

* `SkeinStructure.LoopExpansion.glueProper_strutEnds_iff`: a circle arises with the struts
  exactly when it arises from the pairing.
* `SkeinStructure.LoopExpansion.strutPairing_openClass`: the pairing at one colour.
-/

noncomputable section

namespace SkeinStructure.LoopExpansion

open Jacobi Jacobi.Diagram Jacobi.TangleSpace Jacobi.TangleDiagram Jacobi.GaussianParts

section proper

variable {V L : Type*} [Fintype V] [DecidableEq V] [Fintype L] [DecidableEq L] {n : ℕ}
  (G : Diagram V L) (e : Fin n × Bool ↪ L)

/-- An end of a strut glued to `G` stands at the leg to which it is glued. -/
def projectEnd : HalfEdge (Fin 0 ⊕ V) ((Fin n × Bool) ⊕ L) → HalfEdge V L :=
  Sum.map (Prod.map (Sum.elim Fin.elim0 id) id) (Sum.elim e id)

omit [Fintype V] [DecidableEq V] [Fintype L] in
/-- Chains through the struts are chains through the pairs. -/
theorem reach_projectEnd {a b : HalfEdge (Fin 0 ⊕ V) ((Fin n × Bool) ⊕ L)}
    (h : ((strutEnds n).sum G).Reach (matching e) a b) :
    G.Reach (strutPairs e).1 (projectEnd e a) (projectEnd e b) := by
  induction h with
  | refl => exact Reach.refl _ _ _
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    rcases hbc with rfl | rfl
    · obtain ⟨z | y, rfl⟩ := (sumEquiv (Fin 0) V (Fin n × Bool) L).surjective b
      · rcases z with ⟨v, _⟩ | z
        · exact v.elim0
        · rw [sum_pair_inl]
          have := reach_legMap G (strutPairs e).1 (Sum.inr (e z))
          rwa [legMap_inr, strutPairs_apply] at this
      · rw [sum_pair_inr]
        rcases y with y | y <;>
          · have h1 : ∀ w : HalfEdge V L,
                projectEnd e (sumEquiv (Fin 0) V (Fin n × Bool) L (Sum.inr w)) = w := by
              rintro (w | w) <;> rfl
            rw [h1, h1]
            exact reach_pair _ _ _
    · rcases b with b | z | l
      · exact Reach.refl _ _ _
      · exact Reach.refl _ _ _
      · by_cases hl : ∃ z, e z = l
        · obtain ⟨z, rfl⟩ := hl
          rw [legMap_inr, matching_inr_apply]
          exact Reach.refl _ _ _
        · rw [legMap_inr, matching_inr_of_not_exists e hl]
          exact Reach.refl _ _ _

omit [Fintype V] [DecidableEq V] [Fintype L] in
/-- Chains through the pairs are chains through the struts. -/
theorem reach_sumEquiv {a b : HalfEdge V L} (h : G.Reach (strutPairs e).1 a b) :
    ((strutEnds n).sum G).Reach (matching e) (sumEquiv (Fin 0) V _ L (Sum.inr a))
      (sumEquiv (Fin 0) V _ L (Sum.inr b)) := by
  induction h with
  | refl => exact Reach.refl _ _ _
  | @tail b c _ hbc ih =>
    refine ih.trans ?_
    rcases hbc with rfl | rfl
    · rw [← sum_pair_inr (strutEnds n) G]
      exact reach_pair _ _ _
    · rcases b with b | l
      · exact Reach.refl _ _ _
      by_cases hl : l ∈ Set.range e
      · obtain ⟨z, rfl⟩ := hl
        set G' := (strutEnds n).sum G
        have h1 := reach_legMap G' (matching e) (Sum.inr (Sum.inr (e z)))
        have h2 := reach_pair G' (matching e) (Sum.inr (Sum.inl z))
        have h3 := reach_legMap G' (matching e) (Sum.inr (Sum.inl (flipEnds z)))
        rw [legMap_inr, matching_inr_apply] at h1
        rw [show G'.pair (Sum.inr (Sum.inl z)) = Sum.inr (Sum.inl (flipEnds z)) from
          (sum_pair_inl (strutEnds n) G (Sum.inr z)).trans rfl] at h2
        rw [legMap_inr, matching_inl] at h3
        rw [legMap_inr, strutPairs_apply]
        exact h1.trans (h2.trans h3)
      · rw [legMap_inr, strutPairs_apply_of_notMem e hl]
        exact Reach.refl _ _ _

/-- A circle arises with the struts exactly when it arises from the pairs. -/
theorem glueProper_strutEnds_iff :
    ((strutEnds n).sum G).GlueProper (matching e) ↔ G.GlueProper (strutPairs e).1 := by
  rw [glueProper_iff_reach _ (matching_matching e), glueProper_iff_reach _ (strutPairs e).2]
  constructor
  · intro h l
    obtain ⟨y, hy, hr⟩ := h (Sum.inr l)
    refine ⟨projectEnd e y, ?_, reach_projectEnd G e hr⟩
    rcases y with y | z | l'
    · rfl
    · exact absurd (Sum.inr_injective hy) Sum.inr_ne_inl
    · refine congrArg Sum.inr (strutPairs_apply_of_notMem e fun hl => ?_)
      obtain ⟨z, rfl⟩ := hl
      rw [legMap_inr, matching_inr_apply] at hy
      exact Sum.inl_ne_inr (Sum.inr_injective hy)
  · intro h
    have hleg : ∀ l, ∃ y, legMap (matching e) y = y ∧
        ((strutEnds n).sum G).Reach (matching e) (Sum.inr (Sum.inr l)) y := fun l => by
      obtain ⟨y, hy, hr⟩ := h l
      refine ⟨_, ?_, reach_sumEquiv G e hr⟩
      rcases y with y | l'
      · rfl
      · refine congrArg Sum.inr (matching_inr_of_not_exists e fun hl => ?_)
        exact (strutPairs_ne_iff e l').2 hl (Sum.inr_injective hy)
    rintro (z | l)
    · obtain ⟨y, hy, hr⟩ := hleg (e z)
      exact ⟨y, hy, (reach_legMap _ _ _).trans (by rwa [legMap_inr, matching_inl])⟩
    · exact hleg l

end proper

variable {k : Type*} [CommRing k] {q n : ℕ} {V L : Type} [Fintype V] [DecidableEq V] [Fintype L]
  [DecidableEq L]

omit [Fintype V] in
/-- A component without legs survives a gluing. -/
theorem allLinked_of_glue (G : Diagram V L) {m : L → L} (h : G.GlueValid m)
    (hG : AllLinked (G.glue m h)) : AllLinked G := by
  intro v
  by_contra hv
  push Not at hv
  have key : ∀ x, (G.glue m h).Linked (Sum.inl v) x →
      G.Linked (Sum.inl v) (Sum.map id Subtype.val x) := by
    intro x hx
    induction hx with
    | refl => exact Relation.ReflTransGen.refl
    | @tail b c _ hbc ih =>
      obtain ⟨y, rfl, rfl⟩ := hbc
      have hvert : ∀ z : HalfEdge V {l : L // m l = l},
          Sum.map id Subtype.val (vertexOf z) = vertexOf (glueIncl m z) := by
        rintro (⟨_, _⟩ | _) <;> rfl
      rw [hvert] at ih ⊢
      have hstep : G.Linked (Sum.inl v) (vertexOf (G.pair (glueIncl m y))) :=
        ih.trans (Relation.ReflTransGen.single ⟨_, rfl, rfl⟩)
      rcases hp : G.pair (glueIncl m y) with a | l
      · rw [glueIncl_glue_pair, glueEnd, hp, G.chase_of_fixed m _ rfl, ← hp]
        exact hstep
      · rw [hp] at hstep
        exact absurd hstep (hv l)
  obtain ⟨l, hl⟩ := hG v
  exact hv l.1 (key _ hl)

/-- A graph with a component without legs has none of its gluings among the classes. -/
theorem openClass_contract_of_not_allLinked {G : Diagram V L} (hG : ¬ AllLinked G)
    (p : LegPairs L) (col : {l : L // p.1 l = l} → Colour q) :
    openClass k col (Space.contract k 0 p.1 p.2 (G.cls k)) = 0 := by
  by_cases hP : G.GlueProper p.1
  · rw [contract_zero_of_glueProper G p.2 hP, openClass_cls,
      openValue_of_not_linked _ fun h => hG (allLinked_of_glue G _ h)]
  · rw [contract_zero_eq_zero G p.2 hP, map_zero]

section term

variable {G : Diagram V L} (col : L → Colour q) (hG : AllLinked G) (s : Colour q)
  (φ : Fin n × Bool ↪ L)

/-- `n` struts of the colour `s`. -/
abbrev strutsTangle (n : ℕ) (s : Colour q) : TangleDiagram (Colour q) :=
  colouredTangle (strutEnds n) (fun _ => s) fun v => v.elim0

open Classical in
/-- The term of one way of gluing struts. -/
theorem glueTerm_strutsTangle :
    (if h : (∀ z, φ z ∈ (colouredTangle G col hG).legs ((strutsTangle n s).site z)) ∧
        (strutsTangle n s).forgetColours.GlueAdmissible (colouredTangle G col hG) φ then
      of k (colourKinds q) ((strutsTangle n s).forgetColours.glueInto (colouredTangle G col hG) φ
        h.2) else 0) =
    if ∀ z, col (φ z) = s then
      openClass k (fun l : {l : L // (strutPairs φ).1 l = l} => col l.1)
        (Space.contract k 0 (strutPairs φ).1 (strutPairs φ).2 (G.cls k))
    else 0 := by
  have hsite : ∀ z, (strutsTangle n s).site z = s := fun z =>
    site_eq_of_mem _ ((mem_colouredTangle_legs (strutEnds n) (fun _ => s) _ s z).2 rfl)
  have hleg : (∀ z, φ z ∈ (colouredTangle G col hG).legs ((strutsTangle n s).site z)) ↔
      ∀ z, col (φ z) = s := by
    refine forall_congr' fun z => ?_
    rw [hsite]
    exact mem_colouredTangle_legs G col hG s (φ z)
  by_cases hc : ∀ z, col (φ z) = s
  swap
  · rw [dif_neg fun h => hc (hleg.1 h.1), if_neg hc]
  rw [if_pos hc]
  by_cases hP : G.GlueProper (strutPairs φ).1
  swap
  · rw [dif_neg fun h => ?_, contract_zero_eq_zero G (strutPairs φ).2 hP, map_zero]
    obtain ⟨_, hp, -⟩ := h.2
    exact hP ((glueProper_strutEnds_iff G φ).1 hp)
  rw [contract_zero_of_glueProper G (strutPairs φ).2 hP, openClass_cls]
  set col' : {x : (Fin n × Bool) ⊕ L // matching φ x = x} → Colour q :=
    fun x => Sum.elim (fun _ => s) col x.1
  have hglue : openValue k (((strutEnds n).sum G).glue (matching φ)
      (glueValid_of_involutive _ (matching_matching φ))) col' =
      openValue k (G.glue (strutPairs φ).1 (G.glueValid_of_involutive (strutPairs φ).2))
        (fun l => col l.1) := by
    rw [glue_strutEnds]
    exact openValue_map _ _ _ _ _ fun _ => rfl
  rw [← hglue]
  by_cases hl : AllLinked (((strutEnds n).sum G).glue (matching φ)
      (glueValid_of_involutive _ (matching_matching φ)))
  · have hadm : (strutsTangle n s).forgetColours.GlueAdmissible (colouredTangle G col hG) φ :=
      ⟨_, (glueProper_strutEnds_iff G φ).2 hP, hl⟩
    rw [dif_pos ⟨hleg.2 hc, hadm⟩, openValue_of_linked _ hl]
    refine of_iso (colouredOpenAlgebra.iso_of_equiv (D := colouredTangle _ _ hl)
      (E := (strutsTangle n s).forgetColours.glueInto (colouredTangle G col hG) φ hadm)
      (Equiv.refl _) (Equiv.refl _) (fun z => ?_) fun t x => ?_)
    · have e : ∀ z : HalfEdge (Fin 0 ⊕ V) {x : (Fin n × Bool) ⊕ L // matching φ x = x},
          halfEdgeEquiv (Equiv.refl _) (Equiv.refl _) z = z := by
        rintro (⟨v, i⟩ | l) <;> rfl
      exact (congrArg (((strutEnds n).sum G).glue (matching φ) _).pair (e z)).trans (e _).symm
    · obtain ⟨x, hx⟩ := x
      obtain ⟨y, rfl, hy⟩ := (matching_eq_self_iff φ x).mp hx
      refine Iff.trans ?_ (mem_colouredTangle_legs _ _ hl t _).symm
      exact (mem_legs_glueInto_iff hadm t _).trans (mem_colouredTangle_legs G col hG t y)
  · rw [openValue_of_not_linked _ hl, dif_neg]
    exact fun h => hl h.2.2.2

end term

open Classical in
/-- The operator of `n` struts of one colour. -/
theorem colouredDiffOp_strutsTangle (s : Colour q) (G : Diagram V L) (col : L → Colour q) :
    colouredDiffOp k (openClass k (fun _ => s) ((strutEnds n).cls k))
      (openClass k col (G.cls k)) =
      ∑ φ : Fin n × Bool ↪ L, if ∀ z, col (φ z) = s then
        openClass k (fun l : {l : L // (strutPairs φ).1 l = l} => col l.1)
          (Space.contract k 0 (strutPairs φ).1 (strutPairs φ).2 (G.cls k))
      else 0 := by
  rw [openClass_cls (k := k) (fun _ : Fin n × Bool => s),
    openValue_of_linked (k := k) (G := strutEnds n) _ fun v => v.elim0]
  by_cases hG : AllLinked G
  · rw [openClass_cls, openValue_of_linked col hG, colouredDiffOp_of_of, glueSum]
    refine Finset.sum_congr rfl fun φ _ => ?_
    exact Eq.trans (by congr) (glueTerm_strutsTangle (k := k) col hG s φ)
  · rw [openClass_cls, openValue_of_not_linked col hG, map_zero]
    refine (Finset.sum_eq_zero fun φ _ => ?_).symm
    rw [openClass_contract_of_not_allLinked hG, ite_self]

/-- Keeping the diagrams without legs of a colour, on the class of a graph. -/
theorem legFree_openClass (s : Colour q) [DecidableEq (Colour q)] (col : L → Colour q)
    (hs : colourKinds q s = SiteKind.asterisk ∨ colourKinds q s = SiteKind.circledAsterisk)
    (y : Space k L) :
    legFree (colourKinds q) s hs (openClass k col y) =
      if ∀ l, col l ≠ s then openClass k col y else 0 := by
  induction y using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb => simp only [map_add, ha, hb]; split_ifs <;> simp
  | hsmul r a ha => simp only [map_smul, ha]; split_ifs <;> simp
  | hof i D =>
    rw [← Diagram.cls_fin, openClass_cls]
    by_cases h : AllLinked D
    · rw [openValue_of_linked col h, legFree_of]
      refine if_congr ?_ rfl rfl
      rw [TangleDiagram.numLegs, List.length_eq_zero_iff, List.eq_nil_iff_forall_not_mem]
      exact forall_congr' fun l => not_congr (mem_colouredTangle_legs D col h s l)
    · rw [openValue_of_not_linked col h, map_zero, ite_self]

variable {K : Type*} [Field K] [CharZero K]

/-- The power of the strut at a colour. -/
theorem atColour_strut_pow (s : Colour q) (n : ℕ) :
    atColour K s ((of K _ SmallDiagram.strut : OpenSpace K) ^ n) =
      openClass K (fun _ => s) ((strutEnds n).cls K) := by
  classical
  have hsum : (∑ x, ∑ y, Matrix.single s s (1 : K) x y • colouredStrut K x y) =
      colouredStrut K s s := by
    rw [Finset.sum_eq_single s (fun x _ hx => Finset.sum_eq_zero fun y _ => by
      simp [hx.symm]) (by simp), Finset.sum_eq_single s (fun y _ hy => by simp [hy.symm]) (by simp)]
    simp
  have h := strutsSum_eq_pow (Matrix.single s s (1 : K)) (U := Fin n)
  rw [hsum, Fintype.card_fin, strutsSum, Finset.sum_eq_single (fun _ => (s, s))
    (fun ξ _ hξ => ?_) (by simp)] at h
  · rw [map_pow, atColour_strut, ← h]
    simp only [Matrix.single_apply_same, Finset.prod_const_one, one_smul]
    rw [← Diagram.cls_relabel (strutsGraph (Fin n)) (Equiv.equivOfIsEmpty Empty (Fin 0))]
    refine congrArg₂ (fun c (H : Diagram (Fin 0) (Fin n × Bool)) => openClass K c (H.cls K))
      (funext fun z => ?_) (Diagram.ext fun x => ?_)
    · simp [endColour]
    · rcases x with ⟨v, _⟩ | z
      · exact v.elim0
      · simp [Diagram.relabel, Diagram.map, Diagram.vertexEquiv, strutsGraph, strutEnds]
  · obtain ⟨u, hu⟩ := Function.ne_iff.1 hξ
    rw [Finset.prod_eq_zero (Finset.mem_univ u), zero_smul]
    exact Matrix.single_apply_of_ne _ _ _ _ _ fun hh => hu (Prod.ext hh.1.symm hh.2.symm)

open Classical in
/-- **Struts glued at one colour.** Gluing `n` struts to the legs of the colour `s` and keeping
what has none left: zero unless there are `2 n` of them, and otherwise `2 ^ n * n!` times the sum
over the pairings that move exactly these legs. -/
theorem strutPairing_openClass (s : Colour q) (n : ℕ) (col : L → Colour q) (y : Space K L) :
    LoopExpansion.strutPairing (colourKinds q) s (Or.inl rfl) n (openClass K col y) =
      if (Finset.univ.filter fun l => col l = s).card = 2 * n then
        ((2 : K) ^ n * (n.factorial : K)) •
          ∑ p ∈ Finset.univ.filter (fun p : LegPairs L => ∀ l, p.1 l ≠ l ↔ col l = s),
            openClass K (fun l : {l : L // p.1 l = l} => col l.1) (Space.contract K 0 p.1 p.2 y)
      else 0 := by
  induction y using Space.induction_on with
  | h0 => simp
  | hadd a b ha hb =>
    simp only [map_add, ha, hb, Finset.sum_add_distrib, smul_add]
    split_ifs <;> simp
  | hsmul r a ha =>
    simp only [map_smul, ha, ← Finset.smul_sum, smul_comm _ r]
    split_ifs <;> simp
  | hof i D =>
    rw [← Diagram.cls_fin, LoopExpansion.strutPairing_apply, ← colouredDiffOp_atColour,
      atColour_strut_pow, colouredDiffOp_strutsTangle, map_sum]
    simp only [apply_ite (legFree (k := K) (colourKinds q) s (Or.inl rfl)), map_zero,
      legFree_openClass, ← ite_and]
    have hcard : ∀ p : LegPairs L, (∀ l, p.1 l ≠ l ↔ col l = s) →
        (Finset.univ.filter fun l => col l = s).card = 2 * (movedPairs p.1).card := by
      intro p hp
      have h := card_fixed_add p
      have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset L))
        fun l => p.1 l = l
      rw [Fintype.card_subtype, ← Finset.card_univ] at h
      rw [← Finset.filter_congr fun l _ => hp l]
      simp only [ne_eq] at h2 ⊢
      omega
    have hcond : ∀ φ : Fin n × Bool ↪ L,
        ((∀ z, col (φ z) = s) ∧ ∀ l : {l : L // (strutPairs φ).1 l = l}, col l.1 ≠ s) ↔
          ∀ l, (strutPairs φ).1 l ≠ l ↔ col l = s := by
      intro φ
      constructor
      · rintro ⟨h1, h2⟩ l
        refine ⟨fun hl => ?_, fun hl hfix => h2 ⟨l, hfix⟩ hl⟩
        obtain ⟨z, rfl⟩ := (strutPairs_ne_iff φ l).1 hl
        exact h1 z
      · exact fun h => ⟨fun z => (h _).1 ((strutPairs_ne_iff φ _).2 ⟨z, rfl⟩),
          fun l hl => (h l.1).2 hl l.2⟩
    simp only [hcond]
    rw [← Finset.sum_fiberwise Finset.univ strutPairs]
    have hfib : ∀ p : LegPairs L,
        (∑ φ ∈ Finset.univ.filter (fun φ : Fin n × Bool ↪ L => strutPairs φ = p),
          if ∀ l, (strutPairs φ).1 l ≠ l ↔ col l = s then
            openClass K (fun l : {l : L // (strutPairs φ).1 l = l} => col l.1)
              (Space.contract K 0 (strutPairs φ).1 (strutPairs φ).2 (D.cls K)) else 0) =
        if (∀ l, p.1 l ≠ l ↔ col l = s) ∧ (movedPairs p.1).card = n then
          ((2 : K) ^ n * (n.factorial : K)) •
            openClass K (fun l : {l : L // p.1 l = l} => col l.1)
              (Space.contract K 0 p.1 p.2 (D.cls K)) else 0 := by
      intro p
      rw [Finset.sum_congr rfl fun φ hφ =>
        (show _ = if ∀ l, p.1 l ≠ l ↔ col l = s then
            openClass K (fun l : {l : L // p.1 l = l} => col l.1)
              (Space.contract K 0 p.1 p.2 (D.cls K)) else 0 by
          obtain rfl := (Finset.mem_filter.mp hφ).2; rfl),
        Finset.sum_const, ← Nat.cast_smul_eq_nsmul K, card_fibre_strutPairs]
      by_cases h1 : ∀ l, p.1 l ≠ l ↔ col l = s <;> by_cases h2 : (movedPairs p.1).card = n <;>
        simp [h1, h2]
    rw [Finset.sum_congr rfl fun p _ => hfib p]
    by_cases hn : (Finset.univ.filter fun l => col l = s).card = 2 * n
    · rw [if_pos hn, Finset.smul_sum, ← Finset.sum_filter]
      refine Finset.sum_congr (Finset.filter_congr fun p _ => and_iff_left_of_imp fun hp => ?_)
        fun p _ => rfl
      have := hcard p hp
      omega
    · rw [if_neg hn]
      exact Finset.sum_eq_zero fun p _ => if_neg fun ⟨h1, h2⟩ => hn (h2 ▸ hcard p h1)

end SkeinStructure.LoopExpansion

end
