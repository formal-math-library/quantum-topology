/-
The ends of graphs on fields of one letter in front of other variables.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphEnds
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontList

/-!
# Graph ends with fields in front

The ends of graphs on fields of one letter and other variables are those of the other variables and
one end for each field.  So graphs of two pieces on seam fields are seam pairings.

## Main definitions

* `QuantisationTheory.BVBFV.frontEndEquiv`: the ends.

## Main results

* `QuantisationTheory.BVBFV.isEndPairing_frontEnds_iff`
* `QuantisationTheory.BVBFV.sum_frontGraphs`

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} (V : Interaction n M ι) (G : GaugeData n M N) {k : ℕ}

variable {G} (inA : Bool) (i : Fin k → ι) (a : List (G.variables ι).Point)

section Positions

variable (q : Fin k → ℕ) (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r))

/-- The boundary vertex of a field in front. -/
def frontSeamVertex (r : Fin k) : Fin (boundaryCount G (frontList G inA i a q β)) :=
  ⟨r, by rw [boundaryCount_frontList]; omega⟩

/-- The boundary vertex behind the fields in front. -/
def frontBehindVertex (b : Fin (boundaryCount G a)) :
    Fin (boundaryCount G (frontList G inA i a q β)) :=
  ⟨k + b, by rw [boundaryCount_frontList]; omega⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The block of a field in front is its letter. -/
theorem blockAt_frontSeamVertex (r : Fin k) :
    blockAt G (frontList G inA i a q β) (frontSeamVertex inA i a q β r) = (inA, [i r]) := by
  rw [blockAt, get_frontList_front inA i a q β _ r
    (get_boundaryPositions_frontList inA i a q β _ r.2)]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The blocks behind are those of the other variables. -/
theorem blockAt_frontBehindVertex (b : Fin (boundaryCount G a)) :
    blockAt G (frontList G inA i a q β) (frontBehindVertex inA i a q β b) = blockAt G a b := by
  have h := List.getElem_of_eq (map_val_boundaryPositions_frontList inA i a q β) (i := k + (b : ℕ))
    (by simp only [List.length_map]; exact (frontBehindVertex inA i a q β b).2)
  simp only [List.getElem_map] at h
  rw [List.getElem_append_right (by simp)] at h
  simp only [List.length_range, List.getElem_map, Nat.add_sub_cancel_left] at h
  exact congrArg (fun x : (G.variables ι).Point => (CompositeIndex.block? x.1).getD (true, []))
    (get_frontList_behind inA i a q β _ ((boundaryPositions G a).get b) h)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The residual positions behind. -/
theorem block_frontList_behind (j : Fin a.length) :
    CompositeIndex.block? ((frontList G inA i a q β).get
        ⟨k + j, by rw [length_frontList]; omega⟩).1 = CompositeIndex.block? (a.get j).1 := by
  rw [get_frontList_behind inA i a q β _ j rfl]

end Positions

variable {V} {K : ℕ} (τ : Fin K → V.Monomial) (q : Fin k → ℕ)
  (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Insertions at boundary vertices agree when their numbers do. -/
theorem sigma_blockAt_ext {l : List (G.variables ι).Point}
    (x y : Σ b : Fin (boundaryCount G l), Fin (blockAt G l b).2.length)
    (h : (x.1 : ℕ) = y.1) (h' : (x.2 : ℕ) = y.2) : x = y := by
  obtain ⟨b, p⟩ := x
  obtain ⟨c, p'⟩ := y
  obtain rfl : b = c := Fin.ext h
  obtain rfl : p = p' := Fin.ext h'
  rfl

/-- An end of the other variables or a field in front, as an end of the list. -/
def frontEnd : GraphEnd V G τ a ⊕ Fin k → GraphEnd V G τ (frontList G inA i a q β) :=
  Sum.elim
    (Sum.map
      (Sum.map id fun x => ⟨frontBehindVertex inA i a q β x.1,
        Fin.cast (by rw [blockAt_frontBehindVertex]) x.2⟩)
      fun j => ⟨⟨k + j.1, by rw [length_frontList]; omega⟩,
        (block_frontList_behind inA i a q β j.1).trans j.2⟩)
    fun r => Sum.inl (Sum.inr ⟨frontSeamVertex inA i a q β r,
      ⟨0, by rw [blockAt_frontSeamVertex]; exact Nat.one_pos⟩⟩)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- These are all the ends, once each. -/
theorem bijective_frontEnd : Bijective (frontEnd inA i a τ q β) := by
  constructor
  · rintro ((( x | ⟨b, p⟩) | ⟨j, hj⟩) | r) (((x' | ⟨b', p'⟩) | ⟨j', hj'⟩) | r') h
    case inl.inl.inr.inl.inl.inr =>
      obtain ⟨h1, h2⟩ := Sigma.mk.inj_iff.1 (Sum.inr.inj (Sum.inl.inj h))
      obtain rfl : b = b' := Fin.ext (by simpa [frontBehindVertex] using congrArg Fin.val h1)
      obtain rfl : p = p' := Fin.cast_injective _ (eq_of_heq h2)
      rfl
    all_goals try
      simp only [frontEnd, Sum.elim_inl, Sum.elim_inr, Sum.map_inl, Sum.map_inr, Sum.inl.injEq,
        Sum.inr.injEq, reduceCtorEq, id_eq, Subtype.mk.injEq, Fin.mk.injEq,
        Sigma.mk.inj_iff, frontBehindVertex, frontSeamVertex] at h ⊢
    all_goals
      first
        | exact h
        | exact Fin.ext (by omega)
        | exact Fin.ext h.1
        | (exfalso; have := h.1; omega)
  · have hc := boundaryCount_frontList inA i a q β
    rintro ((x | ⟨b, p⟩) | ⟨j, hj⟩)
    · exact ⟨Sum.inl (Sum.inl (Sum.inl x)), rfl⟩
    · have := b.2
      by_cases hb : (b : ℕ) < k
      · refine ⟨Sum.inr ⟨b, hb⟩, congrArg (Sum.inl ∘ Sum.inr) (sigma_blockAt_ext _ _ rfl ?_)⟩
        have hp := p.2
        have e : blockAt G (frontList G inA i a q β) b = (inA, [i ⟨b, hb⟩]) :=
          blockAt_frontSeamVertex inA i a q β ⟨b, hb⟩
        simp only [e, List.length_singleton] at hp
        show 0 = (p : ℕ)
        omega
      · obtain ⟨c, hc'⟩ : ∃ c : Fin (boundaryCount G a), frontBehindVertex inA i a q β c = b :=
          ⟨⟨b - k, by omega⟩, Fin.ext (by simp [frontBehindVertex]; omega)⟩
        subst hc'
        exact ⟨Sum.inl (Sum.inl (Sum.inr ⟨c, Fin.cast (by rw [blockAt_frontBehindVertex]) p⟩)),
          congrArg (Sum.inl ∘ Sum.inr) (sigma_blockAt_ext _ _ rfl rfl)⟩
    · have hl := length_frontList inA i a q β
      have := j.2
      by_cases hk : (j : ℕ) < k
      · rw [get_frontList_front inA i a q β j ⟨j, hk⟩ rfl] at hj
        simp [CompositeIndex.block?] at hj
      · have hb := block_frontList_behind inA i a q β ⟨j - k, by omega⟩
        rw [show (⟨k + (j - k), by omega⟩ : Fin (frontList G inA i a q β).length) = j from
          Fin.ext (by simp only; omega), hj] at hb
        exact ⟨Sum.inl (Sum.inr ⟨⟨j - k, by omega⟩, hb.symm⟩),
          congrArg Sum.inr (Subtype.ext (Fin.ext (by simp only; omega)))⟩

/-- The ends: those of the other variables and one for each field in front. -/
def frontEndEquiv (q : Fin k → ℕ)
    (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r)) :
    GraphEnd V G τ (frontList G inA i a q β) ≃ GraphEnd V G τ a ⊕ Fin k :=
  (Equiv.ofBijective _ (bijective_frontEnd inA i a τ q β)).symm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The fields of the ends. -/
theorem endField_frontEndEquiv_symm (q : Fin k → ℕ)
    (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r))
    (z : GraphEnd V G τ a ⊕ Fin k) :
    endField ((frontEndEquiv inA i a τ q β).symm z) =
      Sum.elim endField (fun r => bif inA then Sum.inr (i r) else Sum.inl (i r)) z := by
  show endField (frontEnd inA i a τ q β z) = _
  have hfield : ∀ {A B : Bool × List ι} (hAB : A = B) (p : Fin B.2.length)
      (p' : Fin A.2.length), (p' : ℕ) = p →
        (if A.1 then Sum.inr (A.2.get p') else Sum.inl (A.2.get p') : ι ⊕ ι) =
          if B.1 then Sum.inr (B.2.get p) else Sum.inl (B.2.get p) := by
    rintro A B rfl p p' hp
    rw [Fin.ext hp]
  rcases z with ((x | ⟨b, p⟩) | ⟨j, hj⟩) | r
  · rfl
  · exact hfield (blockAt_frontBehindVertex inA i a q β b) p _ rfl
  · show residualEndField _ = residualEndField _
    rw [get_frontList_behind inA i a q β _ j rfl]
  · refine (hfield (blockAt_frontSeamVertex inA i a q β r) ⟨0, Nat.one_pos⟩ _ rfl).trans ?_
    cases inA <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- What may be paired. -/
theorem endOk_frontEnd_iff (z z' : GraphEnd V G τ a ⊕ Fin k) :
    endOk (frontEnd inA i a τ q β z) (frontEnd inA i a τ q β z') ↔ seamOk endOk z z' := by
  rcases z with ((x | ⟨b, p⟩) | ⟨j, hj⟩) | r <;>
    rcases z' with ((x' | ⟨b', p'⟩) | ⟨j', hj'⟩) | r' <;>
      simp [frontEnd, endOk, seamOk]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Ends that may be paired. -/
theorem isEndPairing_frontEnds_iff (q : Fin k → ℕ)
    (β : ∀ r, sideForms n N (bif inA then G.aPart else G.aPartᶜ) (q r))
    (p : GraphEnd V G τ a ⊕ Fin k → GraphEnd V G τ a ⊕ Fin k) :
    IsEndPairing endField endOk
        ((frontEndEquiv inA i a τ q β).symm ∘ p ∘ frontEndEquiv inA i a τ q β) ↔
      IsEndPairing (Sum.elim endField fun r => bif inA then Sum.inr (i r) else Sum.inl (i r))
        (seamOk endOk) p := by
  refine (frontEndEquiv inA i a τ q β).symm.surjective.forall.trans (forall_congr' fun z => ?_)
  simp only [comp_apply, Equiv.apply_symm_apply, EmbeddingLike.apply_eq_iff_eq,
    endField_frontEndEquiv_symm]
  exact and_congr_right fun _ => and_congr_right fun _ => endOk_frontEnd_iff inA i a τ q β z (p z)

/-- Pairings with fields in front are pairings with further ends. -/
def frontPairingEquiv :
    {p : GraphEnd V G τ a ⊕ Fin k → GraphEnd V G τ a ⊕ Fin k //
      IsEndPairing (Sum.elim endField fun r => bif inA then Sum.inr (i r) else Sum.inl (i r))
        (seamOk endOk) p} ≃
    {p // IsEndPairing (endField (V := V) (τ := τ) (l := frontRef inA i a)) endOk p} :=
  ((frontEndEquiv inA i a τ (fun _ => 0) 0).symm.arrowCongr
    (frontEndEquiv inA i a τ (fun _ => 0) 0).symm).subtypeEquiv fun p =>
      (isEndPairing_frontEnds_iff inA i a τ (fun _ => 0) 0 p).symm

variable {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂]
  {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂]
  {V₂ : Interaction n M₂ ι} {G₂ : GaugeData n M₂ N₂} {K₂ : ℕ} (τ₂ : Fin K₂ → V₂.Monomial)
  (c : List (G₂.variables ι).Point) [Fintype ι]

/-- Seam pairings are pairs of graphs on seam fields. -/
def seamGraphEquiv :
    SeamPairings (endField (V := V) (τ := τ) (l := a))
        (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k ≃
      Σ i : Fin k → ι, {P // IsGraph V G τ (frontRef false i a) P} ×
        {Q // IsGraph V₂ G₂ τ₂ (frontRef true i c) Q} where
  toFun D := ⟨D.1.1,
    (graphPairingEquiv V G τ (frontRef false D.1.1 a)).symm
      (frontPairingEquiv false D.1.1 a τ ⟨D.1.2.1, D.2.1⟩),
    (graphPairingEquiv V₂ G₂ τ₂ (frontRef true D.1.1 c)).symm
      (frontPairingEquiv true D.1.1 c τ₂ ⟨D.1.2.2, D.2.2⟩)⟩
  invFun x :=
    ⟨(x.1, ((frontPairingEquiv false x.1 a τ).symm (graphPairingEquiv V G τ _ x.2.1)).1,
        ((frontPairingEquiv true x.1 c τ₂).symm (graphPairingEquiv V₂ G₂ τ₂ _ x.2.2)).1),
      ((frontPairingEquiv false x.1 a τ).symm (graphPairingEquiv V G τ _ x.2.1)).2,
      ((frontPairingEquiv true x.1 c τ₂).symm (graphPairingEquiv V₂ G₂ τ₂ _ x.2.2)).2⟩
  left_inv D := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_)) <;>
      simp only [Equiv.apply_symm_apply, Equiv.symm_apply_apply]
  right_inv x := by
    refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_)) <;>
      simp only [Subtype.coe_eta, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
open Classical in
/-- **Sums over graphs of both pieces on seam fields**: sums over the seam pairings. -/
theorem sum_frontGraphs {R : Type*} [AddCommMonoid R]
    (g : ∀ i : Fin k → ι,
      (HalfEdge V G τ (frontRef false i a) →
        HalfEdge V G τ (frontRef false i a) ⊕ Fin (frontRef false i a).length) →
      (HalfEdge V₂ G₂ τ₂ (frontRef true i c) →
        HalfEdge V₂ G₂ τ₂ (frontRef true i c) ⊕ Fin (frontRef true i c).length) → R)
    [Fintype (SeamPairings (endField (V := V) (τ := τ) (l := a))
      (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)] :
    (∑ i : Fin k → ι, ∑ P ∈ Finset.univ.filter (IsGraph V G τ (frontRef false i a)),
        ∑ Q ∈ Finset.univ.filter (IsGraph V₂ G₂ τ₂ (frontRef true i c)), g i P Q) =
      ∑ D : SeamPairings (endField (V := V) (τ := τ) (l := a))
          (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k,
        g D.1.1
          (pairingGraph ((frontEndEquiv false D.1.1 a τ (fun _ => 0) 0).symm ∘ D.1.2.1 ∘
            frontEndEquiv false D.1.1 a τ (fun _ => 0) 0))
          (pairingGraph ((frontEndEquiv true D.1.1 c τ₂ (fun _ => 0) 0).symm ∘ D.1.2.2 ∘
            frontEndEquiv true D.1.1 c τ₂ (fun _ => 0) 0)) := by
  refine Eq.trans ?_ (((seamGraphEquiv a τ τ₂ c).sum_comp fun x => g x.1 x.2.1.1 x.2.2.1).symm.trans
    (Finset.sum_congr rfl fun D _ => rfl))
  rw [Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type, Finset.sum_subtype (p := IsGraph V G τ (frontRef false i a)) _
    (fun P => by simp)]
  refine Finset.sum_congr rfl fun P _ => ?_
  exact Finset.sum_subtype _ (fun Q => by simp) (g i P.1)

end QuantisationTheory.BVBFV

end
