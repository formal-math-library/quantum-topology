/-
A component of one boundary vertex and its leaf split off.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphSeamSign
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.EmptyWord
import Canon.Lemmas.FieldTheoryResults.BVBFV.EmptyGraph
import Canon.Lemmas.QuantisationTheory.BVBFV.SeamFactor.MarkedState

/-!
# A component of one boundary vertex and its leaf

When a composite field of one letter and a residual coordinate stand first and form a component of
their own, the integral of a graph is the product of the integral of the two forms over the
boundary and that of the graph on the other variables.  The signs cancel: the two parameters have
total degree zero, and moving the vertex behind the others gives the sign of the point.

## Main definitions

* `QuantisationTheory.BVBFV.pairWeight`: the weight of such a component.

## Main results

* `QuantisationTheory.BVBFV.markedState_pair_cons`: the component split off.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV Manifold Manifold.WedgeAlgebra

section Signs

/-- The sign of the parameters through an integral of larger dimension. -/
theorem dataSign_add_dim (d e : ℤ) (ds : List (ℤ × Option (ℤ × ℕ))) :
    dataSign (d + e) ds = (e * degreeTotal (dataItems ds)).negOnePow * dataSign d ds := by
  induction ds with
  | nil => simp [dataSign, dataItems, degreeTotal]
  | cons f ds ih =>
    simp only [dataSign, ih, dataItems_cons, degreeTotal_append, mul_add, add_mul,
      Int.negOnePow_add]
    ac_rfl

end Signs

section Wedge

variable {n o m : ℕ}

/-- Forms on the other points times forms on the first point. -/
theorem wedgeValue_tail_firstPoint (B : List (HomForm (ConfigurationVector n o m)))
    (C : List (HomForm (EuclideanSpace ℝ (Fin n))))
    (w : Fin (o * (n + 1) + (m + 1) * n) → ConfigurationVector n o (m + 1)) :
    wedgeValue (B.map (fun f => f.comp (configurationTail n o m)) ++
        C.map fun f => f.comp (boundaryProjection n 0)) w =
      wedgeValue [(⟨_, (wedgeForm (o * (n + 1) + m * n) B).compContinuousLinearMap
          (configurationTail n o m)⟩ : HomForm (ConfigurationVector n o (m + 1))),
        ⟨n, (wedgeForm n C).compContinuousLinearMap (boundaryProjection n 0)⟩] w := by
  set D := o * (n + 1) + m * n with hD
  set B' := B.map fun f => f.comp (configurationTail n o m)
  set C' := C.map fun f => f.comp (boundaryProjection (k := o) (m := m + 1) n 0)
  have hN : D + n = o * (n + 1) + (m + 1) * n := by rw [hD]; ring
  have hB : degreeSum B' = degreeSum B := degreeSum_map_compContinuousLinearMap B _
  have hC : degreeSum C' = degreeSum C := degreeSum_map_compContinuousLinearMap C _
  by_cases h : degreeSum B = D ∧ degreeSum C = n
  · have e : ∀ (p : ℕ) (l : List (HomForm (ConfigurationVector n o m))),
        wedgeForm p (l.map fun f => f.comp (configurationTail n o m)) =
          (wedgeForm p l).compContinuousLinearMap (configurationTail n o m) := fun p l =>
      ContinuousAlternatingMap.ext fun u => by
        rw [wedgeForm_apply]
        exact (wedgeValue_map_comp l _ u).trans (wedgeForm_apply l _).symm
    have e' : wedgeForm n C' =
        (wedgeForm n C).compContinuousLinearMap (boundaryProjection n 0) :=
      ContinuousAlternatingMap.ext fun u => by
        rw [wedgeForm_apply]
        exact (wedgeValue_map_comp C _ u).trans (wedgeForm_apply C _).symm
    rw [wedgeValue_congr_cast _ hN, wedgeValue_congr_cast (l := [_, _]) hN, ← wedgeForm_apply,
      ← wedgeForm_apply, wedgeForm_append B' C' (hB.trans h.1) (hC.trans h.2), e, e',
      ← List.singleton_append, wedgeForm_append (p := D) (q := n) _ _ (by simp [degreeSum])
        (by simp [degreeSum])]
    exact congrArg₂ (fun a b => wedgeAt a b _)
      (ContinuousAlternatingMap.ext fun u =>
        ((wedgeForm_apply _ u).trans (wedgeValue_singleton_apply _ u)).symm)
      (ContinuousAlternatingMap.ext fun u =>
        ((wedgeForm_apply _ u).trans (wedgeValue_singleton_apply _ u)).symm)
  · have hz : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {p : ℕ}
        (l : List (HomForm X)), degreeSum l ≠ p → wedgeForm p l = 0 := fun l hl =>
      ContinuousAlternatingMap.ext fun u => by
        rw [wedgeForm_apply, wedgeValue_of_degreeSum_ne hl]
        rfl
    have hR : wedgeValue [(⟨D, (wedgeForm D B).compContinuousLinearMap
          (configurationTail n o m)⟩ : HomForm (ConfigurationVector n o (m + 1))),
        ⟨n, (wedgeForm n C).compContinuousLinearMap (boundaryProjection n 0)⟩] w = 0 := by
      by_cases h1 : degreeSum B = D
      · refine wedgeValue_eq_zero_of_mem (q := n) ?_ w
        rw [hz C fun h2 => h ⟨h1, h2⟩]
        exact List.mem_cons_of_mem _ (List.mem_singleton.2
          (congrArg (Sigma.mk n) (ContinuousAlternatingMap.ext fun _ => rfl)))
      · refine wedgeValue_eq_zero_of_mem (q := D) ?_ w
        rw [hz B h1]
        exact List.mem_cons.2 (Or.inl
          (congrArg (Sigma.mk D) (ContinuousAlternatingMap.ext fun _ => rfl)))
    rw [hR]
    by_cases hs : degreeSum B + degreeSum C = o * (n + 1) + (m + 1) * n
    swap
    · refine wedgeValue_of_degreeSum_ne ?_ _
      rwa [degreeSum_append, hB, hC]
    rw [wedgeValue_congr_cast _ hs, ← wedgeForm_apply, wedgeForm_append B' C' hB hC]
    by_cases h2 : n < degreeSum C
    · have : wedgeForm (degreeSum C) C' = 0 := ContinuousAlternatingMap.ext fun u => by
        rw [wedgeForm_apply]
        refine (wedgeValue_map_comp C _ u).trans ?_
        rw [← wedgeForm_apply]
        refine (wedgeForm (degreeSum C) C).toAlternatingMap.map_linearDependent _ fun hli => ?_
        have h1 := hli.fintype_card_le_finrank
        simp at h1
        omega
      rw [this, ← zero_smul ℝ (0 : ConfigurationVector n o (m + 1)
        [⋀^Fin (degreeSum C)]→L[ℝ] ℝ), Manifold.WedgeAlgebra.wedgeAt_smul_right, zero_smul]
      rfl
    · have hd : D < degreeSum B := by
        by_contra hd
        exact h ⟨by omega, by omega⟩
      have : wedgeForm (degreeSum B) B' = 0 := ContinuousAlternatingMap.ext fun u => by
        rw [wedgeForm_apply]
        refine (wedgeValue_map_comp B _ u).trans ?_
        rw [← wedgeForm_apply, eq_zero_of_dimension_lt hd (wedgeForm (degreeSum B) B)]
        rfl
      rw [this, ← zero_smul ℝ (0 : ConfigurationVector n o (m + 1)
        [⋀^Fin (degreeSum B)]→L[ℝ] ℝ), Manifold.WedgeAlgebra.wedgeAt_smul_left, zero_smul]
      rfl

end Wedge

section Split

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial}
  {inA : Bool} {i : ι} {x z : (G.variables ι).Point} {R : List (G.variables ι).Point}
  (hx : CompositeIndex.block? x.1 = some (inA, [i])) (hz : CompositeIndex.block? z.1 = none)

/-- The other variables stand after the two. -/
def restEmbedding (x z : (G.variables ι).Point) (R : List (G.variables ι).Point) :
    VariableEmbedding R (x :: z :: R) where
  position a := a.succ.succ
  strictMono := Fin.strictMono_succ.comp Fin.strictMono_succ
  get_position _ := rfl

include hx hz

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices with the component in front. -/
theorem boundaryPositions_pair_cons :
    boundaryPositions G (x :: z :: R) =
      (0 : Fin (R.length + 2)) :: (boundaryPositions G R).map (fun a => a.succ.succ) := by
  rw [boundaryPositions_cons hx]
  refine congrArg (List.cons _) ?_
  show ((List.finRange (R.length + 1)).filter _).map _ = _
  rw [List.finRange_succ, List.filter_cons_of_neg (by simp [hz]), List.filter_map, List.map_map]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Their number. -/
theorem boundaryCount_pair_cons :
    boundaryCount G (x :: z :: R) = boundaryCount G R + 1 := by
  rw [boundaryCount, boundaryPositions_pair_cons hx hz]
  simp [boundaryCount]

/-- The vertex of the component. -/
def pairVertex : Fin (boundaryCount G (x :: z :: R)) :=
  ⟨0, by rw [boundaryCount_pair_cons hx hz]; exact Nat.succ_pos _⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- It stands first. -/
theorem get_pairVertex :
    (boundaryPositions G (x :: z :: R)).get (pairVertex hx hz) = (0 : Fin (R.length + 2)) := by
  have hget : ∀ (L : List (Fin (x :: z :: R).length)) (h : 0 < L.length),
      L = (0 : Fin (R.length + 2)) :: (boundaryPositions G R).map (fun a => a.succ.succ) →
        L.get ⟨0, h⟩ = (0 : Fin (R.length + 2)) := by
    rintro L h rfl
    rfl
  exact hget _ _ (boundaryPositions_pair_cons hx hz)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Its word is the letter. -/
theorem blockAt_pairVertex : blockAt G (x :: z :: R) (pairVertex hx hz) = (inA, [i]) := by
  unfold blockAt
  rw [get_pairVertex hx hz]
  simp [hx]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The other vertices follow in their order. -/
theorem restEmbedding_vertex (b : Fin (boundaryCount G R)) :
    ((restEmbedding x z R).vertex b).1 = b.1 + 1 := by
  have h := (restEmbedding x z R).get_vertex b
  have hb : b.1 + 1 < boundaryCount G (x :: z :: R) := by
    rw [boundaryCount_pair_cons hx hz]
    omega
  refine congrArg Fin.val ((List.nodup_iff_injective_get.1
    ((List.nodup_finRange _).filter _)) (h.trans (?_ : _ = (boundaryPositions G (x :: z :: R)).get
      ⟨b.1 + 1, hb⟩)))
  simp [boundaryPositions_pair_cons hx hz]
  rfl

variable (V τ) in
/-- The insertion of the component. -/
def pairInsertion : HalfEdge V G τ (x :: z :: R) :=
  Sum.inr ⟨pairVertex hx hz, ⟨0, by rw [blockAt_pairVertex hx hz]; exact Nat.one_pos⟩⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Its field. -/
theorem field_pairInsertion :
    (pairInsertion V τ hx hz : HalfEdge V G τ (x :: z :: R)).field =
      if inA then Sum.inr i else Sum.inl i := by
  simp [pairInsertion, HalfEdge.field, blockAt_pairVertex hx hz]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The insertions are that of the component and those of the rest. -/
theorem bijective_pairInsertions :
    Bijective fun o : Option (HalfEdge V G τ R) =>
      o.elim (pairInsertion V τ hx hz : HalfEdge V G τ (x :: z :: R))
        ((restEmbedding x z R).insertion (V := V) (τ := τ) id) := by
  have hne : ∀ g, (restEmbedding x z R).insertion (V := V) (τ := τ) id g ≠
      pairInsertion V τ hx hz := fun g e => by
    rcases g with g | ⟨b, p⟩
    · simp [VariableEmbedding.insertion, pairInsertion] at e
    · simp only [VariableEmbedding.insertion, pairInsertion, Sum.inr.injEq, Sigma.mk.injEq,
        pairVertex, Fin.ext_iff] at e
      rw [restEmbedding_vertex hx hz] at e
      omega
  refine ⟨?_, fun h => ?_⟩
  · rintro (_ | g) (_ | g') e
    · rfl
    · exact absurd e.symm (hne g')
    · exact absurd e (hne g)
    · exact congrArg some ((restEmbedding x z R).injective_insertion injective_id e)
  · rcases h with v | ⟨b, p⟩
    · exact ⟨some (Sum.inl v), rfl⟩
    · rcases Nat.eq_zero_or_pos b.1 with hb | hb
      · obtain rfl : b = pairVertex hx hz := Fin.ext hb
        refine ⟨none, ?_⟩
        simp only [Option.elim_none, pairInsertion]
        congr 2
        have h1 : (blockAt G (x :: z :: R) (pairVertex hx hz)).2.length = 1 :=
          congrArg (fun w => w.2.length) (blockAt_pairVertex hx hz)
        exact Fin.ext (Nat.lt_one_iff.1 (p.2.trans_eq h1)).symm
      · have hlt : b.1 - 1 < boundaryCount G R := by
          have h1 := boundaryCount_pair_cons (R := R) hx hz
          have := b.2
          omega
        obtain ⟨b', rfl⟩ : ∃ b', (restEmbedding x z R).vertex b' = b :=
          ⟨⟨b.1 - 1, hlt⟩, Fin.ext (by rw [restEmbedding_vertex hx hz]; exact Nat.sub_add_cancel hb)⟩
        exact ⟨some (Sum.inr ⟨_, Fin.cast ((restEmbedding x z R).length_blockAt_vertex _) p⟩),
          rfl⟩

variable (V τ) in
/-- The insertions are that of the component and those of the rest. -/
def pairInsertions : Option (HalfEdge V G τ R) ≃ HalfEdge V G τ (x :: z :: R) :=
  Equiv.ofBijective _ (bijective_pairInsertions hx hz)

variable (V τ) in
/-- A graph on the rest with the component added. -/
def twoPointGraph (Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length) :
    HalfEdge V G τ (x :: z :: R) → HalfEdge V G τ (x :: z :: R) ⊕ Fin (x :: z :: R).length :=
  fun h => ((pairInsertions V τ hx hz).symm h).elim (Sum.inr (1 : Fin (R.length + 2)))
    fun g => (Q g).map ((restEmbedding x z R).insertion id) (restEmbedding x z R).position

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- On the rest it is the graph of the rest. -/
theorem pairGraph_rest (Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length)
    (g : HalfEdge V G τ R) :
    twoPointGraph V τ hx hz Q ((restEmbedding x z R).insertion id g) =
      (Q g).map ((restEmbedding x z R).insertion id) (restEmbedding x z R).position := by
  rw [twoPointGraph, show (restEmbedding x z R).insertion id g = pairInsertions V τ hx hz (some g)
    from rfl, Equiv.symm_apply_apply]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The component is a leaf. -/
theorem pairGraph_pair (Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length) :
    twoPointGraph V τ hx hz Q (pairInsertion V τ hx hz) = Sum.inr (1 : Fin (R.length + 2)) := by
  rw [twoPointGraph, show pairInsertion V τ hx hz = pairInsertions V τ hx hz none from rfl,
    Equiv.symm_apply_apply]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field of the component can be carried by the residual coordinate. -/
def CanPair (inA : Bool) (i : ι) (z : (G.variables ι).Point) : Prop :=
  ∃ r : G.Res, z.1 = Sum.inl (!inA, i, r)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The leaf of the component. -/
theorem canBeLeaf_pairInsertion :
    (pairInsertion V τ hx hz : HalfEdge V G τ (x :: z :: R)).CanBeLeaf (1 : Fin (R.length + 2)) ↔
      CanPair inA i z := by
  unfold HalfEdge.CanBeLeaf CanPair
  rw [field_pairInsertion hx hz]
  cases inA <;> simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Graphs with the component are the graphs on the rest.** -/
theorem isGraph_twoPointGraph {Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length} :
    IsGraph V G τ (x :: z :: R) (twoPointGraph V τ hx hz Q) ↔
      CanPair inA i z ∧ IsGraph V G τ R Q := by
  set f := restEmbedding x z R
  have hinj : Injective (f.insertion (V := V) (τ := τ) id) := f.injective_insertion injective_id
  have hfield : ∀ g : HalfEdge V G τ R, (f.insertion id g).field = g.field :=
    f.field_insertion id
  have hjoin : ∀ g g' : HalfEdge V G τ R,
      (f.insertion id g).CanJoin (f.insertion id g') ↔ g.CanJoin g' :=
    f.canJoin_insertion injective_id
  have hleaf : ∀ (g : HalfEdge V G τ R) a,
      (f.insertion id g).CanBeLeaf (f.position a) ↔ g.CanBeLeaf a := fun g a => by
    simp only [HalfEdge.CanBeLeaf, hfield, f.get_position]
  constructor
  · intro h
    refine ⟨(canBeLeaf_pairInsertion hx hz).1 (h.2.1 _ _ (pairGraph_pair hx hz Q)),
      fun g g' e => ?_, fun g a e => ?_, fun a ha => ?_⟩
    · obtain ⟨e', hj⟩ := h.1 (f.insertion id g) (f.insertion id g')
        (by rw [pairGraph_rest, e]; rfl)
      rw [pairGraph_rest] at e'
      rcases hu : Q g' with u | u <;> rw [hu] at e'
      · exact ⟨congrArg Sum.inl (hinj (Sum.inl_injective e')), (hjoin g g').1 hj⟩
      · cases e'
    · exact (hleaf g a).1 (h.2.1 _ _ (by rw [pairGraph_rest, e]; rfl))
    · obtain ⟨g, hg, huniq⟩ := h.2.2 (f.position a) (by rw [f.get_position]; exact ha)
      obtain ⟨_ | g, rfl⟩ := (pairInsertions V τ hx hz).surjective g
      · rw [show pairInsertions V τ hx hz none = pairInsertion V τ hx hz from rfl,
          pairGraph_pair] at hg
        exact absurd (congrArg Fin.val (Sum.inr_injective hg))
          (by simp [f, restEmbedding])
      · rw [show pairInsertions V τ hx hz (some g) = f.insertion id g from rfl,
          pairGraph_rest] at hg
        rcases hu : Q g with u | u <;> rw [hu] at hg
        · cases hg
        refine ⟨g, hu.trans (congrArg Sum.inr (f.strictMono.injective (Sum.inr_injective hg))),
          fun g' (hg' : Q g' = Sum.inr a) => hinj ?_⟩
        refine huniq (f.insertion id g') ?_
        show twoPointGraph V τ hx hz Q (f.insertion id g') = _
        rw [pairGraph_rest, hg']
        rfl
  · rintro ⟨hc, h⟩
    refine ⟨fun g g' e => ?_, fun g a e => ?_, fun a ha => ?_⟩
    · obtain ⟨_ | g, rfl⟩ := (pairInsertions V τ hx hz).surjective g
      · rw [show pairInsertions V τ hx hz none = pairInsertion V τ hx hz from rfl,
          pairGraph_pair] at e
        cases e
      · rw [show pairInsertions V τ hx hz (some g) = f.insertion id g from rfl] at e ⊢
        rw [pairGraph_rest] at e
        rcases hu : Q g with u | u <;> rw [hu] at e
        · obtain rfl : f.insertion id u = g' := Sum.inl_injective e
          exact ⟨by rw [pairGraph_rest, (h.1 g u hu).1]; rfl, (hjoin g u).2 (h.1 g u hu).2⟩
        · cases e
    · obtain ⟨_ | g, rfl⟩ := (pairInsertions V τ hx hz).surjective g
      · rw [show pairInsertions V τ hx hz none = pairInsertion V τ hx hz from rfl] at e ⊢
        rw [pairGraph_pair] at e
        exact Sum.inr_injective e ▸ (canBeLeaf_pairInsertion hx hz).2 hc
      · rw [show pairInsertions V τ hx hz (some g) = f.insertion id g from rfl] at e ⊢
        rw [pairGraph_rest] at e
        rcases hu : Q g with u | u <;> rw [hu] at e
        · cases e
        · exact Sum.inr_injective e ▸ (hleaf g u).2 (h.2.1 g u hu)
    · induction a using Fin.cases with
      | zero => simp [hx] at ha
      | succ a =>
        induction a using Fin.cases with
        | zero =>
          refine ⟨pairInsertion V τ hx hz, pairGraph_pair hx hz Q, fun g hg => ?_⟩
          obtain ⟨_ | g, rfl⟩ := (pairInsertions V τ hx hz).surjective g
          · rfl
          · rw [show pairInsertions V τ hx hz (some g) = f.insertion id g from rfl,
              pairGraph_rest] at hg
            rcases hu : Q g with u | u <;> rw [hu] at hg
            · cases hg
            · exact absurd (congrArg Fin.val (Sum.inr_injective hg))
                (by simp [restEmbedding])
        | succ a =>
          obtain ⟨g, hg, huniq⟩ := h.2.2 a ha
          refine ⟨f.insertion id g, by
            show twoPointGraph V τ hx hz Q (f.insertion id g) = _
            rw [pairGraph_rest, hg]
            rfl, fun g' hg' => ?_⟩
          obtain ⟨_ | g', rfl⟩ := (pairInsertions V τ hx hz).surjective g'
          · rw [show pairInsertions V τ hx hz none = pairInsertion V τ hx hz from rfl,
              pairGraph_pair] at hg'
            exact absurd (congrArg Fin.val (Sum.inr_injective hg')) (by simp)
          · rw [show pairInsertions V τ hx hz (some g') = f.insertion id g' from rfl] at hg' ⊢
            rw [pairGraph_rest] at hg'
            rcases hu : Q g' with u | u <;> rw [hu] at hg'
            · cases hg'
            · exact congrArg _ (huniq g'
                (hu.trans (congrArg Sum.inr (f.strictMono.injective (Sum.inr_injective hg')))))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Leaves of the rest in the graph with the component. -/
theorem isLeafAt_pairGraph_rest (Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length)
    (c a : Fin R.length) :
    IsLeafAt (twoPointGraph V τ hx hz Q) ((restEmbedding x z R).position c)
        ((restEmbedding x z R).position a) ↔ IsLeafAt Q c a := by
  set f := restEmbedding x z R
  constructor
  · rintro ⟨b, p, hone, hP, hpos⟩
    obtain ⟨_ | g, hg⟩ := (pairInsertions V τ hx hz).surjective (Sum.inr ⟨b, p⟩)
    · rw [← hg, show pairInsertions V τ hx hz none = pairInsertion V τ hx hz from rfl,
        pairGraph_pair] at hP
      exact absurd (congrArg Fin.val (Sum.inr_injective hP)) (by simp [f, restEmbedding])
    · rw [show pairInsertions V τ hx hz (some g) = f.insertion id g from rfl] at hg
      rw [← hg, pairGraph_rest] at hP
      rcases g with g | ⟨b', p'⟩
      · cases hg
      simp only [VariableEmbedding.insertion, Sum.inr.injEq, Sigma.mk.injEq] at hg
      obtain rfl := hg.1
      rcases hu : Q (Sum.inr ⟨b', p'⟩) with u | u <;> rw [hu] at hP
      · cases hP
      refine ⟨b', p', (f.length_blockAt_vertex b').symm.trans hone,
        hu.trans (congrArg Sum.inr (f.strictMono.injective (Sum.inr_injective hP))), ?_⟩
      exact f.strictMono.injective ((f.get_vertex b').symm.trans hpos)
  · rintro ⟨b, p, hone, hQ, hpos⟩
    refine ⟨f.vertex b, Fin.cast (f.length_blockAt_vertex b).symm p,
      (f.length_blockAt_vertex b).trans hone, ?_, (f.get_vertex b).trans (congrArg _ hpos)⟩
    rw [show (Sum.inr ⟨f.vertex b, Fin.cast (f.length_blockAt_vertex b).symm p⟩ :
      HalfEdge V G τ (x :: z :: R)) = f.insertion id (Sum.inr ⟨b, p⟩) from rfl, pairGraph_rest, hQ]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The two variables in front form a component. -/
theorem isLeafAt_pairGraph_pair (Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length) :
    IsLeafAt (twoPointGraph V τ hx hz Q) (1 : Fin (R.length + 2)) (0 : Fin (R.length + 2)) :=
  ⟨pairVertex hx hz, ⟨0, by rw [blockAt_pairVertex hx hz]; exact Nat.one_pos⟩,
    by rw [blockAt_pairVertex hx hz]; rfl, pairGraph_pair hx hz Q, get_pairVertex hx hz⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The component keeps to itself. -/
theorem isLeafPair_rest_of_isGraph {Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length}
    (hQ : IsGraph V G τ (x :: z :: R) (twoPointGraph V τ hx hz Q)) (a : Fin R.length)
    {c : Fin (x :: z :: R).length}
    (h : IsLeafPair (twoPointGraph V τ hx hz Q) ((restEmbedding x z R).position a) c) :
    ∃ c', c = (restEmbedding x z R).position c' ∧ IsLeafPair Q a c' := by
  induction c using Fin.cases with
  | zero =>
    have := h.symm.unique hQ (Or.inr (isLeafAt_pairGraph_pair hx hz Q))
    exact absurd (congrArg Fin.val this) (by simp [restEmbedding])
  | succ c =>
    induction c using Fin.cases with
    | zero =>
      have := h.symm.unique hQ (Or.inl (isLeafAt_pairGraph_pair hx hz Q))
      exact absurd (congrArg Fin.val this) (by simp [restEmbedding])
    | succ c =>
      refine ⟨c, rfl, ?_⟩
      rcases h with h | h
      · exact Or.inl ((isLeafAt_pairGraph_rest hx hz Q _ _).1 h)
      · exact Or.inr ((isLeafAt_pairGraph_rest hx hz Q _ _).1 h)

/-- The two variables in front are paired, the others keep their marks. -/
def pairMarks (m : Fin R.length → PairMark) : Fin (x :: z :: R).length → PairMark :=
  Fin.cons PairMark.paired (Fin.cons PairMark.paired m)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The marks of the rest. -/
theorem respectsMarks_pairGraph {Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length}
    (hQ : IsGraph V G τ (x :: z :: R) (twoPointGraph V τ hx hz Q)) {m : Fin R.length → PairMark}
    (hm : ∀ a, m a ≠ PairMark.paired) :
    RespectsMarks (pairMarks (x := x) (z := z) m) (twoPointGraph V τ hx hz Q) ↔
      RespectsMarks m Q := by
  refine ⟨fun h a => ⟨fun hs c hc => ?_, fun hp => absurd hp (hm a)⟩, fun h b => ?_⟩
  · refine (h ((restEmbedding x z R).position a)).1 hs ((restEmbedding x z R).position c) ?_
    rcases hc with hc | hc
    · exact Or.inl ((isLeafAt_pairGraph_rest hx hz Q _ _).2 hc)
    · exact Or.inr ((isLeafAt_pairGraph_rest hx hz Q _ _).2 hc)
  · induction b using Fin.cases with
    | zero =>
      exact ⟨fun e => by simp [pairMarks] at e, fun _ =>
        ⟨(1 : Fin (R.length + 2)), rfl, Or.inr (isLeafAt_pairGraph_pair hx hz Q)⟩⟩
    | succ b =>
      induction b using Fin.cases with
      | zero =>
        exact ⟨fun e => by simp [pairMarks] at e, fun _ =>
          ⟨(0 : Fin (R.length + 2)), rfl, Or.inl (isLeafAt_pairGraph_pair hx hz Q)⟩⟩
      | succ b =>
        refine ⟨fun e c hc => ?_, fun e => absurd e (hm b)⟩
        obtain ⟨c', rfl, hc'⟩ := isLeafPair_rest_of_isGraph hx hz hQ b hc
        exact (h b).1 e c' hc'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A graph in which the two variables in front are paired adds the component to one of the
rest. -/
theorem exists_eq_pairGraph
    {P : HalfEdge V G τ (x :: z :: R) → HalfEdge V G τ (x :: z :: R) ⊕ Fin (x :: z :: R).length}
    (hP : IsGraph V G τ (x :: z :: R) P) {m : Fin R.length → PairMark}
    (hm : ∀ a, m a ≠ PairMark.paired)
    (h : RespectsMarks (pairMarks (x := x) (z := z) m) P) :
    ∃ Q, P = twoPointGraph V τ hx hz Q := by
  set f := restEmbedding x z R
  have hpair : P (pairInsertion V τ hx hz) = Sum.inr (1 : Fin (R.length + 2)) := by
    obtain ⟨c, hc, hlp⟩ := (h (0 : Fin (R.length + 2))).2 rfl
    obtain rfl : c = (1 : Fin (R.length + 2)) := by
      induction c using Fin.cases with
      | zero => exact absurd hlp (not_isLeafPair_self hP _)
      | succ c =>
        induction c using Fin.cases with
        | zero => rfl
        | succ c => exact absurd hc (hm c)
    rcases hlp with ⟨b, p, -, hb, -⟩ | ⟨b, p, -, hb, hpos⟩
    · have := block_eq_none_of_isGraph hP _ _ hb
      simp [hx] at this
    · obtain rfl : b = pairVertex hx hz :=
        List.nodup_iff_injective_get.1 ((List.nodup_finRange _).filter _)
          (hpos.trans (get_pairVertex hx hz).symm)
      rw [← hb, pairInsertion]
      congr 3
      have h1 : (blockAt G (x :: z :: R) (pairVertex hx hz)).2.length = 1 :=
        congrArg (fun w => w.2.length) (blockAt_pairVertex hx hz)
      exact Fin.ext (Nat.lt_one_iff.1 (p.2.trans_eq h1)).symm
  have hrest : ∀ g : HalfEdge V G τ R,
      ∃ u : HalfEdge V G τ R ⊕ Fin R.length, P (f.insertion id g) =
        u.map (f.insertion id) f.position := by
    intro g
    rcases hu : P (f.insertion id g) with u | u
    · obtain ⟨_ | g', rfl⟩ := (pairInsertions V τ hx hz).surjective u
      · have e := (hP.1 _ _ hu).1
        rw [show pairInsertions V τ hx hz none = pairInsertion V τ hx hz from rfl, hpair] at e
        cases e
      · exact ⟨Sum.inl g', rfl⟩
    · have hb := block_eq_none_of_isGraph hP _ _ hu
      induction u using Fin.cases with
      | zero => simp [hx] at hb
      | succ u =>
        induction u using Fin.cases with
        | zero =>
          have e := (hP.2.2 _ hb).unique hu hpair
          exact absurd (e : f.insertion id g = _) fun e => by
            have := (pairInsertions V τ hx hz).injective (a₁ := some g) (a₂ := none) e
            cases this
        | succ u => exact ⟨Sum.inr u, rfl⟩
  choose Q hQ using hrest
  refine ⟨Q, funext fun h => ?_⟩
  obtain ⟨_ | g, rfl⟩ := (pairInsertions V τ hx hz).surjective h
  · rw [show pairInsertions V τ hx hz none = pairInsertion V τ hx hz from rfl, pairGraph_pair,
      hpair]
  · rw [show pairInsertions V τ hx hz (some g) = f.insertion id g from rfl, pairGraph_rest, hQ]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The component adds to different graphs of the rest differently. -/
theorem pairGraph_injective :
    Injective (twoPointGraph V τ (R := R) hx hz) := fun Q Q' e => funext fun g => by
  have h := congrFun e ((restEmbedding x z R).insertion id g)
  rw [pairGraph_rest, pairGraph_rest] at h
  exact Sum.map_injective.2 ⟨(restEmbedding x z R).injective_insertion injective_id,
    (restEmbedding x z R).strictMono.injective⟩ h

end Split

section Weight

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {k : ℕ} {τ : Fin k → V.Monomial}
  {inA : Bool} {i : ι} {x z : (G.variables ι).Point} {R : List (G.variables ι).Point}
  (hx : CompositeIndex.block? x.1 = some (inA, [i])) (hz : CompositeIndex.block? z.1 = none)
  {Q : HalfEdge V G τ R → HalfEdge V G τ R ⊕ Fin R.length}

/-- The two forms of a component at a boundary point. -/
def pairForms (x z : (G.variables ι).Point) (y : N) : List (HomForm (EuclideanSpace ℝ (Fin n))) :=
  [boundaryForm (G := G) (l := [x, z]) (0 : Fin 2) y,
    (residualForm (G := G) (l := [x, z]) (1 : Fin 2) (G.incl y)).comp
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) from
        mfderiv (𝓡 n) (𝓡∂ (n + 1)) G.incl y)]

/-- Their product on the boundary. -/
def pairTopForm (x z : (G.variables ι).Point) :
    (y : N) → TangentSpace (𝓡 n) y [⋀^Fin n]→L[ℝ] ℝ :=
  fun y => show EuclideanSpace ℝ (Fin n) [⋀^Fin n]→L[ℝ] ℝ from wedgeForm n (pairForms x z y)

/-- The slot of the rest among all. -/
def restSlot (x z : (G.variables ι).Point) :
    GraphSlot V G τ R → GraphSlot V G τ (x :: z :: R) :=
  Sum.map (Sum.map id (restEmbedding x z R).vertex) ((restEmbedding x z R).insertion id)

include hx hz

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The field of an insertion of the rest. -/
theorem hasFactor_pairGraph_rest (g : HalfEdge V G τ R) :
    HalfEdge.hasFactor (twoPointGraph V τ hx hz Q) ((restEmbedding x z R).insertion id g) =
      HalfEdge.hasFactor Q g := by
  simp only [HalfEdge.hasFactor, pairGraph_rest]
  rw [(restEmbedding x z R).field_insertion id g]
  rcases Q g with u | u <;> rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The slots of the graph with the component. -/
theorem graphSlots_pairGraph_perm :
    ((graphSlots V G τ R Q).map (restSlot x z) ++
        [Sum.inl (Sum.inr (pairVertex hx hz)), Sum.inr (pairInsertion V τ hx hz)]).Perm
      (graphSlots V G τ (x :: z :: R) (twoPointGraph V τ hx hz Q)) := by
  have hmem : ∀ (l : List (G.variables ι).Point)
      (P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length) (s : GraphSlot V G τ l),
      s ∈ graphSlots V G τ l P ↔ ∀ h, s = Sum.inr h → HalfEdge.hasFactor P h := by
    intro l P s
    rcases s with (v | b) | h <;> simp [graphSlots, mem_insertionList]
  have hSinj : Injective (restSlot (V := V) (τ := τ) (R := R) x z) :=
    (injective_id.sumMap (restEmbedding x z R).strictMono_vertex.injective).sumMap
      ((restEmbedding x z R).injective_insertion injective_id)
  have hne : ∀ g : HalfEdge V G τ R,
      (restEmbedding x z R).insertion id g ≠ pairInsertion V τ hx hz := fun g e => by
    have := (pairInsertions V τ hx hz).injective (a₁ := some g) (a₂ := none) e
    cases this
  have hnev : ∀ b, (restEmbedding x z R).vertex b ≠ pairVertex hx hz := fun b e => by
    have := congrArg Fin.val e
    rw [restEmbedding_vertex hx hz] at this
    simp [pairVertex] at this
  refine (List.perm_ext_iff_of_nodup ?_ (nodup_graphSlots _)).2 fun s => ?_
  · refine List.Nodup.append ((nodup_graphSlots _).map hSinj) (by simp) ?_
    intro u hu hu'
    simp only [List.mem_map] at hu
    obtain ⟨v, -, rfl⟩ := hu
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu'
    rcases v with (v | b) | g <;> rcases hu' with e | e <;>
      simp only [restSlot, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq, id_eq] at e
    · exact hnev b e
    · exact hne g e
  · rw [hmem]
    simp only [List.mem_append, List.mem_map, List.mem_cons, List.not_mem_nil, or_false, hmem]
    rcases s with (v | b) | h
    · simp only [reduceCtorEq, false_implies, implies_true, iff_true]
      exact Or.inl ⟨Sum.inl (Sum.inl v), by simp, rfl⟩
    · simp only [reduceCtorEq, false_implies, implies_true, iff_true, Sum.inl.injEq,
        Sum.inr.injEq, or_false]
      rcases Nat.eq_zero_or_pos b.1 with hb | hb
      · exact Or.inr (Fin.ext hb)
      · refine Or.inl ⟨Sum.inl (Sum.inr ⟨b.1 - 1, ?_⟩), by simp, ?_⟩
        · have h1 := boundaryCount_pair_cons (R := R) hx hz
          have := b.2
          omega
        · simp only [restSlot, Sum.map_inl, Sum.map_inr, Sum.inl.injEq, Sum.inr.injEq]
          exact Fin.ext (by rw [restEmbedding_vertex hx hz]; exact Nat.sub_add_cancel hb)
    · obtain ⟨_ | g, rfl⟩ := (pairInsertions V τ hx hz).surjective h
      · refine iff_of_true (Or.inr (Or.inr rfl)) fun h e => ?_
        obtain rfl := Sum.inr_injective e
        simp [HalfEdge.hasFactor, show pairInsertions V τ hx hz none =
          pairInsertion V τ hx hz from rfl, pairGraph_pair]
      · simp only [reduceCtorEq, false_or, Sum.inr.injEq, forall_eq',
          show pairInsertions V τ hx hz (some g) = (restEmbedding x z R).insertion id g from rfl,
          hasFactor_pairGraph_rest]
        refine ⟨fun hh => ?_, fun hf => Or.inl ⟨Sum.inr g, fun h e =>
          Sum.inr_injective e ▸ hf, rfl⟩⟩
        rcases hh with ⟨v, hv, e⟩ | e
        · obtain rfl : v = Sum.inr g := hSinj e
          exact hv g rfl
        · exact absurd e (hne g)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The data at a slot of the rest. -/
theorem slotData_restSlot (s : GraphSlot V G τ R) :
    slotData (twoPointGraph V τ hx hz Q) (restSlot x z s) =
      ((slotData Q s).1, (slotData Q s).2.map fun p => (p.1, p.2 + 2)) := by
  set f := restEmbedding x z R
  rcases s with (v | b) | g
  · rfl
  · refine Prod.ext ?_ ?_
    · show (variableFormDegree G ((x :: z :: R).get
        ((boundaryPositions G (x :: z :: R)).get (f.vertex b))).1 : ℤ) = _
      rw [f.get_vertex, f.get_position]
      rfl
    · simp only [slotData, slotPosition, restSlot, Sum.map_inl, Sum.map_inr, Option.map_some]
      rw [f.get_vertex]
      simp [parameterDegree, f, restEmbedding]
  · rcases hu : Q g with u | u
    · simp [slotData, slotDegree, slotPosition, insertionDegree, restSlot, pairGraph_rest, hu]
    · have hu' : twoPointGraph V τ hx hz Q (f.insertion id g) = Sum.inr (f.position u) := by
        rw [pairGraph_rest, hu]; rfl
      simp only [slotData, slotDegree, slotPosition, insertionDegree, restSlot, Sum.map_inr]
      rw [hu', hu]
      simp only [Option.map_some, parameterDegree, f.get_position]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The forms at a slot of the rest. -/
theorem slotHom_restSlot (hQR : IsGraph V G τ R Q) (xp : Fin k → M)
    (y : Fin (boundaryCount G (x :: z :: R)) → N) (s : GraphSlot V G τ R) :
    slotHom (twoPointGraph V τ hx hz Q) xp y (restSlot x z s) =
      (slotHom Q xp (y ∘ (restEmbedding x z R).vertex) s).comp
        ((restEmbedding x z R).restrict id) := by
  set f := restEmbedding x z R
  rcases s with (v | b) | g
  · rfl
  · show slotHom _ xp y (Sum.inl (Sum.inr (f.vertex b))) = _
    rw [slotHom_boundary, slotHom_boundary]
    refine (congrArg (fun c => (boundaryForm c _).comp _) (f.get_vertex b)).trans ?_
    rw [boundaryForm_congr (f.get_position _)]
    rfl
  · rcases hu : Q g with u | u
    · show slotHom _ xp y (Sum.inr (f.insertion id g)) = _
      show (⟨insertionDegree (twoPointGraph V τ hx hz Q (f.insertion id g)),
          insertionFormAt xp y (f.insertion id g) (twoPointGraph V τ hx hz Q (f.insertion id g))⟩ :
            HomForm _) =
          HomForm.comp ⟨insertionDegree (Q g), insertionFormAt xp _ g (Q g)⟩ _
      rw [pairGraph_rest, hu, Sum.map_inl]
      show HalfEdge.edgeForm xp y (f.insertion id g) (f.insertion id u) =
        (HalfEdge.edgeForm xp (y ∘ f.vertex) g u).comp _
      unfold HalfEdge.edgeForm
      rw [f.point_insertion, f.point_insertion, f.pointDeriv_insertion, f.pointDeriv_insertion]
      rfl
    · have hb := block_eq_none_of_isGraph hQR g u hu
      have hu' : twoPointGraph V τ hx hz Q (f.insertion id g) = Sum.inr (f.position u) := by
        rw [pairGraph_rest, hu]; rfl
      show slotHom _ xp y (Sum.inr (f.insertion id g)) = _
      rw [slotHom_leaf hu' (by rw [f.get_position]; exact hb), slotHom_leaf hu hb,
        residualForm_congr (f.get_position u), f.point_insertion, f.pointDeriv_insertion]
      rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The forms of the component. -/
theorem slotHom_pair (xp : Fin k → M) (y : Fin (boundaryCount G (x :: z :: R)) → N) :
    [slotHom (twoPointGraph V τ hx hz Q) xp y (Sum.inl (Sum.inr (pairVertex hx hz))),
        slotHom (twoPointGraph V τ hx hz Q) xp y (Sum.inr (pairInsertion V τ hx hz))] =
      (pairForms x z (y (pairVertex hx hz))).map
        fun f => f.comp (boundaryProjection n (pairVertex hx hz)) := by
  rw [slotHom_boundary, slotHom_leaf (pairGraph_pair hx hz Q) hz]
  refine congrArg₂ (fun a b => [a, b]) ?_ ?_
  · refine (congrArg (fun c => (boundaryForm c _).comp _) (get_pairVertex hx hz)).trans ?_
    rw [boundaryForm_congr (G := G) (l := [x, z]) (l' := x :: z :: R) (a := (0 : Fin 2))
      (a' := (0 : Fin (R.length + 2))) rfl]
  · rw [residualForm_congr (G := G) (l := [x, z]) (l' := x :: z :: R) (a := (1 : Fin 2))
      (a' := (1 : Fin (R.length + 2))) rfl]
    rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of the action of the rest and the component. -/
theorem sortingSign_actionSlots_pair
    (key : GraphSlot V G τ (x :: z :: R) → ℕ)
    (hkey : ∀ s : GraphSlot V G τ R,
      key (restSlot x z s) < key (Sum.inl (Sum.inr (pairVertex hx hz))))
    (hlast : key (Sum.inl (Sum.inr (pairVertex hx hz))) <
      key (Sum.inr (pairInsertion V τ hx hz))) :
    sortingSign (keyed slotItemDegree key (actionSlots V G τ (x :: z :: R))) =
      ((boundaryCount G R * n * n : ℕ) : ℤ).negOnePow *
        sortingSign (keyed slotItemDegree (key ∘ restSlot x z) (actionSlots V G τ R)) := by
  set f := restEmbedding x z R
  set b₀ : Fin (boundaryCount G (x :: z :: R)) := pairVertex hx hz
  let A : List (GraphSlot V G τ R) := (List.finRange k).flatMap fun v =>
    Sum.inl (Sum.inl v) :: (bulkInsertions V G τ R v).map Sum.inr
  let B : List (GraphSlot V G τ R) :=
    (List.finRange (boundaryCount G R)).flatMap (boundaryBlock V τ)
  have hR : actionSlots V G τ R = A ++ B := rfl
  have hfin : List.finRange (boundaryCount G (x :: z :: R)) =
      b₀ :: (List.finRange (boundaryCount G R)).map f.vertex := by
    refine List.ext_getElem (by simp [boundaryCount_pair_cons hx hz]) fun j h1 h2 => ?_
    rcases j with _ | j
    · exact Fin.ext (by simp [b₀, pairVertex])
    · exact Fin.ext (by simp [f, restEmbedding_vertex hx hz])
  have hb₀ : boundaryBlock V τ b₀ = [(Sum.inl (Sum.inr b₀) : GraphSlot V G τ (x :: z :: R)),
      Sum.inr (pairInsertion V τ hx hz)] := by
    have h1 : (blockAt G (x :: z :: R) b₀).2.length = 1 :=
      congrArg (fun w => w.2.length) (blockAt_pairVertex hx hz)
    have h2 : List.finRange (blockAt G (x :: z :: R) b₀).2.length = [⟨0, h1 ▸ Nat.one_pos⟩] := by
      refine List.ext_getElem (by simp [h1]) fun j hj _ => Fin.ext ?_
      simp at hj ⊢
      omega
    simp only [boundaryBlock, boundaryInsertions, h2, List.map_cons, List.map_nil]
    rfl
  have hblock : ∀ b, boundaryBlock V τ (f.vertex b) =
      (boundaryBlock V τ b).map (restSlot x z) := fun b => by
    simp only [boundaryBlock, boundaryInsertions, List.map_cons, List.map_map]
    rw [show List.finRange (blockAt G (x :: z :: R) (f.vertex b)).2.length =
      (List.finRange (blockAt G R b).2.length).map (Fin.cast (f.length_blockAt_vertex b).symm) by
        apply List.ext_getElem <;> simp [f.length_blockAt_vertex], List.map_map]
    rfl
  have hL : actionSlots V G τ (x :: z :: R) =
      A.map (restSlot x z) ++ boundaryBlock V τ b₀ ++ B.map (restSlot x z) := by
    have hbulk : A.map (restSlot x z) = (List.finRange k).flatMap fun v =>
        (Sum.inl (Sum.inl v) : GraphSlot V G τ (x :: z :: R)) ::
          (bulkInsertions V G τ (x :: z :: R) v).map Sum.inr := by
      simp only [A, List.map_flatMap, List.map_cons, bulkInsertions, List.map_map]
      rfl
    rw [hbulk, List.append_assoc]
    refine congrArg _ ?_
    show (List.finRange (boundaryCount G (x :: z :: R))).flatMap (boundaryBlock V τ) = _
    rw [hfin, List.flatMap_cons, List.flatMap_map, List.map_flatMap]
    exact congrArg _ (List.flatMap_congr fun b _ => hblock b)
  have hdeg : degreeTotal (keyed slotItemDegree key (boundaryBlock V τ b₀)) = (n : ℤ) :=
    degreeTotal_boundaryBlock key b₀
  have hdegB : degreeTotal (keyed slotItemDegree key (B.map (restSlot x z))) =
      ((boundaryCount G R * n : ℕ) : ℤ) := by
    simp only [B, degreeTotal, keyed, List.flatMap_def,
      List.sum_flatten, List.map_map, List.map_flatten]
    rw [List.map_congr_left (g := fun _ => (n : ℤ)) fun b _ => ?_]
    · simp
    · simp only [comp_apply]
      rw [← hblock]
      exact degreeTotal_boundaryBlock key _
  have hdis : ∀ a ∈ keyed slotItemDegree key (boundaryBlock V τ b₀),
      ∀ c ∈ keyed slotItemDegree key (B.map (restSlot x z)), c.2 ≠ a.2 := by
    intro a ha c hc
    rw [hb₀] at ha
    simp only [keyed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false]
      at ha
    simp only [keyed, List.map_map, List.mem_map, comp_apply] at hc
    obtain ⟨s, -, rfl⟩ := hc
    have := hkey s
    rcases ha with rfl | rfl <;> simp <;> omega
  have hsplit : keyed slotItemDegree key (actionSlots V G τ (x :: z :: R)) =
      keyed slotItemDegree key (A.map (restSlot x z)) ++
        (keyed slotItemDegree key (boundaryBlock V τ b₀) ++
          (keyed slotItemDegree key (B.map (restSlot x z)) ++ [])) := by
    rw [hL]
    simp [keyed]
  have hfront : sortingSign (keyed slotItemDegree key (A.map (restSlot x z)) ++
        (keyed slotItemDegree key (B.map (restSlot x z)) ++
          (keyed slotItemDegree key (boundaryBlock V τ b₀) ++ []))) =
      sortingSign (keyed slotItemDegree (key ∘ restSlot x z) (actionSlots V G τ R)) := by
    have hitem : ∀ L : List (GraphSlot V G τ R),
        keyed slotItemDegree key (L.map (restSlot x z)) =
          keyed slotItemDegree (key ∘ restSlot x z) L := fun L => by
      simp only [keyed, List.map_map]
      refine List.map_congr_left fun s _ => Prod.ext ?_ rfl
      rcases s with (v | b) | g
      · rfl
      · show compositeDegree n (blockAt G (x :: z :: R) (f.vertex b)).1
          (blockAt G (x :: z :: R) (f.vertex b)).2.length = _
        rw [f.blockAt_vertex]
        rfl
      · exact congrArg (fieldDegree n) (f.field_insertion id g)
    rw [List.append_nil, ← List.append_assoc, sortingSign_append,
      show keyed slotItemDegree key (A.map (restSlot x z)) ++
          keyed slotItemDegree key (B.map (restSlot x z)) =
        keyed slotItemDegree (key ∘ restSlot x z) (actionSlots V G τ R) by
          rw [hR, hitem, hitem]; simp [keyed],
      crossParity_eq_zero fun a ha c hc => ?_,
      sortingSign_eq_one (l := keyed slotItemDegree key (boundaryBlock V τ b₀))]
    · simp
    · rw [hb₀]
      simpa [keyed] using hlast.le
    · rw [hb₀] at hc
      simp only [keyed, List.mem_map] at ha
      obtain ⟨s, -, rfl⟩ := ha
      simp only [keyed, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hc
      have := hkey s
      rcases hc with rfl | rfl <;> simp only [comp_apply] <;> omega
  rw [hsplit, sortingSign_swap_blocks _ _ _ _ hdis, hfront, hdeg, hdegB]
  congr 2
  push_cast
  ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary vertices in their order. -/
theorem finRange_boundaryCount_pair_cons :
    List.finRange (boundaryCount G (x :: z :: R)) =
      pairVertex hx hz ::
        (List.finRange (boundaryCount G R)).map (restEmbedding x z R).vertex := by
  refine List.ext_getElem (by simp [boundaryCount_pair_cons hx hz]) fun j h1 h2 => ?_
  rcases j with _ | j
  · exact Fin.ext (by simp [pairVertex])
  · exact Fin.ext (by simp [restEmbedding_vertex hx hz])

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The items of a slot of the rest. -/
theorem slotBlock_restSlot (s : GraphSlot V G τ R) :
    slotBlock (twoPointGraph V τ hx hz Q) (restSlot x z s) = (slotBlock Q s).map (restSlot x z) := by
  rcases s with s | g
  · rfl
  · rcases hu : Q g with u | u <;>
      simp [restSlot, slotBlock, pairGraph_rest, hu]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The component adds no edge. -/
theorem edgeCount_twoPointGraph :
    edgeCount V G τ (x :: z :: R) (twoPointGraph V τ hx hz Q) = edgeCount V G τ R Q := by
  classical
  unfold edgeCount
  congr 1
  have hset : (Finset.univ.filter fun h => (twoPointGraph V τ hx hz Q h).isLeft) =
      (Finset.univ.filter fun g => (Q g).isLeft).image
        ((restEmbedding x z R).insertion (V := V) (τ := τ) id) := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    obtain ⟨_ | g, rfl⟩ := (pairInsertions V τ hx hz).surjective h
    · rw [show pairInsertions V τ hx hz none = pairInsertion V τ hx hz from rfl, pairGraph_pair]
      refine iff_of_false (by simp) fun ⟨g, _, e⟩ => ?_
      have := (pairInsertions V τ hx hz).injective (a₁ := some g) (a₂ := none) e
      cases this
    · rw [show pairInsertions V τ hx hz (some g) = (restEmbedding x z R).insertion id g from rfl,
        pairGraph_rest]
      constructor
      · intro hl
        exact ⟨g, by simpa using hl, rfl⟩
      · rintro ⟨g', hg', e⟩
        obtain rfl := (restEmbedding x z R).injective_insertion injective_id e
        simpa using hg'
  rw [hset, Finset.card_image_of_injective _
    ((restEmbedding x z R).injective_insertion injective_id)]

variable [T2Space M] [CompactSpace M] [T2Space N] [CompactSpace N]

omit hx hz [T2Space M] [CompactSpace M] in
/-- The weight of a component of a boundary vertex and its leaf. -/
def pairWeight (oN : Manifold.Orientation (𝓡 n) N) (inA : Bool) (x z : (G.variables ι).Point) :
    LaurentPolynomial ℂ :=
  hbarMonomial
    (((((variableFormDegree G x.1 : ℤ) * (G.variables ι).degree z.1).negOnePow : ℤˣ) : ℤ) *
      blockConstant n inA 1 *
      ((Manifold.integral (𝓡 n) oN (pairTopForm x z) : ℝ) : ℂ)) (-1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [T2Space M] [CompactSpace M] in
/-- Forms of the wrong degrees pair to zero. -/
theorem integral_pairTopForm_eq_zero (oN : Manifold.Orientation (𝓡 n) N)
    (h : variableFormDegree G x.1 + variableFormDegree G z.1 ≠ n) :
    Manifold.integral (𝓡 n) oN (pairTopForm x z) = 0 := by
  have hzero : ∀ y, wedgeForm n (pairForms x z y) = 0 := fun y =>
    ContinuousAlternatingMap.ext fun u => by
      rw [wedgeForm_apply, wedgeValue_of_degreeSum_ne]
      · rfl
      · simp only [pairForms, degreeSum, HomForm.comp,
          boundaryForm_degree (G := G) (l := [x, z]) (a := (0 : Fin 2)) (by simp [hx]),
          residualForm_degree (G := G) (l := [x, z]) (a := (1 : Fin 2)) hz, Nat.add_zero]
        exact h
  rw [integral_eq_finsum_firstPointCoefficient]
  refine finsum_eq_zero_of_forall_eq_zero fun e => ?_
  refine MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun u _ => mul_eq_zero_of_right _ ?_
  exact DFunLike.congr_fun (hzero _) _

/-- **The weight of a graph with a component in front** is the product of the two weights. -/
theorem graphWeight_twoPointGraph (hn : n ≠ 0) (hdeg : ∀ r, G.deg r ≤ n + 1)
    {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
    (hconv : FeynmanStateConverges V G oM oN)
    (hP : IsGraph V G τ (x :: z :: R) (twoPointGraph V τ hx hz Q)) :
    graphWeight V G oM oN τ (x :: z :: R) (twoPointGraph V τ hx hz Q) =
      pairWeight oN inA x z * graphWeight V G oM oN τ R Q := by
  classical
  obtain ⟨hcan, hQR⟩ := (isGraph_twoPointGraph hx hz).1 hP
  set P := twoPointGraph V τ hx hz Q
  set f := restEmbedding x z R
  set S : GraphSlot V G τ R → GraphSlot V G τ (x :: z :: R) := restSlot x z
  set sb : GraphSlot V G τ (x :: z :: R) := Sum.inl (Sum.inr (pairVertex hx hz))
  set sh : GraphSlot V G τ (x :: z :: R) := Sum.inr (pairInsertion V τ hx hz)
  set bR := boundaryCount G R
  set D := k * (n + 1) + bR * n
  have hSinj : Injective S := (injective_id.sumMap f.strictMono_vertex.injective).sumMap
    (f.injective_insertion injective_id)
  have hnot : ∀ s, S s ≠ sb ∧ S s ≠ sh := fun s => by
    refine ⟨fun e => ?_, fun e => ?_⟩ <;> rcases s with (v | b) | g <;>
      simp only [S, sb, sh, restSlot, Sum.map_inl, Sum.map_inr, reduceCtorEq, Sum.inl.injEq,
        Sum.inr.injEq, id_eq] at e
    · have := congrArg Fin.val e
      rw [restEmbedding_vertex hx hz] at this
      simp [pairVertex] at this
    · have := (pairInsertions V τ hx hz).injective (a₁ := some g) (a₂ := none) e
      cases this
  set K₀ := slotKey (HalfEdge.rank Q)
  set B₀ := Finset.univ.sup K₀ + 1
  set key : GraphSlot V G τ (x :: z :: R) → ℕ :=
    extend S K₀ fun s => if s = sb then B₀ else B₀ + 1 with hkeydef
  have hkeyS : ∀ s, key (S s) = K₀ s := fun s => hSinj.extend_apply _ _ s
  have hkeyb : key sb = B₀ := by
    rw [hkeydef, extend_apply' _ _ _ fun ⟨s, e⟩ => (hnot s).1 e, if_pos rfl]
  have hkeyh : key sh = B₀ + 1 := by
    rw [hkeydef, extend_apply' _ _ _ fun ⟨s, e⟩ => (hnot s).2 e, if_neg (by simp [sb, sh])]
  have hlt : ∀ s, key (S s) < B₀ := fun s => by
    rw [hkeyS]
    exact Nat.lt_succ_of_le (Finset.le_sup (f := K₀) (Finset.mem_univ s))
  set slots := (graphSlots V G τ R Q).map S ++ [sb, sh]
  have hperm : slots.Perm (graphSlots V G τ (x :: z :: R) P) := graphSlots_pairGraph_perm hx hz
  have hflat : slots.flatMap (slotBlock P) =
      ((graphSlots V G τ R Q).flatMap (slotBlock Q)).map S ++ [sb, sh] := by
    simp only [slots, List.flatMap_append, List.flatMap_map, List.map_flatMap]
    refine congrArg₂ (· ++ ·) (List.flatMap_congr fun s _ => slotBlock_restSlot hx hz s) ?_
    simp [sb, sh, slotBlock, P, pairGraph_pair]
  have hpw : (slots.flatMap (slotBlock P)).Pairwise fun a b => key a < key b := by
    rw [hflat, List.pairwise_append, List.pairwise_map]
    refine ⟨(pairwise_slotKey_rank hQR).imp fun h => by simpa [hkeyS, K₀] using h,
      by simp [hkeyb, hkeyh], fun a ha b hb => ?_⟩
    obtain ⟨s, -, rfl⟩ := List.mem_map.1 ha
    have := hlt s
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl <;> omega
  have hsort : sortingSign (keyed slotItemDegree key (actionSlots V G τ (x :: z :: R))) =
      ((bR * n * n : ℕ) : ℤ).negOnePow *
        sortingSign (actionOrder V G τ R (HalfEdge.rank Q)) := by
    rw [sortingSign_actionSlots_pair hx hz key (fun s => (hlt s).trans_eq hkeyb.symm)
      (by rw [hkeyb, hkeyh]; exact Nat.lt_succ_self _), actionOrder_eq_keyed,
      show key ∘ restSlot x z = K₀ from funext hkeyS]
  set dim := k * (n + 1) + boundaryCount G (x :: z :: R) * n
  have hdim : dim = D + n := by
    simp only [dim, D, bR, boundaryCount_pair_cons hx hz]
    ring
  set dA := (graphSlots V G τ R Q).map (slotData Q)
  set dB := [slotData P sb, slotData P sh]
  set cst : ℤˣ := ((bR * n * n : ℕ) : ℤ).negOnePow *
    sortingSign (actionOrder V G τ R (HalfEdge.rank Q)) *
      dataSign (dim : ℤ) (dA.map (fun d => (d.1, d.2.map fun p => (p.1, p.2 + 2))) ++ dB)
  have hint : ∀ xp y w, graphIntegrand V G τ (x :: z :: R) P xp y w =
      ((signValue cst : ℝ) : ℂ) * (wedgeValue
        (((graphSlots V G τ R Q).map fun s =>
            (slotHom Q xp (y ∘ f.vertex) s).comp (f.restrict id)) ++
          (pairForms x z (y (pairVertex hx hz))).map fun h =>
            h.comp (boundaryProjection n (pairVertex hx hz))) w : ℂ) := by
    intro xp y w
    have e := graphIntegrand_eq_signedProduct hP hdeg key hperm hpw xp y w dim
    have hcast : graphIntegrand V G τ (x :: z :: R) P xp y w =
        ((signValue (sortingSign (actionOrder V G τ (x :: z :: R) (HalfEdge.rank P))) *
          signedProduct (graphFactors V G τ (x :: z :: R) P xp y) dim w : ℝ) : ℂ) := by
      simp only [graphIntegrand, signedProduct, signValue, Units.val_mul, Int.cast_mul, dim]
      push_cast
      ring
    rw [hcast, e, hsort, signedProduct, parameterSign_eq_dataSign, ← mul_assoc, ← signValue_mul,
      Complex.ofReal_mul]
    refine congrArg₂ (fun (a : ℤˣ) (b : ℝ) => ((signValue a : ℝ) : ℂ) * (b : ℂ)) ?_ ?_
    · refine congrArg (_ * ·) (congrArg (dataSign _) ?_)
      simp only [slots, dA, dB, List.map_append, List.map_map, List.map_cons, List.map_nil]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun s _ => ?_) rfl
      exact slotData_restSlot hx hz s
    · refine congrArg (fun L => wedgeValue L w) ?_
      simp only [slots, List.map_append, List.map_map]
      refine congrArg₂ (· ++ ·) (List.map_congr_left fun s _ => ?_)
        (slotHom_pair hx hz xp y)
      exact slotHom_restSlot hx hz hQR xp y s
  let Φ : (Fin k → M) → (Fin bR → N) → ConfigurationVector n k bR [⋀^Fin D]→L[ℝ] ℝ :=
    fun xp ys => wedgeForm D ((graphSlots V G τ R Q).map (slotHom Q xp ys))
  have hc := boundaryCount_pair_cons (R := R) hx hz
  have hIR : configurationIntegral oM oN (graphIntegrand V G τ R Q) =
      ((signValue (graphSign Q) : ℝ) : ℂ) *
        configurationIntegral oM oN fun xp ys w => (Φ xp ys w : ℂ) := by
    rw [← BVBFV.configurationIntegral_mul_left]
    refine congrArg _ (funext fun xp => funext fun ys => funext fun w => ?_)
    rw [graphIntegrand_eq_graphSign Q hQR]
    simp [Φ, wedgeForm_apply, signValue]
  have hgraph : graphIntegrand V G τ (x :: z :: R) P = fun xp y w => ((signValue cst : ℝ) : ℂ) *
      firstPointProduct Φ (pairTopForm x z) xp (y ∘ Fin.cast hc.symm)
        (configurationCast n k hc ∘ w ∘ Fin.cast (by rw [hc])) := by
    funext xp y w
    rw [hint]
    refine congrArg (fun r : ℝ => ((signValue cst : ℝ) : ℂ) * (r : ℂ)) ?_
    set y₁ : Fin (bR + 1) → N := y ∘ Fin.cast hc.symm
    set w₁ : Fin (k * (n + 1) + (bR + 1) * n) → ConfigurationVector n k (bR + 1) :=
      configurationCast n k hc ∘ w ∘ Fin.cast (by rw [hc])
    have hy0 : y (pairVertex hx hz) = y₁ 0 := rfl
    have hytail : y ∘ f.vertex = Fin.tail y₁ := funext fun b =>
      congrArg y (Fin.ext (restEmbedding_vertex hx hz b))
    have hrestr : f.restrict (id : Fin k → Fin k) =
        (configurationTail n k bR).comp (configurationCast n k hc) := by
      refine ContinuousLinearMap.ext fun v => Prod.ext rfl (funext fun b => ?_)
      exact congrArg v.2 (Fin.ext (restEmbedding_vertex hx hz b))
    have hproj : boundaryProjection (k := k) n (pairVertex (R := R) hx hz) =
        (boundaryProjection n 0).comp (configurationCast n k hc) := rfl
    refine Eq.trans ?_ (wedgeValue_tail_firstPoint
      ((graphSlots V G τ R Q).map (slotHom Q xp (Fin.tail y₁))) (pairForms x z (y₁ 0)) w₁)
    rw [hy0, hytail, hrestr, hproj]
    simp only [w₁]
    rw [← wedgeValue_map_comp, List.map_append, List.map_map, List.map_map, List.map_map]
    exact (wedgeValue_congr_cast _ (by rw [hc]) w).trans rfl
  have hsq : ((signValue cst : ℝ) : ℂ) * (signValue cst : ℝ) = 1 := by
    rw [← Complex.ofReal_mul, signValue_mul_self, Complex.ofReal_one]
  have hfirst : IsConfigurationIntegrable oM oN (firstPointProduct Φ (pairTopForm x z)) := by
    have h := Supplements.isConfigurationIntegrable_const_mul ((signValue cst : ℝ) : ℂ)
      (hconv k τ _ P hP)
    simp only [hgraph, ← mul_assoc, hsq, one_mul] at h
    exact (isConfigurationIntegrable_cast oM oN hc _).1 h
  have hIL : configurationIntegral oM oN (graphIntegrand V G τ (x :: z :: R) P) =
      ((signValue cst : ℝ) : ℂ) * ((-1 : ℂ) ^ (bR * n * n) *
        ((Manifold.integral (𝓡 n) oN (pairTopForm x z) : ℝ) : ℂ) *
          configurationIntegral oM oN fun xp ys w => (Φ xp ys w : ℂ)) := by
    rw [hgraph, BVBFV.configurationIntegral_mul_left, configurationIntegral_cast oM oN hc]
    exact congrArg _ (configurationIntegral_firstPoint oM oN hn
      (isConfigurationIntegrable_wedgeForm_slotHom hQR (hconv k τ R Q hQR)) hfirst)
  have hconst : (∏ b, blockConstant n (blockAt G (x :: z :: R) b).1
      (blockAt G (x :: z :: R) b).2.length) =
      blockConstant n inA 1 * ∏ b, blockConstant n (blockAt G R b).1 (blockAt G R b).2.length := by
    rw [Fin.prod_univ_def, Fin.prod_univ_def, finRange_boundaryCount_pair_cons hx hz,
      List.map_cons, List.prod_cons, blockAt_pairVertex hx hz, List.map_map]
    refine congrArg (fun L => _ * List.prod L) (List.map_congr_left fun b _ => ?_)
    simp only [comp_apply]
    rw [(restEmbedding x z R).blockAt_vertex]
  have hsum : (∑ b, ((blockAt G (x :: z :: R) b).2.length : ℤ)) =
      1 + ∑ b, ((blockAt G R b).2.length : ℤ) := by
    rw [Fin.sum_univ_def, Fin.sum_univ_def, finRange_boundaryCount_pair_cons hx hz,
      List.map_cons, List.sum_cons, blockAt_pairVertex hx hz, List.map_map]
    refine congrArg₂ (· + ·) rfl (congrArg List.sum (List.map_congr_left fun b _ => ?_))
    simp only [comp_apply]
    rw [(restEmbedding x z R).blockAt_vertex]
  have hkey : configurationIntegral oM oN (graphIntegrand V G τ (x :: z :: R) P) =
      ((((variableFormDegree G x.1 : ℤ) * (G.variables ι).degree z.1).negOnePow : ℤˣ) : ℤ) *
        ((Manifold.integral (𝓡 n) oN (pairTopForm x z) : ℝ) : ℂ) *
          configurationIntegral oM oN (graphIntegrand V G τ R Q) := by
    rw [hIL, hIR]
    by_cases hI : Manifold.integral (𝓡 n) oN (pairTopForm x z) = 0
    · simp [hI]
    by_cases hJ : (configurationIntegral oM oN fun xp ys w => (Φ xp ys w : ℂ)) = 0
    · simp [hJ]
    have hqd : variableFormDegree G x.1 + variableFormDegree G z.1 = n := by
      by_contra h
      exact hI (integral_pairTopForm_eq_zero hx hz oN h)
    set tx := (G.variables ι).degree x.1
    set tz := (G.variables ι).degree z.1
    have htz : tz + (variableFormDegree G z.1 : ℤ) =
        fieldDegree n (if inA then Sum.inr i else Sum.inl i) := by
      obtain ⟨r, hr⟩ := hcan
      have hr' := hdeg r
      simp only [tz, hr]
      cases inA
      · show (1 - (G.deg r : ℤ)) + (G.deg r : ℤ) = _
        simp [fieldDegree]
      · show ((G.deg r : ℤ) - 2) + ((n + 1 - G.deg r : ℕ) : ℤ) = _
        simp [fieldDegree]
        omega
    have htx : tx + (variableFormDegree G x.1 : ℤ) +
        fieldDegree n (if inA then Sum.inr i else Sum.inl i) = (n : ℤ) := by
      obtain ⟨⟨b, i', r⟩ | ⟨a, I, q⟩, v⟩ := x
      · simp [CompositeIndex.block?] at hx
      · simp only [CompositeIndex.block?, Option.some.injEq, Prod.mk.injEq] at hx
        obtain ⟨rfl, hI⟩ := hx
        simp only [tx, variableFormDegree,
          show (G.variables ι).degree (Sum.inr (a, I, q)) =
            compositeDegree n a I.1.length - (q : ℤ) from rfl, hI, List.length_singleton]
        cases a <;> simp [compositeDegree, fieldDegree]
    have hzero : tx + tz = 0 := by omega
    have hLD : Even ((G.variables ι).listDegree R) := by
      have h2 := slotDegree_add_listDegree hQR hdeg
      have hdsum : (((graphSlots V G τ R Q).map fun s => (slotDegree Q s : ℤ)).sum) = (D : ℤ) := by
        by_contra hne
        refine hJ ((congrArg (configurationIntegral oM oN) (funext fun xp => funext fun ys =>
          funext fun w => ?_)).trans
            ((BVBFV.configurationIntegral_mul_left oM oN 0 fun _ _ _ => 0).trans (zero_mul _)))
        simp only [Φ, wedgeForm_apply]
        rw [wedgeValue_of_degreeSum_ne]
        · simp
        intro hd
        refine hne ?_
        rw [← hd]
        clear hd hne
        induction graphSlots V G τ R Q with
        | nil => rfl
        | cons s L ih =>
          simp only [List.map_cons, List.sum_cons, ih, slotHom, degreeSum, Nat.cast_add]
      rw [hdsum, configurationDimension, Int.cast_add, add_eq_left,
        ← Int.cast_zero, ZMod.intCast_eq_intCast_iff_dvd_sub] at h2
      exact even_iff_two_dvd.2 (by simpa using h2)
    have hitems : degreeTotal (dataItems dA) = (G.variables ι).listDegree R := by
      rw [degreeTotal_perm (perm_dataItems_graphSlots hQR)]
      simp only [degreeTotal, List.map_map, GradedSpace.listDegree]
      conv_rhs => rw [← List.map_get_finRange R, List.map_map]
      rfl
    have hdsB : dB = [((variableFormDegree G x.1 : ℤ), some (tx, 0)),
        ((variableFormDegree G z.1 : ℤ), some (tz, 1))] := by
      refine congrArg₂ (fun a b => [a, b]) ?_ ?_
      · simp only [slotData, slotDegree, slotPosition, sb, get_pairVertex hx hz]
        rfl
      · simp only [slotData, slotDegree, slotPosition, sh, P, pairGraph_pair, insertionDegree]
        rfl
    have hBitems : degreeTotal (dataItems dB) = 0 := by
      rw [hdsB]
      simpa [dataItems, degreeTotal] using hzero
    have hcross : crossParity (dataItems (dA.map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 2))))
        (dataItems dB) = degreeTotal (dataItems
          (dA.map fun d => (d.1, d.2.map fun p => (p.1, p.2 + 2)))) *
            degreeTotal (dataItems dB) := by
      refine crossParity_eq_mul fun a ha c hc => ?_
      simp only [dataItems, List.mem_filterMap, List.mem_map] at ha
      obtain ⟨d, ⟨d', -, rfl⟩, hd⟩ := ha
      rcases hd' : d'.2 with _ | p <;> simp [hd'] at hd
      subst hd
      rw [hdsB] at hc
      simp [dataItems] at hc
      rcases hc with rfl | rfl <;> simp
    have hcst : cst = ((bR * n * n : ℕ) : ℤ).negOnePow * graphSign Q *
        ((variableFormDegree G x.1 : ℤ) * tz).negOnePow := by
      simp only [cst, graphSign]
      rw [dataSign_append, hcross, hBitems, mul_zero, mul_zero, add_zero, Int.negOnePow_zero,
        mul_one, dataSign_map_key _ (· + 2) (fun a b h => Nat.add_lt_add_right h 2),
        show ((dim : ℕ) : ℤ) = (D : ℤ) + (n : ℤ) by rw [hdim]; push_cast; rfl, dataSign_add_dim,
        hitems, Int.negOnePow_even _ (hLD.mul_left _), one_mul]
      have hB : dataSign ((D : ℤ) + (n : ℤ)) dB =
          ((variableFormDegree G x.1 : ℤ) * tz).negOnePow := by
        rw [hdsB]
        simp only [dataSign, dataItems, List.filterMap_cons, List.filterMap_nil,
          Option.toList_some, ← Int.negOnePow_add, mul_one, crossParity, degreeTotal]
        congr 1
        simp
        linear_combination ((D : ℤ) + (n : ℤ)) * hzero
      rw [hB]
      simp only [configurationDimension, D, bR, dA]
      ac_rfl
    rw [hcst, signValue_mul, signValue_mul, signValue_negOnePow]
    simp only [signValue, Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_neg,
      Complex.ofReal_one, Complex.ofReal_intCast]
    have hsq : ((-1 : ℂ) ^ (bR * n * n)) * (-1) ^ (bR * n * n) = 1 := by
      rw [← pow_add]
      exact Even.neg_one_pow ⟨_, rfl⟩
    linear_combination ((((variableFormDegree G x.1 : ℤ) * tz).negOnePow : ℤ) : ℂ) *
      ((graphSign Q : ℤ) : ℂ) * ((Manifold.integral (𝓡 n) oN (pairTopForm x z) : ℝ) : ℂ) *
      (configurationIntegral oM oN fun xp ys w => (Φ xp ys w : ℂ)) * hsq
  have hedge : edgeCount V G τ (x :: z :: R) P = edgeCount V G τ R Q := edgeCount_twoPointGraph hx hz
  simp only [graphWeight, pairWeight, hbarMonomial_mul, hkey, hconst, hsum, hedge]
  congr 1
  · ring
  · ring

open Classical in
/-- **A component in front splits off**: the sum over the graphs with the two variables in front
paired is the weight of the component times that on the other variables. -/
theorem markedState_pair_cons (hn : n ≠ 0) (hdeg : ∀ r, G.deg r ≤ n + 1)
    {oM : Manifold.Orientation (𝓡∂ (n + 1)) M} {oN : Manifold.Orientation (𝓡 n) N}
    (hconv : FeynmanStateConverges V G oM oN)
    {m : Fin R.length → PairMark} (hm : ∀ a, m a ≠ PairMark.paired) :
    markedState V G oM oN (x :: z :: R) (pairMarks (x := x) (z := z) m) =
      (if CanPair inA i z then PowerSeries.C (pairWeight oN inA x z) else 0) *
        markedState V G oM oN R m := by
  ext1 K
  by_cases hcan : CanPair inA i z
  swap
  · rw [if_neg hcan, zero_mul, map_zero, markedState, PowerSeries.coeff_mk]
    refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun τ _ => Finset.sum_eq_zero fun P hP => ?_)
    obtain ⟨hP, hR⟩ := (Finset.mem_filter.1 hP).2
    obtain ⟨Q, rfl⟩ := exists_eq_pairGraph hx hz hP hm hR
    exact absurd ((isGraph_twoPointGraph hx hz).1 hP).1 hcan
  rw [if_pos hcan, PowerSeries.coeff_C_mul, markedState, markedState, PowerSeries.coeff_mk,
    PowerSeries.coeff_mk, mul_smul_comm, Finset.mul_sum]
  refine congrArg _ (Finset.sum_congr rfl fun τ _ => ?_)
  rw [Finset.mul_sum]
  refine (Finset.sum_bij (fun Q _ => twoPointGraph V τ hx hz Q) (fun Q hQ => ?_)
    (fun Q _ Q' _ e => pairGraph_injective hx hz e) (fun P hP => ?_) fun Q hQ => ?_).symm
  · obtain ⟨hQ, hR⟩ := (Finset.mem_filter.1 hQ).2
    have hP := (isGraph_twoPointGraph hx hz).2 ⟨hcan, hQ⟩
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hP, (respectsMarks_pairGraph hx hz hP hm).2 hR⟩
  · obtain ⟨hP, hR⟩ := (Finset.mem_filter.1 hP).2
    obtain ⟨Q, rfl⟩ := exists_eq_pairGraph hx hz hP hm hR
    exact ⟨Q, Finset.mem_filter.2 ⟨Finset.mem_univ _, ((isGraph_twoPointGraph hx hz).1 hP).2,
      (respectsMarks_pairGraph hx hz hP hm).1 hR⟩, rfl⟩
  · exact (graphWeight_twoPointGraph hx hz hn hdeg hconv
      ((isGraph_twoPointGraph hx hz).2 ⟨hcan, (Finset.mem_filter.1 hQ).2.1⟩)).symm

end Weight

end QuantisationTheory.BVBFV
