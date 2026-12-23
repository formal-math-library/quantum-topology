/-
The form of a boundary face as a product of the fields with a universal form.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceFactorisation
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.KernelTransport
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.OperatorSide.DataSign
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Smooth
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.BoundaryFaces.Pointwise

/-!
# The fields come out of the form of a face

The subgraphs collapsing on two lists of composite fields with the same words correspond.  If the
fields of the second list are of degree zero and equal to one on the part, the form of a face of
the first is, up to a sign which depends only on the degrees, the form of the corresponding face
of the second times the fields.

## Main definitions

* `QuantisationTheory.BVBFV.joinsRelabel`: the correspondence of subgraphs.
* `QuantisationTheory.BVBFV.fieldExponent`: the exponent of the sign of the fields among
  themselves.

## Main results

* `QuantisationTheory.BVBFV.variedFaceForm_joinsRelabel`: so it is with any forms on the edges.
* `QuantisationTheory.BVBFV.boundaryFaceForm_joinsRelabel`: **the form is a product.**

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Module MeasureTheory
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

/-- The exponent of the sign of moving the parameters of fields, given by degree and parameter,
to the left of those before: each passes the forms before it. -/
def fieldExponent : List (ℕ × ℤ) → ℤ
  | [] => 0
  | a :: l => a.1 * (l.map Prod.snd).sum + fieldExponent l

/-- Fields of degree zero need no sign. -/
theorem fieldExponent_eq_zero {l : List (ℕ × ℤ)} (h : ∀ a ∈ l, a.1 = 0) : fieldExponent l = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp [fieldExponent, h a List.mem_cons_self, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]

/-- The sign of the fields among themselves as a sum over pairs. -/
theorem fieldExponent_ofFn {a : ℕ} (f : Fin a → ℕ × ℤ) :
    fieldExponent (List.ofFn f) = ∑ x, ∑ y, if x < y then ((f x).1 : ℤ) * (f y).2 else 0 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [List.ofFn_succ, fieldExponent, ih, List.map_ofFn, List.sum_ofFn, Fin.sum_univ_succ]
    simp [Fin.sum_univ_succ, Finset.mul_sum, Fin.succ_pos]

section Data

variable {L : List (ℕ × (ℤ × ℕ))}

/-- The sign of the parameters of fields standing in the order of their positions. -/
theorem dataSign_fields (h : L.Pairwise fun a b => a.2.2 ≤ b.2.2)
    (E : List (ℤ × Option (ℤ × ℕ))) (hE : ∀ d ∈ E, d.2 = none) :
    dataSign 0 (L.map (fun a => ((a.1 : ℤ), some a.2)) ++ E) =
        (fieldExponent (L.map fun a => (a.1, a.2.1))).negOnePow ∧
      dataItems (L.map (fun a => ((a.1 : ℤ), some a.2)) ++ E) = L.map fun a => a.2 := by
  induction L with
  | nil =>
    induction E with
    | nil => simp [dataSign, fieldExponent, dataItems]
    | cons d E ih =>
      obtain ⟨h1, h2⟩ := ih fun x hx => hE x (List.mem_cons_of_mem _ hx)
      simp only [List.map_nil, List.nil_append] at h1 h2 ⊢
      rw [dataSign, dataItems_cons, h2, h1, hE d List.mem_cons_self]
      simp [degreeTotal, crossParity, fieldExponent]
  | cons a L ih =>
    rw [List.pairwise_cons] at h
    obtain ⟨h1, h2⟩ := ih h.2
    simp only [List.map_cons, List.cons_append]
    rw [dataSign, dataItems_cons, h2, h1, Option.toList_some, ← Int.negOnePow_add]
    refine ⟨?_, rfl⟩
    rw [crossParity_eq_zero fun x hx y hy => ?_]
    · congr 1
      simp [fieldExponent, degreeTotal, List.map_map, Function.comp_def]
    · obtain rfl := List.mem_singleton.1 hx
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hy
      exact h.1 b hb

/-- Factors without parameters in front add the parameters behind them. -/
theorem dataSign_none_append (C R : List (ℤ × Option (ℤ × ℕ))) (hC : ∀ d ∈ C, d.2 = none) :
    dataSign 0 (C ++ R) =
        ((C.map Prod.fst).sum * degreeTotal (dataItems R)).negOnePow * dataSign 0 R ∧
      dataItems (C ++ R) = dataItems R := by
  induction C with
  | nil => simp
  | cons d C ih =>
    obtain ⟨h1, h2⟩ := ih fun x hx => hC x (List.mem_cons_of_mem _ hx)
    rw [List.cons_append, dataSign, dataItems_cons, h2, h1, hC d List.mem_cons_self,
      ← mul_assoc, ← Int.negOnePow_add]
    refine ⟨?_, by simp⟩
    simp [degreeTotal, crossParity, add_mul]

end Data

section Relabel

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N}
  {l l' : List (G.variables ι).Point} {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)
  {k : ℕ} (τ : Fin k → V.Monomial)

variable (V) in
/-- The correspondence of the subgraphs on two lists with the same boundary vertices. -/
def joinsRelabel :
    (HalfEdge V G τ l → Option (HalfEdge V G τ l)) ≃
      (HalfEdge V G τ l' → Option (HalfEdge V G τ l')) :=
  Equiv.arrowCongr (relabel V hf hblock τ) (Equiv.optionCongr (relabel V hf hblock τ))

variable {τ} (P : HalfEdge V G τ l → Option (HalfEdge V G τ l))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The corresponding subgraph on a corresponding insertion. -/
theorem joinsRelabel_apply (h : HalfEdge V G τ l) :
    joinsRelabel V hf hblock τ P (relabel V hf hblock τ h) =
      (P h).map (relabel V hf hblock τ) := by
  simp [joinsRelabel]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Collapsing subgraphs correspond. -/
theorem isCollapsedGraph_joinsRelabel (inA : Bool) :
    IsCollapsedGraph V G τ l' inA (joinsRelabel V hf hblock τ P) ↔
      IsCollapsedGraph V G τ l inA P := by
  simp only [IsCollapsedGraph, IsJoining, (relabel V hf hblock τ).surjective.forall,
    joinsRelabel_apply, canJoin_relabel, Option.map_eq_some_iff, Option.map_eq_none_iff,
    field_relabel, (relabel V hf hblock τ).injective.eq_iff, exists_eq_right]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The external insertions correspond in order. -/
theorem externalInsertions_joinsRelabel :
    externalInsertions V G τ l' (joinsRelabel V hf hblock τ P) =
      (externalInsertions V G τ l P).map (relabel V hf hblock τ) := by
  simp [externalInsertions, insertionList_relabel hf hblock, List.filter_map, Function.comp_def,
    joinsRelabel_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The external words agree. -/
theorem externalWord_joinsRelabel :
    externalWord V G τ l' (joinsRelabel V hf hblock τ P) = externalWord V G τ l P := by
  simp [externalWord, externalInsertions_joinsRelabel, field_relabel, Function.comp_def]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The numbers of internal edges agree. -/
theorem internalEdgeCount_joinsRelabel :
    internalEdgeCount V G τ l' (joinsRelabel V hf hblock τ P) = internalEdgeCount V G τ l P := by
  unfold internalEdgeCount
  congr 1
  refine (Finset.card_equiv (relabel V hf hblock τ) fun h => ?_).symm
  simp [joinsRelabel_apply]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The orders of the action of corresponding subgraphs agree. -/
theorem actionOrder_collapsedRank_joinsRelabel :
    actionOrder V G τ l' (collapsedRank V G τ l' (joinsRelabel V hf hblock τ P) HalfEdge.position) =
      actionOrder V G τ l (collapsedRank V G τ l P HalfEdge.position) := by
  have hsum : ∑ b, (blockAt G l' b).2.length = ∑ b, (blockAt G l b).2.length :=
    (Fintype.sum_equiv (finCongr (boundaryCount_relabel hf).symm) _ _
      fun b => by rw [finCongr_apply, blockAt_relabel hf hblock]).symm
  rw [actionOrder_relabel hf hblock]
  refine congrArg _ (funext fun h => ?_)
  simp only [Function.comp_apply, collapsedRank, joinsRelabel_apply, boundaryCount_relabel hf,
    hsum, field_relabel hf hblock h]
  rcases hh : P h with _ | u
  · simp [position_relabel]
  · rcases h.field <;> simp [position_relabel]

end Relabel

section Factors

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {l l' : List (G.variables ι).Point} {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)
  (Pj : HalfEdge V G τ l → Option (HalfEdge V G τ l))
  {η : HalfEdge V G τ l → Σ q, P.PairForm q} {η' : HalfEdge V G τ l' → Σ q, P.PairForm q}
  (hη' : ∀ h, η' (relabel V hf hblock τ h) = η h)

include hη'

/-- The coefficients and propagators of corresponding subgraphs correspond. -/
theorem fieldlessFactors_joinsRelabel (x : Fin (k' + 1) → P.M)
    (y : Fin (boundaryCount G l') → P.N) :
    fieldlessFactors η' (joinsRelabel V hf hblock τ Pj) x y =
      (fieldlessFactors η Pj x (y ∘ Fin.cast (boundaryCount_relabel hf).symm)).map
        fun a => a.comp (configurationCast n (k' + 1) (boundaryCount_relabel hf)) := by
  simp only [fieldlessFactors, List.map_append, List.map_map,
    insertionList_relabel hf hblock, List.filterMap_map, List.map_filterMap]
  refine congrArg₂ (· ++ ·) (List.map_congr_left fun v _ => rfl)
    (List.filterMap_congr fun h _ => ?_)
  simp only [Function.comp_apply, joinsRelabel_apply]
  rw [field_relabel hf hblock h]
  have heq := hη' h
  generalize η' (relabel V hf hblock τ h) = e at heq
  subst heq
  rcases Pj h with _ | u
  · rfl
  · rcases h.field with i | i
    · rcases h with g | g <;> rcases u with g' | g' <;> rfl
    · rfl

/-- The products of corresponding factors on the vectors of a face agree. -/
theorem fieldlessIntegrand_joinsRelabel {q : ℕ} (y : P.N)
    (v : Fin q → EuclideanSpace ℝ (Fin n)) (t : ℝ)
    (u : ConfigurationVector n k' (boundaryCount G l')) :
    fieldlessIntegrand η' (joinsRelabel V hf hblock τ Pj) y v t u =
      fieldlessIntegrand η Pj y v t (configurationCast n k' (boundaryCount_relabel hf) u) := by
  have hc := boundaryCount_relabel hf
  rw [fieldlessIntegrand, fieldlessIntegrand, fieldlessFactors_joinsRelabel hf hblock Pj hη',
    List.map_map, (collapsePoints_cast G hc y t u).1, (collapsePoints_cast G hc y t u).2]
  exact wedgeValue_collapse_cast G hc _ y t u v

end Factors

section Parity

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} (G : GaugeData n M N)

/-- Form degree and parameter degree of the fields at the boundary vertices. -/
def fieldData (S : List (G.variables ι).Point) : List (ℕ × ℤ) :=
  (List.finRange (boundaryCount G S)).map fun b =>
    (variableFormDegree G (S.get ((boundaryPositions G S).get b)).1,
      (G.variables ι).degree (S.get ((boundaryPositions G S).get b)).1)

variable {G} {S : List (G.variables ι).Point}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A sum over the data of the fields is a sum over the boundary vertices. -/
theorem sum_map_fieldData {α : Type*} [AddCommMonoid α] (S : List (G.variables ι).Point)
    (g : ℕ × ℤ → α) :
    ((fieldData G S).map g).sum = ∑ b : Fin (boundaryCount G S),
      g (variableFormDegree G (S.get ((boundaryPositions G S).get b)).1,
        (G.variables ι).degree (S.get ((boundaryPositions G S).get b)).1) := by
  rw [Fin.sum_univ_def]
  exact congrArg List.sum List.map_map

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the fields at a point. -/
theorem degreeSum_boundaryForms (y : N) :
    degreeSum ((List.finRange (boundaryCount G S)).map fun b =>
      boundaryForm (G := G) ((boundaryPositions G S).get b) y) =
        ((fieldData G S).map Prod.fst).sum := by
  refine (degreeSum_map (List.finRange (boundaryCount G S))
    (fun b => (boundaryForm (G := G) ((boundaryPositions G S).get b) y).1)
    fun b => (boundaryForm (G := G) ((boundaryPositions G S).get b) y).2).trans ?_
  rw [fieldData]
  refine congrArg List.sum (Eq.trans ?_ List.map_map.symm)
  exact List.map_congr_left fun b _ => boundaryForm_degree (isSome_block_boundaryPositions b) y

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of the internal product is that of the fields and that of the other factors. -/
theorem internalDegree_eq_add {k : ℕ} (τ : Fin k → V.Monomial)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    internalDegree V G τ S P = ((fieldData G S).map Prod.fst).sum +
      ((∑ v, V.coeffDegree (τ v)) + internalEdgeCount V G τ S P * n) := by
  have h : (∑ b : Fin (boundaryCount G S),
      ((S.get ((boundaryPositions G S).get b)).1.elim (fun _ => 0) fun c => c.2.2 : ℕ)) =
        ((fieldData G S).map Prod.fst).sum := by
    rw [fieldData, Fin.sum_univ_def]
    refine congrArg List.sum (Eq.trans (List.map_congr_left fun b _ => ?_) List.map_map.symm)
    have hb := isSome_block_boundaryPositions (G := G) b
    rcases hx : (S.get ((boundaryPositions G S).get b)).1 with z | c
    · rw [hx] at hb; simp [CompositeIndex.block?] at hb
    · show _ = variableFormDegree G (S.get ((boundaryPositions G S).get b)).1
      rw [hx]
      rfl
  rw [internalDegree, h]
  ring

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of the internal parameters.** -/
theorem internalParity_eq_negOnePow {k' : ℕ} (τ : Fin (k' + 1) → V.Monomial)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) (y : N) :
    internalParity V G S τ P y =
      (((∑ v, V.coeffDegree (τ v) : ℕ) : ℤ) * ((fieldData G S).map Prod.snd).sum +
        fieldExponent (fieldData G S)).negOnePow := by
  let L : List (ℕ × (ℤ × ℕ)) := (List.finRange (boundaryCount G S)).map fun b =>
    (variableFormDegree G (S.get ((boundaryPositions G S).get b)).1,
      ((G.variables ι).degree (S.get ((boundaryPositions G S).get b)).1,
        ((boundaryPositions G S).get b).1))
  let C : List (ℤ × Option (ℤ × ℕ)) :=
    (List.finRange (k' + 1)).map fun v => ((V.coeffDegree (τ v) : ℤ), none)
  let E : List (ℤ × Option (ℤ × ℕ)) := (insertionList V G τ S).filterMap fun h =>
    match P h, h.field with
    | some _, Sum.inl _ => some ((n : ℤ), none)
    | _, _ => none
  have hdata : (internalFactors V G τ S P (fun _ => G.incl y) fun _ => y).map factorData =
      C ++ (L.map (fun a => ((a.1 : ℤ), some a.2)) ++ E) := by
    simp only [internalFactors, vertexFactors, C, L, E, List.map_append, List.map_map,
      List.map_filterMap, List.append_assoc]
    refine congrArg₂ (· ++ ·) (List.map_congr_left fun v _ => rfl)
      (congrArg₂ (· ++ ·) ?_ (List.filterMap_congr fun h _ => ?_))
    · erw [List.map_map, List.map_map]
      refine List.map_congr_left fun b _ => ?_
      simp only [Function.comp_apply, factorData]
      rw [boundaryForm_degree (isSome_block_boundaryPositions b)]
      rfl
    · rcases P h with - | h' <;> rcases h.field with i | i <;> rfl
  have hsorted : L.Pairwise fun a b => a.2.2 ≤ b.2.2 := by
    refine List.Pairwise.map _ (fun a b hab => ?_) (List.pairwise_lt_finRange _)
    exact (List.pairwise_iff_get.1
      ((List.pairwise_lt_finRange S.length).filter _) a b hab).le
  have hE : ∀ d ∈ E, d.2 = none := by
    intro d hd
    obtain ⟨h, -, hh⟩ := List.mem_filterMap.1 hd
    rcases hP : P h with - | h' <;> rcases hl : h.field with i | i <;>
      simp only [hP, hl, reduceCtorEq, Option.some.injEq] at hh
    rw [← hh]
  obtain ⟨h1, h2⟩ := dataSign_fields hsorted E hE
  rw [internalParity, parameterSign_eq_dataSign, hdata]
  refine (dataSign_none_append C _ fun d hd => ?_).1.trans ?_
  · obtain ⟨v, -, rfl⟩ := List.mem_map.1 hd
    rfl
  · rw [h1, h2, ← Int.negOnePow_add]
    simp only [C, L, fieldData, degreeTotal, Fin.sum_univ_def, Nat.cast_list_sum]
    erw [List.map_map, List.map_map, List.map_map, List.map_map, List.map_map, List.map_map]
    rfl

end Parity

section Form

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {l l' : List (G.variables ι).Point} {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)
  (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta) {inA : Bool}
  (hl : ∀ x ∈ l, ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hl' : ∀ x ∈ l', ∃ J, CompositeIndex.block? x.1 = some (inA, J))
  (hone : ∀ b : Fin (boundaryCount G l), ∀ y ∈ (bif inA then G.aPart else G.aPartᶜ),
    boundaryForm (G := G) ((boundaryPositions G l).get b) y =
      ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) 1⟩)
  {Pj : HalfEdge V G τ l → Option (HalfEdge V G τ l)} (hPj : IsCollapsedGraph V G τ l inA Pj)

include hone in
/-- Fields equal to one have degree zero. -/
theorem fieldData_fst_eq_zero {y : P.N} (hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)) :
    ∀ a ∈ fieldData G l, a.1 = 0 := by
  intro a ha
  obtain ⟨b, -, rfl⟩ := List.mem_map.1 ha
  exact ((congrArg Sigma.fst (hone b y hy)).symm.trans
    (boundaryForm_degree (isSome_block_boundaryPositions b) y)).symm

include hf hblock hone in
/-- The parameters of fields equal to one are the degrees of the composite fields. -/
theorem sum_snd_fieldData {y : P.N} (hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)) :
    ((fieldData G l).map Prod.snd).sum =
      ((fieldData G l').map Prod.snd).sum + ((((fieldData G l').map Prod.fst).sum : ℕ) : ℤ) := by
  have key : ∀ x x' : (G.variables ι).Index,
      CompositeIndex.block? x' = CompositeIndex.block? x → (CompositeIndex.block? x).isSome →
      variableFormDegree G x = 0 → (G.variables ι).degree x =
        (G.variables ι).degree x' + (variableFormDegree G x' : ℤ) := by
    rintro (z | ⟨b, I, q⟩) (z' | ⟨b', I', q'⟩) h hs hq <;>
      simp only [CompositeIndex.block?, Option.isSome_none, Bool.false_eq_true, reduceCtorEq,
        Option.some.injEq, Prod.mk.injEq] at h hs
    obtain ⟨rfl, h⟩ := h
    obtain rfl := Subtype.ext h
    obtain rfl : q = 0 := hq
    show compositeDegree n b' I'.1.length - ((0 : ℕ) : ℤ) =
      compositeDegree n b' I'.1.length - (q' : ℤ) + (q' : ℤ)
    simp
  rw [sum_map_fieldData, sum_map_fieldData, sum_map_fieldData, Nat.cast_sum,
    ← Finset.sum_add_distrib]
  refine Fintype.sum_equiv (finCongr (boundaryCount_relabel hf).symm) _ _ fun b => ?_
  simp only [finCongr_apply]
  refine key _ _ ?_ (isSome_block_boundaryPositions b) ?_
  · erw [boundaryPositions_get_relabel hf b]
    exact hblock _
  · exact fieldData_fst_eq_zero hone hy _ (List.mem_map.2 ⟨b, List.mem_finRange _, rfl⟩)

include hone in
/-- The fields equal to one wedge to one. -/
theorem wedgeForm_ones {y : P.N} (hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)) :
    wedgeForm 0 ((List.finRange (boundaryCount G l)).map fun b =>
      boundaryForm (G := G) ((boundaryPositions G l).get b) y) =
      ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) 1 := by
  erw [List.map_congr_left fun b _ => hone b y hy]
  generalize List.finRange (boundaryCount G l) = L
  induction L with
  | nil => rfl
  | cons a L ih =>
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [List.map_cons, wedgeForm_apply, wedgeValue_cons_wedgeForm _ _ (M := 0) ?_ rfl, ih]
    · exact (Manifold.LocalCohomology.wedgeAt_degree_zero _ _ _).trans (by simp)
    · exact (degreeSum_map L (fun _ => 0) fun _ => _).trans (by simp)

section Varied

variable {η : HalfEdge V G τ l → Σ q, P.PairForm q} {η' : HalfEdge V G τ l' → Σ q, P.PairForm q}
  (hη : ∀ h, IsSmoothOnTwoPoints P (η h).2) (hη' : ∀ h, η' (relabel V hf hblock τ h) = η h)

include hincl in
/-- A face whose fields have more degree than it has vectors is zero. -/
theorem variedFaceForm_eq_zero_of_lt (hη₁ : ∀ h, IsSmoothOnTwoPoints P (η' h).2)
    (hl₁ : ∀ x ∈ l', ∃ J, CompositeIndex.block? x.1 = some (inA, J))
    {Q : HalfEdge V G τ l' → Option (HalfEdge V G τ l')} (hQ : IsJoining V G τ l' Q) {d' : ℕ}
    (h : d' < ((fieldData G l').map Prod.fst).sum) (oN : Manifold.Orientation (𝓡 n) P.N)
    (y : P.N) : variedFaceForm η' Q oN inA d' y = 0 := by
  by_cases hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)
  swap
  · exact if_neg hy
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (variedFaceForm_apply hincl hη₁ hl₁ hQ oN hy v).trans ?_
  have hlim : ∀ u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G l'),
      (limUnder (𝓝[>] (0 : ℝ)) fun t => faceIntegrandWith η' Q y v t u) = 0 :=
    fun u hu => ((((exists_tendsto_fieldless hincl hη₁ hl₁ hQ y hu).2 v).1
      (by rw [degreeSum_boundaryForms]; exact h))).limUnder_eq
  rw [setIntegral_congr_fun isOpen_relativeDomain.measurableSet hlim, integral_zero, mul_zero]
  rfl

include hf hblock hincl hl hl' hone hPj hη hη'

/-- **With given forms on the edges the face is, up to a sign, the face without fields times the
fields.** -/
theorem variedFaceForm_joinsRelabel {d d' : ℕ} (hd : ((fieldData G l').map Prod.fst).sum + d = d')
    (oN : Manifold.Orientation (𝓡 n) P.N) (y : P.N) :
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin d']→L[ℝ] ℝ from
      variedFaceForm η' (joinsRelabel V hf hblock τ Pj) oN inA d' y) =
      ((-1 : ℝ) ^ ((∑ w, V.coeffDegree (τ w)) * ((fieldData G l').map Prod.fst).sum +
          d * ((fieldData G l').map Prod.fst).sum)) •
        wedgeForm d' (⟨d, (show EuclideanSpace ℝ (Fin n) [⋀^Fin d]→L[ℝ] ℝ from
            variedFaceForm η Pj oN inA d y)⟩ ::
          (List.finRange (boundaryCount G l')).map fun b =>
            boundaryForm (G := G) ((boundaryPositions G l').get b) y) := by
  classical
  set Pj' := joinsRelabel V hf hblock τ Pj
  set B := (List.finRange (boundaryCount G l')).map fun b =>
    boundaryForm (G := G) ((boundaryPositions G l').get b) y
  set Q := ((fieldData G l').map Prod.fst).sum with hQ
  have hBQ : degreeSum B = Q := degreeSum_boundaryForms y
  have hη₁ : ∀ h, IsSmoothOnTwoPoints P (η' h).2 := fun h => by
    obtain ⟨g, rfl⟩ := (relabel V hf hblock τ).surjective h
    rw [hη']
    exact hη g
  by_cases hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)
  swap
  · refine (if_neg hy : variedFaceForm η' Pj' oN inA d' y = 0).trans ?_
    rw [show variedFaceForm η Pj oN inA d y = 0 from if_neg hy]
    show (0 : EuclideanSpace ℝ (Fin n) [⋀^Fin d']→L[ℝ] ℝ) = _
    refine (smul_eq_zero_of_right _ (ContinuousAlternatingMap.ext fun v => ?_)).symm
    rw [wedgeForm_apply]
    exact _root_.BVBFV.wedgeValue_eq_zero_of_mem List.mem_cons_self v
  have hc : boundaryCount G l' = boundaryCount G l := boundaryCount_relabel hf
  have hQ₁ : ((fieldData G l).map Prod.fst).sum = 0 := List.sum_eq_zero fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact fieldData_fst_eq_zero hone hy p hp
  have hj' : IsCollapsedGraph V G τ l' inA Pj' := (isCollapsedGraph_joinsRelabel hf hblock Pj inA).2
    hPj
  have hm : MeasurableSet (relativeDomain (n := n) (k' := k') (boundaryCount G l')) :=
    isOpen_relativeDomain.measurableSet
  refine ContinuousAlternatingMap.ext fun v => ?_
  refine (variedFaceForm_apply hincl hη₁ hl' hj'.1 oN hy v).trans ?_
  rw [ContinuousAlternatingMap.smul_apply, wedgeForm_apply, smul_eq_mul]
  have hdd : degreeSum B + d = d' := by omega
  set φ : EuclideanSpace ℝ (Fin n) [⋀^Fin d]→L[ℝ] ℝ := variedFaceForm η Pj oN inA d y
  have hones : ∀ {q : ℕ} (z : Fin q → EuclideanSpace ℝ (Fin n)),
      ∀ u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G l),
        ∃ θ : ℝ, Tendsto (fun t => fieldlessIntegrand η Pj y z t u) (𝓝[>] 0) (𝓝 θ) ∧
          Tendsto (fun t => faceIntegrandWith η Pj y z t u) (𝓝[>] 0) (𝓝 θ) := by
    intro q z u hu
    obtain ⟨h1, h2⟩ := exists_tendsto_fieldless hincl hη hl hPj.1 y hu
    obtain ⟨θ, hθ⟩ := h1 q
    refine ⟨θ z, hθ z, ?_⟩
    have hB₁ : degreeSum ((List.finRange (boundaryCount G l)).map fun b =>
        boundaryForm (G := G) ((boundaryPositions G l).get b) y) = 0 := by
      rw [degreeSum_boundaryForms, hQ₁]
    have h := (h2 z).2 q (by rw [hB₁, Nat.zero_add]) θ hθ
    have hw : ∀ (d : ℕ) (L : List (HomForm (EuclideanSpace ℝ (Fin n)))) (hd : d = 0)
        (hL : wedgeForm 0 L = ContinuousAlternatingMap.constOfIsEmpty ℝ _ (Fin 0) 1)
        (hq : d + q = q), Manifold.wedgeAt (wedgeForm d L) θ (z ∘ Fin.cast hq) = θ z := by
      intro d L hd hL hq
      subst hd
      rw [hL, Manifold.LocalCohomology.wedgeAt_degree_zero]
      simp
      rfl
    convert h using 2
    rw [hw _ _ hB₁ (wedgeForm_ones hone hy)]
    exact ((congrArg (fun d => (-1 : ℝ) ^ ((∑ w, V.coeffDegree (τ w)) * d) * θ z) hB₁).trans
      (by simp)).symm
  let Λ := baseProduct (wedgeForm (degreeSum B) B) (ContinuousLinearMap.id ℝ _)
    (v ∘ Fin.cast hdd)
  obtain ⟨a, ha⟩ := exists_coefficients (EuclideanSpace.basisFun (Fin n) ℝ).toBasis Λ
  set e := fun i : Fin d → Fin n => ⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∘ i
  set g := fun i u => limUnder (𝓝[>] (0 : ℝ)) fun t => faceIntegrandWith η Pj y (e i) t u
  have hlim : ∀ u ∈ relativeDomain (n := n) (k' := k') (boundaryCount G l'),
      (limUnder (𝓝[>] (0 : ℝ)) fun t => faceIntegrandWith η' Pj' y v t u) =
        (-1) ^ ((∑ w, V.coeffDegree (τ w)) * Q) *
          ∑ i, a i * g i (configurationCast n k' hc u) := by
    intro u hu
    obtain ⟨h1, h2⟩ := exists_tendsto_fieldless hincl hη₁ hl' hj'.1 y hu
    obtain ⟨θ, hθ⟩ := h1 d
    have hcast : ∀ {a b : ℕ} (h : a = b) (u : ConfigurationVector n k' a),
        u ∈ relativeDomain (n := n) (k' := k') a →
          configurationCast n k' h u ∈ relativeDomain (n := n) (k' := k') b := by
      intro a b h u hu
      subst h
      exact hu
    have hu₁ := hcast hc u hu
    have hval : ∀ i, θ (e i) = g i (configurationCast n k' hc u) := fun i => by
      obtain ⟨θ', h3, h4⟩ := hones (e i) _ hu₁
      have h5 := (hθ (e i)).congr fun t =>
        fieldlessIntegrand_joinsRelabel hf hblock Pj hη' y (e i) t u
      exact (tendsto_nhds_unique h5 h3).trans h4.limUnder_eq.symm
    refine (((h2 v).2 _ hdd θ hθ).limUnder_eq).trans ?_
    refine congrArg₂ (· * ·)
      (congrArg (fun d => (-1 : ℝ) ^ ((∑ w, V.coeffDegree (τ w)) * d)) hBQ) ?_
    refine Eq.trans ?_ ((ha θ).trans (Finset.sum_congr rfl fun i _ => by rw [← hval i]))
    rfl
  have hint : ∀ i, IntegrableOn (g i) (relativeDomain (boundaryCount G l)) := fun i =>
    (faceIntegrandWith_converges hincl hη hl hPj.1 y (e i)).2
  have hφ : ∀ i, φ (e i) = relativeSign oN y (k' + boundaryCount G l) *
      ∫ u in relativeDomain (boundaryCount G l), g i u := fun i =>
    variedFaceForm_apply hincl hη hl hPj.1 oN hy (e i)
  have hΛ : wedgeValue (⟨d, φ⟩ :: B) v = (-1) ^ (d * Q) * Λ φ := by
    rw [← List.append_nil B, ← List.singleton_append, wedgeValue_move_block, List.append_nil,
      ← hBQ]
    rw [show degreeSum [(⟨d, φ⟩ : HomForm _)] = d from Nat.add_zero _,
      wedgeValue_congr_cast _ hdd, ← wedgeForm_apply,
      wedgeForm_append B [⟨_, φ⟩] rfl (Nat.add_zero _), wedgeForm_singleton]
    rfl
  rw [hΛ, ha φ, setIntegral_congr_fun hm hlim, integral_const_mul]
  simp only [show ∀ i, φ (⇑(EuclideanSpace.basisFun (Fin n) ℝ).toBasis ∘ i) = _ from hφ]
  rw [integral_relativeDomain_cast hc fun u => ∑ i, a i * g i u,
    integral_finsetSum _ fun i _ => (hint i).const_mul (a i), hc]
  simp only [integral_const_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h2 : ((-1 : ℝ) ^ (d * Q)) * (-1) ^ (d * Q) = 1 := by
    rw [← mul_pow]
    simp
  rw [pow_add]
  linear_combination -((-1 : ℝ) ^ ((∑ w, V.coeffDegree (τ w)) * Q) *
    relativeSign oN y (k' + boundaryCount G l) *
      (a i * ∫ u in relativeDomain (boundaryCount G l), g i u)) * h2

end Varied

include hf hblock hincl heta hl hl' hone hPj

/-- **The form of a face is the sign of the fields times the face without fields times the
fields.** -/
theorem boundaryFaceForm_joinsRelabel (oN : Manifold.Orientation (𝓡 n) P.N) (y : P.N) :
    (show EuclideanSpace ℝ (Fin n)
        [⋀^Fin (boundaryFaceDegree V G l' τ (joinsRelabel V hf hblock τ Pj))]→L[ℝ] ℝ from
      boundaryFaceForm V G l' τ (joinsRelabel V hf hblock τ Pj) oN inA y) =
      signValue (fieldExponent (fieldData G l') +
          ((((fieldData G l').map Prod.fst).sum : ℕ) : ℤ) *
            (boundaryFaceDegree V G l τ Pj : ℤ)).negOnePow •
        wedgeForm (boundaryFaceDegree V G l' τ (joinsRelabel V hf hblock τ Pj))
          (⟨boundaryFaceDegree V G l τ Pj, (show EuclideanSpace ℝ (Fin n)
              [⋀^Fin (boundaryFaceDegree V G l τ Pj)]→L[ℝ] ℝ from
              boundaryFaceForm V G l τ Pj oN inA y)⟩ ::
            (List.finRange (boundaryCount G l')).map fun b =>
              boundaryForm (G := G) ((boundaryPositions G l').get b) y) := by
  classical
  set Pj' := joinsRelabel V hf hblock τ Pj
  set B := (List.finRange (boundaryCount G l')).map fun b =>
    boundaryForm (G := G) ((boundaryPositions G l').get b) y
  set Q := ((fieldData G l').map Prod.fst).sum with hQ
  set c := boundaryFaceForm V G l τ Pj oN inA
  -- where the universal form is zero
  have hzero : c y = 0 → wedgeForm (boundaryFaceDegree V G l' τ Pj')
      (⟨boundaryFaceDegree V G l τ Pj, (show EuclideanSpace ℝ (Fin n)
        [⋀^Fin (boundaryFaceDegree V G l τ Pj)]→L[ℝ] ℝ from c y)⟩ :: B) = 0 := fun h0 => by
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [wedgeForm_apply, h0]
    exact _root_.BVBFV.wedgeValue_eq_zero_of_mem List.mem_cons_self v
  by_cases hy : y ∈ (bif inA then G.aPart else G.aPartᶜ)
  swap
  · rw [hzero (if_neg fun h => hy h.1), smul_zero]
    exact if_neg fun h => hy h.1
  have hc : boundaryCount G l' = boundaryCount G l := boundaryCount_relabel hf
  set Nf := k' * (n + 1) + boundaryCount G l * n
  set R := (∑ v, V.coeffDegree (τ v)) + internalEdgeCount V G τ l Pj * n
  have hQ₁ : ((fieldData G l).map Prod.fst).sum = 0 := List.sum_eq_zero fun a ha => by
    obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ha
    exact fieldData_fst_eq_zero hone hy p hp
  have hdeg : internalDegree V G τ l Pj = R := by
    rw [internalDegree_eq_add, hQ₁, Nat.zero_add]
  have hdeg' : internalDegree V G τ l' Pj' = Q + R := by
    rw [internalDegree_eq_add, internalEdgeCount_joinsRelabel]
  have hd : boundaryFaceDegree V G l τ Pj = R - Nf := by rw [boundaryFaceDegree, hdeg]
  have hd' : boundaryFaceDegree V G l' τ Pj' = Q + R - Nf := by
    rw [boundaryFaceDegree, hdeg', hc]
  by_cases hfull : Nf ≤ Q + R
  swap
  · rw [hzero (if_neg fun h => hfull (le_trans h.2 (by rw [hdeg]; omega))), smul_zero]
    exact if_neg fun h => hfull (le_of_le_of_eq (le_of_eq_of_le (by rw [hc]) h.2) hdeg')
  have hj' : IsCollapsedGraph V G τ l' inA Pj' := (isCollapsedGraph_joinsRelabel hf hblock Pj inA).2
    hPj
  obtain ⟨Γ', pos', hΓ'⟩ := exists_faceGraph (η := fun _ => ⟨n, G.eta⟩) (fun _ => heta) hl' hj'.1
  refine (boundaryFaceForm_eq hincl hΓ' oN inA y y).trans ?_
  rw [if_pos (by rw [hc, hdeg']; exact hfull)]
  by_cases hR : Nf ≤ R
  swap
  · rw [variedFaceForm_eq_zero_of_lt hincl (η' := fun _ => ⟨n, G.eta⟩) (fun _ => heta) hl' hj'.1
        (show boundaryFaceDegree V G l' τ Pj' < Q by omega) oN y,
      hzero (if_neg fun h => hR (hdeg ▸ h.2)), smul_zero, smul_zero]
    rfl
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph (η := fun _ => ⟨n, G.eta⟩) (fun _ => heta) hl hPj.1
  have hcφ : (show EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G l τ Pj)]→L[ℝ] ℝ
      from c y) = signValue (sortingSign (actionOrder V G τ l
        (collapsedRank V G τ l Pj HalfEdge.position)) * internalParity V G l τ Pj y) •
        (show EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G l τ Pj)]→L[ℝ] ℝ from
          variedFaceForm (fun _ => ⟨n, G.eta⟩) Pj oN inA (boundaryFaceDegree V G l τ Pj) y) := by
    refine (boundaryFaceForm_eq hincl hΓ oN inA y y).trans ?_
    rw [if_pos (by rw [hdeg]; exact hR)]
    rfl
  refine (congrArg (_ • ·) (variedFaceForm_joinsRelabel hf hblock hincl hl hl' hone hPj
    (η := fun _ => ⟨n, G.eta⟩) (η' := fun _ => ⟨n, G.eta⟩) (fun _ => heta) (fun _ => rfl)
    (d := boundaryFaceDegree V G l τ Pj) (show Q + boundaryFaceDegree V G l τ Pj =
      boundaryFaceDegree V G l' τ Pj' by omega) oN y)).trans ?_
  refine (smul_smul (α := EuclideanSpace ℝ (Fin n)
    [⋀^Fin (boundaryFaceDegree V G l' τ Pj')]→L[ℝ] ℝ) _ _ _).trans ?_
  refine ContinuousAlternatingMap.ext fun v => ?_
  rw [ContinuousAlternatingMap.smul_apply, ContinuousAlternatingMap.smul_apply,
    wedgeForm_apply, wedgeForm_apply, hcφ]
  conv_rhs => rw [← List.nil_append (_ :: B), wedgeValue_smul, List.nil_append]
  rw [smul_eq_mul, smul_eq_mul, ← mul_assoc]
  refine congrArg (· * wedgeValue _ v) ?_
  rw [actionOrder_collapsedRank_joinsRelabel hf hblock Pj, internalParity_eq_negOnePow,
    internalParity_eq_negOnePow, fieldExponent_eq_zero (fieldData_fst_eq_zero hone hy), add_zero,
    sum_snd_fieldData hf hblock hone hy, ← hQ]
  rw [← signValue_negOnePow]
  simp only [signValue, ← Int.cast_mul, ← Units.val_mul]
  refine congrArg (fun u : ℤˣ => ((u : ℤ) : ℝ)) ?_
  rw [mul_comm (sortingSign _), mul_comm (sortingSign _), mul_assoc]
  rw [mul_comm (sortingSign _), ← mul_assoc, ← mul_assoc]
  congr 1
  rw [← Int.negOnePow_add, ← Int.negOnePow_add, Int.negOnePow_eq_iff]
  refine ⟨0, ?_⟩
  push_cast
  ring

end Form

end QuantisationTheory.BVBFV
