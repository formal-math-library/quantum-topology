/-
Collapses of lists of composite fields of given words.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Plugging.FaceForm
import Canon.Lemmas.QuantisationTheory.BVBFV.ResidualImage
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree
import Canon.FieldTheoryResults.BVBFV.StateSpace

/-!
# Collapses on composite fields of given words

The subgraphs collapsing on composite fields depend only on their words.  The form of a face is
the sign of the degrees times the universal form of the face on constant fields times the fields.

## Main definitions

* `QuantisationTheory.BVBFV.fieldsRelabel`: the correspondence for fields of the same words.

## Main results

* `QuantisationTheory.BVBFV.boundaryFaceForm_mem_sideForms`: forms of faces are smooth on the part.
* `QuantisationTheory.BVBFV.boundaryFaceForm_fields`: **the form of a face on given fields.**

This file contains lemmas and auxiliary definitions only.
-/

open Module Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV FieldTheoryResults.BVBFV

section Lists

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N] {ι : Type} {G : GaugeData n M N}
  {S : List (G.variables ι).Point} {inA : Bool}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- What the boundary vertices read of a list on a part is read of the list. -/
theorem map_boundaryPositions {α : Type*} (hS : IsOnPart G inA S)
    (F : (G.variables ι).Point → α) :
    (List.finRange (boundaryCount G S)).map (fun b => F (S.get ((boundaryPositions G S).get b))) =
      S.map F := by
  have h : (boundaryPositions G S).map (fun a => F (S.get a)) = S.map F := by
    rw [boundaryPositions_of_isOnPart hS]
    conv_rhs => rw [← List.map_get_finRange S, List.map_map]
    rfl
  rw [← h]
  conv_rhs => rw [← List.map_get_finRange (boundaryPositions G S), List.map_map]
  rfl

variable {a : ℕ} (c : Fin a → WordKind ι) (hside : ∀ x, (c x).1 = inA)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hside in
/-- Fields of words of one part are on it. -/
theorem isOnPart_variableList (q : Fin a → ℕ)
    (β : ∀ x, KindForms n N G.aPart ((c x).inDegree (q x))) :
    IsOnPart G inA (variableList [] (fun x => (c x).inDegree (q x)) β) := by
  intro z hz
  obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hz
  exact ⟨(c x).2.1, congrArg (fun b => some (b, (c x).2.1)) (hside x)⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Lists of fields have the lengths of their families. -/
theorem length_variableList (q q' : Fin a → ℕ)
    (β : ∀ x, KindForms n N G.aPart ((c x).inDegree (q x)))
    (β' : ∀ x, KindForms n N G.aPart ((c x).inDegree (q' x))) :
    (variableList (ρ := G.Res) (deg := G.deg) [] (fun x => (c x).inDegree (q x)) β).length =
      (variableList (ρ := G.Res) (deg := G.deg) [] (fun x => (c x).inDegree (q' x)) β').length := by
  simp [variableList]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
include hside in
/-- The boundary vertices of two lists of fields of the same words correspond. -/
theorem boundaryPositions_variableList (q q' : Fin a → ℕ)
    (β : ∀ x, KindForms n N G.aPart ((c x).inDegree (q x)))
    (β' : ∀ x, KindForms n N G.aPart ((c x).inDegree (q' x))) :
    boundaryPositions G (variableList [] (fun x => (c x).inDegree (q' x)) β') =
      (boundaryPositions G (variableList [] (fun x => (c x).inDegree (q x)) β)).map
        (Fin.cast (length_variableList c q q' β β')) := by
  rw [boundaryPositions_of_isOnPart (isOnPart_variableList c hside q β),
    boundaryPositions_of_isOnPart (isOnPart_variableList c hside q' β')]
  exact List.ext_getElem (by simp [variableList]) fun i _ _ => by simp

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Corresponding boundary vertices have the same words. -/
theorem block_variableList (q q' : Fin a → ℕ)
    (β : ∀ x, KindForms n N G.aPart ((c x).inDegree (q x)))
    (β' : ∀ x, KindForms n N G.aPart ((c x).inDegree (q' x)))
    (i : Fin (variableList (ρ := G.Res) (deg := G.deg) [] (fun x => (c x).inDegree (q x))
      β).length) :
    CompositeIndex.block?
        ((variableList (ρ := G.Res) (deg := G.deg) [] (fun x => (c x).inDegree (q' x)) β').get
          (Fin.cast (length_variableList c q q' β β') i)).1 =
      CompositeIndex.block?
        ((variableList (ρ := G.Res) (deg := G.deg) [] (fun x => (c x).inDegree (q x)) β).get i).1 :=
  by
  show CompositeIndex.block? (List.get (List.ofFn (α := (G.variables ι).Point) (n := a) _) _).1 =
    CompositeIndex.block? (List.get (List.ofFn (α := (G.variables ι).Point) (n := a) _) _).1
  erw [List.get_ofFn, List.get_ofFn]
  rfl

variable (V : Interaction n M ι)

/-- The correspondence of the subgraphs on two lists of fields of the same words. -/
def fieldsRelabel (q q' : Fin a → ℕ)
    (β : ∀ x, KindForms n N G.aPart ((c x).inDegree (q x)))
    (β' : ∀ x, KindForms n N G.aPart ((c x).inDegree (q' x)))
    {k : ℕ} (τ : Fin k → V.Monomial) :
    (HalfEdge V G τ (variableList [] (fun x => (c x).inDegree (q x)) β) →
        Option (HalfEdge V G τ (variableList [] (fun x => (c x).inDegree (q x)) β))) ≃
      (HalfEdge V G τ (variableList [] (fun x => (c x).inDegree (q' x)) β') →
        Option (HalfEdge V G τ (variableList [] (fun x => (c x).inDegree (q' x)) β'))) :=
  joinsRelabel V (boundaryPositions_variableList c hside q q' β β')
    (block_variableList c q q' β β') τ

variable {l l' : List (G.variables ι).Point} {f : Fin l.length → Fin l'.length}
  (hf : boundaryPositions G l' = (boundaryPositions G l).map f)
  (hblock : ∀ a, CompositeIndex.block? (l'.get (f a)).1 = CompositeIndex.block? (l.get a).1)
  {V} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  (P : HalfEdge V G τ l → Option (HalfEdge V G τ l))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The constants of corresponding collapses agree. -/
theorem collapseScalar_joinsRelabel (inA : Bool) :
    collapseScalar V G inA τ l' (joinsRelabel V hf hblock τ P) =
      collapseScalar V G inA τ l P := by
  have hc := boundaryCount_relabel hf
  have hext : ((externalInsertions V G τ l' (joinsRelabel V hf hblock τ P)).map
      fun h => fieldDegree n h.field) =
      (externalInsertions V G τ l P).map fun h => fieldDegree n h.field := by
    rw [externalInsertions_joinsRelabel hf hblock, List.map_map]
    exact List.map_congr_left fun h _ => congrArg _ (field_relabel hf hblock h)
  have hsum : ∑ b, ((blockAt G l' b).2.length : ℤ) = ∑ b, ((blockAt G l b).2.length : ℤ) :=
    (Fintype.sum_equiv (finCongr hc.symm) _ _
      fun b => by rw [finCongr_apply, blockAt_relabel hf hblock]).symm
  have hprod : ∏ b, blockConstant n (blockAt G l' b).1 (blockAt G l' b).2.length =
      ∏ b, blockConstant n (blockAt G l b).1 (blockAt G l b).2.length :=
    (Fintype.prod_equiv (finCongr hc.symm) _ _
      fun b => by rw [finCongr_apply, blockAt_relabel hf hblock]).symm
  simp only [collapseScalar, hext, hsum, hprod, internalEdgeCount_joinsRelabel,
    externalWord_joinsRelabel, hc]

/-- A function constant on a clopen part and zero off it is a smooth form. -/
theorem isSmoothForm_indicator {s : Set N} (hs : IsClopen s) :
    Manifold.IsSmoothForm (𝓡 n) fun y : N => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 n) y) (Fin 0) (s.indicator (fun _ => (1 : ℝ)) y) := by
  refine (Manifold.isSmoothForm_constOfIsEmpty_iff _).2 fun y => ?_
  by_cases hy : y ∈ s
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.isOpen.mem_nhds hy) fun z hz => Set.indicator_of_mem hz _)
  · exact contMDiffAt_const.congr_of_eventuallyEq
      (Filter.eventually_of_mem (hs.isClosed.isOpen_compl.mem_nhds hy)
        fun z hz => Set.indicator_of_notMem hz _)

end Lists

section Face

variable {n : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  (hincl : G.incl = P.incl) (heta : IsSmoothOnTwoPoints P G.eta) {inA : Bool}
  (oN : Manifold.Orientation (𝓡 n) P.N)

include hincl heta

/-- **The form of a face is smooth on its part and vanishes off it.** -/
theorem boundaryFaceForm_mem_sideForms (hpart : IsClopen G.aPart)
    {S : List (G.variables ι).Point} (hS : IsOnPart G inA S)
    {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)} (hQ : IsJoining V G τ S Q) :
    boundaryFaceForm V G S τ Q oN inA ∈
      sideForms n P.N (bif inA then G.aPart else G.aPartᶜ) (boundaryFaceDegree V G S τ Q) := by
  obtain ⟨Γ, pos, hΓ⟩ := exists_faceGraph (η := fun _ => ⟨n, G.eta⟩) (fun _ => heta) hS hQ
  rcases isEmpty_or_nonempty P.N with hN | ⟨⟨y₁⟩⟩
  · exact ⟨fun y => isEmptyElim y, fun y => isEmptyElim y⟩
  rw [funext fun y => boundaryFaceForm_eq hincl hΓ oN inA y y₁]
  exact Submodule.smul_mem _ _
    (variedFaceForm_mem_sideForms hincl (fun _ => heta) hS hQ oN hpart _)

variable {a : ℕ} (c : Fin a → WordKind ι) (hside : ∀ x, (c x).1 = inA)
  (one : ∀ x, KindForms n P.N G.aPart ((c x).inDegree 0))
  (hone : ∀ x, ∀ y ∈ (bif inA then G.aPart else G.aPartᶜ), (one x).1 y =
    ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) 1)
  {Pj : HalfEdge V G τ (variableList [] (fun x => (c x).inDegree 0) one) →
    Option (HalfEdge V G τ (variableList [] (fun x => (c x).inDegree 0) one))}
  (hPj : IsCollapsedGraph V G τ (variableList [] (fun x => (c x).inDegree 0) one) inA Pj)

include hone hPj

/-- **The form of a face on given fields**: the sign of their degrees times the form of the face
on constant fields times the fields. -/
theorem boundaryFaceForm_fields (q : Fin a → ℕ)
    (β : ∀ x, KindForms n P.N G.aPart ((c x).inDegree (q x))) (y : P.N) :
    (show EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G
        (variableList [] (fun x => (c x).inDegree (q x)) β) τ
        (fieldsRelabel c hside V (fun _ => 0) q one β τ Pj))]→L[ℝ] ℝ from
      boundaryFaceForm V G (variableList [] (fun x => (c x).inDegree (q x)) β) τ
        (fieldsRelabel c hside V (fun _ => 0) q one β τ Pj) oN inA y) =
      signValue (fieldExponent (List.ofFn fun x =>
          (q x, compositeDegree n (c x).1 (c x).2.1.length - (q x : ℤ))) +
        ((∑ x, q x : ℕ) : ℤ) * (boundaryFaceDegree V G
          (variableList [] (fun x => (c x).inDegree 0) one) τ Pj : ℤ)).negOnePow •
      wedgeForm _ ((⟨boundaryFaceDegree V G (variableList [] (fun x => (c x).inDegree 0) one) τ Pj,
          (show EuclideanSpace ℝ (Fin n) [⋀^Fin (boundaryFaceDegree V G
              (variableList [] (fun x => (c x).inDegree 0) one) τ Pj)]→L[ℝ] ℝ from
            boundaryFaceForm V G (variableList [] (fun x => (c x).inDegree 0) one) τ Pj
              oN inA y)⟩ : HomForm (EuclideanSpace ℝ (Fin n))) ::
        List.ofFn fun x => (⟨q x, (β x).1 y⟩ : HomForm (EuclideanSpace ℝ (Fin n)))) := by
  have h₁ := isOnPart_variableList c hside (fun _ => 0) one
  have h₂ := isOnPart_variableList c hside q β
  have hone' : ∀ b, ∀ z ∈ (bif inA then G.aPart else G.aPartᶜ),
      boundaryForm (G := G) ((boundaryPositions G
          (variableList [] (fun x => (c x).inDegree 0) one)).get b) z =
        ⟨0, ContinuousAlternatingMap.constOfIsEmpty ℝ (EuclideanSpace ℝ (Fin n)) (Fin 0) 1⟩ := by
    intro b z hz
    obtain ⟨x, hx⟩ := List.mem_ofFn.1 (List.get_mem _ ((boundaryPositions G
      (variableList [] (fun x => (c x).inDegree 0) one)).get b))
    refine Eq.trans ?_ (congrArg (Sigma.mk 0) (hone x z hz))
    rw [boundaryForm]
    erw [← hx]
  have hdata : fieldData G (variableList [] (fun x => (c x).inDegree (q x)) β) =
      List.ofFn fun x => (q x, compositeDegree n (c x).1 (c x).2.1.length - (q x : ℤ)) :=
    (map_boundaryPositions h₂ fun z =>
      (variableFormDegree G z.1, (G.variables ι).degree z.1)).trans (List.map_ofFn ..)
  have hforms : ((List.finRange (boundaryCount G (variableList [] (fun x => (c x).inDegree (q x))
        β))).map fun b => boundaryForm (G := G) ((boundaryPositions G
          (variableList [] (fun x => (c x).inDegree (q x)) β)).get b) y) =
      List.ofFn fun x => (⟨q x, (β x).1 y⟩ : HomForm (EuclideanSpace ℝ (Fin n))) :=
    (map_boundaryPositions h₂ fun z => boundaryForm (G := G) (l := [z]) 0 y).trans
      (List.map_ofFn ..)
  refine (boundaryFaceForm_joinsRelabel _ _ hincl heta h₁ h₂ hone' hPj oN y).trans ?_
  rw [hdata, hforms, List.map_ofFn, List.sum_ofFn]
  rfl

omit hincl heta hone hPj in
/-- The degree of a face on given fields, when there are enough vectors. -/
theorem boundaryFaceDegree_fields
    (hR : k' * (n + 1) + boundaryCount G (variableList [] (fun x => (c x).inDegree 0) one) * n ≤
      internalDegree V G τ (variableList [] (fun x => (c x).inDegree 0) one) Pj)
    (q : Fin a → ℕ) (β : ∀ x, KindForms n P.N G.aPart ((c x).inDegree (q x))) :
    boundaryFaceDegree V G (variableList [] (fun x => (c x).inDegree (q x)) β) τ
        (fieldsRelabel c hside V (fun _ => 0) q one β τ Pj) =
      boundaryFaceDegree V G (variableList [] (fun x => (c x).inDegree 0) one) τ Pj + ∑ x, q x := by
  have h₁ := internalDegree_eq_add τ Pj
  have h₂ := internalDegree_eq_add τ (fieldsRelabel c hside V (fun _ => 0) q one β τ Pj)
  have hQ : ∀ (r : Fin a → ℕ) (γ : ∀ x, KindForms n P.N G.aPart ((c x).inDegree (r x))),
      ((fieldData G (variableList [] (fun x => (c x).inDegree (r x)) γ)).map Prod.fst).sum =
        ∑ x, r x := fun r γ => by
    refine ((congrArg (fun L => (List.map Prod.fst L).sum)
      (map_boundaryPositions (isOnPart_variableList c hside r γ) fun z =>
        (variableFormDegree G z.1, (G.variables ι).degree z.1))).trans ?_)
    rw [variableList, List.map_nil, List.nil_append, List.map_ofFn, List.map_ofFn, List.sum_ofFn]
    rfl
  rw [hQ, Finset.sum_const_zero, Nat.zero_add] at h₁
  rw [hQ] at h₂
  have h₃ : boundaryCount G (variableList [] (fun x => (c x).inDegree (q x)) β) =
      boundaryCount G (variableList [] (fun x => (c x).inDegree 0) one) :=
    boundaryCount_relabel (boundaryPositions_variableList c hside (fun _ => 0) q one β)
  have h₄ : internalEdgeCount V G τ (variableList [] (fun x => (c x).inDegree (q x)) β)
      (fieldsRelabel c hside V (fun _ => 0) q one β τ Pj) =
      internalEdgeCount V G τ (variableList [] (fun x => (c x).inDegree 0) one) Pj :=
    internalEdgeCount_joinsRelabel _ _ Pj
  unfold boundaryFaceDegree
  rw [h₂, h₃, h₄]
  omega

end Face

end QuantisationTheory.BVBFV

end
