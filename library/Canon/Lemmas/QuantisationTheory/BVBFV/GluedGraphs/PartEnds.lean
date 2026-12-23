/-
The ends of a graph divided between two parts of a manifold.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossedGraphs

/-!
# The ends of a graph divided between two parts

The bulk vertices and the variables of a graph are those of two parts, with monomials, residual
coordinates and words corresponding.  The ends are then those of both parts, and crossed pairings
are pairings of both with crossing pairs having their `B` in the first part.

## Main definitions

* `QuantisationTheory.BVBFV.PartSplit`: the correspondence.
* `QuantisationTheory.BVBFV.PartSplit.endEquiv`: the ends.

## Main results

* `QuantisationTheory.BVBFV.PartSplit.isCrossedPairing_iff`: crossed pairings are pairings of both.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open Function
open _root_.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {M₁ : Type} [TopologicalSpace M₁] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  {N₁ : Type} [TopologicalSpace N₁] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₁]
  [IsManifold (𝓡 n) ∞ N₁]
  {M₂ : Type} [TopologicalSpace M₂] [ChartedSpace (EuclideanHalfSpace (n + 1)) M₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂]
  {N₂ : Type} [TopologicalSpace N₂] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N₂]
  [IsManifold (𝓡 n) ∞ N₂]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {V₁ : Interaction n M₁ ι}
  {G₁ : GaugeData n M₁ N₁} {V₂ : Interaction n M₂ ι} {G₂ : GaugeData n M₂ N₂}

variable (ι) in
/-- An index of a part among those of the whole, its residual coordinate renamed by `f`. -/
def partIndex {R R' : Type} (f : R → R') : CompositeIndex ι R → CompositeIndex ι R' :=
  Sum.map (fun x => (x.1, x.2.1, f x.2.2)) id

/-- The vertices and variables of a graph divided between two parts. -/
structure PartSplit {K K₁ K₂ : ℕ} (side : G.Res → Bool) (τ : Fin K → V.Monomial)
    (l : List (G.variables ι).Point) (τ₁ : Fin K₁ → V₁.Monomial) (a : List (G₁.variables ι).Point)
    (τ₂ : Fin K₂ → V₂.Monomial) (c : List (G₂.variables ι).Point) where
  /-- The bulk vertices. -/
  bulk : Fin K₁ ⊕ Fin K₂ ≃ Fin K
  /-- The monomials of the first part. -/
  arity_fst : ∀ v, V.arity (τ (bulk (Sum.inl v))) = V₁.arity (τ₁ v)
  /-- Their fields. -/
  field_fst : ∀ v p, V.field (τ (bulk (Sum.inl v))) (Fin.cast (arity_fst v).symm p) =
    V₁.field (τ₁ v) p
  /-- The monomials of the second part. -/
  arity_snd : ∀ v, V.arity (τ (bulk (Sum.inr v))) = V₂.arity (τ₂ v)
  /-- Their fields. -/
  field_snd : ∀ v p, V.field (τ (bulk (Sum.inr v))) (Fin.cast (arity_snd v).symm p) =
    V₂.field (τ₂ v) p
  /-- The residual coordinates of the first part. -/
  resFst : G₁.Res → G.Res
  /-- They are of the first part. -/
  side_fst : ∀ r, side (resFst r) = false
  /-- The residual coordinates of the second part. -/
  resSnd : G₂.Res → G.Res
  /-- They are of the second part. -/
  side_snd : ∀ r, side (resSnd r) = true
  /-- The positions of the variables of the first part. -/
  posFst : Fin a.length → Fin l.length
  /-- In order. -/
  strictMono_fst : StrictMono posFst
  /-- The positions of the variables of the second part. -/
  posSnd : Fin c.length → Fin l.length
  /-- In order. -/
  strictMono_snd : StrictMono posSnd
  /-- Every variable is of one part. -/
  bijective : Bijective (Sum.elim posFst posSnd)
  /-- The indices of the first part. -/
  index_fst : ∀ j, (l.get (posFst j)).1 = partIndex ι resFst (a.get j).1
  /-- The indices of the second part. -/
  index_snd : ∀ j, (l.get (posSnd j)).1 = partIndex ι resSnd (c.get j).1

/-- A renamed index is a word as before. -/
theorem block_partIndex {R R' : Type} (f : R → R') (x : CompositeIndex ι R) :
    CompositeIndex.block? (partIndex ι f x) = CompositeIndex.block? x := by
  rcases x with ⟨_, _, _⟩ | _ <;> rfl

/-- A renamed residual index attaches to the same field. -/
theorem residualEndField_partIndex {R R' : Type} (f : R → R') (x : CompositeIndex ι R) :
    residualEndField (partIndex ι f x) = residualEndField x := by
  rcases x with ⟨_, _, _⟩ | _ <;> rfl

/-- Families of finite sets of the sizes of a divided family form that family. -/
def splitFibres {α β γ : Type} (e : α ⊕ β ≃ γ) {p : α → ℕ} {q : β → ℕ} {r : γ → ℕ}
    (hp : ∀ a, r (e (Sum.inl a)) = p a) (hq : ∀ b, r (e (Sum.inr b)) = q b) :
    (Σ a, Fin (p a)) ⊕ (Σ b, Fin (q b)) ≃ Σ c, Fin (r c) :=
  ((Equiv.sumSigmaDistrib fun u => Fin (r (e u))).trans (Equiv.sumCongr
      (Equiv.sigmaCongrRight fun a => finCongr (hp a))
      (Equiv.sigmaCongrRight fun b => finCongr (hq b)))).symm.trans
    (Equiv.sigmaCongrLeft (β := fun c => Fin (r c)) e)

/-- The positions that a test keeps. -/
def filterEquiv {k : ℕ} (q : Fin k → Bool) :
    Fin ((List.finRange k).filter q).length ≃ {x : Fin k // q x = true} :=
  (List.Nodup.getEquiv _ ((List.nodup_finRange _).filter q)).trans
    (Equiv.subtypeEquivRight fun x => by simp)

/-- The position of a kept one. -/
theorem get_filterEquiv_symm {k : ℕ} (q : Fin k → Bool) (x : {x : Fin k // q x = true}) :
    ((List.finRange k).filter q).get ((filterEquiv q).symm x) = x.1 :=
  congrArg Subtype.val ((filterEquiv q).apply_symm_apply x)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Two insertions at bulk vertices may be paired when the vertices differ. -/
theorem endOk_inl_inl {k : ℕ} {τ : Fin k → V.Monomial} {l : List (G.variables ι).Point}
    (g g' : Σ v : Fin k, Fin (V.arity (τ v))) :
    endOk (Sum.inl (Sum.inl g) : GraphEnd V G τ l) (Sum.inl (Sum.inl g')) ↔ g.1 ≠ g'.1 :=
  ⟨fun h => h g g' rfl rfl, fun h a b ea eb => by cases ea; cases eb; exact h⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The boundary variables are listed in order. -/
theorem strictMono_boundaryPositions (G : GaugeData n M N) (l : List (G.variables ι).Point) :
    StrictMono (boundaryPositions G l).get :=
  ((List.pairwise_lt_finRange _).filter _).sortedLT.strictMono_get

namespace PartSplit

variable {K K₁ K₂ : ℕ} {side : G.Res → Bool} {τ : Fin K → V.Monomial}
  {l : List (G.variables ι).Point} {τ₁ : Fin K₁ → V₁.Monomial} {a : List (G₁.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (G₂.variables ι).Point}
  (S : PartSplit side τ l τ₁ a τ₂ c)

/-- The positions of the variables of both parts. -/
def position : Fin a.length ⊕ Fin c.length ≃ Fin l.length :=
  Equiv.ofBijective _ S.bijective

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The variables of the parts are words as in the whole list. -/
theorem block_position (z : Fin a.length ⊕ Fin c.length) :
    CompositeIndex.block? (l.get (S.position z)).1 =
      Sum.elim (fun j => CompositeIndex.block? (a.get j).1)
        (fun j => CompositeIndex.block? (c.get j).1) z := by
  rcases z with j | j
  · exact (congrArg _ (S.index_fst j)).trans (block_partIndex _ _)
  · exact (congrArg _ (S.index_snd j)).trans (block_partIndex _ _)

/-- The boundary vertices. -/
def boundary : Fin (boundaryCount G₁ a) ⊕ Fin (boundaryCount G₂ c) ≃ Fin (boundaryCount G l) :=
  by
  classical
  exact ((Equiv.sumCongr (filterEquiv _) (filterEquiv _)).trans
    (Equiv.subtypeSum (p := fun z => (Sum.elim (fun j => CompositeIndex.block? (a.get j).1)
      (fun j => CompositeIndex.block? (c.get j).1) z).isSome = true)).symm).trans
    ((S.position.subtypeEquiv fun z => by rw [S.block_position]).trans (filterEquiv _).symm)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Their positions. -/
theorem get_boundaryPositions_boundary (b : Fin (boundaryCount G₁ a) ⊕ Fin (boundaryCount G₂ c)) :
    (boundaryPositions G l).get (S.boundary b) =
      Sum.elim (fun j => S.posFst ((boundaryPositions G₁ a).get j))
        (fun j => S.posSnd ((boundaryPositions G₂ c).get j)) b :=
  by
  classical
  rcases b with b | b <;> exact get_filterEquiv_symm _ _

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Their words. -/
theorem blockAt_boundary (b : Fin (boundaryCount G₁ a) ⊕ Fin (boundaryCount G₂ c)) :
    blockAt G l (S.boundary b) = Sum.elim (blockAt G₁ a) (blockAt G₂ c) b := by
  unfold blockAt
  rw [S.get_boundaryPositions_boundary]
  rcases b with b | b
  · exact congrArg (fun o => o.getD (true, []))
      ((congrArg _ (S.index_fst _)).trans (block_partIndex _ _))
  · exact congrArg (fun o => o.getD (true, []))
      ((congrArg _ (S.index_snd _)).trans (block_partIndex _ _))

/-- The part of every vertex. -/
def part : Fin K ⊕ Fin (boundaryCount G l) → Bool :=
  Sum.elim (fun v => (S.bulk.symm v).isRight) fun b => (S.boundary.symm b).isRight

/-- The insertions. -/
def halfEdgeEquiv : HalfEdge V₁ G₁ τ₁ a ⊕ HalfEdge V₂ G₂ τ₂ c ≃ HalfEdge V G τ l :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr
    (splitFibres S.bulk S.arity_fst S.arity_snd)
    (splitFibres S.boundary
      (fun b => congrArg (fun z => z.2.length) (S.blockAt_boundary (Sum.inl b)))
      fun b => congrArg (fun z => z.2.length) (S.blockAt_boundary (Sum.inr b))))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Their fields. -/
theorem field_halfEdgeEquiv (h : HalfEdge V₁ G₁ τ₁ a ⊕ HalfEdge V₂ G₂ τ₂ c) :
    (S.halfEdgeEquiv h).field = Sum.elim HalfEdge.field HalfEdge.field h :=
  by
  have key : ∀ (z z' : Bool × List ι) (ez : z' = z) (e : z.2.length = z'.2.length)
      (q : Fin z.2.length),
      (if z'.1 then Sum.inr (z'.2.get (Fin.cast e q))
        else Sum.inl (z'.2.get (Fin.cast e q)) : ι ⊕ ι) =
        if z.1 then Sum.inr (z.2.get q) else Sum.inl (z.2.get q) := by
    intro z z' ez e q
    subst ez
    rfl
  rcases h with (⟨v, p⟩ | ⟨b, p⟩) | (⟨v, p⟩ | ⟨b, p⟩)
  · exact S.field_fst v p
  · exact key _ _ (S.blockAt_boundary (Sum.inl b)) (congrArg (fun z => z.2.length)
      (S.blockAt_boundary (Sum.inl b))).symm p
  · exact S.field_snd v p
  · exact key _ _ (S.blockAt_boundary (Sum.inr b)) (congrArg (fun z => z.2.length)
      (S.blockAt_boundary (Sum.inr b))).symm p

/-- The ends. -/
def endEquiv : GraphEnd V₁ G₁ τ₁ a ⊕ GraphEnd V₂ G₂ τ₂ c ≃ GraphEnd V G τ l :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr S.halfEdgeEquiv
    ((Equiv.subtypeSum (p := fun z => Sum.elim (fun j => CompositeIndex.block? (a.get j).1)
      (fun j => CompositeIndex.block? (c.get j).1) z = none)).symm.trans
        (S.position.subtypeEquiv fun z => by rw [S.block_position])))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The fields of the ends. -/
theorem endField_endEquiv (z : GraphEnd V₁ G₁ τ₁ a ⊕ GraphEnd V₂ G₂ τ₂ c) :
    endField (S.endEquiv z) = Sum.elim endField endField z :=
  by
  rcases z with (h | r) | (h | r)
  · exact S.field_halfEdgeEquiv (Sum.inl h)
  · exact (congrArg residualEndField (S.index_fst r.1)).trans (residualEndField_partIndex _ _)
  · exact S.field_halfEdgeEquiv (Sum.inr h)
  · exact (congrArg residualEndField (S.index_snd r.1)).trans (residualEndField_partIndex _ _)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The parts of the ends. -/
theorem endPart_endEquiv (z : GraphEnd V₁ G₁ τ₁ a ⊕ GraphEnd V₂ G₂ τ₂ c) :
    endPart side S.part (S.endEquiv z) = z.isRight :=
  by
  rcases z with ((⟨v, p⟩ | ⟨b, p⟩) | ⟨j, hj⟩) | ((⟨v, p⟩ | ⟨b, p⟩) | ⟨j, hj⟩)
  · exact congrArg Sum.isRight (S.bulk.symm_apply_apply _)
  · exact congrArg Sum.isRight (S.boundary.symm_apply_apply _)
  · show variablePart side (l.get (S.posFst j)).1 = false
    rw [S.index_fst]
    rcases (a.get j).1 with ⟨_, _, r⟩ | _
    exacts [S.side_fst r, rfl]
  · exact congrArg Sum.isRight (S.bulk.symm_apply_apply _)
  · exact congrArg Sum.isRight (S.boundary.symm_apply_apply _)
  · show variablePart side (l.get (S.posSnd j)).1 = true
    rw [S.index_snd]
    rcases hx : (c.get j).1 with ⟨_, _, r⟩ | x
    · exact S.side_snd r
    · have hj' : CompositeIndex.block? (c.get j).1 = none := hj
      rw [hx] at hj'
      cases hj'

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A residual coordinate of the first part among the ends. -/
theorem endEquiv_residual_fst (j : ResidualPosition a) :
    S.endEquiv (Sum.inl (Sum.inr j)) = Sum.inr ⟨S.posFst j.1,
      (S.block_position (Sum.inl j.1)).trans j.2⟩ :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A residual coordinate of the second part among the ends. -/
theorem endEquiv_residual_snd (j : ResidualPosition c) :
    S.endEquiv (Sum.inr (Sum.inr j)) = Sum.inr ⟨S.posSnd j.1,
      (S.block_position (Sum.inr j.1)).trans j.2⟩ :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Ends of the first part may be paired as in it. -/
theorem endOk_endEquiv_inl (u v : GraphEnd V₁ G₁ τ₁ a) :
    endOk (S.endEquiv (Sum.inl u)) (S.endEquiv (Sum.inl v)) ↔ endOk u v := by
  rcases u with (u | u) | r <;> rcases v with (v | v) | r'
  any_goals exact Iff.rfl
  · exact (endOk_inl_inl _ _).trans
      ((not_congr (S.bulk.injective.eq_iff.trans Sum.inl_injective.eq_iff)).trans
        (endOk_inl_inl u v).symm)
  all_goals
    refine iff_of_true ?_ ?_ <;> intro a b e e' <;>
      first | exact absurd e Sum.inr_ne_inl | exact absurd e' Sum.inr_ne_inl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Ends of the second part may be paired as in it. -/
theorem endOk_endEquiv_inr (u v : GraphEnd V₂ G₂ τ₂ c) :
    endOk (S.endEquiv (Sum.inr u)) (S.endEquiv (Sum.inr v)) ↔ endOk u v := by
  rcases u with (u | u) | r <;> rcases v with (v | v) | r'
  any_goals exact Iff.rfl
  · exact (endOk_inl_inl _ _).trans
      ((not_congr (S.bulk.injective.eq_iff.trans Sum.inr_injective.eq_iff)).trans
        (endOk_inl_inl u v).symm)
  all_goals
    refine iff_of_true ?_ ?_ <;> intro a b e e' <;>
      first | exact absurd e Sum.inr_ne_inl | exact absurd e' Sum.inr_ne_inl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **Crossed pairings are pairings of both parts.** -/
theorem isCrossedPairing_iff (p : GraphEnd V₁ G₁ τ₁ a ⊕ GraphEnd V₂ G₂ τ₂ c →
      GraphEnd V₁ G₁ τ₁ a ⊕ GraphEnd V₂ G₂ τ₂ c) :
    IsCrossedPairing side S.part (S.endEquiv ∘ p ∘ S.endEquiv.symm) ↔
      IsEndPairing (Sum.elim endField endField) (crossingOk endField endOk endOk) p :=
  by
  refine S.endEquiv.surjective.forall.trans (forall_congr' fun z => ?_)
  simp only [comp_apply, Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq,
    S.endField_endEquiv]
  refine and_congr_right fun _ => and_congr_right fun _ => ?_
  unfold crossedOk
  simp only [S.endPart_endEquiv]
  rcases z with u | u <;> rcases p _ with v | v
  · simpa [crossingOk] using S.endOk_endEquiv_inl u v
  · simp [crossingOk, S.endField_endEquiv, Sum.isRight_iff]
  · simp [crossingOk, S.endField_endEquiv, Sum.isRight_iff]
  · simpa [crossingOk] using S.endOk_endEquiv_inr u v

end PartSplit

end QuantisationTheory.BVBFV
