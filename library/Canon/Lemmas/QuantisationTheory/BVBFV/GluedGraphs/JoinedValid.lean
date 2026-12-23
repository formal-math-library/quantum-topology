/-
The factors of a joined graph are balanced and its crossings valid.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.BlockItems
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.FrontRestItems

/-!
# The factors and crossings of a joined graph

When the parts of a division have the degrees of the whole, the factors of the pieces and of the
joined graph are balanced and the two factors at a seam point form a valid crossing, once a pair of
residual coordinates there is written with forms of the degrees of its parameters.

## Main definitions

* `QuantisationTheory.BVBFV.IsMatchedSplit`: the parts have the degrees of the whole.
* `QuantisationTheory.BVBFV.balancedCrossing`: the crossing with such pairs.

## Main results

* `QuantisationTheory.BVBFV.isValid_balancedCrossing`
* `QuantisationTheory.BVBFV.itemSign_mul_dataSign_balancedCrossing`: the same sign as the crossings.

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff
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
  {K K₁ K₂ : ℕ} {side : G.Res → Bool} {τ : Fin K → V.Monomial}
  {l : List (G.variables ι).Point} {τ₁ : Fin K₁ → V₁.Monomial} {a : List (G₁.variables ι).Point}
  {τ₂ : Fin K₂ → V₂.Monomial} {c : List (G₂.variables ι).Point} {k : ℕ}
  (S : PartSplit side τ l τ₁ a τ₂ c)
  (D : SeamPairings (endField (V := V₁) (τ := τ₁) (l := a))
    (endField (V := V₂) (τ := τ₂) (l := c)) endOk endOk k)

/-- The two parts have the bulk vertices, residual degrees and variables of the whole. -/
structure IsMatchedSplit : Prop where
  /-- The residual degrees of the first part. -/
  res_fst : ∀ r, G.deg (S.resFst r) = G₁.deg r
  /-- Those of the second part. -/
  res_snd : ∀ r, G.deg (S.resSnd r) = G₂.deg r
  /-- The degrees of the coefficients of the first part. -/
  coeff_fst : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inl v))) = V₁.coeffDegree (τ₁ v)
  /-- Those of the second part. -/
  coeff_snd : ∀ v, V.coeffDegree (τ (S.bulk (Sum.inr v))) = V₂.coeffDegree (τ₂ v)
  /-- Degrees are at most the dimension, in the first part. -/
  deg_fst : ∀ r, G₁.deg r ≤ n + 1
  /-- And in the second. -/
  deg_snd : ∀ r, G₂.deg r ≤ n + 1
  /-- And in the whole. -/
  deg_all : ∀ r, G.deg r ≤ n + 1

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The form and the parameter of a residual coordinate have the degree of its field. -/
theorem variableFormDegree_add_degree (hdeg : ∀ r, G.deg r ≤ n + 1) {x : CompositeIndex ι G.Res}
    (hx : CompositeIndex.block? x = none) :
    (variableFormDegree G x : ℤ) + (G.variables ι).degree x =
      fieldDegree n (residualEndField x).swap := by
  rcases x with ⟨_ | _, i, r⟩ | z
  · simp only [variableFormDegree, residualEndField, cond_false, Sum.swap_inl, fieldDegree]
    rw [show (G.variables ι).degree (Sum.inl (false, i, r)) = (G.deg r : ℤ) - 2 from rfl]
    push_cast [Nat.cast_sub (hdeg r)]
    ring
  · simp only [variableFormDegree, residualEndField, cond_true, Sum.swap_inr, fieldDegree]
    rw [show (G.variables ι).degree (Sum.inl (true, i, r)) = 1 - (G.deg r : ℤ) from rfl]
    ring
  · simp [CompositeIndex.block?] at hx

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The position of a variable behind fields in front. -/
theorem behindPosition_val (inA : Bool) (i : Fin k → ι) (b : List (G.variables ι).Point)
    (j : Fin b.length) : (behindPosition inA i b j : ℕ) = k + j :=
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The degree of a variable behind fields in front. -/
theorem parameterDegree_behindPosition (inA : Bool) (i : Fin k → ι)
    (b : List (G.variables ι).Point) (j : Fin b.length) :
    parameterDegree (frontRef inA i b) (some (behindPosition inA i b j)) =
      (G.variables ι).degree (b.get j).1 := by
  simp only [parameterDegree, get_behindPosition]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A variable of the first part among all. -/
theorem parameterDegree_posFst (h : IsMatchedSplit S) (j : Fin a.length) :
    parameterDegree l (some (S.posFst j)) = (G₁.variables ι).degree (a.get j).1 ∧
      variableFormDegree G (l.get (S.posFst j)).1 = variableFormDegree G₁ (a.get j).1 :=
  ⟨(variableData_partIndex h.res_fst (S.index_fst j)).2,
    (variableData_partIndex h.res_fst (S.index_fst j)).1⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A variable of the second part among all. -/
theorem parameterDegree_posSnd (h : IsMatchedSplit S) (j : Fin c.length) :
    parameterDegree l (some (S.posSnd j)) = (G₂.variables ι).degree (c.get j).1 ∧
      variableFormDegree G (l.get (S.posSnd j)).1 = variableFormDegree G₂ (c.get j).1 :=
  ⟨(variableData_partIndex h.res_snd (S.index_snd j)).2,
    (variableData_partIndex h.res_snd (S.index_snd j)).1⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- Residual coordinates that meet with complementary forms have opposite degrees. -/
theorem parameterDegree_add_of_seam (h : IsMatchedSplit S)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree G₂ (c.get j.1).1 + variableFormDegree G₁ (a.get j'.1).1 = n)
    {r : Fin k} {j : ResidualPosition c} {j' : ResidualPosition a} (e₂ : D.end₂ r = Sum.inr j)
    (e₁ : D.end₁ r = Sum.inr j') :
    parameterDegree l (some (S.posSnd j.1)) + parameterDegree l (some (S.posFst j'.1)) = 0 := by
  have f₂ := D.field_end₂ r
  have f₁ := D.field_end₁ r
  rw [e₂] at f₂
  rw [e₁] at f₁
  simp only [endField, Sum.elim_inr] at f₁ f₂
  have h₂ := variableFormDegree_add_degree (ι := ι) h.deg_snd j.2
  have h₁ := variableFormDegree_add_degree (ι := ι) h.deg_fst j'.2
  rw [f₂] at h₂
  rw [f₁] at h₁
  simp only [Sum.swap_inl, Sum.swap_inr, fieldDegree] at h₁ h₂
  have := hLL r j j' e₂ e₁
  rw [(parameterDegree_posSnd S h j.1).1, (parameterDegree_posFst S h j'.1).1]
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M₁] [IsManifold (𝓡∂ (n + 1)) ∞ M₂]
  [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A renamed factor is balanced. -/
theorem isBalanced_rename {J J' : Type*} {deg : J → ℤ} {deg' : J' → ℤ} (f : J → J')
    (hdeg : ∀ z, deg' (f z) = deg z) (φ : ℕ → ℕ) {x : ItemFactor J} (hx : IsBalanced deg x) :
    IsBalanced deg' ((x.1.1, x.1.2.map fun p => (p.1, φ p.2)), x.2.map f) := by
  obtain ⟨⟨q, _ | p⟩, items⟩ := x <;>
    simp only [IsBalanced, List.map_map, comp_def, hdeg, Option.map_some, Option.map_none,
      Option.toList_some, Option.toList_none, degreeTotal, List.map_cons, List.map_nil] at hx ⊢ <;>
    exact hx

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The factors of the first piece are balanced. -/
theorem isBalanced_pieceFactor_fst (hdeg : ∀ r, G₁.deg r ≤ n + 1)
    {z : GraphSlot V₁ G₁ τ₁ (frontRef false D.1.1 a)}
    (hz : z ∈ graphSlots V₁ G₁ τ₁ _ (graphFst D)) :
    IsBalanced (joinedItemDegree D) (pieceFactor S D (Sum.inl z)) :=
  isBalanced_rename (x := slotItems (graphFst D) z) Sum.inl (fun _ => rfl)
    (renamePosition S.posFst k) (isBalanced_slotItems (isGraph_frontGraph _ _ D.2.1).1
      (isGraph_frontGraph _ _ D.2.1).2.1 hdeg hz)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The factors of the second piece are balanced. -/
theorem isBalanced_pieceFactor_snd (hdeg : ∀ r, G₂.deg r ≤ n + 1)
    {z : GraphSlot V₂ G₂ τ₂ (frontRef true D.1.1 c)}
    (hz : z ∈ graphSlots V₂ G₂ τ₂ _ (graphSnd D)) :
    IsBalanced (joinedItemDegree D) (pieceFactor S D (Sum.inr z)) :=
  isBalanced_rename (x := slotItems (graphSnd D) z) Sum.inr (fun _ => rfl)
    (renamePosition S.posSnd k) (isBalanced_slotItems (isGraph_frontGraph _ _ D.2.2).1
      (isGraph_frontGraph _ _ D.2.2).2.1 hdeg hz)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- A leaf of the joined graph may be one. -/
theorem canBeLeaf_of_joinedPairing (h : HalfEdge V G τ l) (p : Fin l.length)
    (e : pairingGraph (joinedPairing S D) h = Sum.inr p) : h.CanBeLeaf p := by
  obtain ⟨-, h2, -⟩ := isCrossedPairing_joinedPairing S D (Sum.inl h)
  rcases e' : joinedPairing S D (Sum.inl h) with g | j <;> simp [pairingGraph, e'] at e
  subst e
  rw [e'] at h2
  exact (canBeLeaf_iff_swap h j.1).2 ⟨j.2, h2⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The factors of the joined graph at slots are balanced. -/
theorem isBalanced_crossedFactor (h : IsMatchedSplit S) {z : GraphSlot V G τ l}
    (hz : z ∈ graphSlots V G τ l (pairingGraph (joinedPairing S D))) :
    IsBalanced (joinedItemDegree D) (crossedFactor S D (Sum.inl z)) := by
  have hb := isBalanced_slotItems (canJoin_of_joinedPairing S D)
    (canBeLeaf_of_joinedPairing S D) h.deg_all hz
  simp only [IsBalanced, crossedFactor, Sum.elim_inl, renameItems, List.map_map, comp_def,
    joinedItemDegree_joinedEmb S D h.coeff_fst h.coeff_snd] at hb ⊢
  exact hb

/-- The degrees of what replaces a crossing, a residual pair reversed and with forms of the
degrees of its parameters. -/
def balancedMerged (r : Fin k) : List (ItemFactor (JoinedItem D)) :=
  ((seamResidualPair S D r).map fun ab =>
      [((parameterDegree l (some ab.2), some (parameterDegree l (some ab.2), (ab.2 : ℕ))),
          ([] : List (JoinedItem D))),
        ((parameterDegree l (some ab.1), some (parameterDegree l (some ab.1), (ab.1 : ℕ))),
          ([] : List (JoinedItem D)))]).getD (seamCrossing S D r).merged

/-- The crossing with balanced factors in the place of the two. -/
def balancedCrossing (r : Fin k) : Crossing (JoinedItem D) :=
  { seamCrossing S D r with merged := balancedMerged S D r }

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The join of the insertion in front of the first piece. -/
theorem graphFst_seamInsertion (r : Fin k) :
    graphFst D (seamInsertion false D.1.1 a τ₁ r) =
      behindJoin false D.1.1 a τ₁ (Sum.inl (D.end₁ r)) := by
  rw [graphFst, frontGraph_seam, D.apply_inr₁]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The join of the insertion in front of the second piece. -/
theorem graphSnd_seamInsertion (r : Fin k) :
    graphSnd D (seamInsertion true D.1.1 c τ₂ r) =
      behindJoin true D.1.1 c τ₂ (Sum.inl (D.end₂ r)) := by
  rw [graphSnd, frontGraph_seam, D.apply_inr₂]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **A crossing at an insertion of the second piece**: the factor of the first takes its place. -/
theorem seamCrossing_of_inl (h : IsMatchedSplit S) {r : Fin k} {x : HalfEdge V₂ G₂ τ₂ c}
    (e : D.end₂ r = Sum.inl x) :
    (seamCrossing S D r).first = ((n : ℤ), none) ∧
      (seamCrossing S D r).merged = [((seamCrossing S D r).second,
        (seamCrossing S D r).firstItems ++ (seamCrossing S D r).secondItems)] := by
  have hP : graphSnd D (behindInsertion true D.1.1 c τ₂ x) =
      Sum.inl (seamInsertion true D.1.1 c τ₂ r) := by
    have h' := seamPairings_apply_end₂ D r
    rw [e] at h'
    rw [graphSnd, frontGraph_behind, h']
    rfl
  refine ⟨?_, ?_⟩
  · simp [seamCrossing, pieceFactor, crossSlotSnd, e, slotData, slotDegree, insertionDegree,
      slotPosition, hP]
  have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inr x)) =
      (D.end₁ r).map (fun g => S.halfEdgeEquiv (Sum.inl g)) (fun j => S.posFst j.1) := by
    have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inr x))) = _ :=
      joinedPairing_snd S D (Sum.inl x)
    rw [pairingGraph, e', ← e, seamPairings_apply_end₂, Sum.elim_inr]
    rcases D.end₁ r with g | j <;> rfl
  have hi₂ : joinedEmb S D (Sum.inr (S.halfEdgeEquiv (Sum.inr x))) =
      Sum.inr (Sum.inr (behindInsertion true D.1.1 c τ₂ x)) :=
    joinedEmb_slotEquiv S D (Sum.inr (Sum.inr x))
  have hi₁ : ∀ y, joinedEmb S D (Sum.inr (S.halfEdgeEquiv (Sum.inl y))) =
      Sum.inl (Sum.inr (behindInsertion false D.1.1 a τ₁ y)) := fun y =>
    joinedEmb_slotEquiv S D (Sum.inl (Sum.inr y))
  simp only [seamCrossing, mergedIndices, e, pieceFactor, crossSlotFst, crossedFactor,
    List.map_cons, List.map_nil, Sum.elim_inl, renameItems, slotItems, slotData, slotDegree,
    slotPosition, slotBlock, graphFst_seamInsertion, hQ, Sum.getLeft?_inl, Option.map_some,
    Option.toList_some]
  rcases e₁ : D.end₁ r with g | j
  · simp [behindJoin, insertionDegree, hi₁, hi₂]
  · simp only [behindJoin, Sum.elim_inl, Sum.map_inr, insertionDegree, get_behindPosition,
      (parameterDegree_posFst S h j.1).2]
    simp [parameterDegree_behindPosition, (parameterDegree_posFst S h j.1).1, hi₂,
      -List.get_eq_getElem, renamePosition_add, behindPosition_val]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **A crossing at a residual coordinate of the second piece and an insertion of the first**: the
factor of the second takes its place. -/
theorem seamCrossing_of_inr_inl (h : IsMatchedSplit S) {r : Fin k} {j : ResidualPosition c}
    {g : HalfEdge V₁ G₁ τ₁ a} (e₂ : D.end₂ r = Sum.inr j) (e₁ : D.end₁ r = Sum.inl g) :
    (seamCrossing S D r).second = ((n : ℤ), none) ∧
      (seamCrossing S D r).merged = [((seamCrossing S D r).first,
        (seamCrossing S D r).firstItems ++ (seamCrossing S D r).secondItems)] := by
  refine ⟨?_, ?_⟩
  · simp [seamCrossing, pieceFactor, crossSlotFst, slotData, slotDegree, insertionDegree,
      slotPosition, graphFst_seamInsertion, e₁, behindJoin]
  have hQ : pairingGraph (joinedPairing S D) (S.halfEdgeEquiv (Sum.inl g)) =
      Sum.inr (S.posSnd j.1) := by
    have e' : joinedPairing S D (Sum.inl (S.halfEdgeEquiv (Sum.inl g))) = _ :=
      joinedPairing_fst S D (Sum.inl g)
    rw [pairingGraph, e', ← e₁, seamPairings_apply_end₁, Sum.elim_inr, e₂]
    rfl
  have hi₁ : joinedEmb S D (Sum.inr (S.halfEdgeEquiv (Sum.inl g))) =
      Sum.inl (Sum.inr (behindInsertion false D.1.1 a τ₁ g)) :=
    joinedEmb_slotEquiv S D (Sum.inl (Sum.inr g))
  simp only [seamCrossing, mergedIndices, e₂, e₁, pieceFactor, crossSlotSnd, crossedFactor,
    List.map_cons, List.map_nil, Sum.elim_inl, Sum.elim_inr, renameItems, slotItems, slotData,
    slotDegree, slotPosition, slotBlock, graphSnd_seamInsertion, hQ, behindJoin, Sum.map_inr,
    insertionDegree, get_behindPosition, (parameterDegree_posSnd S h j.1).2]
  simp [parameterDegree_behindPosition, (parameterDegree_posSnd S h j.1).1, hi₁,
    -List.get_eq_getElem, renamePosition_add, behindPosition_val]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **A crossing of two residual coordinates.** -/
theorem seamCrossing_of_inr_inr (h : IsMatchedSplit S) {r : Fin k} {j : ResidualPosition c}
    {j' : ResidualPosition a} (e₂ : D.end₂ r = Sum.inr j) (e₁ : D.end₁ r = Sum.inr j') :
    (seamCrossing S D r).first = ((variableFormDegree G₂ (c.get j.1).1 : ℤ),
        some (parameterDegree l (some (S.posSnd j.1)), (S.posSnd j.1 : ℕ))) ∧
      (seamCrossing S D r).second = ((variableFormDegree G₁ (a.get j'.1).1 : ℤ),
        some (parameterDegree l (some (S.posFst j'.1)), (S.posFst j'.1 : ℕ))) ∧
      (seamCrossing S D r).firstItems = [] ∧ (seamCrossing S D r).secondItems = [] ∧
      (seamCrossing S D r).merged =
        [((0, some (parameterDegree l (some (S.posSnd j.1)), (S.posSnd j.1 : ℕ))), []),
          ((0, some (parameterDegree l (some (S.posFst j'.1)), (S.posFst j'.1 : ℕ))), [])] := by
  rw [(parameterDegree_posSnd S h j.1).1, (parameterDegree_posFst S h j'.1).1]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp [seamCrossing, pieceFactor, crossSlotSnd, e₂, slotData, slotDegree, insertionDegree,
      slotPosition, graphSnd_seamInsertion, behindJoin, parameterDegree_behindPosition,
      get_behindPosition, -List.get_eq_getElem, renamePosition_add, behindPosition_val]
  · simp [seamCrossing, pieceFactor, crossSlotFst, slotData, slotDegree, insertionDegree,
      slotPosition, graphFst_seamInsertion, e₁, behindJoin, parameterDegree_behindPosition,
      get_behindPosition, -List.get_eq_getElem, renamePosition_add, behindPosition_val]
  · simp [seamCrossing, e₂]
  · simp [seamCrossing, e₁]
  · simp [seamCrossing, mergedIndices, e₂, e₁, crossedFactor, (parameterDegree_posSnd S h j.1).1,
      (parameterDegree_posFst S h j'.1).1]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The crossings are valid.** -/
theorem isValid_balancedCrossing (h : IsMatchedSplit S)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree G₂ (c.get j.1).1 + variableFormDegree G₁ (a.get j'.1).1 = n)
    (r : Fin k) : (balancedCrossing S D r).IsValid (joinedItemDegree D) n := by
  have ho := List.cons.inj (map_pieceFactor_crossSlots S D r)
  have hW : IsBalanced (joinedItemDegree D) ((seamCrossing S D r).first,
      (seamCrossing S D r).firstItems ++ [(seamCrossing S D r).left]) := by
    rw [← ho.1]
    refine isBalanced_pieceFactor_snd S D h.deg_snd ?_
    rw [crossSlotSnd]
    refine List.mem_append_right _
      (List.mem_map_of_mem (List.mem_filter.2 ⟨mem_insertionList _, ?_⟩))
    rcases e : D.end₂ r with x | j
    · exact hasFactor_crossedSnd D x (by rw [← e, seamPairings_apply_end₂]; rfl)
    · exact (hasFactor_seamSnd D r).trans (by rw [e]; rfl)
  have hU : IsBalanced (joinedItemDegree D) ((seamCrossing S D r).second,
      (seamCrossing S D r).right :: (seamCrossing S D r).secondItems) := by
    rw [← (List.cons.inj ho.2).1]
    exact isBalanced_pieceFactor_fst S D h.deg_fst (List.mem_append_right _
      (List.mem_map_of_mem (List.mem_filter.2 ⟨mem_insertionList _, hasFactor_seamFst D r⟩)))
  have hg : joinedItemDegree D (seamCrossing S D r).left +
      joinedItemDegree D (seamCrossing S D r).right = n := by
    simp [seamCrossing, joinedItemDegree, slotItemDegree, field_seamInsertion, fieldDegree]
  have hsum : ((((seamCrossing S D r).firstItems ++ (seamCrossing S D r).secondItems).map
      (joinedItemDegree D)).sum : ZMod 2) =
      (seamCrossing S D r).first.1 + degreeTotal (seamCrossing S D r).first.2.toList +
        ((seamCrossing S D r).second.1 + degreeTotal (seamCrossing S D r).second.2.toList) - n := by
    simp only [IsBalanced, List.map_append, List.map_cons, List.map_nil, List.sum_append,
      List.sum_cons, List.sum_nil, Int.cast_add, add_zero] at hW hU
    have hg' := congrArg (fun z : ℤ => (z : ZMod 2)) hg
    push_cast at hW hU hg' ⊢
    simp only [List.map_append, List.sum_append]
    linear_combination hW + hU - hg'
  rcases e₂ : D.end₂ r with x | j
  · obtain ⟨hf, hm⟩ := seamCrossing_of_inl S D h e₂
    have hb : (balancedCrossing S D r).merged = [((seamCrossing S D r).second,
        (seamCrossing S D r).firstItems ++ (seamCrossing S D r).secondItems)] := by
      simp [balancedCrossing, balancedMerged, seamResidualPair, e₂, hm]
    refine ⟨hW, hU, ?_, hg, ?_, ?_, fun d u v => ?_⟩
    · intro f hf'
      rw [hb, List.mem_singleton] at hf'
      subst hf'
      simp only [IsBalanced, hsum, hf]
      simp [degreeTotal]
    · rw [hb]
      simp [factorsItems, balancedCrossing]
    · rw [hb]
      simp [factorsData, balancedCrossing, hf]
    · rw [hb]
      rcases hsnd : (seamCrossing S D r).second with ⟨qU, pU⟩
      simp only [balancedCrossing, hf, hsnd, dataSign_split, factorsData, List.map_cons,
        List.map_nil, List.append_assoc, List.cons_append, List.nil_append, dataSign_cons_zero,
        add_sub_cancel_left]
  rcases e₁ : D.end₁ r with g | j'
  · obtain ⟨hs, hm⟩ := seamCrossing_of_inr_inl S D h e₂ e₁
    have hb : (balancedCrossing S D r).merged = [((seamCrossing S D r).first,
        (seamCrossing S D r).firstItems ++ (seamCrossing S D r).secondItems)] := by
      simp [balancedCrossing, balancedMerged, seamResidualPair, e₂, e₁, hm]
    refine ⟨hW, hU, ?_, hg, ?_, ?_, fun d u v => ?_⟩
    · intro f hf'
      rw [hb, List.mem_singleton] at hf'
      subst hf'
      simp only [IsBalanced, hsum, hs]
      simp [degreeTotal]
    · rw [hb]
      simp [factorsItems, balancedCrossing]
    · rw [hb]
      simp [factorsData, balancedCrossing, hs]
    · rw [hb]
      rcases hfst : (seamCrossing S D r).first with ⟨qW, pW⟩
      simp only [balancedCrossing, hs, hfst, dataSign_split, factorsData, List.map_cons,
        List.map_nil, List.append_assoc, List.cons_append, List.nil_append, add_sub_cancel_right,
        dataSign_cons_parameter]
  obtain ⟨hf, hs, hfi, hsi, hm⟩ := seamCrossing_of_inr_inr S D h e₂ e₁
  have ht := parameterDegree_add_of_seam S D h hLL e₂ e₁
  have hn :
      (variableFormDegree G₂ (c.get j.1).1 : ℤ) + variableFormDegree G₁ (a.get j'.1).1 = n := by
    exact_mod_cast hLL r j j' e₂ e₁
  have hb : (balancedCrossing S D r).merged =
      [((parameterDegree l (some (S.posFst j'.1)),
          some (parameterDegree l (some (S.posFst j'.1)), (S.posFst j'.1 : ℕ))), []),
        ((parameterDegree l (some (S.posSnd j.1)),
          some (parameterDegree l (some (S.posSnd j.1)), (S.posSnd j.1 : ℕ))), [])] := by
    simp [balancedCrossing, balancedMerged, seamResidualPair, e₂, e₁]
  refine ⟨hW, hU, ?_, hg, ?_, ?_, fun d u v => ?_⟩
  · intro f hf'
    simp only [hb, List.mem_cons, List.not_mem_nil, or_false] at hf'
    rcases hf' with rfl | rfl <;>
      simp [IsBalanced, degreeTotal, CharTwo.add_self_eq_zero]
  · rw [hb]
    simp [factorsItems, balancedCrossing, hfi, hsi]
  · rw [hb]
    simp only [factorsData, balancedCrossing, hf, hs, List.map_cons, List.map_nil, List.sum_cons,
      List.sum_nil]
    omega
  · rw [hb]
    simp only [balancedCrossing, hf, hs, dataSign_split, factorsData, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, hn, sub_self]
    refine congrArg (_ * ·) (dataSign_pair_reversed d ht (fun e => ?_) u v)
    exact Sum.inr_ne_inl (S.bijective.1 (a₁ := Sum.inr j.1) (a₂ := Sum.inl j'.1) (Fin.ext e))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
open Classical in
/-- **The balanced factors give the same sign.** -/
theorem itemSign_mul_dataSign_balancedCrossing (h : IsMatchedSplit S)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree G₂ (c.get j.1).1 + variableFormDegree G₁ (a.get j'.1).1 = n)
    (dim : ℤ) (pre : List (ItemFactor (JoinedItem D))) (L : List (JoinedItem D)) :
    itemSign (joinedItemDegree D)
        (pre ++ (List.ofFn (balancedCrossing S D)).flatMap Crossing.merged) L *
        dataSign dim
          (factorsData (pre ++ (List.ofFn (balancedCrossing S D)).flatMap Crossing.merged)) =
      itemSign (joinedItemDegree D)
          (pre ++ (List.finRange k).flatMap fun r => (seamCrossing S D r).merged) L *
        dataSign dim
        (factorsData (pre ++ (List.finRange k).flatMap fun r => (seamCrossing S D r).merged)) := by
  have hone : ∀ r, factorsItems (balancedCrossing S D r).merged =
      factorsItems (seamCrossing S D r).merged ∧
      ∀ u v, dataSign dim (u ++ factorsData (balancedCrossing S D r).merged ++ v) =
        dataSign dim (u ++ factorsData (seamCrossing S D r).merged ++ v) := by
    intro r
    rcases e₂ : D.end₂ r with x | j
    · simp [balancedCrossing, balancedMerged, seamResidualPair, e₂]
    rcases e₁ : D.end₁ r with g | j'
    · simp [balancedCrossing, balancedMerged, seamResidualPair, e₂, e₁]
    obtain ⟨-, -, -, -, hm⟩ := seamCrossing_of_inr_inr S D h e₂ e₁
    simp only [balancedCrossing, balancedMerged, seamResidualPair, e₂, e₁, Sum.getRight?_inr,
      Option.bind_some, Option.map_some, Option.getD_some, hm]
    refine ⟨rfl, fun u v => ?_⟩
    simp only [factorsData, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]
    refine (dataSign_pair_reversed dim (parameterDegree_add_of_seam S D h hLL e₂ e₁)
      (fun e => ?_) u v).symm
    exact Sum.inr_ne_inl (S.bijective.1 (a₁ := Sum.inr j.1) (a₂ := Sum.inl j'.1) (Fin.ext e))
  rw [List.ofFn_eq_map, List.flatMap_map]
  have hI : factorsItems (pre ++ (List.finRange k).flatMap fun r =>
      (balancedCrossing S D r).merged) =
      factorsItems (pre ++ (List.finRange k).flatMap fun r => (seamCrossing S D r).merged) := by
    simp only [factorsItems, List.flatMap_append, List.flatMap_assoc]
    exact congrArg _ (List.flatMap_congr fun r _ => (hone r).1)
  have hD : ∀ (rs : List (Fin k)) (u : List (ℤ × Option (ℤ × ℕ))),
      dataSign dim (u ++ factorsData (rs.flatMap fun r => (balancedCrossing S D r).merged)) =
        dataSign dim (u ++ factorsData (rs.flatMap fun r => (seamCrossing S D r).merged)) := by
    intro rs
    induction rs with
    | nil => exact fun _ => rfl
    | cons r rs ih =>
      intro u
      simp only [factorsData, List.flatMap_cons, List.map_append, ← List.append_assoc] at ih ⊢
      exact ((hone r).2 u _).trans (ih _)
  refine congrArg₂ (· * ·) (by simp only [itemSign, hI]) ?_
  simpa [factorsData] using hD (List.finRange k) (pre.map Prod.fst)

end QuantisationTheory.BVBFV
