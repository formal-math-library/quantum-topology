/-
The sign of a joined graph against the signs of the pieces.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.Gluing.GraphUnits
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.CrossedPair
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedValid

/-!
# The sign of a joined graph

The sign of a crossed pairing, with the crossings opened, is an explicit sign times the signs of
both pieces without their fields in front.  The identities hold for any forms of the degrees of
the factors, the order of the products changing with the factors.

## Main definitions

* `QuantisationTheory.BVBFV.joinedExponent`: the exponent of the sign.

## Main results

* `QuantisationTheory.BVBFV.crossedSign_mul_wedgeValue`: the factors of the joined graph reordered.
* `QuantisationTheory.BVBFV.joinedSign_mul_wedgeValue`: **the crossings opened, piece by piece.**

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

/-- The sign of the crossings opened and the pieces taken apart: `d` are the degrees of what
replaces the crossings, `R` the form degrees of the first piece. -/
def joinedExponent (d : Fin k → ℤ) (R : ℤ) : ℤ :=
  let dim : ℤ := (configurationDimension n K (boundaryCount G l) : ℕ)
  let e : ℤ := (n : ℤ) * k
  let T₁ := (G₁.variables ι).listDegree a
  let T₂ := (G₂.variables ι).listDegree c
  (n : ℤ) * ∑ j : Fin k, ((j : ℕ) : ℤ) * d j + e * dim +
    ∑ j, (seamCrossing S D j).first.1 * degreeTotal (seamCrossing S D j).second.2.toList +
    (e * (T₁ + T₂) + (R * T₂ +
      crossParity ((List.finRange a.length).map fun j =>
          ((G₁.variables ι).degree (a.get j).1, (S.posFst j : ℕ)))
        ((List.finRange c.length).map fun j =>
          ((G₂.variables ι).degree (c.get j).1, (S.posSnd j : ℕ))) +
      (configurationDimension n K₂ (k + boundaryCount G₂ c) : ℕ) * T₁ +
      (configurationDimension n K₁ (k + boundaryCount G₁ a) : ℕ) * T₂)) +
    ((n + 1 : ℤ) * (K₂ * k) + ((n : ℤ) - 1) * ((k + 1).choose 2 : ℕ))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The parameters of the factors of the joined graph have different positions. -/
theorem nodup_keys_crossedIndices :
    ((dataItems (factorsData ((crossedIndices S D).map (crossedFactor S D)))).map
      Prod.snd).Nodup := by
  rw [factorsData_crossedIndices]
  refine (((perm_dataItems_crossedData (isCrossedPairing_joinedPairing S D)).map
    Prod.snd).nodup_iff).2 ?_
  rw [List.map_map]
  exact (List.nodup_finRange _).map fun _ _ e => Fin.ext e

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The factors of the joined graph reordered**, with the sign of the crossed pairing. -/
theorem crossedSign_mul_wedgeValue (h : IsMatchedSplit S)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree G₂ (c.get j.1).1 + variableFormDegree G₁ (a.get j'.1).1 = n)
    {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (φ : GraphSlot V G τ l ⊕ Fin l.length → HomForm E)
    (hφ : ∀ i ∈ crossedIndices S D, ((φ i).1 : ℤ) = (crossedFactor S D i).1.1) {N : ℕ}
    (w : Fin N → E) :
    signValue (sortingSign
          (actionOrder V G τ l (HalfEdge.rank (pairingGraph (joinedPairing S D)))) *
        dataSign (configurationDimension n K (boundaryCount G l) : ℕ)
          (crossedData V G τ l side (joinedPairing S D))) *
        wedgeValue ((crossedIndices S D).map φ) w =
      signValue (itemSign (joinedItemDegree D) ((joinedIndices S D).map (crossedFactor S D))
          ((actionSlots V G τ l).map (joinedEmb S D)) *
        dataSign (configurationDimension n K (boundaryCount G l) : ℕ)
          (factorsData ((joinedIndices S D).map (crossedFactor S D)))) *
        wedgeValue ((joinedIndices S D).map φ) w := by
  let blk : GraphSlot V G τ l ⊕ (Fin l.length × Fin l.length) →
      List (GraphSlot V G τ l ⊕ Fin l.length) :=
    Sum.elim (fun z => [Sum.inl z]) fun ab => [Sum.inr ab.1, Sum.inr ab.2]
  let B : List (GraphSlot V G τ l ⊕ (Fin l.length × Fin l.length)) :=
    (graphSlots V G τ l (pairingGraph (joinedPairing S D))).map Sum.inl ++
      (crossedPairs side (joinedPairing S D)).map Sum.inr
  let B' : List (GraphSlot V G τ l ⊕ (Fin l.length × Fin l.length)) :=
    ((uncrossedFst D).map Sum.inl ++ (uncrossedSnd D).map Sum.inr).map (Sum.inl ∘ slotEquiv S) ++
      (List.finRange k).flatMap fun r =>
        ((mergedIndices S D r).filterMap Sum.getLeft?).map Sum.inl ++
          (seamResidualPair S D r).toList.map Sum.inr
  have hB : B.flatMap blk = crossedIndices S D := by
    simp [B, blk, crossedIndices, List.flatMap_append, List.map_eq_flatMap, List.flatMap_assoc]
  have hB' : B'.flatMap blk = joinedIndices S D := by
    simp only [B', joinedIndices, uncrossedIndices, List.flatMap_append, List.flatMap_assoc,
      List.map_eq_flatMap, blk, comp_apply]
    refine congrArg₂ _ (by simp) (List.flatMap_congr fun r _ => ?_)
    rcases e₂ : D.end₂ r with x | j <;> rcases e₁ : D.end₁ r with g | j' <;>
      simp [mergedIndices, seamResidualPair, e₂, e₁]
  have hleft : ∀ L : List (GraphSlot V G τ l ⊕ (Fin l.length × Fin l.length)),
      (L.flatMap blk).filterMap Sum.getLeft? = L.filterMap Sum.getLeft? := fun L => by
    induction L with
    | nil => rfl
    | cons x L ih => rcases x with z | ab <;> simp [blk] at ih ⊢ <;> exact ih
  have hBB' : B.Perm B' := by
    refine (perm_lefts_append_rights B).trans (List.Perm.trans ?_
      (perm_lefts_append_rights B').symm)
    refine List.Perm.append (List.Perm.map _ ?_) (List.Perm.map _ ?_)
    · rw [← hleft B, ← hleft B', hB, hB']
      exact (crossedIndices_perm S D).filterMap _
    · simp only [B, B', List.filterMap_append, List.filterMap_map, List.filterMap_flatMap]
      have hnone : ∀ {α : Type} (L : List α), L.filterMap (fun _ => (none : Option
          (Fin l.length × Fin l.length))) = [] :=
        fun L => List.filterMap_eq_nil_iff.2 fun _ _ => rfl
      simp only [comp_def, Sum.getRight?_inl, Sum.getRight?_inr, hnone, List.filterMap_some,
        List.nil_append, List.append_nil]
      exact crossedPairs_perm S D
  have hF : ∀ b ∈ B, ((((factorsItems ((blk b).map (crossedFactor S D))).map
      (joinedItemDegree D)).sum : ℤ) : ZMod 2) =
        ((factorsData ((blk b).map (crossedFactor S D))).map Prod.fst).sum +
          degreeTotal (dataItems (factorsData ((blk b).map (crossedFactor S D)))) := by
    intro b hb
    rcases List.mem_append.1 hb with hb | hb <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hb
    · exact sum_items_of_isBalanced _ _ fun f hf => by
        simp only [blk, Sum.elim_inl, List.map_cons, List.map_nil, List.mem_singleton] at hf
        subst hf
        exact isBalanced_crossedFactor S D h hz
    · obtain ⟨r, -, hr⟩ := List.mem_flatMap.1 ((crossedPairs_perm S D).mem_iff.1 hz)
      rcases e₂ : D.end₂ r with x | j <;> rcases e₁ : D.end₁ r with g | j' <;>
        simp [seamResidualPair, e₂, e₁] at hr
      subst hr
      have := congrArg (fun z : ℤ => (z : ZMod 2))
        (parameterDegree_add_of_seam S D h hLL e₂ e₁)
      simp only [Int.cast_add, Int.cast_zero] at this
      simp [blk, crossedFactor, factorsItems, factorsData, dataItems, degreeTotal, this]
  have hnd : (factorsItems ((crossedIndices S D).map (crossedFactor S D))).Nodup :=
    (perm_factorsItems_crossedIndices S D).nodup_iff.2
      (nodup_actionSlots.map (joinedEmb_injective S D))
  have key := itemValue_flatMap_perm (joinedItemDegree D)
    ((configurationDimension n K (boundaryCount G l) : ℕ) : ℤ) (crossedFactor S D) φ blk hBB'
    (hB.symm ▸ hnd) (hB.symm ▸ nodup_keys_crossedIndices S D)
    (hB.symm ▸ (perm_factorsItems_crossedIndices S D).symm) hF (hB.symm ▸ hφ) w
  rw [hB, hB'] at key
  simp only [itemValue, factorsData_crossedIndices] at key
  rw [sortingSign_actionOrder_joined S D h.coeff_fst h.coeff_snd]
  exact key

/-- The items of a unit of both pieces. -/
def unitItems : PieceUnit K (boundaryCount G l) k → List (JoinedItem D)
  | Sum.inl (Sum.inl v) =>
      ((Sum.inl (Sum.inl v) : GraphSlot V G τ l) ::
        (bulkInsertions V G τ l v).map Sum.inr).map (joinedEmb S D)
  | Sum.inl (Sum.inr b) =>
      ((Sum.inl (Sum.inr b) : GraphSlot V G τ l) ::
        (boundaryInsertions V G τ l b).map Sum.inr).map (joinedEmb S D)
  | Sum.inr (false, r) => [Sum.inl (Sum.inr (seamInsertion false D.1.1 a τ₁ r))]
  | Sum.inr (true, r) => [Sum.inr (Sum.inr (seamInsertion true D.1.1 c τ₂ r))]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The actions of the pieces by units.** -/
theorem flatMap_unitItems_pieceUnits :
    (pieceUnits (s := k) (S.bulk ∘ Sum.inl) (S.bulk ∘ Sum.inr) (S.boundary ∘ Sum.inl)
        (S.boundary ∘ Sum.inr)).flatMap (unitItems S D) =
      (frontRestItems V₁ G₁ τ₁ (frontRef false D.1.1 a) k).map Sum.inl ++
        (frontRestItems V₂ G₂ τ₂ (frontRef true D.1.1 c) k).map Sum.inr := by
  have hv₁ : ∀ v, unitItems S D (Sum.inl (Sum.inl (S.bulk (Sum.inl v)))) =
      (((Sum.inl (Sum.inl v) : GraphSlot V₁ G₁ τ₁ a) ::
        (bulkInsertions V₁ G₁ τ₁ a v).map Sum.inr).map
          (behindSlot false D.1.1 a τ₁)).map Sum.inl := fun v => by
    simp only [unitItems, List.map_cons, List.map_map, bulkInsertions]
    refine congrArg₂ List.cons (joinedEmb_slotEquiv S D (Sum.inl (Sum.inl (Sum.inl v))))
      (List.ext_getElem (by simp [S.arity_fst v]) fun p h₁ h₂ => ?_)
    simp only [List.getElem_map, List.getElem_finRange, comp_apply]
    exact joinedEmb_slotEquiv S D (Sum.inl (Sum.inr (Sum.inl ⟨v, ⟨p, by simpa using h₂⟩⟩)))
  have hv₂ : ∀ v, unitItems S D (Sum.inl (Sum.inl (S.bulk (Sum.inr v)))) =
      (((Sum.inl (Sum.inl v) : GraphSlot V₂ G₂ τ₂ c) ::
        (bulkInsertions V₂ G₂ τ₂ c v).map Sum.inr).map
          (behindSlot true D.1.1 c τ₂)).map Sum.inr := fun v => by
    simp only [unitItems, List.map_cons, List.map_map, bulkInsertions]
    refine congrArg₂ List.cons (joinedEmb_slotEquiv S D (Sum.inr (Sum.inl (Sum.inl v))))
      (List.ext_getElem (by simp [S.arity_snd v]) fun p h₁ h₂ => ?_)
    simp only [List.getElem_map, List.getElem_finRange, comp_apply]
    exact joinedEmb_slotEquiv S D (Sum.inr (Sum.inr (Sum.inl ⟨v, ⟨p, by simpa using h₂⟩⟩)))
  have hb₁ : ∀ b, unitItems S D (Sum.inl (Sum.inr (S.boundary (Sum.inl b)))) =
      (((Sum.inl (Sum.inr b) : GraphSlot V₁ G₁ τ₁ a) ::
        (boundaryInsertions V₁ G₁ τ₁ a b).map Sum.inr).map
          (behindSlot false D.1.1 a τ₁)).map Sum.inl := fun b => by
    simp only [unitItems, List.map_cons, List.map_map, boundaryInsertions]
    refine congrArg₂ List.cons (joinedEmb_slotEquiv S D (Sum.inl (Sum.inl (Sum.inr b))))
      (List.ext_getElem (by simp [S.blockAt_boundary]) fun p h₁ h₂ => ?_)
    simp only [List.getElem_map, List.getElem_finRange, comp_apply]
    exact joinedEmb_slotEquiv S D (Sum.inl (Sum.inr (Sum.inr ⟨b, ⟨p, by simpa using h₂⟩⟩)))
  have hb₂ : ∀ b, unitItems S D (Sum.inl (Sum.inr (S.boundary (Sum.inr b)))) =
      (((Sum.inl (Sum.inr b) : GraphSlot V₂ G₂ τ₂ c) ::
        (boundaryInsertions V₂ G₂ τ₂ c b).map Sum.inr).map
          (behindSlot true D.1.1 c τ₂)).map Sum.inr := fun b => by
    simp only [unitItems, List.map_cons, List.map_map, boundaryInsertions]
    refine congrArg₂ List.cons (joinedEmb_slotEquiv S D (Sum.inr (Sum.inl (Sum.inr b))))
      (List.ext_getElem (by simp [S.blockAt_boundary]) fun p h₁ h₂ => ?_)
    simp only [List.getElem_map, List.getElem_finRange, comp_apply]
    exact joinedEmb_slotEquiv S D (Sum.inr (Sum.inr (Sum.inr ⟨b, ⟨p, by simpa using h₂⟩⟩)))
  simp only [pieceUnits, List.flatMap_append, List.flatMap_map, comp_apply,
    frontRestItems_frontRef, List.map_append, List.map_flatMap, hv₁, hv₂, hb₁, hb₂,
    List.append_assoc]
  simp [unitItems, List.map_eq_flatMap, List.flatMap_assoc]

/-- The units in the order of the joined action. -/
def joinedUnits : List (PieceUnit K (boundaryCount G l) k) :=
  ((List.finRange k).flatMap fun r => [Sum.inr (true, r), Sum.inr (false, r)]) ++
    ((List.finRange K).map (Sum.inl ∘ Sum.inl) ++
      (List.finRange (boundaryCount G l)).map (Sum.inl ∘ Sum.inr))

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The joined action by units. -/
theorem flatMap_unitItems_joinedUnits :
    (joinedUnits (K := K) (k := k) (G := G) (l := l)).flatMap (unitItems S D) =
      joinedAction S D := by
  simp [joinedUnits, joinedAction, unitItems, actionSlots, List.flatMap_assoc,
    List.flatMap_map, List.map_flatMap]
  rfl

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- The units of both pieces are those of the joined action. -/
theorem pieceUnits_perm :
    (pieceUnits (s := k) (S.bulk ∘ Sum.inl) (S.bulk ∘ Sum.inr) (S.boundary ∘ Sum.inl)
        (S.boundary ∘ Sum.inr)).Perm (joinedUnits (K := K) (k := k) (G := G) (l := l)) := by
  have hp : ((List.finRange k).flatMap fun r =>
      [(Sum.inr (true, r) : PieceUnit K (boundaryCount G l) k), Sum.inr (false, r)]).Perm
      ((List.finRange k).map (fun r => Sum.inr (true, r)) ++
        (List.finRange k).map fun r => Sum.inr (false, r)) := by
    rw [List.map_eq_flatMap, List.map_eq_flatMap]
    exact (List.flatMap_append_perm _ (fun r => [(Sum.inr (true, r) :
      PieceUnit K (boundaryCount G l) k)]) fun r => [Sum.inr (false, r)]).symm
  refine List.Perm.trans ?_ ((hp.symm.append (((finRange_perm_sum S.bulk).map _).symm.append
    ((finRange_perm_sum S.boundary).map _).symm)))
  simp only [pieceUnits, List.map_append, List.map_map, ← Multiset.coe_eq_coe, ← Multiset.coe_add,
    comp_def]
  abel

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
/-- **The joined action against the actions of the pieces.** -/
theorem itemSign_joinedAction (h : IsMatchedSplit S) (F : List (ItemFactor (JoinedItem D)))
    (hnd : (factorsItems F).Nodup)
    (hact : ((frontRestItems V₁ G₁ τ₁ (frontRef false D.1.1 a) k).map Sum.inl ++
      (frontRestItems V₂ G₂ τ₂ (frontRef true D.1.1 c) k).map Sum.inr).Perm (factorsItems F)) :
    itemSign (joinedItemDegree D) F (joinedAction S D) =
        (((n + 1 : ℤ) * (K₂ * k) + ((n : ℤ) - 1) * ((k + 1).choose 2 : ℕ)).negOnePow *
          shuffleSign S) *
          itemSign (joinedItemDegree D) F
            ((frontRestItems V₁ G₁ τ₁ (frontRef false D.1.1 a) k).map Sum.inl ++
              (frontRestItems V₂ G₂ τ₂ (frontRef true D.1.1 c) k).map Sum.inr) ∧
      (joinedAction S D).Perm (factorsItems F) := by
  have hL := pieceUnits_perm (k := k) S
  have hbulk : ∀ v : Fin K, degreeTotal (keyed slotItemDegree (fun _ => (0 : ℕ))
      ((Sum.inl (Sum.inl v) : GraphSlot V G τ l) :: (bulkInsertions V G τ l v).map Sum.inr)) =
        (n : ℤ) + 1 := fun v : Fin K =>
        degreeTotal_bulkItems (V := V) (G := G) (τ := τ) (l := l) _ v
  have hdeg : ∀ u ∈ pieceUnits (s := k) (S.bulk ∘ Sum.inl) (S.bulk ∘ Sum.inr)
      (S.boundary ∘ Sum.inl) (S.boundary ∘ Sum.inr),
      Even ((unitItems S D u |>.map (joinedItemDegree D)).sum - pieceUnitDegree (n : ℤ) u) := by
    rintro ((v | b) | ⟨(_ | _), r⟩) - <;>
      simp only [unitItems, pieceUnitDegree, List.map_map, comp_def,
        joinedItemDegree_joinedEmb S D h.coeff_fst h.coeff_snd]
    · have := hbulk v
      simp only [degreeTotal, keyed, List.map_cons, List.sum_cons, List.map_map, comp_def] at this
      simp [comp_def, this]
    · have := compositeDegree_add_sum_fieldDegree (V := V) (G := G) (τ := τ) b
      simp [slotItemDegree, boundaryInsertions, comp_def, ← Fin.sum_univ_def, this]
    · simp [joinedItemDegree, slotItemDegree, field_seamInsertion, fieldDegree]
    · simp [joinedItemDegree, slotItemDegree, field_seamInsertion, fieldDegree]
  have hT : (joinedUnits (K := K) (k := k) (G := G) (l := l)).Pairwise fun u u' =>
      pieceUnitKey u < pieceUnitKey u' := by
    simp only [joinedUnits, List.pairwise_append, List.pairwise_flatMap, List.pairwise_map,
      comp_apply, List.mem_map, List.mem_append, List.mem_flatMap, List.mem_finRange, true_and]
    refine ⟨⟨fun r => by simp [pieceUnitKey],
        (List.pairwise_lt_finRange k).imp fun {r r'} hr => ?_⟩,
      ⟨(List.pairwise_lt_finRange K).imp fun h => by simp [pieceUnitKey, h],
        (List.pairwise_lt_finRange _).imp fun h => by simp [pieceUnitKey, h], ?_⟩, ?_⟩
    · have : r.1 < r'.1 := hr
      simp [pieceUnitKey]
      omega
    · rintro _ ⟨v, rfl⟩ _ ⟨b, rfl⟩
      have := v.2
      simp only [pieceUnitKey]
      omega
    · rintro x ⟨r, hx⟩ y hy
      have := r.2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> rcases hy with ⟨v, rfl⟩ | ⟨b, rfl⟩ <;>
        simp only [pieceUnitKey] <;> omega
  have hperm := hact
  rw [← flatMap_unitItems_pieceUnits S D] at hperm ⊢
  have hact' : (joinedAction S D).Perm (factorsItems F) := by
    rw [← flatMap_unitItems_joinedUnits S D]
    exact (hL.flatMap_right _).symm.trans hperm
  refine ⟨?_, hact'⟩
  have e := itemSign_reorder (joinedItemDegree D) (pieceUnitDegree (n : ℤ)) (unitItems S D)
    pieceUnitKey hL hT hdeg F (hperm.nodup_iff.2 hnd) fun z hz => hperm.mem_iff.1 hz
  rw [flatMap_unitItems_joinedUnits, sortingSign_pieceUnits] at e
  rw [e, ← mul_assoc]
  simp only [shuffleSign, comp_def]
  rw [Int.units_mul_self, one_mul]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- Renamed positions keep their order. -/
theorem renamePosition_lt_iff {A L : ℕ} {pos : Fin A → Fin L} (hpos : StrictMono pos) {k p q : ℕ}
    (hp : k ≤ p ∧ p < k + A) (hq : k ≤ q ∧ q < k + A) :
    renamePosition pos k p < renamePosition pos k q ↔ p < q := by
  rw [renamePosition, renamePosition, dif_pos (show p - k < A by omega),
    dif_pos (show q - k < A by omega)]
  refine Iff.trans Fin.lt_def.symm (hpos.lt_iff_lt.trans ?_)
  simp only [Fin.mk_lt_mk]
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
open Classical in
/-- **The factors of one piece**: their items, parameters and sign. -/
theorem frontRest_rename {L : ℕ} {J : Type} {deg : J → ℤ} (inA : Bool) (i : Fin k → ι)
    {f : GraphSlot V G τ (frontRef inA i l) → J} (hf : Injective f)
    (hdeg : ∀ z, deg (f z) = slotItemDegree z) {pos : Fin l.length → Fin L} (hpos : StrictMono pos)
    {P : HalfEdge V G τ (frontRef inA i l) →
      HalfEdge V G τ (frontRef inA i l) ⊕ Fin (frontRef inA i l).length}
    (hP : IsGraph V G τ (frontRef inA i l) P) (F : List (ItemFactor J))
    (hF : F = (frontRest V G τ (frontRef inA i l) k P).map fun z =>
      (((slotData P z).1, (slotData P z).2.map fun p => (p.1, renamePosition pos k p.2)),
        (slotBlock P z).map f)) :
    ((frontRestItems V G τ (frontRef inA i l) k).map f).Perm (factorsItems F) ∧
      itemSign deg F ((frontRestItems V G τ (frontRef inA i l) k).map f) *
          dataSign (configurationDimension n K (k + boundaryCount G l) : ℕ) (factorsData F) =
        frontRestSign k P ∧
      (dataItems (factorsData F)).Perm
        ((List.finRange l.length).map fun j => ((G.variables ι).degree (l.get j).1, (pos j : ℕ))) ∧
      ((factorsData F).map Prod.fst).sum =
        ((frontRest V G τ (frontRef inA i l) k P).map fun z => (slotDegree P z : ℤ)).sum := by
  subst hF
  have hfront := isFront_frontList (G := G) inA i l (fun _ => 0) 0
  set R := frontRest V G τ (frontRef inA i l) k P
  have hitems : factorsItems (R.map fun z => (((slotData P z).1,
      (slotData P z).2.map fun p => (p.1, renamePosition pos k p.2)), (slotBlock P z).map f)) =
      (factorsItems (R.map (slotItems P))).map f := by
    simp [factorsItems, slotItems, List.flatMap_map, List.map_flatMap]
  have hdata : factorsData (R.map fun z => (((slotData P z).1,
      (slotData P z).2.map fun p => (p.1, renamePosition pos k p.2)), (slotBlock P z).map f)) =
      (R.map (slotData P)).map fun d =>
        (d.1, d.2.map fun p => (p.1, renamePosition pos k p.2)) := by
    simp [factorsData, comp_def]
  have hlen : (frontRef inA i l).length = k + l.length := length_frontList inA i l _ _
  refine ⟨hitems ▸ (perm_factorsItems_frontRest hfront hP).symm.map f, ?_, ?_, ?_⟩
  · rw [frontRestSign_eq_itemSign hfront hP, hdata]
    refine congrArg₂ (· * ·) ?_ (((dataSign_congr_key _ _ _ fun p hp q hq => ?_)).trans
      (congrArg (fun m : ℕ => dataSign (configurationDimension n K m : ℕ) _)
        (boundaryCount_frontList inA i l (fun _ => 0) 0).symm))
    · rw [← itemSign_map slotItemDegree deg hf hdeg]
      have e : factorsItems ((R.map (slotItems P)).map (renameItems f)) =
          (factorsItems (R.map (slotItems P))).map f := by
        simp [factorsItems, renameItems, List.flatMap_map, List.map_flatMap]
      simp only [itemSign, hitems]
      exact congrArg (fun F => sortingSign (keyed deg (fun z => List.idxOf z F) _)) e.symm
    · have hp' := le_key_of_mem_dataItems_frontRest hfront hP hp
      have hq' := le_key_of_mem_dataItems_frontRest hfront hP hq
      exact renamePosition_lt_iff hpos ⟨hp'.1, hlen ▸ hp'.2⟩ ⟨hq'.1, hlen ▸ hq'.2⟩
  · rw [hdata]
    have e : dataItems ((R.map (slotData P)).map fun d =>
        (d.1, d.2.map fun p => (p.1, renamePosition pos k p.2))) =
        (dataItems (R.map (slotData P))).map fun p => (p.1, renamePosition pos k p.2) := by
      simp only [dataItems, List.filterMap_map, List.map_filterMap]
      rfl
    rw [e]
    refine ((perm_dataItems_frontRest i l hP).map _).trans (List.Perm.of_eq ?_)
    simp [List.map_map, comp_def, renamePosition_add]
  · rw [hdata]
    simp [List.map_map, comp_def, slotData]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] [IsManifold (𝓡∂ (n + 1)) ∞ M₁]
  [IsManifold (𝓡∂ (n + 1)) ∞ M₂] in
open Classical in
/-- **The crossings opened, piece by piece**: forms `φ` of all factors of the pieces. -/
theorem joinedSign_mul_wedgeValue (h : IsMatchedSplit S)
    (hLL : ∀ r j j', D.end₂ r = Sum.inr j → D.end₁ r = Sum.inr j' →
      variableFormDegree G₂ (c.get j.1).1 + variableFormDegree G₁ (a.get j'.1).1 = n)
    (hdim : ((factorsData ((joinedIndices S D).map (crossedFactor S D))).map Prod.fst).sum =
      (configurationDimension n K (boundaryCount G l) : ℕ))
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (φ : JoinedItem D → HomForm E)
    (hφ : ∀ i ∈ pieceIndices D, ((φ i).1 : ℤ) = (pieceFactor S D i).1.1) {N : ℕ}
    (w : Fin N → E) :
    signValue (itemSign (joinedItemDegree D) ((joinedIndices S D).map (crossedFactor S D))
          ((actionSlots V G τ l).map (joinedEmb S D)) *
        dataSign (configurationDimension n K (boundaryCount G l) : ℕ)
          (factorsData ((joinedIndices S D).map (crossedFactor S D)))) *
        wedgeValue ((openedIndices D).map φ) w =
      signValue ((joinedExponent S D
          (fun j => (seamCrossing S D j).first.1 + (seamCrossing S D j).second.1 - n)
          ((frontRest V₁ G₁ τ₁ (frontRef false D.1.1 a) k (graphFst D)).map fun z =>
            (slotDegree (graphFst D) z : ℤ)).sum).negOnePow *
          shuffleSign S * frontRestSign k (graphFst D) * frontRestSign k (graphSnd D)) *
        wedgeValue ((pieceIndices D).map φ) w := by
  set dim : ℤ := ((configurationDimension n K (boundaryCount G l) : ℕ) : ℤ) with hdim'
  set F₁ := ((frontRest V₁ G₁ τ₁ (frontRef false D.1.1 a) k (graphFst D)).map Sum.inl).map
    (pieceFactor S D) with hF₁
  set F₂ := ((frontRest V₂ G₂ τ₂ (frontRef true D.1.1 c) k (graphSnd D)).map Sum.inr).map
    (pieceFactor S D) with hF₂
  have hF : (pieceIndices D).map (pieceFactor S D) = F₁ ++ F₂ := by
    simp [hF₁, hF₂, pieceIndices]
  obtain ⟨p₁, s₁, t₁, r₁⟩ := frontRest_rename (G := G₁) (deg := joinedItemDegree D) false D.1.1
    (f := Sum.inl) Sum.inl_injective (fun _ => rfl) S.strictMono_fst
    (isGraph_frontGraph _ _ D.2.1) F₁ (by rw [hF₁, List.map_map]; rfl)
  obtain ⟨p₂, s₂, t₂, -⟩ := frontRest_rename (G := G₂) (deg := joinedItemDegree D) true D.1.1
    (f := Sum.inr) Sum.inr_injective (fun _ => rfl) S.strictMono_snd
    (isGraph_frontGraph _ _ D.2.2) F₂ (by rw [hF₂, List.map_map]; rfl)
  set act₁ := (frontRestItems V₁ G₁ τ₁ (frontRef false D.1.1 a) k).map
    (Sum.inl : _ → JoinedItem D)
  set act₂ := (frontRestItems V₂ G₂ τ₂ (frontRef true D.1.1 c) k).map
    (Sum.inr : _ → JoinedItem D)
  have hact : (act₁ ++ act₂).Perm (factorsItems (F₁ ++ F₂)) := by
    simp only [factorsItems, List.flatMap_append]
    exact p₁.append p₂
  have hnd₁ : ∀ {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace (n + 1)) M']
      {N' : Type} [TopologicalSpace N'] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N']
      [IsManifold (𝓡 n) ∞ N'] {V' : Interaction n M' ι} {G' : GaugeData n M' N'}
      {K' : ℕ} {τ' : Fin K' → V'.Monomial} {l' : List (G'.variables ι).Point} {inA : Bool},
      IsFront l' k inA → (frontRestItems V' G' τ' l' k).Nodup := fun hf =>
    (List.nodup_append.1 ((perm_slot_append_frontRestItems hf).nodup_iff.2
      nodup_actionSlots)).2.1
  have hnd : (factorsItems (F₁ ++ F₂)).Nodup := by
    refine hact.nodup_iff.1 (List.Nodup.append
      ((hnd₁ (isFront_frontList false D.1.1 a (fun _ => 0) 0)).map Sum.inl_injective)
      ((hnd₁ (isFront_frontList true D.1.1 c (fun _ => 0) 0)).map Sum.inr_injective) ?_)
    intro z hz hz'
    obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
    obtain ⟨v, -, hv⟩ := List.mem_map.1 hz'
    cases hv
  have hkey : ((dataItems (factorsData (F₁ ++ F₂))).map Prod.snd).Nodup := by
    simp only [factorsData, List.map_append, dataItems_append]
    refine ((t₁.map Prod.snd).append (t₂.map Prod.snd)).nodup_iff.2 ?_
    rw [List.map_map, List.map_map]
    have e := (((List.nodup_finRange a.length).map Sum.inl_injective).append
      ((List.nodup_finRange c.length).map Sum.inr_injective) fun z hz hz' => by
        obtain ⟨u, -, rfl⟩ := List.mem_map.1 hz
        obtain ⟨v, -, hv⟩ := List.mem_map.1 hz'
        cases hv).map (Fin.val_injective.comp S.bijective.1)
    simpa [comp_def] using e
  obtain ⟨hU, hjA⟩ := itemSign_joinedAction S D h (F₁ ++ F₂) hnd hact
  -- the pieces
  have hB : ∀ i ∈ pieceIndices D, IsBalanced (joinedItemDegree D) (pieceFactor S D i) := by
    intro i hi
    rcases List.mem_append.1 hi with hi | hi <;> obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hi
    · exact isBalanced_pieceFactor_fst S D h.deg_fst (mem_graphSlots_of_mem_frontRest hz)
    · exact isBalanced_pieceFactor_snd S D h.deg_snd (mem_graphSlots_of_mem_frontRest hz)
  have hK : K = K₁ + K₂ := by simpa using (Fintype.card_congr S.bulk).symm
  have hBd : boundaryCount G l = boundaryCount G₁ a + boundaryCount G₂ c := by
    simpa using (Fintype.card_congr S.boundary).symm
  have hpieces := itemSign_mul_dataSign_pieces (joinedItemDegree D) (act := joinedAction S D)
    (act₁ := act₁) (act₂ := act₂)
    (((n + 1 : ℤ) * (K₂ * k) + ((n : ℤ) - 1) * ((k + 1).choose 2 : ℕ)).negOnePow * shuffleSign S)
    (dim + (n : ℤ) * k) ((n : ℤ) * k)
    ((configurationDimension n K₁ (k + boundaryCount G₁ a) : ℕ) : ℤ)
    ((configurationDimension n K₂ (k + boundaryCount G₂ c) : ℕ) : ℤ) p₁ p₂ hnd hU (by
      simp only [hdim', hK, hBd, configurationDimension]
      push_cast
      ring)
  rw [s₁, s₂] at hpieces
  have hperm := itemValue_perm (joinedItemDegree D) (dim + (n : ℤ) * k) (pieceFactor S D) φ
    (act := joinedAction S D) (pieceIndices_perm D) (hF ▸ hnd) (hF ▸ hkey) (hF ▸ hjA) hB hφ w
  simp only [itemValue, hF] at hperm
  -- the crossings
  have hopen : (openedIndices D).map (pieceFactor S D) =
      (uncrossedIndices S D).map (crossedFactor S D) ++
        (List.ofFn (balancedCrossing S D)).flatMap Crossing.opened := by
    rw [map_pieceFactor_openedIndices S D h.res_fst h.res_snd h.coeff_fst h.coeff_snd]
    simp only [List.ofFn_eq_map, List.flatMap_map]
    rfl
  have hpairs : (List.ofFn (balancedCrossing S D)).flatMap Crossing.pair =
      (List.finRange k).flatMap (seamPairItems D) := by
    simp only [List.ofFn_eq_map, List.flatMap_map]
    rfl
  have hsame := ((pieceIndices_perm D).map (pieceFactor S D)).flatMap_right Prod.snd
  rw [hF] at hsame
  have hmerged : (uncrossedIndices S D).map (crossedFactor S D) ++
      ((List.finRange k).flatMap fun r => (seamCrossing S D r).merged) =
        (joinedIndices S D).map (crossedFactor S D) := by
    simp [joinedIndices, seamCrossing, List.map_flatMap]
  have hpre : ∀ f ∈ (uncrossedIndices S D).map (crossedFactor S D),
      IsBalanced (joinedItemDegree D) f := by
    intro f hf
    obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hf
    have hi' := (crossedIndices_perm S D).mem_iff.2
      (List.mem_append_left ((List.finRange k).flatMap (mergedIndices S D)) hi)
    obtain ⟨z, -, rfl⟩ : ∃ z, z ∈ (uncrossedFst D).map Sum.inl ++ (uncrossedSnd D).map Sum.inr ∧
        Sum.inl (slotEquiv S z) = i := List.mem_map.1 hi
    rcases List.mem_append.1 hi' with hz | hz
    · obtain ⟨z', hz', e⟩ := List.mem_map.1 hz
      exact isBalanced_crossedFactor S D h (Sum.inl_injective e ▸ hz')
    · simp [List.mem_flatMap] at hz
  have hcross := itemSign_mul_dataSign_crossings (joinedItemDegree D) (n : ℤ)
    (List.ofFn (balancedCrossing S D)) dim ((uncrossedIndices S D).map (crossedFactor S D))
    ((actionSlots V G τ l).map (joinedEmb S D))
    (fun x hx => by
      obtain ⟨r, rfl⟩ := List.mem_ofFn.1 hx
      exact isValid_balancedCrossing S D h hLL r)
    hpre (hopen ▸ hsame.nodup_iff.1 hnd) (by
      rw [hpairs, ← hopen]
      exact hjA.trans hsame)
    (by
      have hv : ∀ r, ((factorsData (seamCrossing S D r).merged).map Prod.fst).sum =
          (seamCrossing S D r).first.1 + (seamCrossing S D r).second.1 - n := by
        intro r
        rcases e₂ : D.end₂ r with x | j
        · obtain ⟨hf, hm⟩ := seamCrossing_of_inl S D h e₂
          simp [hm, hf]
        rcases e₁ : D.end₁ r with g | j'
        · obtain ⟨hs, hm⟩ := seamCrossing_of_inr_inl S D h e₂ e₁
          simp [hm, hs]
        obtain ⟨hf, hs, -, -, hm⟩ := seamCrossing_of_inr_inr S D h e₂ e₁
        have := hLL r j j' e₂ e₁
        simp only [hm, hf, hs, factorsData, List.map_cons, List.map_nil, List.sum_cons,
          List.sum_nil]
        omega
      rw [← hdim, ← hmerged]
      simp only [factorsData, List.map_append, List.sum_append, List.flatMap_def, List.map_flatten,
        List.sum_flatten, List.map_map, List.ofFn_eq_map]
      refine congrArg _ (congrArg List.sum (List.map_congr_left fun r _ => ?_))
      simp only [factorsData, List.map_map] at hv
      simpa [balancedCrossing] using (hv r).symm)
  rw [itemSign_mul_dataSign_balancedCrossing S D h hLL, hmerged, ← hopen, hpairs,
    List.length_ofFn] at hcross
  have hsec : ∀ r : Fin k,
      (((n : ℤ) * ((seamCrossing S D r).secondItems.map (joinedItemDegree D)).sum : ℤ) : ZMod 2) =
        0 := by
    intro r
    rcases e₁ : D.end₁ r with g | j'
    · have hf : g.field = Sum.inr (D.1.1 r) := by
        have := D.field_end₁ r
        rwa [e₁] at this
      simp [seamCrossing, e₁, slotItemDegree, field_behindInsertion, hf, fieldDegree]
      have hm : ∀ x : ZMod 2, x * (x - 1) = 0 := by decide
      exact hm _
    · simp [seamCrossing, e₁]
  -- the exponent
  have hA : itemSign (joinedItemDegree D) ((joinedIndices S D).map (crossedFactor S D))
        ((actionSlots V G τ l).map (joinedEmb S D)) *
      dataSign dim (factorsData ((joinedIndices S D).map (crossedFactor S D))) =
      (crossingExponent (joinedItemDegree D) n dim
          (List.ofFn (balancedCrossing S D))).negOnePow *
        (itemSign (joinedItemDegree D) ((openedIndices D).map (pieceFactor S D))
            (joinedAction S D) *
        dataSign (dim + (n : ℤ) * k) (factorsData ((openedIndices D).map (pieceFactor S D)))) := by
    rw [joinedAction, hcross, ← mul_assoc, Int.units_mul_self, one_mul]
  rw [hA, signValue_mul, mul_assoc, ← hperm, hpieces, ← mul_assoc, ← signValue_mul]
  refine congrArg (fun u => signValue u * _) ?_
  have hT : ∀ {W : GradedSpace} (L : List W.Point) (f : Fin L.length → ℕ),
      degreeTotal ((List.finRange L.length).map fun j => (W.degree (L.get j).1, f j)) =
        W.listDegree L := fun L f => by
    simp only [degreeTotal, GradedSpace.listDegree, List.map_map, comp_def]
    conv_rhs => rw [← List.map_get_finRange L, List.map_map]
    rfl
  rw [r₁, degreeTotal_perm t₁, degreeTotal_perm t₂, crossParity_perm_left t₁,
    crossParity_perm_right t₂, hT a, hT c]
  simp only [← mul_assoc, ← Int.negOnePow_add]
  refine congrArg (· * frontRestSign k (graphSnd D)) (congrArg (· * frontRestSign k (graphFst D))
    (congrArg (· * shuffleSign S) (negOnePow_congr_cast ?_)))
  have hce := crossingExponent_ofFn (joinedItemDegree D) (n : ℤ) dim (balancedCrossing S D)
  push_cast at hce hsec ⊢
  rw [hce]
  simp only [joinedExponent, balancedCrossing, ← hdim']
  push_cast
  simp only [hsec, zero_add]
  ring

end QuantisationTheory.BVBFV
