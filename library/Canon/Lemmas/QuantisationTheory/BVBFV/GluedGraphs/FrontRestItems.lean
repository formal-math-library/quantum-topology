/-
The factors of a graph behind the fields in front, with their items and parameters.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GluedGraphs.JoinedPerms
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.InteriorFaces.SplitSign

/-!
# The factors behind the fields in front

The factors of a graph that are not fields in front have the items of the action without the
vertices in front and the parameters of the other variables; their sign is the sign of sorting
these items into them and of moving the parameters out.

## Main results

* `QuantisationTheory.BVBFV.isGraph_frontGraph`: the graph of a pairing with seam ends.
* `QuantisationTheory.BVBFV.perm_factorsItems_frontRest`: the items.
* `QuantisationTheory.BVBFV.frontRestSign_eq_itemSign`: **the sign.**
* `QuantisationTheory.BVBFV.perm_dataItems_frontRest`: the parameters.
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
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {K : ℕ} {τ : Fin K → V.Monomial}
  {l : List (G.variables ι).Point} {P : HalfEdge V G τ l → HalfEdge V G τ l ⊕ Fin l.length}
  {k : ℕ} {inA : Bool}

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A pairing with seam ends gives a graph on fields in front. -/
theorem isGraph_frontGraph (i : Fin k → ι) (a : List (G.variables ι).Point)
    {p : GraphEnd V G τ a ⊕ Fin k → GraphEnd V G τ a ⊕ Fin k}
    (hp : IsEndPairing (Sum.elim endField fun r => bif inA then Sum.inr (i r) else Sum.inl (i r))
      (seamOk endOk) p) :
    IsGraph V G τ (frontRef inA i a) (frontGraph inA i a τ p) :=
  isGraph_pairingGraph ((isEndPairing_frontEnds_iff inA i a τ (fun _ => 0) 0 p).2 hp)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A factor behind the fields is a factor of the graph. -/
theorem mem_graphSlots_of_mem_frontRest {z : GraphSlot V G τ l}
    (hz : z ∈ frontRest V G τ l k P) : z ∈ graphSlots V G τ l P :=
  (((List.Sublist.refl _).append ((List.filter_sublist).map _)).append
    (List.Sublist.refl _)).subset hz

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The fields in front and the other factors are all. -/
theorem perm_slot_append_frontRest (h : IsFront l k inA) :
    ((List.finRange k).map (h.slot (τ := τ)) ++ frontRest V G τ l k P).Perm
      (graphSlots V G τ l P) := by
  simp only [frontRest, graphSlots, ← List.append_assoc]
  refine List.Perm.append_right _ ?_
  conv_rhs => rw [finRange_eq_castLE_append h.le, List.map_append, ← List.append_assoc]
  refine List.Perm.append_right _ ?_
  rw [List.map_map]
  exact List.perm_append_comm

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The vertices in front and the other items are the action. -/
theorem perm_slot_append_frontRestItems (h : IsFront l k inA) :
    ((List.finRange k).map (h.slot (τ := τ)) ++ frontRestItems V G τ l k).Perm
      (actionSlots V G τ l) := by
  have hlow : (List.finRange (boundaryCount G l)).filter (fun b => b.1 < k) =
      (List.finRange k).map (Fin.castLE h.le) := by
    conv_lhs => rw [finRange_eq_castLE_append h.le]
    rw [List.filter_append, List.filter_eq_self.2, List.filter_eq_nil_iff.2, List.append_nil]
    · intro b hb
      have := (List.mem_filter.1 hb).2
      simp only [decide_eq_true_eq] at this ⊢
      omega
    · intro b hb
      obtain ⟨r, -, rfl⟩ := List.mem_map.1 hb
      simp [Fin.castLE]
  simp only [frontRestItems, actionSlots, hlow]
  conv_rhs =>
    rw [finRange_eq_castLE_append h.le, List.flatMap_append]
  refine List.Perm.trans ?_ ((((flatMap_cons_perm ((List.finRange k).map (Fin.castLE h.le))
    (fun b => (Sum.inl (Sum.inr b) : GraphSlot V G τ l))
    fun b => (boundaryInsertions V G τ l b).map Sum.inr).symm).append_right _).append_left _)
  rw [List.map_map]
  rw [show h.slot (τ := τ) = fun r => Sum.inl (Sum.inr (Fin.castLE h.le r)) from rfl]
  simp only [← Multiset.coe_eq_coe, ← Multiset.coe_add, comp_def]
  abel

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The items of the factors behind the fields.** -/
theorem perm_factorsItems_frontRest (h : IsFront l k inA) (hP : IsGraph V G τ l P) :
    (factorsItems ((frontRest V G τ l k P).map (slotItems P))).Perm
      (frontRestItems V G τ l k) := by
  refine (List.perm_append_left_iff ((List.finRange k).map (h.slot (τ := τ)))).1
    (List.Perm.trans ?_ ((perm_factorsItems_slotItems hP.1).trans
      (perm_slot_append_frontRestItems h).symm))
  refine List.Perm.trans (List.Perm.of_eq ?_)
    (((perm_slot_append_frontRest (P := P) h).map (slotItems P)).flatMap_right _)
  simp only [factorsItems, List.map_append, List.map_map, List.flatMap_append, List.flatMap_map,
    slotItems, comp_apply, IsFront.slot, slotBlock]
  rw [← List.map_eq_flatMap]
  rfl

open Classical in
omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The sign of the factors behind the fields** is that of sorting their items and moving their
parameters out. -/
theorem frontRestSign_eq_itemSign (h : IsFront l k inA) (hP : IsGraph V G τ l P) :
    frontRestSign k P =
      itemSign slotItemDegree ((frontRest V G τ l k P).map (slotItems P))
          (frontRestItems V G τ l k) *
        dataSign (configurationDimension n K (boundaryCount G l) : ℕ)
          ((frontRest V G τ l k P).map (slotData P)) := by
  rw [frontRestSign]
  refine congrArg (· * _) (itemSign_eq_sortingSign_key slotItemDegree
    (slotKey (HalfEdge.rank P)) ?_ fun z hz =>
      (perm_factorsItems_frontRest h hP).mem_iff.2 hz).symm
  have hsub : ((frontRest V G τ l k P).flatMap (slotBlock P)).Sublist
      ((graphSlots V G τ l P).flatMap (slotBlock P)) :=
    List.Sublist.flatMap (((List.Sublist.refl _).append ((List.filter_sublist).map _)).append
      (List.Sublist.refl _)) _
  have e : factorsItems ((frontRest V G τ l k P).map (slotItems P)) =
      (frontRest V G τ l k P).flatMap (slotBlock P) := by
    simp [factorsItems, slotItems, List.flatMap_map]
  rw [e]
  exact (pairwise_slotKey_rank hP).sublist hsub

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- A parameter behind the fields stands at a later position. -/
theorem le_key_of_mem_dataItems_frontRest (h : IsFront l k inA) (hP : IsGraph V G τ l P)
    {q : ℤ × ℕ} (hq : q ∈ dataItems ((frontRest V G τ l k P).map (slotData P))) :
    k ≤ q.2 ∧ q.2 < l.length := by
  simp only [dataItems, List.mem_filterMap, List.mem_map] at hq
  obtain ⟨_, ⟨z, hz, rfl⟩, hq⟩ := hq
  obtain ⟨c, hc, rfl⟩ := Option.map_eq_some_iff.1 hq
  exact ⟨h.le_position hP hz hc, c.2⟩

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **The parameters behind the fields** are those of the other variables. -/
theorem perm_dataItems_frontRest (i : Fin k → ι) (a : List (G.variables ι).Point)
    {Q : HalfEdge V G τ (frontRef inA i a) →
      HalfEdge V G τ (frontRef inA i a) ⊕ Fin (frontRef inA i a).length}
    (hQ : IsGraph V G τ (frontRef inA i a) Q) :
    (dataItems ((frontRest V G τ (frontRef inA i a) k Q).map (slotData Q))).Perm
      ((List.finRange a.length).map fun j => ((G.variables ι).degree (a.get j).1, k + j.1)) := by
  have h := isFront_frontList (G := G) inA i a (fun _ => 0) 0
  set d := fun c : Fin (frontRef inA i a).length =>
    (parameterDegree (frontRef inA i a) (some c), (c : ℕ))
  have e₁ : dataItems ((frontRest V G τ (frontRef inA i a) k Q).map (slotData Q)) =
      (dataItems (((List.finRange k).map (h.slot (τ := τ)) ++
        frontRest V G τ (frontRef inA i a) k Q).map (slotData Q))).filter fun q => k ≤ q.2 := by
    rw [List.map_append, dataItems_append, List.filter_append, List.filter_eq_nil_iff.2,
      List.filter_eq_self.2 fun q hq =>
        decide_eq_true (le_key_of_mem_dataItems_frontRest h hQ hq).1,
      List.nil_append]
    intro q hq
    simp only [dataItems, List.mem_filterMap, List.mem_map] at hq
    obtain ⟨_, ⟨_, ⟨r, -, rfl⟩, rfl⟩, hq⟩ := hq
    simp only [slotData, IsFront.slot, slotPosition, Option.map_some, Option.some.injEq] at hq
    subst hq
    simp only [decide_eq_true_eq, not_le, h.position (Fin.castLE h.le r) r.2]
    exact r.2
  rw [e₁]
  refine ((((perm_slot_append_frontRest h).map (slotData Q)).filterMap Prod.snd).filter _).trans
    (((perm_dataItems_graphSlots hQ).filter _).trans ?_)
  rw [List.filter_map]
  refine List.Perm.trans (List.Perm.map d (l₂ := (List.finRange a.length).map
    (behindPosition inA i a)) ((List.perm_ext_iff_of_nodup
      ((List.nodup_finRange _).filter _) ((List.nodup_finRange _).map fun j j' e => ?_)).2
        fun c => ?_)) (List.Perm.of_eq ?_)
  · simpa [behindPosition, Fin.ext_iff] using e
  · simp only [List.mem_filter, List.mem_finRange, true_and, List.mem_map, comp_apply,
      decide_eq_true_eq]
    constructor
    · intro hc
      have := c.2
      have hl := length_frontList (G := G) inA i a (fun _ => 0) 0
      exact ⟨⟨c.1 - k, by simp only [frontRef] at *; omega⟩,
        Fin.ext (by simp [behindPosition]; omega)⟩
    · rintro ⟨j, rfl⟩
      simp [behindPosition]
  · rw [List.map_map]
    refine List.map_congr_left fun j _ => ?_
    simp only [d, comp_apply, parameterDegree, get_behindPosition]
    rfl

end QuantisationTheory.BVBFV
