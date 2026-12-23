/-
The relations of the nodes and of the line layer of a configuration.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Configuration.Dimension
import Mathlib.RingTheory.MvPolynomial.Basic
import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Algebra.MvPolynomial.Supported

/-!
# The relations of a configuration

The root of a node is its class less the class of the node containing it.  The product of `1 + t η`
over the roots `η` on the chain of a node is the total Chern series of the quotient of the block by
the node.  So the series of `low` divided by that of the node is the total Chern series of the
quotient of the node by `low`, and its coefficient one above the rank is the relation of the node;
the relation of the line layer is the product of the differences with all its roots.  Both lift to
polynomials over the parameters that vanish at every fixed point, so they are in the radical.

* `HodgeRiemann.Configuration.chernSeries`, `HodgeRiemann.Configuration.segreSeries`.
* `HodgeRiemann.Configuration.nodeRelation`, `HodgeRiemann.Configuration.layerRelation`.
* `HodgeRiemann.Configuration.IsValidWith.nodeRelation_mem_radical`,
  `HodgeRiemann.Configuration.IsValidWith.layerRelation_mem_radical`.
* `HodgeRiemann.Configuration.map_nodeRelation_eq_zero`: the criterion for the relation of a node
  to vanish in another algebra.
-/

open Finset MvPolynomial

namespace HodgeRiemann.Configuration

variable {X V : Type} [Fintype X] [DecidableEq X] [DecidableEq V] (c : Configuration X V) {k : ℕ}
  (arr : Fin k → c.Arrow)

/-- The class of the line between a node and the node containing it. -/
noncomputable def nodeRoot (r : Fin c.numNodes) : MvPolynomial c.Gen ℝ :=
  MvPolynomial.X (Sum.inl r) - c.nodeClass (c.up r)

/-- The total Chern series of the quotient of the block by a node. -/
noncomputable def chernSeries (r : Fin c.numNodes) : PowerSeries (MvPolynomial c.Gen ℝ) :=
  (match _h : c.up r with
    | none => 1
    | some s => chernSeries s) * (1 + PowerSeries.C (c.nodeRoot r) * PowerSeries.X)
termination_by r.val
decreasing_by exact c.up_lt r s _h

/-- The inverse of the total Chern series of the quotient of the block by a node. -/
noncomputable def segreSeries (r : Fin c.numNodes) : PowerSeries (MvPolynomial c.Gen ℝ) :=
  (match _h : c.up r with
    | none => 1
    | some s => segreSeries s) * PowerSeries.mk fun n => (-c.nodeRoot r) ^ n
termination_by r.val
decreasing_by exact c.up_lt r s _h

/-- The Chern series of an optional node, `1` for `none`. -/
noncomputable def optChernSeries (o : Option (Fin c.numNodes)) :
    PowerSeries (MvPolynomial c.Gen ℝ) :=
  o.elim 1 c.chernSeries

theorem chernSeries_eq (r : Fin c.numNodes) : c.chernSeries r =
    c.optChernSeries (c.up r) * (1 + PowerSeries.C (c.nodeRoot r) * PowerSeries.X) := by
  rw [chernSeries]
  rcases hu : c.up r with _ | s <;> simp [optChernSeries]

theorem segreSeries_eq (r : Fin c.numNodes) : c.segreSeries r =
    (c.up r).elim 1 c.segreSeries * PowerSeries.mk fun n => (-c.nodeRoot r) ^ n := by
  rw [segreSeries]
  rcases hu : c.up r with _ | s <;> simp

theorem geometric_mul_one_add {R : Type*} [CommRing R] (a : R) :
    (PowerSeries.mk fun n => (-a) ^ n) * (1 + PowerSeries.C a * PowerSeries.X) = 1 := by
  ext n
  cases n with
  | zero => simp
  | succ n =>
    rw [mul_add, mul_one, map_add, ← mul_assoc, PowerSeries.coeff_succ_mul_X,
      PowerSeries.coeff_mul_C, PowerSeries.coeff_mk, PowerSeries.coeff_mk, pow_succ,
      PowerSeries.coeff_one, if_neg n.succ_ne_zero]
    ring

theorem segreSeries_mul_chernSeries : ∀ r : Fin c.numNodes,
    c.segreSeries r * c.chernSeries r = 1 := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    rw [segreSeries_eq, chernSeries_eq, mul_mul_mul_comm, geometric_mul_one_add, mul_one]
    rcases hu : c.up r with _ | s
    · simp [optChernSeries]
    · simpa [optChernSeries] using ih s (c.up_lt r s hu)

/-- The number of coordinates left for a node. -/
def nodeRank (r : Fin c.numNodes) : ℕ :=
  ((c.low r).map c.codim).getD (c.blockSet (c.nodeBlock r)).card - ((c.up r).map c.codim).getD 0

/-- The relation of a node: the Chern class of the node modulo `low` one above its rank. -/
noncomputable def nodeRelation (r : Fin c.numNodes) : MvPolynomial c.Gen ℝ :=
  PowerSeries.coeff (c.nodeRank r) (c.optChernSeries (c.low r) * c.segreSeries r)

/-- The class of the root of the line layer at an entry. -/
noncomputable def rootClass (e : c.Entry arr) : MvPolynomial c.Gen ℝ :=
  (c.nodeClass ((arr e.1).src e.2.1.1.castSucc) - c.nodeClass ((arr e.1).src e.2.1.1.succ)) -
    (c.nodeClass ((arr e.1).tgt e.2.1.2.castSucc) - c.nodeClass ((arr e.1).tgt e.2.1.2.succ))

/-- The relation of the line layer: the product of the differences with all its roots. -/
noncomputable def layerRelation : MvPolynomial c.Gen ℝ :=
  MvPolynomial.X (Sum.inr (Sum.inr ())) *
    ∏ e : c.Entry arr, (MvPolynomial.X (Sum.inr (Sum.inr ())) - c.rootClass arr e)

variable {c} {arr}

/-- A lift over the parameters that vanishes at all fixed points is in the radical. -/
theorem IsValidWith.map_mem_radical (h : c.IsValidWith arr)
    {F : MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ)}
    (hF : ∀ p : c.Point arr, MvPolynomial.aeval (c.genValue arr p) F = 0) :
    MvPolynomial.map constantCoeff F ∈ c.radical arr := by
  obtain ⟨Φ, hΦ, hdeg⟩ := h.exists_linearMap_localSum
  refine h.mem_radical_iff.2 fun g => ?_
  have hg : MvPolynomial.map (constantCoeff (σ := c.Param k) (R := ℝ))
      (MvPolynomial.map MvPolynomial.C g) = g := by
    rw [MvPolynomial.map_map, MvPolynomial.constantCoeff_comp_C, MvPolynomial.map_id]
  rw [← hg, ← map_mul, ← hdeg]
  have h0 : Φ (F * MvPolynomial.map MvPolynomial.C g) = 0 := by
    refine IsFractionRing.injective (MvPolynomial (c.Param k) ℝ)
      (FractionRing (MvPolynomial (c.Param k) ℝ)) ?_
    rw [hΦ, map_zero]
    exact sum_eq_zero fun p _ => by rw [map_mul, hF p, zero_mul, map_zero, zero_div]
  rw [h0, map_zero]

/-- The value of a lifted polynomial at a fixed point. -/
theorem aeval_genValue_map (p : c.Point arr) (f : MvPolynomial c.Gen ℝ) :
    MvPolynomial.aeval (c.genValue arr p)
        (MvPolynomial.map (MvPolynomial.C (σ := c.Param k)) f) = c.value arr p f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => simp only [map_add, hf, hg]
  | mul_X f i hf =>
    simp only [map_mul, MvPolynomial.map_X, MvPolynomial.aeval_X, hf]
    rfl

/-- The value of the class of an optional node. -/
theorem value_nodeClass (p : c.Point arr) {v : V} {o : Option (Fin c.numNodes)}
    (ho : ∀ s, o = some s → c.nodeBlock s = v) :
    c.value arr p (c.nodeClass o) = c.chern p.1.1.2 v o := by
  cases o with
  | none => simp [nodeClass, chern, upSet]
  | some s => simp [nodeClass, value, ho s rfl]

/-- The value of the root of a node is the picked coordinate. -/
theorem IsValidWith.value_nodeRoot (h : c.IsValidWith arr) (p : c.Point arr)
    (r : Fin c.numNodes) :
    c.value arr p (c.nodeRoot r) = c.coord k (p.1.1.2 r) := by
  rw [nodeRoot, map_sub, value_nodeClass p (fun s hs => h.valid.up_block r s hs),
    h.valid.coord_pick (c.isPickBelow_all p.1.2.2.1 _)]
  simp [value]

/-- The value of the class of a root: the root plus the scalar of its arrow. -/
theorem IsValidWith.value_rootClass (h : c.IsValidWith arr) (p : c.Point arr)
    (e : c.Entry arr) :
    c.value arr p (c.rootClass arr e) =
      c.root arr p.1 (some e) + MvPolynomial.X (Sum.inr e.1) := by
  obtain ⟨a, ⟨r, s⟩, hrs⟩ := e
  simp only [rootClass, map_sub, root,
    value_nodeClass p ((h.arrow a).src_block r.castSucc),
    value_nodeClass p ((h.arrow a).src_block r.succ),
    value_nodeClass p ((h.arrow a).tgt_block s.castSucc),
    value_nodeClass p ((h.arrow a).tgt_block s.succ)]
  ring

/-- The values of the Chern series of a node are the products over the coordinates outside its
kernel set. -/
theorem IsValidWith.map_value_chernSeries (h : c.IsValidWith arr) (p : c.Point arr) :
    ∀ r : Fin c.numNodes, PowerSeries.map (c.value arr p).toRingHom (c.chernSeries r) =
      ∏ x ∈ c.blockSet (c.nodeBlock r) \ c.kernel p.1.1.2 r,
        (1 + PowerSeries.C (c.coord k x) * PowerSeries.X) := by
  intro r
  induction r using WellFoundedLT.induction with
  | _ r ih =>
    have hup : PowerSeries.map (c.value arr p).toRingHom (c.optChernSeries (c.up r)) =
        ∏ x ∈ c.blockSet (c.nodeBlock r) \ c.upSet p.1.1.2 (c.nodeBlock r) (c.up r),
          (1 + PowerSeries.C (c.coord k x) * PowerSeries.X) := by
      rcases hu : c.up r with _ | s
      · simp [optChernSeries, upSet]
      · rw [← h.valid.up_block r s hu]
        exact ih s (c.up_lt r s hu)
    have hmem := c.pick_mem_upSet p.1 r
    have hB : p.1.1.2 r ∈ c.blockSet (c.nodeBlock r) :=
      upSet_subset_blockSet h.valid p.1.1.2 (h.valid.up_block r) hmem
    rw [chernSeries_eq, map_mul, hup, kernel_eq, sdiff_erase hB,
      prod_insert (by simp [hmem]), mul_comm]
    simp [h.value_nodeRoot p r]

theorem coeff_prod_one_add_eq_zero {ι R : Type*} [CommRing R] (s : Finset ι) (a : ι → R) :
    ∀ n, #(s) < n →
      PowerSeries.coeff n (∏ x ∈ s, (1 + PowerSeries.C (a x) * PowerSeries.X)) = 0 := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro n hn
    rw [prod_empty, PowerSeries.coeff_one, if_neg (by simp at hn; omega)]
  | insert x s hx ih =>
    intro n hn
    rw [card_insert_of_notMem hx] at hn
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 1 ≤ n by omega)
    rw [prod_insert hx, add_mul, one_mul, map_add, mul_assoc, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_succ_X_mul, ih _ (by omega), ih _ (by omega), mul_zero, add_zero]

/-- A ring map kills the relation of a node if it sends the series of `low` to that of the node
times fewer linear factors than the rank. -/
theorem map_nodeRelation_eq_zero {Q ι : Type*} [CommRing Q] (φ : MvPolynomial c.Gen ℝ →+* Q)
    (r : Fin c.numNodes) {s : Finset ι} (y : ι → Q) (hs : #(s) < c.nodeRank r)
    (h : PowerSeries.map φ (c.optChernSeries (c.low r)) =
      PowerSeries.map φ (c.chernSeries r) * ∏ x ∈ s, (1 + PowerSeries.C (y x) * PowerSeries.X)) :
    φ (c.nodeRelation r) = 0 := by
  rw [nodeRelation, ← PowerSeries.coeff_map, map_mul, h, mul_right_comm, ← map_mul,
    mul_comm (c.chernSeries r), segreSeries_mul_chernSeries, map_one, one_mul]
  exact coeff_prod_one_add_eq_zero s y _ hs

/-- The coordinates left for a node, apart from the picked one, are one less than its rank. -/
theorem IsValid.card_kernel_sdiff_lowSet (hc : c.IsValid) {pick : Fin c.numNodes → X}
    (hp : c.IsPick pick) (r : Fin c.numNodes) :
    #(c.kernel pick r \ c.lowSet pick (c.low r)) + 1 = c.nodeRank r := by
  have h := card_node_weights hc hp r
  rw [nodeRank]
  omega

variable (k) in
/-- The lift over the parameters of the series whose coefficient is the relation of a node. -/
noncomputable def nodeSeriesLift (r : Fin c.numNodes) :
    PowerSeries (MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ)) :=
  ((c.low r).elim (∏ x ∈ c.blockSet (c.nodeBlock r),
      (1 + PowerSeries.C (MvPolynomial.C (c.coord k x)) * PowerSeries.X)) fun _ => 1) *
    PowerSeries.map (MvPolynomial.map MvPolynomial.C) (c.optChernSeries (c.low r) * c.segreSeries r)

/-- The relation of a node is in the radical. -/
theorem IsValidWith.nodeRelation_mem_radical (h : c.IsValidWith arr) (r : Fin c.numNodes) :
    c.nodeRelation r ∈ c.radical arr := by
  have hcc : MvPolynomial.map (constantCoeff (σ := c.Param k) (R := ℝ))
      (PowerSeries.coeff (c.nodeRank r) (nodeSeriesLift k r)) = c.nodeRelation r := by
    rw [← PowerSeries.coeff_map, nodeSeriesLift, map_mul, nodeRelation]
    have h1 : PowerSeries.map (MvPolynomial.map (constantCoeff (σ := c.Param k) (R := ℝ)))
        ((c.low r).elim (∏ x ∈ c.blockSet (c.nodeBlock r),
          (1 + PowerSeries.C (MvPolynomial.C (c.coord k x)) * PowerSeries.X)) fun _ => 1) =
        (1 : PowerSeries (MvPolynomial c.Gen ℝ)) := by
      cases c.low r <;> simp
    have h2 : (MvPolynomial.map (constantCoeff (σ := c.Param k) (R := ℝ))).comp
        (MvPolynomial.map MvPolynomial.C) = RingHom.id (MvPolynomial c.Gen ℝ) := by
      refine MvPolynomial.ringHom_ext (fun a => ?_) fun i => ?_ <;> simp
    rw [h1, one_mul, ← RingHom.comp_apply, ← PowerSeries.map_comp, h2, PowerSeries.map_id]
    rfl
  rw [← hcc]
  refine h.map_mem_radical fun p => ?_
  have hev : (MvPolynomial.aeval (c.genValue arr p)).toRingHom.comp
      (MvPolynomial.map MvPolynomial.C) = (c.value arr p).toRingHom :=
    RingHom.ext fun f => aeval_genValue_map p f
  rw [show MvPolynomial.aeval (c.genValue arr p) (PowerSeries.coeff (c.nodeRank r)
      (nodeSeriesLift k r)) = PowerSeries.coeff (c.nodeRank r) (PowerSeries.map
        (MvPolynomial.aeval (c.genValue arr p)).toRingHom (nodeSeriesLift k r)) from
    (PowerSeries.coeff_map _ _ _).symm]
  set P : Finset X → PowerSeries (MvPolynomial (c.Param k) ℝ) := fun s =>
    ∏ x ∈ s, (1 + PowerSeries.C (c.coord k x) * PowerSeries.X) with hP
  set K := c.kernel p.1.1.2 r
  set B := c.blockSet (c.nodeBlock r)
  set L := c.lowSet p.1.1.2 (c.low r) with hL
  have hval : PowerSeries.map (MvPolynomial.aeval (c.genValue arr p)).toRingHom
      (nodeSeriesLift k r) =
      P (B \ L) * PowerSeries.map (c.value arr p).toRingHom (c.segreSeries r) := by
    rw [nodeSeriesLift, map_mul, ← RingHom.comp_apply, ← PowerSeries.map_comp, hev, map_mul,
      ← mul_assoc]
    congr 1
    rcases hl : c.low r with _ | s
    · simp [optChernSeries, P, B, hL, hl, lowSet]
    · simp only [optChernSeries, P, B, hL, hl, lowSet, Option.elim_some, map_one, one_mul]
      rw [← h.valid.low_block r s hl]
      exact h.map_value_chernSeries p s
  have hsplit : P (B \ L) = P (K \ L) * P (B \ K) := by
    have hLK : L ⊆ K := lowSet_subset_kernel h.valid p.1.2.2.1 r
    have hKB : K ⊆ B := kernel_subset_blockSet h.valid p.1.1.2 r
    simp only [hP]
    rw [← prod_union (disjoint_left.2 fun x hx hx' => (mem_sdiff.1 hx').2 (mem_sdiff.1 hx).1)]
    refine prod_congr ?_ fun _ _ => rfl
    ext x
    by_cases hxK : x ∈ K
    · simp [hxK, hKB hxK]
    · simpa [hxK] using fun _ hx => hxK (hLK hx)
  have hinv : P (B \ K) * PowerSeries.map (c.value arr p).toRingHom (c.segreSeries r) = 1 := by
    rw [show P (B \ K) = _ from (h.map_value_chernSeries p r).symm, ← map_mul, mul_comm,
      segreSeries_mul_chernSeries, map_one]
  rw [hval, hsplit, mul_assoc, hinv, mul_one]
  exact coeff_prod_one_add_eq_zero _ _ _
    (Nat.lt_of_lt_of_eq (Nat.lt_succ_self _) (h.valid.card_kernel_sdiff_lowSet p.1.2.2.1 r))

variable (c arr) in
/-- The product of the differences of the class of the layer with the lifts of its roots. -/
noncomputable def layerLift : MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ) :=
  ∏ e : c.Entry arr, (MvPolynomial.map MvPolynomial.C
      (MvPolynomial.X (Sum.inr (Sum.inr ())) - c.rootClass arr e) +
    MvPolynomial.C (MvPolynomial.X (Sum.inr e.1)))

theorem map_constantCoeff_layerLift :
    MvPolynomial.map constantCoeff (c.layerLift arr) =
      ∏ e : c.Entry arr, (MvPolynomial.X (Sum.inr (Sum.inr ())) - c.rootClass arr e) := by
  rw [layerLift, map_prod]
  refine prod_congr rfl fun e _ => ?_
  rw [map_add, MvPolynomial.map_map, MvPolynomial.constantCoeff_comp_C, MvPolynomial.map_id]
  simp

/-- The value of the lift of the layer is the product of the differences with the roots. -/
theorem IsValidWith.aeval_layerLift (h : c.IsValidWith arr) (p : c.Point arr) :
    MvPolynomial.aeval (c.genValue arr p) (c.layerLift arr) =
      ∏ e : c.Entry arr, (c.root arr p.1 p.2 - c.root arr p.1 (some e)) := by
  rw [layerLift, map_prod]
  refine prod_congr rfl fun e _ => ?_
  rw [map_add, aeval_genValue_map, map_sub, h.value_rootClass]
  simp [value]
  ring

/-- The relation of the line layer is in the radical. -/
theorem IsValidWith.layerRelation_mem_radical (h : c.IsValidWith arr) :
    c.layerRelation arr ∈ c.radical arr := by
  have hmap : MvPolynomial.map constantCoeff
      ((MvPolynomial.X (Sum.inr (Sum.inr ())) :
        MvPolynomial c.Gen (MvPolynomial (c.Param k) ℝ)) * c.layerLift arr) =
      c.layerRelation arr := by
    rw [map_mul, map_constantCoeff_layerLift, layerRelation]
    simp
  rw [← hmap]
  refine h.map_mem_radical fun p => ?_
  rw [map_mul, h.aeval_layerLift, MvPolynomial.aeval_X]
  obtain ⟨q, e⟩ := p
  cases e with
  | none => simp [genValue, value, root]
  | some e => rw [prod_eq_zero (mem_univ e) (sub_self _), mul_zero]

end HodgeRiemann.Configuration
