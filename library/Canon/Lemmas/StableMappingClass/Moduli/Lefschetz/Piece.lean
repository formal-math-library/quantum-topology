/-
The local models of a family of curves in which nodes open.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Piece

/-!
# The models over the parameters

The parameters `Param c N n` of a branched cover are read in linear coordinates `L` on a space `V`.
Over `V` the models of the critical points and nodes fit together in open subsets of `V × ℂ`.  The
model of a critical point consists of the `(b, u)` with `‖u² + δ(b)‖ < 4`.  In the model of a node
with smoothing parameter `t` the points over `b` are the solutions of `u v = t(b)`; they are
recorded by `v` and by the point `a` that has `u` in place of `t(b)`, so they are free.  The annuli
`1 < ‖z‖ < 2` are glued by `u² + δ = z²` and `u + v + δ = z`.

## Main definitions

* `nodeSmoothing L k`, `nodeDirection L k`: the functional `t` and a vector on which it is `1`.
* `partBase L p`, `partRadius L p`: the parameter of a point of a model and the function `‖z‖`.
* `partOf s`, `toPart L s`: the model glued to the annulus at a disc, and the gluing map.
* `partSide L p`, `fromPart L p`: their inverse.
-/

open Set Metric Filter Topology

noncomputable section

namespace StableMappingClass.Moduli

variable {c N n : ℕ} {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
  (L : V ≃L[ℂ] Param c N n)

/-- The critical value at a critical point, as a functional. -/
def critValue (j : Fin c) : V →L[ℂ] ℂ :=
  ((ContinuousLinearMap.proj j).comp (ContinuousLinearMap.fst ℂ _ _)).comp
    (L : V →L[ℂ] Param c N n)

/-- The value at a node, as a functional. -/
def nodeValue (k : Fin N) : V →L[ℂ] ℂ :=
  ((ContinuousLinearMap.fst ℂ ℂ ℂ).comp ((ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))).comp
    (L : V →L[ℂ] Param c N n)

/-- The smoothing parameter of a node, as a functional. -/
def nodeSmoothing (k : Fin N) : V →L[ℂ] ℂ :=
  ((ContinuousLinearMap.snd ℂ ℂ ℂ).comp ((ContinuousLinearMap.proj k).comp
    ((ContinuousLinearMap.fst ℂ _ _).comp (ContinuousLinearMap.snd ℂ _ _)))).comp
    (L : V →L[ℂ] Param c N n)

/-- The functional reads the value at the critical point. -/
theorem critValue_apply (j : Fin c) (b : V) : critValue L j b = (L b).1 j := rfl

/-- The functional reads the value at the node. -/
theorem nodeValue_apply (k : Fin N) (b : V) : nodeValue L k b = ((L b).2.1 k).1 := rfl

/-- The functional reads the smoothing parameter. -/
theorem nodeSmoothing_apply (k : Fin N) (b : V) : nodeSmoothing L k b = ((L b).2.1 k).2 := rfl

/-- The direction in which only the smoothing parameter of one node changes. -/
def nodeDirection (k : Fin N) : V :=
  L.symm (0, Pi.single k (0, 1), 0)

/-- The smoothing parameter is `1` on its direction. -/
@[simp]
theorem nodeSmoothing_nodeDirection (k : Fin N) : nodeSmoothing L k (nodeDirection L k) = 1 := by
  simp [nodeSmoothing_apply, nodeDirection]

/-- The value at the node does not change in this direction. -/
@[simp]
theorem nodeValue_nodeDirection (k : Fin N) : nodeValue L k (nodeDirection L k) = 0 := by
  simp [nodeValue_apply, nodeDirection]

/-- The models: one for each critical point and one for each node. -/
abbrev Part (c N : ℕ) : Type :=
  Fin c ⊕ Fin N

/-- The parameter over which a point of a model lies: at a node the product `u v` replaces `u`. -/
def partBase : Part c N → V × ℂ → V
  | .inl _, y => y.1
  | .inr k, y => y.1 + (nodeSmoothing L k y.1 * (y.2 - 1)) • nodeDirection L k

/-- The function on a model whose value is `‖z‖` where it is glued to an annulus. -/
def partRadius : Part c N → V × ℂ → ℝ
  | .inl j, y => Real.sqrt ‖y.2 ^ 2 + critValue L j y.1‖
  | .inr k, y => ‖nodeSmoothing L k y.1 + y.2 + nodeValue L k y.1‖

/-- The model to which the annulus at a cut disc is glued. -/
def partOf : Cut c N → Part c N
  | .inl j => .inl j
  | .inr (k, _) => .inr k

/-- The point of the model of a node with coordinates `u` and `v` over `b`, where `u v = t(b)`. -/
def nodePoint (k : Fin N) (b : V) (u v : ℂ) : V × ℂ :=
  (b + (u - nodeSmoothing L k b) • nodeDirection L k, v)

/-- The map of the annulus at a cut disc to its model. -/
def toPart : Cut c N → V → ℂ → V × ℂ
  | .inl j, b, z => (b, critRoot (-critValue L j b) z)
  | .inr (k, false), b, z => nodePoint L k b (neckRoot (z - nodeValue L k b) (nodeSmoothing L k b))
      (nodeSmoothing L k b / neckRoot (z - nodeValue L k b) (nodeSmoothing L k b))
  | .inr (k, true), b, z => nodePoint L k b
      (nodeSmoothing L k b / neckRoot (z - nodeValue L k b) (nodeSmoothing L k b))
      (neckRoot (z - nodeValue L k b) (nodeSmoothing L k b))

/-- The disc to whose annulus a point of a model is glued. -/
def partSide : Part c N → V × ℂ → Cut c N
  | .inl j, _ => .inl j
  | .inr k, y => .inr (k, decide (‖nodeSmoothing L k y.1‖ < ‖y.2‖))

/-- The coordinate in that annulus of a point of a model. -/
def fromPart : Part c N → V × ℂ → ℂ
  | .inl j, y => critRoot (critValue L j y.1) y.2
  | .inr k, y => nodeSmoothing L k y.1 + y.2 + nodeValue L k y.1

variable {L}

/-- The first coordinate at a node is recorded by the smoothing parameter. -/
@[simp]
theorem nodeSmoothing_nodePoint (k : Fin N) (b : V) (u v : ℂ) :
    nodeSmoothing L k (nodePoint L k b u v).1 = u := by
  simp [nodePoint]

/-- The value at the node is the one of the parameter. -/
@[simp]
theorem nodeValue_nodePoint (k : Fin N) (b : V) (u v : ℂ) :
    nodeValue L k (nodePoint L k b u v).1 = nodeValue L k b := by
  simp [nodePoint]

/-- The product of the two coordinates at a node is its smoothing parameter. -/
theorem nodeSmoothing_partBase (k : Fin N) (y : V × ℂ) :
    nodeSmoothing L k (partBase L (.inr k) y) = nodeSmoothing L k y.1 * y.2 := by
  simp [partBase]
  ring

/-- The value at the node is the same for a point of the model and its parameter. -/
@[simp]
theorem nodeValue_partBase (k : Fin N) (y : V × ℂ) :
    nodeValue L k (partBase L (.inr k) y) = nodeValue L k y.1 := by
  simp [partBase]

/-- A point of the model of a node lies over `b` when the product of its coordinates is `t(b)`. -/
theorem partBase_nodePoint {k : Fin N} {b : V} {u v : ℂ} (h : u * v = nodeSmoothing L k b) :
    partBase L (.inr k) (nodePoint L k b u v) = b := by
  simp only [partBase, nodeSmoothing_nodePoint]
  simp only [nodePoint]
  rw [add_assoc, ← add_smul, show u - nodeSmoothing L k b + u * (v - 1) = 0 by
    rw [← h]; ring, zero_smul, add_zero]

/-- Every point of the model of a node is given by its parameter and its coordinates. -/
theorem nodePoint_partBase (k : Fin N) (y : V × ℂ) :
    nodePoint L k (partBase L (.inr k) y) (nodeSmoothing L k y.1) y.2 = y := by
  refine Prod.ext ?_ rfl
  simp only [nodePoint, nodeSmoothing_partBase]
  simp only [partBase]
  rw [add_assoc, ← add_smul, show nodeSmoothing L k y.1 * (y.2 - 1) +
    (nodeSmoothing L k y.1 - nodeSmoothing L k y.1 * y.2) = 0 by ring, zero_smul, add_zero]

/-- The radius at a point of the model of a node. -/
theorem partRadius_nodePoint (k : Fin N) (b : V) (u v : ℂ) :
    partRadius L (.inr k) (nodePoint L k b u v) = ‖u + v + nodeValue L k b‖ := by
  simp only [partRadius, nodeSmoothing_nodePoint, nodeValue_nodePoint]
  rfl

/-- A point of the annulus is far enough from the critical values of the node. -/
theorem four_norm_nodeSmoothing_lt {b : V} (hb : ‖L b‖ < 1 / 8) (k : Fin N) {z : ℂ}
    (hz : 1 < ‖z‖) : 4 * ‖nodeSmoothing L k b‖ < ‖z - nodeValue L k b‖ ^ 2 :=
  four_norm_lt_sub_sq hb k hz

/-- A point of the annulus is far enough from the critical value. -/
theorem norm_critValue_lt {b : V} (hb : ‖L b‖ < 1 / 8) (j : Fin c) {z : ℂ} (hz : 1 < ‖z‖) :
    ‖-critValue L j b‖ < ‖z‖ ^ 2 :=
  norm_crit_lt_sq hb j hz

/-- **The gluing map keeps the parameter, and the radius is the distance from the centre.** -/
theorem toPart_spec {b : V} (hb : ‖L b‖ < 1 / 8) (s : Cut c N) {z : ℂ} (hz : 1 < ‖z‖) :
    partBase L (partOf s) (toPart L s b z) = b ∧
      partRadius L (partOf s) (toPart L s b z) = ‖z‖ ∧
      partSide L (partOf s) (toPart L s b z) = s ∧
      fromPart L (partOf s) (toPart L s b z) = z := by
  rcases s with j | ⟨k, e⟩
  · have h := norm_critValue_lt hb j hz
    refine ⟨rfl, ?_, rfl, ?_⟩
    · simp only [partOf, partRadius, toPart]
      rw [critRoot_sq h, neg_add_cancel_right, norm_pow, Real.sqrt_sq (norm_nonneg z)]
    · have h' : ‖-critValue L j b‖ < ‖z ^ 2 + -critValue L j b‖ := by
        have := norm_sub_norm_le (z ^ 2) (critValue L j b)
        rw [norm_neg, ← sub_eq_add_neg]
        have := Param.norm_crit_lt hb j
        rw [norm_pow, critValue_apply] at *
        nlinarith
      simpa [partOf, fromPart, toPart] using critRoot_critRoot h h'
  · have h := four_norm_nodeSmoothing_lt hb k hz
    have h0 := neckRoot_ne_zero h
    have he := neckRoot_add_div h
    have hlt := norm_lt_norm_neckRoot_sq h
    set r := neckRoot (z - nodeValue L k b) (nodeSmoothing L k b)
    set t := nodeSmoothing L k b
    have hlt' : ‖t / r‖ < ‖r‖ := by
      rw [norm_div, div_lt_iff₀ (norm_pos_iff.2 h0), ← sq]
      exact hlt
    have hz' : r + t / r + nodeValue L k b = z := by rw [he, sub_add_cancel]
    cases e
    · refine ⟨partBase_nodePoint (mul_div_cancel₀ _ h0), ?_, ?_, ?_⟩
      · simp only [partOf, toPart]
        rw [partRadius_nodePoint, hz']
      · simp only [partOf, toPart, partSide, nodeSmoothing_nodePoint, Sum.inr.injEq,
          Prod.mk.injEq, true_and, decide_eq_false_iff_not, not_lt]
        exact hlt'.le
      · simp only [partOf, toPart, fromPart, nodeSmoothing_nodePoint, nodeValue_nodePoint]
        exact hz'
    · refine ⟨partBase_nodePoint (div_mul_cancel₀ _ h0), ?_, ?_, ?_⟩
      · simp only [partOf, toPart]
        rw [partRadius_nodePoint, add_comm (_ / _), hz']
      · simp only [partOf, toPart, partSide, nodeSmoothing_nodePoint, Sum.inr.injEq,
          Prod.mk.injEq, true_and, decide_eq_true_eq]
        exact hlt'
      · simp only [partOf, toPart, fromPart, nodeSmoothing_nodePoint, nodeValue_nodePoint]
        exact (congrArg (· + _) (add_comm _ _)).trans hz'

/-- A point of the model of a critical point outside radius `1` is far from the critical point. -/
theorem norm_critValue_lt_of_one_lt {j : Fin c} {y : V × ℂ}
    (hb : ‖L (partBase L (.inl j) y)‖ < 1 / 8) (hr : 1 < partRadius L (.inl j) y) :
    ‖critValue L j y.1‖ < ‖y.2‖ ^ 2 := by
  have hd : ‖critValue L j y.1‖ < 1 / 8 := Param.norm_crit_lt hb j
  have h4 : 1 < ‖y.2 ^ 2 + critValue L j y.1‖ := by
    by_contra h
    have := Real.sqrt_le_sqrt (not_lt.1 h)
    rw [Real.sqrt_one] at this
    exact (hr.trans_le this).false
  have := norm_add_le (y.2 ^ 2) (critValue L j y.1)
  rw [norm_pow] at this
  linarith

/-- Outside radius `1` the sum of the two coordinates at a node exceeds their product. -/
theorem four_norm_mul_lt {k : Fin N} {y : V × ℂ} (hb : ‖L (partBase L (.inr k) y)‖ < 1 / 8)
    (hr : 1 < partRadius L (.inr k) y) :
    4 * ‖nodeSmoothing L k y.1 * y.2‖ < ‖nodeSmoothing L k y.1 + y.2‖ ^ 2 := by
  obtain ⟨hd, ht⟩ := Param.norm_node_lt hb k
  rw [← nodeValue_apply, nodeValue_partBase] at hd
  rw [← nodeSmoothing_apply, nodeSmoothing_partBase] at ht
  simp only [partRadius] at hr
  have := norm_add_le (nodeSmoothing L k y.1 + y.2) (nodeValue L k y.1)
  nlinarith

/-- Outside radius `1` the two coordinates at a node differ in size. -/
theorem norm_nodeSmoothing_ne {k : Fin N} {y : V × ℂ}
    (hb : ‖L (partBase L (.inr k) y)‖ < 1 / 8) (hr : 1 < partRadius L (.inr k) y) :
    ‖nodeSmoothing L k y.1‖ ≠ ‖y.2‖ := fun h => by
  have h4 := four_norm_mul_lt hb hr
  have h2 := norm_add_le (nodeSmoothing L k y.1) y.2
  rw [norm_mul, h] at h4
  rw [h] at h2
  nlinarith [norm_nonneg (nodeSmoothing L k y.1 + y.2)]

/-- **The part of a model outside radius `1` comes from the annuli.** -/
theorem fromPart_spec {p : Part c N} {y : V × ℂ} (hb : ‖L (partBase L p y)‖ < 1 / 8)
    (hr : 1 < partRadius L p y) :
    partOf (partSide L p y) = p ∧
      toPart L (partSide L p y) (partBase L p y) (fromPart L p y) = y ∧
      ‖fromPart L p y‖ = partRadius L p y := by
  rcases p with j | k
  · have h := norm_critValue_lt_of_one_lt hb hr
    have hd : ‖critValue L j y.1‖ < 1 / 8 := Param.norm_crit_lt hb j
    have h4 : 1 < ‖y.2 ^ 2 + critValue L j y.1‖ := by
      by_contra h
      have := Real.sqrt_le_sqrt (not_lt.1 h)
      rw [Real.sqrt_one] at this
      exact (hr.trans_le this).false
    refine ⟨rfl, Prod.ext rfl (critRoot_critRoot h (by linarith)), ?_⟩
    simp only [fromPart, partRadius]
    rw [← critRoot_sq h, norm_pow, Real.sqrt_sq (norm_nonneg _)]
  · have h4 := four_norm_mul_lt hb hr
    have hne := norm_nodeSmoothing_ne hb hr
    set u := nodeSmoothing L k y.1 with hu
    set v := y.2 with hv
    refine ⟨rfl, ?_, rfl⟩
    have hz : fromPart L (.inr k) y - nodeValue L k (partBase L (.inr k) y) = u + v := by
      rw [nodeValue_partBase]
      exact add_sub_cancel_right _ _
    conv_rhs => rw [← nodePoint_partBase (L := L) k y]
    simp only [partSide]
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have hv0 : v ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
      have e : v + u * v / v = u + v := by rw [mul_div_cancel_right₀ _ hv0, add_comm]
      have hr : neckRoot (u + v) (u * v) = v := by
        have := neckRoot_eq (t := u * v) (u := v) (by
          rw [norm_mul, sq]
          exact mul_lt_mul_of_pos_right hlt (norm_pos_iff.2 hv0)) (by rw [e]; exact h4)
        rwa [e] at this
      simp only [← hu, ← hv, hlt, decide_true, toPart, hz, nodeSmoothing_partBase]
      rw [hr, mul_div_cancel_right₀ _ hv0]
    · have hu0 : u ≠ 0 := norm_pos_iff.1 ((norm_nonneg _).trans_lt hlt)
      have e : u + u * v / u = u + v := by rw [mul_div_cancel_left₀ _ hu0]
      have hr : neckRoot (u + v) (u * v) = u := by
        have := neckRoot_eq (t := u * v) (u := u) (by
          rw [norm_mul, sq]
          exact mul_lt_mul_of_pos_left hlt (norm_pos_iff.2 hu0)) (by rw [e]; exact h4)
        rwa [e] at this
      simp only [← hu, ← hv, hlt.not_gt, decide_false, toPart, hz, nodeSmoothing_partBase]
      rw [hr, mul_div_cancel_left₀ _ hu0]

/-! ### Analyticity -/

/-- The parameter of a point of a model is analytic in the point. -/
theorem analyticAt_partBase (p : Part c N) (y : V × ℂ) : AnalyticAt ℂ (partBase L p) y := by
  rcases p with j | k
  · exact analyticAt_fst
  · exact analyticAt_fst.add (((((nodeSmoothing L k).analyticAt _).comp analyticAt_fst).mul
      (analyticAt_snd.sub analyticAt_const)).smul analyticAt_const)

/-- The parameter of a point of a model is continuous in the point. -/
theorem continuous_partBase (p : Part c N) : Continuous (partBase L p) :=
  continuous_iff_continuousAt.2 fun y => (analyticAt_partBase p y).continuousAt

/-- The radius is continuous. -/
theorem continuous_partRadius (p : Part c N) : Continuous (partRadius L p) := by
  rcases p with j | k
  · exact Real.continuous_sqrt.comp (by fun_prop)
  · unfold partRadius
    fun_prop

/-- The gluing maps are analytic in the parameter and the point. -/
theorem analyticAt_toPart {b : V} (hb : ‖L b‖ < 1 / 8) (s : Cut c N) {z : ℂ} (hz : 1 < ‖z‖) :
    AnalyticAt ℂ (fun q : V × ℂ => toPart L s q.1 q.2) (b, z) := by
  have hl : ∀ f : V →L[ℂ] ℂ, AnalyticAt ℂ (fun q : V × ℂ => f q.1) (b, z) := fun f =>
    (f.analyticAt _).comp analyticAt_fst
  rcases s with j | ⟨k, e⟩
  · exact analyticAt_fst.prod ((analyticAt_critRoot (norm_critValue_lt hb j hz)).comp₂
      (hl _).neg analyticAt_snd)
  · have h := four_norm_nodeSmoothing_lt hb k hz
    have hr : AnalyticAt ℂ (fun q : V × ℂ =>
        neckRoot (q.2 - nodeValue L k q.1) (nodeSmoothing L k q.1)) (b, z) :=
      (analyticAt_neckRoot h).comp₂ (analyticAt_snd.sub (hl _)) (hl _)
    have hd := (hl (nodeSmoothing L k)).div hr (neckRoot_ne_zero h)
    have hp : ∀ {u v : V × ℂ → ℂ}, AnalyticAt ℂ u (b, z) → AnalyticAt ℂ v (b, z) →
        AnalyticAt ℂ (fun q => nodePoint L k q.1 (u q) (v q)) (b, z) := fun hu hv =>
      (analyticAt_fst.add ((hu.sub (hl _)).smul analyticAt_const)).prod hv
    cases e
    exacts [hp hr hd, hp hd hr]

/-- The maps back from the models are analytic. -/
theorem analyticAt_fromPart {p : Part c N} {y : V × ℂ} (hb : ‖L (partBase L p y)‖ < 1 / 8)
    (hr : 1 < partRadius L p y) : AnalyticAt ℂ (fromPart L p) y := by
  have hl : ∀ f : V →L[ℂ] ℂ, AnalyticAt ℂ (fun q : V × ℂ => f q.1) y := fun f =>
    (f.analyticAt _).comp analyticAt_fst
  rcases p with j | k
  · refine (analyticAt_critRoot ?_).comp₂ (hl _) analyticAt_snd
    exact norm_critValue_lt_of_one_lt hb hr
  · exact ((hl _).add analyticAt_snd).add (hl _)

/-- The disc to which a point of a model is glued is locally constant outside radius `1`. -/
theorem eventually_partSide_eq {p : Part c N} {y : V × ℂ} (hb : ‖L (partBase L p y)‖ < 1 / 8)
    (hr : 1 < partRadius L p y) : ∀ᶠ q in 𝓝 y, partSide L p q = partSide L p y := by
  rcases p with j | k
  · exact Eventually.of_forall fun _ => rfl
  have hc₁ : ContinuousAt (fun q : V × ℂ => ‖nodeSmoothing L k q.1‖) y := by fun_prop
  have hc₂ : ContinuousAt (fun q : V × ℂ => ‖q.2‖) y := by fun_prop
  rcases lt_or_gt_of_ne (norm_nodeSmoothing_ne hb hr) with h | h
  · filter_upwards [hc₁.eventually_lt hc₂ h] with q hq
    simp [partSide, h, hq]
  · filter_upwards [hc₂.eventually_lt hc₁ h] with q hq
    simp [partSide, h.not_gt, hq.not_gt]

end StableMappingClass.Moduli
