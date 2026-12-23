/-
Small balls of a nonpositively curved cube complex.
-/
import Canon.Lemmas.Geometry.OrthantSpace.CATZero
import Canon.Lemmas.Topology.CubeComplex.LinkCondition.Position

/-!
# Small balls of a nonpositively curved cube complex

Short strings of points in a cube complex with flag links and short broken lines in the cone on the
link of a vertex correspond to each other. So every point has a ball that is isometric to a ball of
such a cone, which is an orthant space and so CAT(0).

## Main results

* `CubeComplex.IsNonpositivelyCurved.exists_isometryEquiv_ball`: the charts.
* `CubeComplex.IsNonpositivelyCurved.exists_isCATZero_ball`: every point has a CAT(0) ball.
-/

noncomputable section

open Geometry Metric.Glued

universe u

namespace CubeComplex

variable {X : Type u} [TopologicalSpace X] {K : CubeComplex X} {l m n : ℕ} {v : X}

/-- Distances in a cube are those of the coordinates at a corner. -/
theorem EuclideanCube.dist_turn (c : Fin n → Bool) (p q : EuclideanCube n) :
    dist (WithLp.toLp 2 fun i => turn (c i) (p i) : EuclideanCube n)
      (WithLp.toLp 2 fun i => turn (c i) (q i)) = dist p q := by
  refine (sq_eq_sq₀ dist_nonneg dist_nonneg).1 ?_
  rw [sq_dist_eq, sq_dist_eq]
  exact Finset.sum_congr rfl fun i _ => (sq_eq_sq_iff_abs_eq_abs _ _).2 (abs_turn_sub _ _ _)

/-- A short string of points lifts to a broken line of positions. -/
theorem HasPosition.exists_broken (hK : K.IsNonpositivelyCurved) {u : K.VertexCone v}
    {e : K.cell n} {c : Fin n → Bool} {w : Cube n} (h : K.HasPosition u e c w) {x y : K.LengthSpace}
    {L : ℝ} (hx : K.fromCorner e c w = x) (hc : Chain K.euclideanMap x y L)
    (hL : ∀ a, u.weight a + L < 1) :
    ∃ (u' : K.VertexCone v) (m : ℕ) (e' : K.cell m) (c' : Fin m → Bool) (w' : Cube m),
      K.HasPosition u' e' c' w' ∧ K.fromCorner e' c' w' = y ∧ OrthantSpace.Broken u u' L := by
  induction hc with
  | refl => exact ⟨u, n, e, c, w, h, hx, .refl⟩
  | @step L i p q hc ih =>
    have hd := dist_nonneg (x := p) (y := q)
    obtain ⟨u₁, k, e₁, c₁, w₁, h₁, hp, hb⟩ := ih fun a => by linarith [hL a]
    obtain ⟨c₂, w₂, h₂, hp₂⟩ := h₁.lift hK hp
    have hv : ∀ j, (K.side i.2 c₂ j).origin = v := fun j => by
      rw [K.origin_side, ← K.fromCorner_zero, h₂.fromCorner_zero]
    have hw : ∀ j, ((turn (c₂ j) (q j) : unitInterval) : ℝ) < 1 := fun j => by
      have e₁ := h₂.weight_eq ⟨_, hv j⟩ j rfl
      have e₂ := (abs_le.1 ((OrthantSpace.abs_weight_sub_le_dist u u₁ ⟨_, hv j⟩).trans
        (OrthantSpace.dist_le_of_broken hb))).1
      have e₃ : |((turn (c₂ j) (q j) : unitInterval) : ℝ) - w₂ j| ≤ dist p q := by
        rw [← abs_turn_sub (c₂ j), turn_turn, ← congrFun hp₂ j, abs_sub_comm]
        exact EuclideanCube.abs_sub_le_dist p q j
      linarith [(abs_le.1 e₃).2, hL ⟨_, hv j⟩]
    obtain ⟨u₂, h₃⟩ := exists_hasPosition hK h₂.fromCorner_zero hw
    refine ⟨u₂, i.1, i.2, c₂, _, h₃, ?_, ?_⟩
    · simp only [fromCorner, turn_turn]
      rfl
    · have hs := hb.step (h₂.joined hK h₃)
      rwa [h₂.norm_vec_sub hK h₃, ← EuclideanCube.dist_turn c₂, ← hp₂,
        show (fun j => turn (c₂ j) (turn (c₂ j) (q j))) = q.ofLp from
          funext fun j => turn_turn _ _] at hs

/-- A short broken line of positions gives a string of points. -/
theorem HasPosition.exists_chain (hK : K.IsNonpositivelyCurved)
    {u u' : K.VertexCone v} {e : K.cell n} {c : Fin n → Bool} {w : Cube n}
    (h : K.HasPosition u e c w) {L : ℝ} (hb : OrthantSpace.Broken u u' L)
    (hL : ∀ a, u.weight a + L < 1) :
    ∃ (m : ℕ) (e' : K.cell m) (c' : Fin m → Bool) (w' : Cube m), K.HasPosition u' e' c' w' ∧
      Chain K.euclideanMap (K.fromCorner e c w : K.LengthSpace) (K.fromCorner e' c' w') L := by
  induction hb using OrthantSpace.Broken.induction with
  | refl => exact ⟨n, e, c, w, h, .refl⟩
  | step u₁ u₂ L hb hj ih =>
    have hd := norm_nonneg (u₁.vec - u₂.vec)
    obtain ⟨k, e₁, c₁, w₁, h₁, hc⟩ := ih fun a => by linarith [hL a]
    obtain ⟨k', e₂, c₂, w₂, w₃, h₂, h₃⟩ := h₁.exists_of_joined hK hj fun a => by
      have := (abs_le.1 ((OrthantSpace.abs_weight_sub_le_dist u u₂ a).trans
        (OrthantSpace.dist_le_of_broken (hb.step hj)))).1
      linarith [hL a]
    refine ⟨k', e₂, c₂, w₃, h₃, ?_⟩
    rw [h₁.fromCorner_eq hK h₂] at hc
    have := Chain.step (κ := K.euclideanMap) ⟨k', e₂⟩ (WithLp.toLp 2 fun i => turn (c₂ i) (w₂ i))
      (WithLp.toLp 2 fun i => turn (c₂ i) (w₃ i)) hc
    rwa [EuclideanCube.dist_turn c₂ (WithLp.toLp 2 w₂) (WithLp.toLp 2 w₃),
      ← h₂.norm_vec_sub hK h₃] at this

/-- The coordinates of a point near a vertex are less than `1` by a margin. -/
theorem HasPosition.exists_margin {u : K.VertexCone v} (h : ∀ a, u.weight a < 1) :
    ∃ η > 0, ∀ a, u.weight a + η < 1 := by
  rcases (Function.support u.weight).eq_empty_or_nonempty with h0 | h0
  · rw [Function.support_eq_empty_iff] at h0
    exact ⟨1 / 2, one_half_pos, fun a => by rw [h0]; norm_num⟩
  · obtain ⟨b, -, hb⟩ := Set.exists_max_image _ u.weight u.finite h0
    refine ⟨(1 - u.weight b) / 2, half_pos (sub_pos.2 (h b)), fun a => ?_⟩
    have : u.weight a ≤ u.weight b := by
      by_cases ha : u.weight a = 0
      · rw [ha]
        exact u.nonneg b
      · exact hb a ha
    linarith [h b]

/-- **Charts.** In a nonpositively curved cube complex every point has a ball that is isometric to
a ball of the orthant space of the ends at some vertex. -/
theorem IsNonpositivelyCurved.exists_isometryEquiv_ball (hK : K.IsNonpositivelyCurved)
    (x : K.LengthSpace) : ∃ (v : X) (u₀ : K.VertexCone v) (r : ℝ), 0 < r ∧
      Nonempty (Metric.ball u₀ r ≃ᵢ Metric.eball x (ENNReal.ofReal r)) := by
  obtain ⟨⟨n, e, q⟩, ⟨hq, hx⟩, -⟩ := K.existsUnique_interior x
  obtain ⟨u₀, h₀⟩ := exists_hasPosition (e := e) (c := fun _ => false) hK rfl fun i => (hq i).2
  have hx₀ : K.fromCorner e (fun _ => false) q = x := by
    rw [← hx, fromCorner]
    rfl
  have hlt : ∀ a, u₀.weight a < 1 := fun a => by
    by_cases ha : u₀.weight a = 0
    · rw [ha]
      exact one_pos
    · obtain ⟨i, hi⟩ := h₀.exists_side a ha
      rw [h₀.weight_eq a i hi]
      exact h₀.lt_one i
  obtain ⟨η, hη, hlt'⟩ := HasPosition.exists_margin hlt
  obtain ⟨δ, hδ, huniq⟩ := HasPosition.exists_forall_eq hK hlt
  set r := min η δ / 4 with hr
  have hr0 : 0 < r := by positivity
  have hrη : 4 * r ≤ η := by linarith [min_le_left η δ]
  have hrδ : 4 * r ≤ δ := by linarith [min_le_right η δ]
  refine ⟨_, u₀, r, hr0, ?_⟩
  have hcoord : ∀ u ∈ Metric.ball u₀ r, ∀ a, u.weight a < u₀.weight a + r := fun u hu a => by
    linarith [(abs_le.1 (OrthantSpace.abs_weight_sub_le_dist u u₀ a)).2, Metric.mem_ball.1 hu]
  -- the point with a given position
  have hpt : ∀ u : Metric.ball u₀ r, ∃ y : Metric.eball x (ENNReal.ofReal r),
      ∃ (m : ℕ) (e' : K.cell m) (c' : Fin m → Bool) (w' : Cube m),
        K.HasPosition u.1 e' c' w' ∧ K.fromCorner e' c' w' = y.1 := fun ⟨u, hu⟩ => by
    obtain ⟨L, hL, hb⟩ := OrthantSpace.exists_broken_lt (Metric.mem_ball'.1 hu)
    obtain ⟨m, e', c', w', h', hc⟩ := h₀.exists_chain hK hb fun a => by linarith [hlt' a]
    rw [hx₀] at hc
    exact ⟨⟨K.fromCorner e' c' w', Metric.mem_eball'.2 ((iInf₂_le L hc).trans_lt
      ((ENNReal.ofReal_lt_ofReal_iff hr0).2 hL))⟩, m, e', c', w', h', rfl⟩
  choose f hf using hpt
  have hiso : Isometry f := fun u u' => by
    obtain ⟨m, e', c', w', h, hy⟩ := hf u
    obtain ⟨m', e'', c'', w'', h', hy'⟩ := hf u'
    have hd : dist u.1 u'.1 < 2 * r := by
      linarith [dist_triangle_right u.1 u'.1 u₀, Metric.mem_ball.1 u.2, Metric.mem_ball.1 u'.2]
    rw [Subtype.edist_eq, Subtype.edist_eq, edist_dist]
    refine le_antisymm ?_ (le_iInf₂ fun L hL => ?_)
    · refine ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
      obtain ⟨L, hL, hb⟩ := OrthantSpace.exists_broken_lt (lt_min hd
        (lt_add_of_pos_right (dist u.1 u'.1) (NNReal.coe_pos.2 hε)))
      obtain ⟨k, e₁, c₁, w₁, h₁, hc⟩ := h.exists_chain hK hb fun a => by
        linarith [hlt' a, hcoord _ u.2 a, min_le_left (2 * r) (dist u.1 u'.1 + ε)]
      rw [h₁.fromCorner_eq hK h', hy, hy'] at hc
      refine (iInf₂_le L hc).trans ?_
      rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_add dist_nonneg ε.coe_nonneg]
      exact ENNReal.ofReal_le_ofReal (hL.le.trans (min_le_right _ _))
    · refine ENNReal.ofReal_le_ofReal ?_
      rcases le_or_gt (2 * r) L with hL2 | hL2
      · exact hd.le.trans hL2
      obtain ⟨u₁, k, e₁, c₁, w₁, h₁, hy₁, hb⟩ := h.exists_broken hK hy hL fun a => by
        linarith [hlt' a, hcoord _ u.2 a]
      have hle := OrthantSpace.dist_le_of_broken hb
      rwa [← huniq u₁ u'.1 (by
        linarith [dist_triangle_left u₁ u₀ u.1, Metric.mem_ball.1 u.2]) (by
        linarith [Metric.mem_ball.1 u'.2]) h₁ h' (hy₁.trans hy'.symm)]
  have hsurj : Function.Surjective f := fun ⟨y, hy⟩ => by
    rw [Metric.mem_eball, edist_comm] at hy
    obtain ⟨L, hL⟩ := iInf_lt_iff.1 hy
    obtain ⟨hc, hL⟩ := iInf_lt_iff.1 hL
    have hL' : L < r := (ENNReal.ofReal_lt_ofReal_iff hr0).1 hL
    obtain ⟨u, k, e', c', w', h', hy', hb⟩ := h₀.exists_broken hK hx₀ hc fun a => by
      linarith [hlt' a]
    refine ⟨⟨u, Metric.mem_ball'.2 ((OrthantSpace.dist_le_of_broken hb).trans_lt hL')⟩,
      Subtype.ext ?_⟩
    obtain ⟨m, e₁, c₁, w₁, h₁, hy₁⟩ := hf _
    exact hy₁.symm.trans ((h₁.fromCorner_eq hK h').trans hy')
  exact ⟨⟨Equiv.ofBijective f ⟨hiso.injective, hsurj⟩, hiso⟩⟩

/-- **A nonpositively curved cube complex is locally CAT(0)**: every point has a ball that is a
CAT(0) space. -/
theorem IsNonpositivelyCurved.exists_isCATZero_ball (hK : K.IsNonpositivelyCurved)
    (x : K.LengthSpace) :
    ∃ r : ℝ, 0 < r ∧ EMetric.IsCATZero (Metric.eball x (ENNReal.ofReal r)) := by
  obtain ⟨v, u₀, r, hr, ⟨e⟩⟩ := hK.exists_isometryEquiv_ball x
  exact ⟨r, hr, (OrthantSpace.isCATZeroSet_univ.isCATZero_ball OrthantSpace.hasGeodesics u₀
    r).of_isometryEquiv e⟩

end CubeComplex
