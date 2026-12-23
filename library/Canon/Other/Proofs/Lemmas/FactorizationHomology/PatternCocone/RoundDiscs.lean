import Canon.Other.Proofs.Lemmas.FactorizationHomology.PointShadow
import Canon.Other.Proofs.Lemmas.Manifold.Surface.OrientationChart
import Mathlib.Topology.SeparatedMap

/-!
# Round discs in the developed coordinate

About every family of points there are disjoint sheets of the developing map over discs of one
radius. Points and round discs given there by their developed coordinates form families of points
and of embedded discs which depend continuously on the coordinates. A family of round discs is
determined by its centres and factors, and its shadow has positive multiples of the factors as
framings.

## Main definitions

* `Canon.GluingPattern.developChart`: a chart at a point which is the developing map.
* `Canon.GluingPattern.IsRoom`: a radius of disjoint sheets about a family.
* `Canon.GluingPattern.developFamily`, `Canon.GluingPattern.roundFamily`: families given in these
  sheets.
* `Canon.GluingPattern.IsRound`: round discs.

## Main results

* `Canon.GluingPattern.IsRound.ext`: round discs are determined by centres and factors.
* `Canon.GluingPattern.IsRound.precomp`: smaller round discs in round discs are round.
-/

open Set Topology Filter Complex Metric

noncomputable section

namespace Canon.GluingPattern

variable {n : ℕ} (P : GluingPattern n) {r s : ℕ}

/-- A chart at a point which is the developing map there. -/
def developChart (x : P.Surface) : OpenPartialHomeomorph P.Surface ℂ :=
  (P.isLocalHomeomorph_develop x).choose

theorem mem_developChart_source (x : P.Surface) : x ∈ (P.developChart x).source :=
  (P.isLocalHomeomorph_develop x).choose_spec.1

theorem coe_developChart (x : P.Surface) : ⇑P.develop = P.developChart x :=
  (P.isLocalHomeomorph_develop x).choose_spec.2

theorem develop_developChart_symm (x : P.Surface) {z : ℂ} (hz : z ∈ (P.developChart x).target) :
    P.develop ((P.developChart x).symm z) = z := by
  rw [P.coe_developChart x]
  exact (P.developChart x).right_inv hz

/-- The inverse of such a chart is positive. -/
theorem isPositiveAt_developChart_symm (x : P.Surface) {z : ℂ}
    (hz : z ∈ (P.developChart x).target) :
    P.orientation.IsPositiveAt (P.developChart x).symm z := by
  refine ⟨P.mem_manifoldInterior _, (P.developChart x).continuousAt_symm hz, fun e he hy => ?_⟩
  set y := (P.developChart x).symm z with hy'
  let g := e.symm.trans (P.developChart x)
  have hg : e y ∈ g.source :=
    ⟨e.map_source hy, by simpa [e.left_inv hy] using (P.developChart x).map_target hz⟩
  have h : IsPlaneOrientationPreservingAt g (e y) := by
    refine (P.isPlaneOrientationPreservingAt_develop e he y hy).congr (.of_forall fun u => ?_)
    simp [g, P.coe_developChart x]
  have hgy : g (e y) = z := by
    show P.developChart x (e.symm (e y)) = z
    rw [e.left_inv hy, hy', (P.developChart x).right_inv hz]
  have := isPlaneOrientationPreservingAt_symm g hg h
  rw [hgy] at this
  exact this.congr (.of_forall fun u => by simp [g])

/-- A radius such that the sheets about the points of a family over the discs of that radius about
their developed coordinates are defined and disjoint. -/
structure IsRoom (c : P.PointFamily r) (R : ℝ) : Prop where
  /-- It is positive. -/
  pos : 0 < R
  /-- The sheets are defined. -/
  subset_target : ∀ i, ball (P.develop (c.point i)) R ⊆ (P.developChart (c.point i)).target
  /-- The sheets are disjoint. -/
  eq_of_eq : ∀ i j, ∀ z ∈ ball (P.develop (c.point i)) R, ∀ w ∈ ball (P.develop (c.point j)) R,
    (P.developChart (c.point i)).symm z = (P.developChart (c.point j)).symm w → i = j

theorem developChart_symm_develop (c : P.PointFamily r) (i : Fin r) :
    (P.developChart (c.point i)).symm (P.develop (c.point i)) = c.point i := by
  rw [P.coe_developChart (c.point i)]
  exact (P.developChart _).left_inv (P.mem_developChart_source _)

theorem exists_isRoom (c : P.PointFamily r) : ∃ R, P.IsRoom c R := by
  obtain ⟨U, hU, hd⟩ := (finite_range c.point).t2_separation
  let V : Fin r → Set ℂ := fun i =>
    (P.developChart (c.point i)).target ∩ (P.developChart (c.point i)).symm ⁻¹' U (c.point i)
  have hV : ∀ i, V i ∈ 𝓝 (P.develop (c.point i)) := fun i => by
    have ht : P.develop (c.point i) ∈ (P.developChart (c.point i)).target := by
      rw [P.coe_developChart (c.point i)]
      exact (P.developChart _).map_source (P.mem_developChart_source _)
    refine inter_mem ((P.developChart _).open_target.mem_nhds ht)
      (((P.developChart _).continuousAt_symm ht).preimage_mem_nhds ?_)
    rw [P.developChart_symm_develop c i]
    exact (hU _).2.mem_nhds (hU _).1
  obtain ⟨R, hR, hpos⟩ := ((eventually_all.2 fun i => (Metric.mem_nhds_iff.1 (hV i)).elim
    fun δ hδ => (eventually_le_nhds hδ.1).mono fun R (hR : R ≤ δ) =>
      (ball_subset_ball hR).trans hδ.2).filter_mono nhdsWithin_le_nhds |>.and
        (eventually_mem_nhdsWithin (s := Ioi (0 : ℝ)) (a := 0))).exists
  refine ⟨R, hpos, fun i => (hR i).trans inter_subset_left, fun i j z hz w hw h => ?_⟩
  by_contra hij
  exact disjoint_left.1 (hd (mem_range_self i) (mem_range_self j) (c.2.1.ne hij))
    (hR i hz).2 (h ▸ (hR j hw).2)

/-- The chosen room of a family. -/
def room (c : P.PointFamily r) : ℝ := (P.exists_isRoom c).choose

theorem isRoom_room (c : P.PointFamily r) : P.IsRoom c (P.room c) :=
  (P.exists_isRoom c).choose_spec

/-- Developed coordinates of points in the sheets about a family, the point `j` in the sheet
`π j`, distinct in each sheet, with framings. -/
abbrev SheetPoints (c : P.PointFamily r) (π : Fin s → Fin r) : Type :=
  {q : Fin s → ℂ × ℂ // (∀ j, (q j).1 ∈ ball (P.develop (c.point (π j))) (P.room c)) ∧
    (∀ j j', π j = π j' → (q j).1 = (q j').1 → j = j') ∧ ∀ j, (q j).2 ≠ 0}

/-- The family of points given by coordinates in the sheets. -/
def developFamily (c : P.PointFamily r) (π : Fin s → Fin r) :
    C(P.SheetPoints c π, P.PointFamily s) where
  toFun q := ⟨fun j => ((P.developChart (c.point (π j))).symm (q.1 j).1, (q.1 j).2),
    fun j j' h => by
      have e := (P.isRoom_room c).eq_of_eq _ _ _ (q.2.1 j) _ (q.2.1 j') h
      refine q.2.2.1 j j' e ?_
      have h' := congrArg P.develop h
      simpa only [P.develop_developChart_symm _ ((P.isRoom_room c).subset_target _ (q.2.1 _))]
        using h',
    q.2.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_pi fun j => Continuous.prodMk ?_ ?_) _
    · exact (P.developChart _).continuousOn_symm.comp_continuous
        (continuous_fst.comp ((continuous_apply j).comp continuous_subtype_val))
        fun q => (P.isRoom_room c).subset_target _ (q.2.1 j)
    · exact continuous_snd.comp ((continuous_apply j).comp continuous_subtype_val)

@[simp]
theorem framing_developFamily (c : P.PointFamily r) (π : Fin s → Fin r) (q : P.SheetPoints c π)
    (j : Fin s) : (P.developFamily c π q).framing j = (q.1 j).2 :=
  rfl

/-- Discs of a family are round in the developed coordinate with given factors. -/
def IsRound (e : DiscEmbeddings P.orientation r) (a : Fin r → ℂ) : Prop :=
  ∀ (i : Fin r) (z : PlaneDisc), P.develop (e.1 (i, z)) = P.develop (e.centres i) + a i * z

variable {P}

/-- Round discs are determined by their centres and factors. -/
theorem IsRound.ext {e e' : DiscEmbeddings P.orientation r} {a : Fin r → ℂ} (h : P.IsRound e a)
    (h' : P.IsRound e' a) (hc : ∀ i, e.centres i = e'.centres i) : e = e' := by
  refine DiscEmbeddings.ext fun i z => ?_
  have : PreconnectedSpace PlaneDisc :=
    Subtype.preconnectedSpace (convex_ball (0 : ℂ) 1).isPreconnected
  exact congrFun ((T2Space.isSeparatedMap P.develop).eq_of_comp_eq
    P.isLocalHomeomorph_develop.isLocallyInjective (A := PlaneDisc) (g₁ := fun w => e.1 (i, w))
    (g₂ := fun w => e'.1 (i, w)) (e.1.continuous.comp (Continuous.prodMk_right i))
    (e'.1.continuous.comp (Continuous.prodMk_right i))
    (funext fun w => by simp only [Function.comp_apply, h i w, h' i w, hc i])
    planeDiscCentre (hc i)) z

/-- A configuration of smaller discs inside round discs. -/
theorem IsRound.precomp {e : DiscEmbeddings P.orientation r} {a : Fin r → ℂ} (h : P.IsRound e a)
    (c : DiscConfiguration s r) :
    P.IsRound (c.precomp e) (fun j => a (c.target j) * c.scale j) := fun j z => by
  show P.develop (e.1 (c.toFun (j, z))) = P.develop (e.1 (c.toFun (j, planeDiscCentre))) + _
  rw [h _ (c.toFun (j, z)).2, h _ (c.toFun (j, planeDiscCentre)).2]
  simp [DiscConfiguration.toFun, planeDiscCentre]
  ring

/-- The shadow of a round disc is framed by a positive multiple of the factor. -/
theorem IsRound.exists_shadow_framing {e : DiscEmbeddings P.orientation r} {a : Fin r → ℂ}
    (h : P.IsRound e a) (i : Fin r) : ∃ t : ℝ, 0 < t ∧ (P.shadow r e).framing i = t * a i :=
  P.shadow_framing_of_affine (h i)

variable (P)

/-- Coordinates of centres and factors of round discs which fit in the sheets about a family. -/
abbrev SheetDiscs (c : P.PointFamily r) : Type :=
  {q : Fin r → ℂ × ℂ // ∀ i, (q i).2 ≠ 0 ∧
    dist (q i).1 (P.develop (c.point i)) + ‖(q i).2‖ ≤ P.room c}

theorem add_mul_mem_ball {c : P.PointFamily r} (q : P.SheetDiscs c) (i : Fin r) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (q.1 i).1 + (q.1 i).2 * z ∈ ball (P.develop (c.point i)) (P.room c) := by
  refine mem_ball.2 (((dist_triangle _ (q.1 i).1 _).trans_lt ?_).trans_le (q.2 i).2)
  rw [add_comm (dist (q.1 i).1 _), add_lt_add_iff_right, dist_self_add_left, norm_mul]
  exact mul_lt_of_lt_one_right (norm_pos_iff.2 (q.2 i).1) (mem_ball_zero_iff.1 hz)

/-- The map of the round discs with given coordinates. -/
def roundMap (c : P.PointFamily r) (q : P.SheetDiscs c) (p : Fin r × PlaneDisc) : P.Surface :=
  (P.developChart (c.point p.1)).symm ((q.1 p.1).1 + (q.1 p.1).2 * p.2)

theorem continuous_roundMap (c : P.PointFamily r) :
    Continuous fun x : P.SheetDiscs c × (Fin r × PlaneDisc) => P.roundMap c x.1 x.2 := by
  have h : Continuous fun x : Fin r × (P.SheetDiscs c × PlaneDisc) =>
      P.roundMap c x.2.1 (x.1, x.2.2) := continuous_prod_of_discrete_left.2 fun i => by
    have hq : Continuous fun x : P.SheetDiscs c × PlaneDisc => x.1.1 i :=
      (continuous_apply i).comp (continuous_subtype_val.comp continuous_fst)
    exact (P.developChart _).continuousOn_symm.comp_continuous
      ((continuous_fst.comp hq).add ((continuous_snd.comp hq).mul
        (continuous_subtype_val.comp continuous_snd)))
      fun x : P.SheetDiscs c × PlaneDisc =>
        (P.isRoom_room c).subset_target _ (P.add_mul_mem_ball x.1 i x.2.2)
  exact h.comp ((continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))

/-- The round discs with given coordinates in the sheets about a family. -/
def roundFamily (c : P.PointFamily r) : C(P.SheetDiscs c, DiscEmbeddings P.orientation r) where
  toFun q := ⟨⟨P.roundMap c q, (P.continuous_roundMap c).comp (Continuous.prodMk_right q)⟩, by
    have hm := fun i {z} (hz : z ∈ ball (0 : ℂ) 1) =>
      (P.isRoom_room c).subset_target i (P.add_mul_mem_ball q i hz)
    refine ⟨.of_continuous_injective_isOpenMap
      ((P.continuous_roundMap c).comp (Continuous.prodMk_right q)) ?_ ?_, fun i z hz => ?_⟩
    · rintro ⟨i, z⟩ ⟨j, w⟩ h
      obtain rfl := (P.isRoom_room c).eq_of_eq i j _ (P.add_mul_mem_ball q i z.2) _
        (P.add_mul_mem_ball q j w.2) h
      refine Prod.ext rfl (Subtype.ext (mul_left_cancel₀ (q.2 i).1 (add_left_cancel
        (((P.developChart (c.point i)).symm).injOn (hm i z.2) (hm i w.2) h))))
    · intro V hV
      have e : P.roundMap c q '' V = ⋃ i, (P.developChart (c.point i)).symm ''
          ((fun z : ℂ => (q.1 i).1 + (q.1 i).2 * z) ''
            (Subtype.val '' ((fun z : PlaneDisc => (i, z)) ⁻¹' V))) := by
        ext x
        simp only [mem_iUnion, mem_image, mem_preimage, Prod.exists]
        constructor
        · rintro ⟨i, z, hz, rfl⟩
          exact ⟨i, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
        · rintro ⟨i, _, ⟨_, ⟨z, hz, rfl⟩, rfl⟩, rfl⟩
          exact ⟨i, z, hz, rfl⟩
      simp only [ContinuousMap.coe_mk, e]
      refine isOpen_iUnion fun i =>
        ((P.developChart _).symm).isOpen_image_of_subset_source ?_ ?_
      · exact ((Homeomorph.mulLeft₀ _ (q.2 i).1).trans (Homeomorph.addLeft _)).isOpenMap _
          (isOpen_ball.isOpenMap_subtype_val _ (hV.preimage (Continuous.prodMk_right i)))
      · rintro _ ⟨_, ⟨z, -, rfl⟩, rfl⟩
        exact hm i z.2
    · have hf := (isPlaneOrientationPreservingAt_affine (q.2 i).1 (q.1 i).1 z).congr
        (g := fun w => (q.1 i).1 + (q.1 i).2 * w) (.of_forall fun w => add_comm _ _)
      refine ((P.isPositiveAt_developChart_symm _ (hm i hz)).comp
        (f := fun w => (q.1 i).1 + (q.1 i).2 * w) hf (by fun_prop)
        ((P.developChart _).open_target.mem_nhds (hm i hz))
        (P.developChart _).continuousOn_symm (P.developChart _).symm.injOn).congr ?_
      filter_upwards [isOpen_ball.mem_nhds hz] with w hw
      simp only [Function.comp_apply, discToPlane, dif_pos hw]
      rfl⟩
  continuous_toFun :=
    continuous_induced_rng.2 (ContinuousMap.continuous_of_continuous_uncurry _
      (P.continuous_roundMap c))

theorem centres_roundFamily (c : P.PointFamily r) (q : P.SheetDiscs c) (i : Fin r) :
    (P.roundFamily c q).centres i = (P.developChart (c.point i)).symm (q.1 i).1 := by
  simp [DiscEmbeddings.centres, roundFamily, roundMap, planeDiscCentre]

theorem isRound_roundFamily (c : P.PointFamily r) (q : P.SheetDiscs c) :
    P.IsRound (P.roundFamily c q) fun i => (q.1 i).2 := fun i z => by
  have h := fun w : PlaneDisc => P.develop_developChart_symm _
    ((P.isRoom_room c).subset_target i (P.add_mul_mem_ball q i w.2))
  have h0 := h planeDiscCentre
  simp only [planeDiscCentre, mul_zero, add_zero] at h0
  rw [centres_roundFamily, h0]
  exact h z

end Canon.GluingPattern

end
