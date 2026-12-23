import Canon.Lemmas.Manifold.FlatTorus
import Canon.Lemmas.Manifold.OrientedBoundary
import Canon.Lemmas.Manifold.Orientation.BoundaryOrientation
import Canon.Lemmas.Manifold.Orientation.Neg
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Manifold.Models.ClosedBallSpin
import Canon.Manifold.OrientedBoundary
import Canon.Manifold.SpinBoundary.Sanity

/-!
# Tests for oriented boundaries

The relation `Manifold.Orientation.IsBoundary oM j oW` is tested as follows.

* The domain.  An oriented boundary has one dimension less, and the map `j` is a bijection onto
  the boundary; a non-empty manifold is not the boundary of a manifold without boundary, and
  the empty manifold of one dimension less is the boundary of every manifold without boundary.
* Reversing both orientations keeps the relation.
* For a manifold `W` modelled on a closed half-space: every orientation of `W` induces exactly one
  orientation of its boundary.  If `M` has no boundary, the orientation of `M` is determined by
  that of `W`, so a non-empty boundary with the reversed orientation is not an oriented boundary;
  a vector tangent to the boundary does not point outward; and a spin boundary
  (`Manifold.SpinStructureB.IsBoundaryOf`), whose frames carry the same convention, is an oriented
  boundary.
* The line is the oriented boundary of the closed half-plane `{y | 0 ≤ y 0}` by `x ↦ (0, -x)`,
  for the standard orientations: the outward vector `(-1, 0)` followed by `(0, -1)` is a
  positive basis of the plane.  By `x ↦ (0, s x)` with `s > 0` it is not, nor by the map that
  collapses the line to the origin, nor by the embedding `x ↦ (0, -x³)`, which is critical at `0`,
  nor by one whose derivative has no zero but is not continuous, nor with the reversed orientation
  of the line; the empty open subset of the line is not the boundary of the half-plane, and neither
  are two pieces of a half-line that cover the edge bijectively.
* The circle is the oriented boundary of the closed unit disc, and the 3-sphere is the oriented
  boundary of the closed unit ball of `ℝ⁴`, by the inclusions, for the standard orientations;
  the 3-sphere with the reversed orientation is not.
* Dimension zero.  A point is the oriented boundary of the closed half-line `{y | 0 ≤ y}`,
  with its standard orientation, exactly when its sign is negative: the outward vectors at the
  end of the half-line are negative.
* The empty manifold of dimension 3 is the oriented boundary of the flat 4-torus.
-/

namespace Manifold

open scoped Manifold ContDiff
open Module Set

namespace Orientation

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {W : Type*} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold J 1 W]
  {oM : Orientation I M} {oW : Orientation J W} {j : M → W}

/-- Property. An oriented boundary has one dimension less. -/
theorem IsBoundary.finrank_add_one (h : oM.IsBoundary j oW) :
    finrank ℝ E + 1 = finrank ℝ E' := by
  obtain ⟨-, -, -, -, hd, -⟩ := h
  exact hd

/-- Property. The map of an oriented boundary takes its values in the boundary. -/
theorem IsBoundary.isBoundaryPoint (h : oM.IsBoundary j oW) (x : M) :
    J.IsBoundaryPoint (j x) := by
  obtain ⟨-, -, hrange, -⟩ := h
  have hx : j x ∈ J.boundary W := hrange ▸ mem_range_self x
  exact hx

/-- Property. Every boundary point is the image of exactly one point of an oriented
boundary. -/
theorem IsBoundary.existsUnique_eq (h : oM.IsBoundary j oW) {w : W}
    (hw : J.IsBoundaryPoint w) : ∃! x, j x = w := by
  obtain ⟨-, hemb, hrange, -⟩ := h
  have hw' : w ∈ range j := hrange ▸ hw
  obtain ⟨x, rfl⟩ := hw'
  exact ⟨x, rfl, fun y hy => hemb.injective hy⟩

/-- Non-example. A manifold without boundary has no non-empty oriented boundary. -/
theorem not_isBoundary_of_boundaryless [BoundarylessManifold J W] [Nonempty M] :
    ¬ oM.IsBoundary j oW := fun h => by
  obtain ⟨x⟩ := ‹Nonempty M›
  have hx := h.isBoundaryPoint x
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint] at hx
  exact hx BoundarylessManifold.isInteriorPoint

/-- Example. The empty manifold is the oriented boundary of a manifold without boundary
exactly when the dimensions differ by one. -/
theorem isBoundary_iff_of_isEmpty [IsEmpty M] [BoundarylessManifold J W] :
    oM.IsBoundary j oW ↔ finrank ℝ E + 1 = finrank ℝ E' := by
  refine ⟨fun h => h.finrank_add_one, fun h => ⟨fun x => isEmptyElim x,
    Topology.IsEmbedding.of_subsingleton j, ?_, fun x => isEmptyElim x, h,
    fun x => isEmptyElim x⟩⟩
  rw [ModelWithCorners.Boundaryless.boundary_eq_empty, range_eq_empty]

/-- Property. Reversing both orientations keeps an oriented boundary. -/
theorem isBoundary_neg_iff : (-oM).IsBoundary j (-oW) ↔ oM.IsBoundary j oW := by
  have key : ∀ (oM : Orientation I M) (oW : Orientation J W),
      oM.IsBoundary j oW → (-oM).IsBoundary j (-oW) := by
    rintro oM oW ⟨hj, hemb, hrange, hinj, h, hor⟩
    refine ⟨hj, hemb, hrange, hinj, h, fun x b c hc0 hci => ?_⟩
    have h1 := hor x b c hc0 hci
    change b.orientation = -oM.toFun x ↔ c.orientation = -oW.toFun (j x)
    have e1 : b.orientation = -oM.toFun x ↔ oM.toFun x ≠ b.orientation := by
      rw [b.orientation_ne_iff_eq_neg]
      exact ⟨fun h => by rw [h]; exact (_root_.neg_neg (oM.toFun x)).symm,
        fun h => by rw [h]; exact (_root_.neg_neg b.orientation).symm⟩
    have e2 : c.orientation = -oW.toFun (j x) ↔ oW.toFun (j x) ≠ c.orientation := by
      rw [c.orientation_ne_iff_eq_neg]
      exact ⟨fun h => by rw [h]; exact (_root_.neg_neg (oW.toFun (j x))).symm,
        fun h => by rw [h]; exact (_root_.neg_neg c.orientation).symm⟩
    rw [e1, e2, ne_comm, ne_comm (a := oW.toFun (j x))]
    exact not_congr h1
  refine ⟨fun h => ?_, key oM oW⟩
  have h2 := key _ _ h
  rwa [Orientation.neg_neg, Orientation.neg_neg] at h2

end General

section HalfSpace

variable {m : ℕ} [NeZero m] {W : Type*} [TopologicalSpace W]
  [ChartedSpace (EuclideanHalfSpace m) W] [IsManifold (𝓡∂ m) 1 W]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M]
  [BoundarylessManifold I M] {oM oM' : Orientation I M} {oW : Orientation (𝓡∂ m) W} {j : M → W}

/-- The boundary orientation is determined.  For `W` modelled on a closed half-space and `M`
without boundary, at most one orientation of `M` makes it the oriented boundary of `W` by a
given map and for a given orientation of `W`. -/
theorem IsBoundary.unique (hM : oM.IsBoundary j oW) (hM' : oM'.IsBoundary j oW) : oM = oM' := by
  have h : oM.toFun = oM'.toFun := funext fun x => hM.toFun_eq hM' x
  cases oM
  cases oM'
  simpa using h

/-- **The induced orientation.**  Every oriented manifold with boundary induces exactly one
orientation of its boundary.  The boundary is a manifold by charts that restrict those of the
manifold, and it is compared with the manifold by the inclusion. -/
theorem existsUnique_isBoundary_subtypeVal {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace (m + 1)) X] [IsManifold (𝓡∂ (m + 1)) ∞ X]
    [cs : ChartedSpace (EuclideanSpace ℝ (Fin m)) ((𝓡∂ (m + 1)).boundary X)]
    [IsManifold (𝓡 m) ∞ ((𝓡∂ (m + 1)).boundary X)]
    (hcs : BoundaryStatement.ChartsRestrict (n := m + 1) cs) (oX : Orientation (𝓡∂ (m + 1)) X) :
    ∃! o : Orientation (𝓡 m) ((𝓡∂ (m + 1)).boundary X), o.IsBoundary Subtype.val oX := by
  obtain ⟨o, ho⟩ := Orientation.exists_isBoundary_subtypeVal hcs oX
  exact ⟨o, ho, fun o' ho' => ho'.unique ho⟩

/-- Non-example. A non-empty oriented boundary with the reversed orientation is not an oriented
boundary of the same oriented manifold. -/
theorem IsBoundary.not_neg [Nonempty M] (h : oM.IsBoundary j oW) : ¬ (-oM).IsBoundary j oW :=
  fun h' => by
    obtain ⟨x⟩ := ‹Nonempty M›
    exact Module.Ray.ne_neg_self (oM.toFun x) (h.toFun_eq h' x)

omit [FiniteDimensional ℝ E] in
/-- Property. A vector tangent to an oriented boundary does not point outward. -/
theorem IsBoundary.not_isOutwardPointing_mfderiv (h : oM.IsBoundary j oW) (x : M)
    (v : TangentSpace I x) : ¬ IsOutwardPointing (𝓡∂ m) (j x) (mfderiv I (𝓡∂ m) j x v) :=
  fun hv => by
    have h1 := ((isOutwardPointing_iff_apply_zero_neg (j x) _).1 hv).2
    have h2 := mfderiv_apply_zero_eq_zero ((h.1 x).mdifferentiableAt one_ne_zero)
      BoundarylessManifold.isInteriorPoint (h.isBoundaryPoint x) v
    exact absurd h1 (not_lt_of_ge (le_of_eq h2.symm))

/-- Link with spin boundaries.  A manifold with a spin structure that is the spin boundary of a
manifold with a spin structure is, with its orientation, the oriented boundary of that
manifold with its orientation: the frames of a spin boundary follow the same rule, outward
normal first. -/
theorem isBoundary_of_isBoundaryOf [ConnectedSpace M] [ConnectedSpace W]
    {p₀ : OrientedFrameBundle oM} {σ : SpinStructureB oM p₀}
    {F : C(OrientedFrameBundle oM, OrientedFrameBundle oW)} {τ : SpinStructureB oW (F p₀)}
    (h : σ.IsBoundaryOf j F τ) : oM.IsBoundary j oW :=
  h.isBoundary

end HalfSpace

section Examples

/-- Example. The line with its standard orientation is the oriented boundary of the closed
half-plane `{y | 0 ≤ y 0}` with its standard orientation, by the embedding `x ↦ (0, -x)`: the
outward vector `(-1, 0)` followed by the image `(0, -1)` of the positive vector of the line is
a positive basis of the plane. -/
theorem isBoundary_line_halfPlane :
    (Orientation.euclidean 1).IsBoundary (HalfPlane.edge (-1)) HalfPlane.orientation := by
  obtain ⟨p₀, τ, σ, h⟩ := SpinStructureB.exists_isBoundaryOf_line_halfPlane
  exact h.isBoundary

/-- Non-example. With the reversed orientation the line is not the oriented boundary of the
closed half-plane by the embedding `x ↦ (0, -x)`. -/
theorem not_isBoundary_neg_line_halfPlane :
    ¬ (-Orientation.euclidean 1).IsBoundary (HalfPlane.edge (-1)) HalfPlane.orientation :=
  isBoundary_line_halfPlane.not_neg

/-- Example. With both orientations reversed the line is the oriented boundary of the closed
half-plane by the embedding `x ↦ (0, -x)`. -/
theorem isBoundary_neg_line_halfPlane :
    (-Orientation.euclidean 1).IsBoundary (HalfPlane.edge (-1)) (-HalfPlane.orientation) :=
  isBoundary_neg_iff.2 isBoundary_line_halfPlane

/-- Non-example. The rule is outward normal first: by the embedding `x ↦ (0, s x)` with
`s > 0` the line with its standard orientation is not the oriented boundary of the closed
half-plane with its standard orientation, an outward vector followed by `(0, s)` being a
negative basis of the plane. -/
theorem not_isBoundary_line_halfPlane_of_pos {s : ℝ} (hs : 0 < s) :
    ¬ (Orientation.euclidean 1).IsBoundary (HalfPlane.edge s) HalfPlane.orientation := by
  intro hbd
  have hpt := hbd.isBoundaryPoint 0
  obtain ⟨hj, -, -, hinj, h, hor⟩ := hbd
  let b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ (EuclideanSpace ℝ (Fin 1)) :=
    (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have hb : b.orientation = (Orientation.euclidean 1).toFun 0 := orientation_basisFun_reindex 1 0
  obtain ⟨c₀, hc0, hci⟩ := exists_basis_isOutwardPointing
    ((hj 0).mdifferentiableAt one_ne_zero) BoundarylessManifold.isInteriorPoint hpt (hinj 0) h b
  let c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) ℝ (EuclideanSpace ℝ (Fin 2)) := c₀
  have hdet := (orientation_eq_euclidean_iff c 0).1 ((hor 0 b c₀ hc0 hci).1 hb)
  rw [Matrix.det_fin_two] at hdet
  simp only [Matrix.of_apply] at hdet
  have h0 : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 0 = Fin.cast h 0 :=
    Fin.ext rfl
  have h1 : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)).symm 1 =
      Fin.cast h (Fin.cast HalfPlane.finrank_line.symm 0 : Fin _).succ := Fin.ext rfl
  have hν := ((isOutwardPointing_halfSpace_iff _ (c (Fin.cast h 0))).1 hc0).2
  have hw : c (Fin.cast h (Fin.cast HalfPlane.finrank_line.symm 0 : Fin _).succ) =
      HalfPlane.edgeLinear s (b (Fin.cast HalfPlane.finrank_line.symm 0)) :=
    (hci _).trans (HalfPlane.mfderiv_edge s _ _)
  have hb0 : b (Fin.cast HalfPlane.finrank_line.symm 0) 0 = 1 := by
    simp [b]
  rw [h0, h1, hw, HalfPlane.edgeLinear_apply_zero, HalfPlane.edgeLinear_apply_one, hb0] at hdet
  nlinarith

/-- Non-example. The line collapsed to the origin of the edge, by `x ↦ (0, 0)`, is not the
oriented boundary of the closed half-plane: the map is not injective. -/
theorem not_isBoundary_line_halfPlane_zero (o : Orientation (𝓡 1) (EuclideanSpace ℝ (Fin 1)))
    (o' : Orientation (𝓡∂ 2) (EuclideanHalfSpace 2)) : ¬ o.IsBoundary (HalfPlane.edge 0) o' := by
  rintro ⟨-, hj, -⟩
  have h1 : HalfPlane.edge 0 0 = HalfPlane.edge 0 (EuclideanSpace.single 0 1) :=
    Subtype.ext (by rw [SpinStructureB.coe_edge_eq, SpinStructureB.coe_edge_eq, zero_mul,
      zero_mul])
  have h2 := congrArg (fun x : EuclideanSpace ℝ (Fin 1) => x 0) (hj.injective h1)
  simp at h2

/-- Non-example. The line is not the oriented boundary of the closed half-plane by the smooth
embedding `x ↦ (0, -x³)` onto the edge: its differential vanishes at `0`. -/
theorem not_isBoundary_cube_halfPlane :
    ¬ (Orientation.euclidean 1).IsBoundary (fun x => HalfPlane.edge (-1) (x 0 ^ 2 • x))
      HalfPlane.orientation := fun h => by
  have hc : HasFDerivAt (𝕜 := ℝ) (fun x : EuclideanSpace ℝ (Fin 1) => x 0 ^ 2 • x) 0 0 := by
    have h0 : HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) => x 0) _ 0 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).hasFDerivAt
    simpa using (h0.pow 2).fun_smul (hasFDerivAt_id 0)
  have h1 := h.2.2.2.1 0
  rw [show mfderiv (𝓡 1) (𝓡∂ 2) (fun x => HalfPlane.edge (-1) (x 0 ^ 2 • x)) 0 = _ from
    (((HalfPlane.contMDiff_edge (-1)).mdifferentiable (by simp) _).hasMFDerivAt.comp 0
      hc.hasMFDerivAt).mfderiv] at h1
  have h2 : EuclideanSpace.single (0 : Fin 1) (1 : ℝ) = 0 := h1 rfl
  simp at h2

/-- Non-example. The map must be continuously differentiable: the line is not the oriented boundary
of the closed half-plane by the embedding `x ↦ (0, -(4x + x² sin(1/x)))` onto the edge, whose
derivative has no zero but is not continuous at `0`. -/
theorem not_isBoundary_sin_halfPlane :
    ¬ (Orientation.euclidean 1).IsBoundary
      (fun x => HalfPlane.edge (-1) ((4 + x 0 * Real.sin (x 0)⁻¹) • x))
      HalfPlane.orientation := fun h => by
  have h1 : ContDiff ℝ 1 fun t : ℝ => -((4 + t * Real.sin t⁻¹) * t) := by
    have h2 : ContDiff ℝ 1 fun x : EuclideanSpace ℝ (Fin 1) =>
        HalfPlane.edgeLinear (-1) ((4 + x 0 * Real.sin (x 0)⁻¹) • x) :=
      ((𝓡∂ 2).contMDiff.comp h.1).contDiff
    simpa [Function.comp_def, HalfPlane.edgeLinear_apply_one] using
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (h2.comp
        (ContinuousLinearMap.toSpanSingleton ℝ (EuclideanSpace.single (0 : Fin 1) 1)).contDiff)
  have h2 : ∀ n : ℕ, deriv (fun t : ℝ => -((4 + t * Real.sin t⁻¹) * t)) ((n + 1) * Real.pi)⁻¹ =
      (-1) ^ (n + 1) - 4 := fun n => by
    have hn : (n + 1) * Real.pi ≠ 0 := by positivity
    have h3 := ((((hasDerivAt_id _).fun_mul
      (((Real.hasDerivAt_sin _).comp _ (hasDerivAt_inv (inv_ne_zero hn))))).const_add 4).fun_mul
        (hasDerivAt_id _)).fun_neg.deriv
    refine h3.trans ?_
    have h4 := Real.sin_nat_mul_pi (n + 1)
    have h5 := Real.cos_nat_mul_pi (n + 1)
    push_cast at h4 h5
    simp only [Function.comp, inv_inv, h4, h5, id]
    field_simp
    ring
  have h3 : Filter.Tendsto (fun n : ℕ => (-1 : ℝ) ^ (n + 1) - 4) Filter.atTop (nhds _) :=
    (((h1.continuous_deriv le_rfl).tendsto 0).comp (tendsto_inv_atTop_zero.comp
      ((Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop).atTop_mul_const
        Real.pi_pos))).congr h2
  have h4 := fun k : ℕ => h3.comp (Filter.tendsto_atTop_mono
    (fun m => by omega : ∀ m, m ≤ 2 * m + k) Filter.tendsto_id)
  have h5 := tendsto_nhds_unique (tendsto_const_nhds (x := (-5 : ℝ)))
    ((h4 0).congr fun m => by norm_num [pow_succ, pow_mul])
  have h6 := tendsto_nhds_unique (tendsto_const_nhds (x := (-3 : ℝ)))
    ((h4 1).congr fun m => by norm_num [pow_succ, pow_mul])
  linarith

/-- The half-line without the point `1`, in two pieces: `[0, 1)` and `(1, ∞)`. -/
def cutHalfLine : TopologicalSpace.Opens (EuclideanHalfSpace 1) :=
  ⟨{x | x.1 0 ≠ 1}, isOpen_ne_fun (by fun_prop) continuous_const⟩

/-- The two pieces of the half-line, carried to the half-lines `[0, ∞)` and `(-∞, 0)`. -/
noncomputable def cutMap (x : cutHalfLine) : EuclideanSpace ℝ (Fin 1) :=
  EuclideanSpace.single 0 ((1 - x.1.1 0)⁻¹ - if x.1.1 0 < 1 then 1 else 0)

/-- Non-example. The map must be an embedding: the pieces `[0, 1)` and `(1, ∞)` of the half-line,
placed end to end, cover the edge of the half-plane bijectively, but the edge is not cut there. -/
theorem not_isBoundary_cut_halfPlane :
    ¬ ((Orientation.ofModel (𝓡∂ 1) ((Orientation.euclidean 1).toFun 0)).restrictOpens
      cutHalfLine).IsBoundary (HalfPlane.edge (-1) ∘ cutMap) HalfPlane.orientation := fun h => by
  have hmem : ∀ n : ℕ, (⟨EuclideanSpace.single 0 (n + 2 : ℝ), by simp; positivity⟩ :
      EuclideanHalfSpace 1) ∈ cutHalfLine := fun n => by
    show ¬ (EuclideanSpace.single 0 (n + 2 : ℝ) : EuclideanSpace ℝ (Fin 1)) 0 = 1
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp
    linarith
  let x : ℕ → cutHalfLine := fun n => ⟨_, hmem n⟩
  let o : cutHalfLine := ⟨0, by show ¬ (0 : ℝ) = 1; simp⟩
  have hxn : ∀ n, (x n).1.1 0 = n + 2 := fun n => by simp [x]
  have ho : cutMap o = EuclideanSpace.single 0 0 := by
    show EuclideanSpace.single 0 ((1 - (0 : ℝ))⁻¹ - if (0 : ℝ) < 1 then 1 else 0) = _
    simp
  have hx : Filter.Tendsto (cutMap ∘ x) Filter.atTop (nhds (cutMap o)) := by
    have h1 : Filter.Tendsto (fun n : ℕ => -((n : ℝ) + 1)⁻¹) Filter.atTop (nhds 0) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).neg
    have h2 : Continuous fun t : ℝ => (EuclideanSpace.single 0 t : EuclideanSpace ℝ (Fin 1)) :=
      (PiLp.continuous_toLp 2 _).comp (continuous_single (A := fun _ => ℝ) (0 : Fin 1))
    rw [ho]
    refine ((h2.tendsto 0).comp h1).congr fun n => ?_
    have : (0 : ℝ) ≤ n := n.cast_nonneg
    simp only [Function.comp, cutMap, hxn, if_neg (show ¬ (n : ℝ) + 2 < 1 by linarith), sub_zero]
    rw [← inv_neg]
    congr 2
    ring
  have h1 : Filter.Tendsto x Filter.atTop (nhds o) := (h.2.1.tendsto_nhds_iff).2
    (((HalfPlane.continuous_edge (-1)).tendsto _).comp hx)
  have h2 : Continuous fun p : cutHalfLine => p.1.1 0 := by fun_prop
  refine not_tendsto_nhds_of_tendsto_atTop (f := fun n : ℕ => (n : ℝ) + 2)
    (Filter.tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop) _
    (((h2.tendsto o).comp h1).congr hxn)

/-- Non-example. The empty open subset of the line is not the oriented boundary of the closed
half-plane: the image of an oriented boundary is the whole boundary. -/
theorem not_isBoundary_bot_halfPlane :
    ¬ ((Orientation.euclidean 1).restrictOpens ⊥).IsBoundary
      (fun x : (⊥ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1))) =>
        HalfPlane.edge (-1) x) HalfPlane.orientation := fun h => by
  obtain ⟨x, -⟩ := h.existsUnique_eq (w := HalfPlane.edge (-1) 0)
    (isBoundary_line_halfPlane.isBoundaryPoint 0)
  exact x.2

attribute [local instance] connectedSpace_sphere

/-- Example. The circle with its standard orientation is the oriented boundary of the closed
unit disc with its standard orientation, by the inclusion. -/
theorem isBoundary_circle_disc :
    (sphereOrientation 1).IsBoundary (ClosedBall.sphereInclusion 1) (ClosedBall.orientation 2) := by
  obtain ⟨p₀, -⟩ := OrientedFrameBundle.exists_proj_eq (sphereOrientation 1) (by simp)
    (Classical.arbitrary _)
  obtain ⟨τ, σ, h⟩ := SpinStructureB.exists_isBoundaryOf_circle_disc p₀
  exact h.isBoundary

/-- Example. The 3-sphere with its standard orientation is the oriented boundary of the closed
unit ball of `ℝ⁴` with its standard orientation, by the inclusion: at a point `x` of the sphere
the position vector `x` points outward, and followed by a positive basis of the tangent space
of the sphere it is a positive basis of `ℝ⁴`. -/
theorem isBoundary_sphere_closedBall_four :
    (sphereOrientation 3).IsBoundary (ClosedBall.sphereInclusion 3) (ClosedBall.orientation 4) := by
  obtain ⟨p₀, -⟩ := OrientedFrameBundle.exists_proj_eq (sphereOrientation 3) (by simp)
    (Classical.arbitrary _)
  obtain ⟨τ⟩ := ClosedBall.nonempty_spinStructure_four (ClosedBall.boundaryFrame 3 p₀)
  exact (SpinStructureB.isBoundaryOf_sphere_closedBall 3 τ).isBoundary

/-- Non-example. The 3-sphere with the reversed orientation is not the oriented boundary of the
closed unit ball of `ℝ⁴` with its standard orientation. -/
theorem not_isBoundary_neg_sphere_closedBall_four :
    ¬ (-sphereOrientation 3).IsBoundary (ClosedBall.sphereInclusion 3)
      (ClosedBall.orientation 4) :=
  isBoundary_sphere_closedBall_four.not_neg

/-- Example. The empty open subset of the 3-sphere, an empty manifold of dimension 3, is the
oriented boundary of the flat 4-torus, a manifold without boundary, by the one map there is. -/
theorem isBoundary_bot_flatTorus
    (j : (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) →
      FlatTorus 4) :
    ((sphereOrientation 3).restrictOpens ⊥).IsBoundary j (FlatTorus.orientation 4) := by
  have : IsEmpty (⊥ : TopologicalSpace.Opens (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)) :=
    ⟨fun x => x.2⟩
  rw [isBoundary_iff_of_isEmpty]
  simp

/-- Dimension zero.  A point with the orientation `o`, a sign, is the oriented boundary of the
closed half-line `{y | 0 ≤ y}` with its standard orientation, by the map to the end `0`,
exactly when the sign is negative, that is, opposite to the orientation of the empty basis: the
outward vectors at `0` are the negative multiples of the positive vector of the line. -/
theorem isBoundary_point_halfLine_iff (o : Orientation (𝓡 0) (EuclideanSpace ℝ (Fin 0))) :
    o.IsBoundary (fun _ => (0 : EuclideanHalfSpace 1))
        (Orientation.ofModel (𝓡∂ 1) ((Orientation.euclidean 1).toFun 0)) ↔
      o.toFun 0 = -(Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation := by
  have hd : finrank ℝ (EuclideanSpace ℝ (Fin 0)) + 1 = finrank ℝ (EuclideanSpace ℝ (Fin 1)) := by
    simp
  have hempty : IsEmpty (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) := by
    rw [finrank_euclideanSpace_fin]
    infer_instance
  have hneg : ∀ c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 1)))) ℝ
      (EuclideanSpace ℝ (Fin 1)),
      IsOutwardPointing (𝓡∂ 1) (0 : EuclideanHalfSpace 1) (c (Fin.cast hd 0)) →
        ¬ c.orientation = (Orientation.euclidean 1).toFun 0 := by
    intro c hc0 hc
    have hdet := (orientation_eq_euclidean_iff c 0).1 hc
    rw [Matrix.det_fin_one] at hdet
    have hν := ((isOutwardPointing_halfSpace_iff _ (c (Fin.cast hd 0))).1 hc0).2
    have h0 : finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 1)).symm 0 = Fin.cast hd 0 :=
      Fin.ext rfl
    simp only [Matrix.of_apply, h0] at hdet
    exact lt_irrefl _ (hdet.trans hν)
  have hall : ∀ b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 0)))) ℝ
      (EuclideanSpace ℝ (Fin 0)),
      b.orientation = (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0))).orientation := fun b => by
    rw [Basis.orientation_isEmpty, Basis.orientation_isEmpty]
  constructor
  · intro hbd
    have hpt := hbd.isBoundaryPoint 0
    obtain ⟨hj, -, -, hinj, h, hor⟩ := hbd
    obtain ⟨c, hc0, hci⟩ := exists_basis_isOutwardPointing
      ((hj 0).mdifferentiableAt one_ne_zero) BoundarylessManifold.isInteriorPoint hpt (hinj 0) h
      (Module.finBasis ℝ (EuclideanSpace ℝ (Fin 0)))
    exact (Basis.orientation_ne_iff_eq_neg _ _).1 fun ho =>
      hneg c hc0 ((hor 0 _ c hc0 hci).1 ho.symm)
  · intro ho
    refine ⟨contMDiff_const, Topology.IsEmbedding.of_subsingleton _, ?_,
      fun x v w _ => Subsingleton.elim (α := EuclideanSpace ℝ (Fin 0)) v w, hd,
      fun x b c hc0 _ => ?_⟩
    · ext y
      rw [range_const, mem_singleton_iff]
      change _ ↔ (𝓡∂ 1).IsBoundaryPoint y
      rw [EuclideanHalfSpace.isBoundaryPoint_iff]
      refine ⟨fun h => by rw [h]; rfl, fun h => Subtype.ext ?_⟩
      ext i
      rw [Subsingleton.elim i 0, h]
      rfl
    · obtain rfl : x = 0 := Subsingleton.elim _ _
      refine ⟨fun hb => ?_, fun hc => absurd hc (hneg c hc0)⟩
      exact absurd ((hall b).symm.trans (hb.trans ho)) (Module.Ray.ne_neg_self _)

end Examples

end Orientation

end Manifold
