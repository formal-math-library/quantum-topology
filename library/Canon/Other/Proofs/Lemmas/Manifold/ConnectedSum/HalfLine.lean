import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.Interval.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.InverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.Oriented
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Maps into and out of the oriented half-line

An embedded line in the half-line preserves orientation exactly if its coordinate increases, and
the scalings of the half-line preserve it.

## Main results

* `Canon.HalfLineSum.strictMono_coord`, `Canon.HalfLineSum.strictAnti_coord`;
* `Canon.HalfLineSum.expDisc`, `Canon.HalfLineSum.scale`: the maps of a sum of two half-lines.
-/

noncomputable section

open Set Function Module Topology
open scoped Manifold ContDiff

namespace Canon.HalfLineSum

open Canon.Manifold

/-- The line as a Euclidean space. -/
abbrev Line : Type := EuclideanSpace ℝ (Fin 1)

/-- The point of the line with coordinate `t`. -/
abbrev pt (t : ℝ) : Line := EuclideanSpace.single 0 t

theorem pt_apply (v : Line) : pt (v 0) = v :=
  PiLp.ext fun j => by simp [pt, Subsingleton.elim j 0]

theorem contDiff_pt : ContDiff ℝ ∞ pt := by
  have e : pt = fun t : ℝ => t • pt 1 := funext fun t => PiLp.ext fun j => by
    simp [pt, Subsingleton.elim j 0]
  rw [e]
  exact contDiff_id.smul contDiff_const

/-- The coordinate of the line preserves orientation. -/
theorem isOrientationPreserving_proj :
    IsOrientationPreserving (standardOrientation 1) ManifoldOrientation.real
      (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ) := fun v => by
  have h := isOrientationPreserving_halfLineCoord 0
  rw [differential_halfLineCoord] at h
  have e : differential (𝓡 1) 𝓘(ℝ, ℝ) (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ) v =
      EuclideanSpace.proj (0 : Fin 1) :=
    (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).hasMFDerivAt.mfderiv
  rw [e]
  exact h

theorem preservesOrientationAt_pt (t : ℝ) :
    PreservesOrientationAt ManifoldOrientation.real (standardOrientation 1) pt t := by
  refine PreservesOrientationAt.of_comp_left (g := (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ))
    (isOrientationPreserving_proj (pt t)) ?_ ?_
    (contDiff_pt.contMDiff.mdifferentiable (by simp) t)
  · have e : (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ) ∘ pt = id :=
      funext fun s => by simp [pt]
    rw [e]
    exact preservesOrientationAt_id t
  · exact (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).hasMFDerivAt.mdifferentiableAt

/-- The coordinate of an embedded line that preserves orientation increases. -/
theorem strictMono_coord {i : Line → EuclideanHalfSpace 1} (hi : ContMDiff (𝓡 1) (𝓡∂ 1) ∞ i)
    (ho : ∀ v, PreservesOrientationAt (standardOrientation 1) (ManifoldOrientation.halfSpace 1) i v) :
    StrictMono fun t => halfLineCoord (i (pt t)) := by
  refine strictMono_of_deriv_pos fun t => ?_
  have h := (PreservesOrientationAt.comp (g := halfLineCoord ∘ i)
    ((PreservesOrientationAt.comp (g := halfLineCoord) (isOrientationPreserving_halfLineCoord _)
      (ho (pt t)) (contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero)
      (hi.mdifferentiable (by simp) _)))
    (preservesOrientationAt_pt t)
    ((contMDiff_halfLineCoord.comp hi).mdifferentiable (by simp) _)
    (contDiff_pt.contMDiff.mdifferentiable (by simp) t))
  have h' : PreservesOrientation _ (ManifoldOrientation.real.orient t)
    (ManifoldOrientation.real.orient t) := h
  rw [preservesOrientation_self_iff_det_pos, differential, mfderiv_eq_fderiv,
    LinearMap.det_ring] at h'
  exact h'

/-- The coordinate of an embedded line that reverses orientation decreases. -/
theorem strictAnti_coord {i : Line → EuclideanHalfSpace 1} (hi : ContMDiff (𝓡 1) (𝓡∂ 1) ∞ i)
    (ho : ∀ v,
      PreservesOrientationAt (standardOrientation 1) (-ManifoldOrientation.halfSpace 1) i v) :
    StrictAnti fun t => halfLineCoord (i (pt t)) := by
  refine strictAnti_of_deriv_neg fun t => ?_
  have hg : PreservesOrientationAt (standardOrientation 1) (-ManifoldOrientation.real)
      (halfLineCoord ∘ i) (pt t) :=
    PreservesOrientationAt.comp (g := halfLineCoord)
      (preservesOrientationAt_neg_neg_iff.2 (isOrientationPreserving_halfLineCoord _))
      (ho (pt t)) (contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero)
      (hi.mdifferentiable (by simp) _)
  have h := PreservesOrientationAt.comp (g := halfLineCoord ∘ i) hg (preservesOrientationAt_pt t)
    ((contMDiff_halfLineCoord.comp hi).mdifferentiable (by simp) _)
    (contDiff_pt.contMDiff.mdifferentiable (by simp) t)
  have hb : deriv (fun s => halfLineCoord (i (pt s))) t ≠ 0 := fun h0 => by
    obtain ⟨e, he⟩ := h.bijective.2 1
    have hz : (fderiv ℝ (fun s => halfLineCoord (i (pt s))) t) 1 = 0 := h0
    rw [differential, mfderiv_eq_fderiv] at he
    rw [show fderiv ℝ ((halfLineCoord ∘ i) ∘ pt) t = 0 from
      ContinuousLinearMap.ext_ring hz] at he
    exact zero_ne_one he
  refine hb.lt_or_gt.resolve_right fun hpos => h.not_neg ?_
  rw [neg_neg]
  exact preservesOrientationAt_line_of_deriv_pos hpos

/-- The embedded line `v ↦ exp (a v)` in the half-line. -/
def expDisc (a : ℝ) (v : Line) : EuclideanHalfSpace 1 := halfLineMk (Real.exp (a * v 0))

theorem halfLineCoord_expDisc (a : ℝ) (v : Line) :
    halfLineCoord (expDisc a v) = Real.exp (a * v 0) :=
  (halfLineCoord_mk _).trans (max_eq_left (Real.exp_pos _).le)

theorem contMDiff_expDisc (a : ℝ) : ContMDiff (𝓡 1) (𝓡∂ 1) ∞ (expDisc a) :=
  contMDiffOn_halfLineMk.comp_contMDiff
    (Real.contDiff_exp.comp (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 1)).contDiff)).contMDiff
    fun _ => (Real.exp_pos _).le

theorem isLocalDiffeomorph_expDisc {a : ℝ} (ha : a ≠ 0) :
    IsLocalDiffeomorph (𝓡 1) (𝓡∂ 1) ∞ (expDisc a) := fun v => by
  refine (isLocalDiffeomorphAt_halfLineCoord (n := ∞)
    (halfLineCoord_expDisc a v ▸ Real.exp_pos _)).of_comp
      (contMDiff_expDisc a).continuous.continuousAt ?_
  have e : halfLineCoord ∘ expDisc a = fun v => Real.exp (a * v 0) :=
    funext (halfLineCoord_expDisc a)
  rw [e]
  have hd : HasFDerivAt (fun v : Line => Real.exp (a * v 0))
      (Real.exp (a * v 0) • a • (EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ)) v :=
    ((EuclideanSpace.proj (0 : Fin 1) : Line →L[ℝ] ℝ).hasFDerivAt.const_mul a).exp
  refine isLocalDiffeomorphAt_of_bijective_mfderiv isOpen_univ
    (Real.contDiff_exp.comp
      (contDiff_const.mul (EuclideanSpace.proj (0 : Fin 1)).contDiff)).contMDiff.contMDiffOn
    (mem_univ v) ?_
  rw [mfderiv_eq_fderiv, hd.fderiv]
  show Bijective fun x : Line => Real.exp (a * v 0) * (a * x 0)
  refine ⟨fun x y hxy => ?_, fun r : ℝ => ⟨pt (r / (Real.exp (a * v 0) * a)), ?_⟩⟩
  · rw [← pt_apply x, ← pt_apply y,
      mul_left_cancel₀ ha (mul_left_cancel₀ (Real.exp_pos _).ne' hxy)]
  · simp [pt]
    field_simp

theorem isOpenEmbedding_expDisc {a : ℝ} (ha : a ≠ 0) : IsOpenEmbedding (expDisc a) :=
  .of_continuous_injective_isOpenMap (contMDiff_expDisc a).continuous
    (fun x y h => by
      have := congrArg halfLineCoord h
      simp only [halfLineCoord_expDisc, Real.exp_eq_exp, mul_right_inj' ha] at this
      rw [← pt_apply x, ← pt_apply y, this])
    (isLocalDiffeomorph_expDisc ha).isOpenMap

/-- Scaling of the half-line. -/
def scale (a : ℝ) (x : EuclideanHalfSpace 1) : EuclideanHalfSpace 1 :=
  halfLineMk (a * halfLineCoord x)

theorem halfLineCoord_scale {a : ℝ} (ha : 0 ≤ a) (x : EuclideanHalfSpace 1) :
    halfLineCoord (scale a x) = a * halfLineCoord x :=
  (halfLineCoord_mk _).trans (max_eq_left (mul_nonneg ha x.2))

theorem contMDiff_scale {a : ℝ} (ha : 0 ≤ a) : ContMDiff (𝓡∂ 1) (𝓡∂ 1) ∞ (scale a) :=
  contMDiffOn_halfLineMk.comp_contMDiff ((contDiff_const.mul contDiff_id).contMDiff.comp contMDiff_halfLineCoord)
    fun x => mul_nonneg ha x.2

theorem scale_scale {a b : ℝ} (hb : 0 ≤ b) (x : EuclideanHalfSpace 1) :
    scale a (scale b x) = scale (a * b) x := by
  rw [scale, halfLineCoord_scale hb, ← mul_assoc]
  rfl

/-- A positive scaling as a diffeomorphism. -/
def scaleDiffeomorph (a : ℝ) (ha : 0 < a) :
    EuclideanHalfSpace 1 ≃ₘ⟮𝓡∂ 1, 𝓡∂ 1⟯ EuclideanHalfSpace 1 where
  toFun := scale a
  invFun := scale a⁻¹
  left_inv x := by rw [scale_scale ha.le, inv_mul_cancel₀ ha.ne', scale, one_mul, halfLineMk_coord]
  right_inv x := by
    rw [scale_scale (inv_pos.2 ha).le, mul_inv_cancel₀ ha.ne', scale, one_mul, halfLineMk_coord]
  contMDiff_toFun := contMDiff_scale ha.le
  contMDiff_invFun := contMDiff_scale (inv_pos.2 ha).le

theorem isOrientationPreserving_scale {a : ℝ} (ha : 0 < a) :
    IsOrientationPreserving (ManifoldOrientation.halfSpace 1) (ManifoldOrientation.halfSpace 1)
      (scale a) := fun x => by
  refine PreservesOrientationAt.of_comp_left (isOrientationPreserving_halfLineCoord _) ?_
    (contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero)
    ((contMDiff_scale ha.le).mdifferentiable (by simp) x)
  have e : halfLineCoord ∘ scale a = (fun r => a * r) ∘ halfLineCoord :=
    funext (halfLineCoord_scale ha.le)
  rw [e]
  exact (preservesOrientationAt_line_of_deriv_pos (by simp [ha])).comp
    (isOrientationPreserving_halfLineCoord x)
    ((differentiableAt_id.const_mul a).mdifferentiableAt)
    (contMDiff_halfLineCoord.mdifferentiableAt (n := 1) one_ne_zero)

/-- The points left of a removed point form a preconnected set. -/
theorem isPreconnected_left {U : TopologicalSpace.Opens (EuclideanHalfSpace 1)} {c : ℝ}
    (hc : 0 < c) (hU : ∀ x, halfLineCoord x < c → x ∈ U) :
    IsPreconnected {p : U | halfLineCoord (p : EuclideanHalfSpace 1) < c} := by
  refine IsInducing.subtypeVal.isPreconnected_image.1 ?_
  have e : Subtype.val '' {p : U | halfLineCoord (p : EuclideanHalfSpace 1) < c} =
      halfLineMk '' Iio c := by
    ext x
    refine ⟨?_, ?_⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨_, hp, halfLineMk_coord _⟩
    · rintro ⟨s, hs, rfl⟩
      have hlt : halfLineCoord (halfLineMk s) < c := by
        rw [halfLineCoord_mk]
        exact max_lt hs hc
      exact ⟨⟨_, hU _ hlt⟩, hlt, rfl⟩
  exact Eq.mpr (congrArg IsPreconnected e)
    (isPreconnected_Iio.image _ continuous_halfLineMk.continuousOn)

/-- The end of the half-line is the only point of its boundary. -/
theorem isBoundaryPoint_iff (x : EuclideanHalfSpace 1) :
    (𝓡∂ 1).IsBoundaryPoint x ↔ x = 0 := by
  rw [ModelWithCorners.isBoundaryPoint_iff_not_isInteriorPoint, ModelWithCorners.IsInteriorPoint,
    interior_range_modelWithCornersEuclideanHalfSpace, ← halfLineCoord_eq_zero]
  simp only [extChartAt, OpenPartialHomeomorph.extend, PartialEquiv.coe_trans, chartAt_self_eq]
  refine ⟨fun h => le_antisymm (not_lt.1 h) x.2, fun h => not_lt.2 h.le⟩

/-- An embedded line does not reach the end of the half-line. -/
theorem coord_pos_of_strictMono {i : Line → EuclideanHalfSpace 1}
    (hi : StrictMono fun t => halfLineCoord (i (pt t))) (v : Line) : 0 < halfLineCoord (i v) := by
  rw [← pt_apply v]
  exact (halfLineCoord_nonneg _).trans_lt (hi (show v 0 - 1 < v 0 by linarith))

/-- Two copies of the half-line have their two ends in different components. -/
theorem eq_of_isBoundaryPoint_sum {x y : EuclideanHalfSpace 1 ⊕ EuclideanHalfSpace 1}
    (hx : (𝓡∂ 1).IsBoundaryPoint x) (hy : (𝓡∂ 1).IsBoundaryPoint y)
    (hxy : y ∈ connectedComponent x) : x = y := by
  have hz : ∀ z : EuclideanHalfSpace 1 ⊕ EuclideanHalfSpace 1,
      (𝓡∂ 1).IsBoundaryPoint z → z = Sum.inl 0 ∨ z = Sum.inr 0 := by
    rintro (a | a) ha
    · exact .inl (congrArg Sum.inl ((isBoundaryPoint_iff a).1
        (((isLocalDiffeomorph_inl a).isBoundaryPoint_iff (n := ∞) (by simp)).2 ha)))
    · exact .inr (congrArg Sum.inr ((isBoundaryPoint_iff a).1
        (((isLocalDiffeomorph_inr a).isBoundaryPoint_iff (n := ∞) (by simp)).2 ha)))
  have hl : IsClopen (range (Sum.inl : EuclideanHalfSpace 1 → _ ⊕ EuclideanHalfSpace 1)) :=
    ⟨isClosed_range_inl, isOpen_range_inl⟩
  rcases hz x hx with rfl | rfl <;> rcases hz y hy with rfl | rfl
  · rfl
  · exact absurd (hl.connectedComponent_subset ⟨0, rfl⟩ hxy) (by simp)
  · exact absurd (hl.compl.connectedComponent_subset (by simp) hxy) (by simp)
  · rfl

/-- If two half-lines are glued along lines that both increase, their left pieces form an arc
between two ends. -/
theorem exists_joined_ends {X : Type*} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 1) X] [IsManifold (𝓡∂ 1) ∞ X]
    {i₁ i₂ : Line → EuclideanHalfSpace 1}
    (m₁ : StrictMono fun t => halfLineCoord (i₁ (pt t)))
    (m₂ : StrictMono fun t => halfLineCoord (i₂ (pt t)))
    {U₁ U₂ : TopologicalSpace.Opens (EuclideanHalfSpace 1)}
    (hU₁ : ∀ x, x ≠ i₁ 0 → x ∈ U₁) (hU₂ : ∀ x, x ≠ i₂ 0 → x ∈ U₂)
    {ψ₁ : U₁ → X} {ψ₂ : U₂ → X} (hl₁ : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ ψ₁)
    (hl₂ : IsLocalDiffeomorph (𝓡∂ 1) (𝓡∂ 1) ∞ ψ₂)
    (he : ∀ p q, ψ₁ p = ψ₂ q ↔ ∃ u ∈ Metric.sphere (0 : Line) 1, ∃ t ∈ Ioo (0 : ℝ) 1,
      (p : EuclideanHalfSpace 1) = i₁ (t • u) ∧ (q : EuclideanHalfSpace 1) = i₂ ((1 - t) • u)) :
    ∃ x y : X, (𝓡∂ 1).IsBoundaryPoint x ∧ (𝓡∂ 1).IsBoundaryPoint y ∧ x ≠ y ∧
      y ∈ connectedComponent x := by
  have h0 : pt 0 = (0 : Line) := by simp [pt]
  have hlt₁ : ∀ x, halfLineCoord x < halfLineCoord (i₁ 0) → x ∈ U₁ := fun x hx =>
    hU₁ x fun e => hx.ne (congrArg halfLineCoord e)
  have hlt₂ : ∀ x, halfLineCoord x < halfLineCoord (i₂ 0) → x ∈ U₂ := fun x hx =>
    hU₂ x fun e => hx.ne (congrArg halfLineCoord e)
  have c₁ := coord_pos_of_strictMono m₁ 0
  have c₂ := coord_pos_of_strictMono m₂ 0
  let z₁ : U₁ := ⟨0, hlt₁ 0 (by simpa using c₁)⟩
  let z₂ : U₂ := ⟨0, hlt₂ 0 (by simpa using c₂)⟩
  refine ⟨ψ₁ z₁, ψ₂ z₂, ((hl₁ z₁).isBoundaryPoint_iff (by simp)).1
    (((U₁.isLocalDiffeomorph_val z₁).isBoundaryPoint_iff (n := ∞) (by simp)).2
      ((isBoundaryPoint_iff _).2 rfl)), ((hl₂ z₂).isBoundaryPoint_iff (by simp)).1
    (((U₂.isLocalDiffeomorph_val z₂).isBoundaryPoint_iff (n := ∞) (by simp)).2
      ((isBoundaryPoint_iff _).2 rfl)), fun e => ?_, ?_⟩
  · obtain ⟨u, -, t, -, hp, -⟩ := (he z₁ z₂).1 e
    exact (coord_pos_of_strictMono m₁ (t • u)).ne'
      ((congrArg halfLineCoord hp.symm).trans halfLineCoord_zero)
  have hu : pt (-1) ∈ Metric.sphere (0 : Line) 1 := by simp [pt]
  have hm₁ : halfLineCoord (i₁ (pt (-1 / 2))) < halfLineCoord (i₁ 0) :=
    h0 ▸ m₁ (show (-1 / 2 : ℝ) < 0 by norm_num)
  have hm₂ : halfLineCoord (i₂ (pt (-1 / 2))) < halfLineCoord (i₂ 0) :=
    h0 ▸ m₂ (show (-1 / 2 : ℝ) < 0 by norm_num)
  have hs : ∀ r : ℝ, r • pt (-1) = pt (-r) := fun r =>
    PiLp.ext fun j => by simp [pt, Subsingleton.elim j 0]
  let p : U₁ := ⟨_, hlt₁ _ hm₁⟩
  let q : U₂ := ⟨_, hlt₂ _ hm₂⟩
  have hpq : ψ₁ p = ψ₂ q := (he p q).2 ⟨pt (-1), hu, 1 / 2, by norm_num,
    by rw [hs]; norm_num [p, q], by rw [hs]; norm_num [p, q]⟩
  have h1 := ((isPreconnected_left c₁ hlt₁).image ψ₁ hl₁.contMDiff.continuous.continuousOn)
    |>.subset_connectedComponent ⟨z₁, (by simpa [z₁] using c₁), rfl⟩
  have h2 := ((isPreconnected_left c₂ hlt₂).image ψ₂ hl₂.contMDiff.continuous.continuousOn)
    |>.subset_connectedComponent ⟨q, hm₂, rfl⟩
  have h3 : ψ₂ z₂ ∈ connectedComponent (ψ₁ p) := hpq ▸ h2 ⟨z₂, by simpa [z₂] using c₂, rfl⟩
  rwa [connectedComponent_eq (h1 ⟨p, hm₁, rfl⟩)]

end Canon.HalfLineSum
