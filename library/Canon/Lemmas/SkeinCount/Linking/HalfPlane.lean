/-
A half-plane in ℝ³ with boundary on the third axis.
-/
import Canon.Geometry.SkeinCount.Curve
import Canon.Lemmas.SkeinCount.CrossedBrane

/-!
# A half-plane with boundary on the third axis

The chain of the flat brane `SkeinsOnBranes.Flat.crossed` comes back to `ℝ³` in the third axis,
which bounds the half-plane `{x₁ ≤ 0, x₂ = 0}`.

## Main definitions

* `SkeinsOnBranes.Flat.filmMap`: the half-plane.
* `SkeinsOnBranes.Flat.dualFrame`: a frame of the chain, dual to that of `ℝ³`.

## Main results

* `SkeinsOnBranes.Flat.exists_frames`: the frame begins with the third axis, downwards.
* `SkeinsOnBranes.Flat.neg_of_dual`: no such frame begins with the third axis upwards.
-/

open Module Set
open SkeinCount.Flat (Part partOrientation)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.Flat

/-- The map `q ↦ (-q₀, 0, -q₁)`. -/
def filmLinear : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 3 => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi ![-EuclideanSpace.proj 0, 0, -EuclideanSpace.proj 1])

theorem filmLinear_apply (q : EuclideanSpace ℝ (Fin 2)) :
    (filmLinear q : Fin 3 → ℝ) = ![-q 0, 0, -q 1] := by
  funext k
  fin_cases k <;> simp [filmLinear]

theorem filmLinear_injective : Function.Injective filmLinear := fun q q' h => by
  have h' := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => (v : Fin 3 → ℝ)) h
  simp only [filmLinear_apply] at h'
  ext k
  fin_cases k
  exacts [neg_injective (congrFun h' 0), neg_injective (congrFun h' 2)]

/-- The half-plane. -/
def filmMap (q : EuclideanHalfSpace 2) : EuclideanSpace ℝ (Fin 3) :=
  filmLinear q.val

theorem contMDiff_filmMap : ContMDiff (𝓡∂ 2) (𝓡 3) ∞ filmMap :=
  filmLinear.contMDiff.comp (ModelWithCorners.contMDiff (I := 𝓡∂ 2))

theorem mfderiv_filmMap (q : EuclideanHalfSpace 2) (v : EuclideanSpace ℝ (Fin 2)) :
    (show EuclideanSpace ℝ (Fin 3) from mfderiv (𝓡∂ 2) (𝓡 3) filmMap q v) = filmLinear v := by
  have h := (filmLinear.hasFDerivAt (x := q.val)).hasMFDerivAt.comp q (𝓡∂ 2).hasMFDerivAt
  exact DFunLike.congr_fun h.mfderiv v

theorem isProperMap_filmMap : IsProperMap filmMap :=
  ((filmLinear.toLinearMap.isClosedEmbedding_of_injective
    (LinearMap.ker_eq_bot.2 filmLinear_injective)).comp
      (isClosed_le continuous_const (EuclideanSpace.proj (0 : Fin 2)).continuous
        ).isClosedEmbedding_subtypeVal).isProperMap

/-- The point of the four-space which is at `(0, 0, -t)`. -/
def crossingPoint (t : ℝ) : Part :=
  ⟨⟨WithLp.toLp 2 ![1, 0, -t, 0], zero_le_one⟩, show (0 : ℝ) < 1 from one_pos⟩

theorem crossing_crossingPoint (q : EuclideanHalfSpace 2) (hq : q.val 0 = 0) :
    crossing (crossingPoint (q.val 1)) = real (filmMap q) := by
  funext k
  rw [real_apply, filmMap, filmLinear_apply, hq]
  fin_cases k <;> apply Complex.ext <;> simp [crossing, crossingFun, crossingPoint]

/-- The points where the four-space is at `ℝ³`. -/
theorem eq_crossingPoint {v : Part} {m : EuclideanSpace ℝ (Fin 3)} (h : crossing v = real m) :
    v = crossingPoint (-m 2) ∧ m = filmLinear (EuclideanSpace.single 1 (-m 2)) := by
  have h0 := Complex.ext_iff.1 (congrFun h 0)
  have h1 := Complex.ext_iff.1 (congrFun h 1)
  have h2 := Complex.ext_iff.1 (congrFun h 2)
  simp only [crossing, crossingFun, real_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Complex.ofReal_re, Complex.ofReal_im] at h0 h1 h2
  have hv0 : v.1.val 0 = 1 := Real.eq_one_of_pos_of_log_eq_zero v.2 h1.2
  refine ⟨Subtype.ext (Subtype.ext (PiLp.ext fun k => ?_)), PiLp.ext fun k => ?_⟩
  · fin_cases k
    exacts [hv0, h0.2, h2.1.trans (neg_neg _).symm, h2.2]
  · rw [filmLinear_apply]
    fin_cases k
    · simp [← h0.1, hv0]
    · simp [← h1.1, h0.2]
    · simp

/-- The frame of the four-space dual to that of `ℝ³`. -/
def dualFrame : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ (EuclideanSpace ℝ (Fin 4)) :=
  frameFour.map (LinearEquiv.ofLinearMap
    { toFun := fun x => WithLp.toLp 2 ![x 2, x 1, -x 0, x 3]
      map_add' := fun x y => PiLp.ext fun k => by fin_cases k <;> simp [add_comm]
      map_smul' := fun a x => PiLp.ext fun k => by fin_cases k <;> simp }
    { toFun := fun x => WithLp.toLp 2 ![-x 2, x 1, x 0, x 3]
      map_add' := fun x y => PiLp.ext fun k => by fin_cases k <;> simp [add_comm]
      map_smul' := fun a x => PiLp.ext fun k => by fin_cases k <;> simp }
    (LinearMap.ext fun x => PiLp.ext fun k => by fin_cases k <;> simp)
    (LinearMap.ext fun x => PiLp.ext fun k => by fin_cases k <;> simp))

theorem dualFrame_apply (i : Fin 4) :
    dualFrame (i.cast finrank_euclideanSpace_fin.symm) =
      ![EuclideanSpace.single 2 (-1), EuclideanSpace.single 1 1, EuclideanSpace.single 0 1,
        EuclideanSpace.single 3 1] i := by
  refine PiLp.ext fun k => ?_
  fin_cases i <;> fin_cases k <;> simp [dualFrame, frameFour]

/-- The orientation of the half-plane. -/
def filmOrientation : Manifold.Orientation (𝓡∂ 2) (EuclideanHalfSpace 2) :=
  Manifold.Orientation.ofModel (𝓡∂ 2) halfPlaneFrame.orientation

theorem mfderiv_crossed (s : ℝ) (v : Part) (u : EuclideanSpace ℝ (Fin 4)) :
    (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (crossed.chainMap s) (Sum.inr v) u) =
      ![⟨(v.1.val 0)⁻¹ * u 0, u 1⟩, ⟨u 1, (v.1.val 0)⁻¹ * u 0⟩, ⟨u 2, u 3⟩] :=
  (DFunLike.congr_fun (Manifold.mfderiv_comp_inr (Sum.elim chainMap crossing) v).symm u).trans
    (mfderiv_crossing_apply v u)

theorem mfderiv_real (x v : EuclideanSpace ℝ (Fin 3)) :
    (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real x v) = real v := by
  rw [mfderiv_eq_fderiv]
  exact DFunLike.congr_fun real.fderiv v

theorem mem_boundary {q : EuclideanHalfSpace 2} :
    q ∈ (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ↔ q.val 0 = 0 := by
  change (𝓡∂ 2).IsBoundaryPoint q ↔ _
  rw [ModelWithCorners.isBoundaryPoint_iff, frontier_range_modelWithCornersEuclideanHalfSpace]
  simp only [mfld_simps]
  exact eq_comm

/-- **The curve `γ`**: off its boundary the chain meets `ℝ³` where the four-space does. -/
theorem mem_closure_iff {s : ℝ} {q : crossed.Chain × EuclideanSpace ℝ (Fin 3)} :
    (q.1 ∉ range crossed.boundaryParam ∧ q ∈ closure {p | p.1 ∉ range crossed.boundaryParam ∧
      crossed.chainMap s p.1 = crossed.map s p.2 ∧ crossed.vectorField s p.2 ≠ 0}) ↔
    ∃ v, q.1 = Sum.inr v ∧ crossing v = real q.2 := by
  have hC : Continuous (crossed.chainMap s) :=
    crossed.contMDiff_chainMap.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨fun h => ?_, fun ⟨v, hv, h⟩ => ?_⟩
  · have h2 : crossed.chainMap s q.1 = real q.2 := closure_minimal (fun _ hp => hp.2.1)
      (isClosed_eq (hC.comp continuous_fst) (real.continuous.comp continuous_snd)) h.2
    obtain ⟨w | v, m⟩ := q
    · exact absurd ⟨m, h2.symm⟩ (chainMap_notMem w fun ⟨b, hb⟩ => h.1 ⟨b, congrArg Sum.inl hb⟩)
    · exact ⟨v, rfl, h2⟩
  · obtain ⟨_, m⟩ := q
    subst hv
    have h2 : Sum.inr v ∉ range crossed.boundaryParam := fun ⟨b, hb⟩ => Sum.inl_ne_inr hb
    exact ⟨h2, subset_closure ⟨h2, h, field_ne_zero⟩⟩

/-- The boundary of the half-plane is the curve `γ`. -/
theorem exists_boundary_equiv (s : ℝ) :
    ∃ e : (𝓡∂ 2).boundary (EuclideanHalfSpace 2) ≃ {q : crossed.Chain × EuclideanSpace ℝ (Fin 3) |
      q.1 ∉ range crossed.boundaryParam ∧ q ∈ closure {p | p.1 ∉ range crossed.boundaryParam ∧
        crossed.chainMap s p.1 = crossed.map s p.2 ∧ crossed.vectorField s p.2 ≠ 0}},
      ∀ b, (e b).1 = (Sum.inr (crossingPoint (b.1.val 1)), filmMap b.1) := by
  refine ⟨.ofBijective (fun b => ⟨(Sum.inr (crossingPoint (b.1.val 1)), filmMap b.1),
    mem_closure_iff.2 ⟨_, rfl, crossing_crossingPoint b.1 (mem_boundary.1 b.2)⟩⟩)
      ⟨fun b c h => ?_, fun ⟨q, hq⟩ => ?_⟩, fun b => rfl⟩
  · have h1 := filmLinear_injective (congrArg (fun q => q.1.2) h)
    exact Subtype.ext (Subtype.ext h1)
  · obtain ⟨v, hv, h⟩ := mem_closure_iff.1 hq
    obtain ⟨h1, h2⟩ := eq_crossingPoint h
    refine ⟨⟨⟨EuclideanSpace.single 1 (-q.2 2), by simp⟩, mem_boundary.2 (by simp)⟩, ?_⟩
    refine Subtype.ext (Prod.ext (Eq.trans ?_ (hv.trans (congrArg Sum.inr h1)).symm) h2.symm)
    exact congrArg (fun t => Sum.inr (crossingPoint t)) (by simp)

/-- **The frames at `γ`.**  The third axis, downwards, comes first in a positive frame of the chain
whose other vectors are dual to a positive frame of `ℝ³`. -/
theorem exists_frames (s : ℝ) (q : EuclideanHalfSpace 2) :
    ∃ (e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡 3) (filmMap q)))
      (c : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 4)))) ℝ
        (TangentSpace (𝓡∂ 4) (Sum.inr (crossingPoint (q.val 1)) : crossed.Chain))),
      e.orientation = crossed.orientation.toFun (filmMap q) ∧
      c.orientation = crossed.chainOrientation.toFun (Sum.inr (crossingPoint (q.val 1))) ∧
      (show Fin 3 → ℂ from mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (crossed.chainMap s)
        (Sum.inr (crossingPoint (q.val 1))) (c (Fin.cast finrank_three_add_one 0))) =
          (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (crossed.map s) (filmMap q)
            (mfderiv (𝓡∂ 2) (𝓡 3) filmMap q (EuclideanSpace.single 1 (1 : ℝ)))) ∧
      ∀ i j, form ![mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) (crossed.map s) (filmMap q) (e i),
        mfderiv (𝓡∂ 4) 𝓘(ℝ, Fin 3 → ℂ) (crossed.chainMap s) (Sum.inr (crossingPoint (q.val 1)))
          (c (Fin.cast finrank_three_add_one j.succ))] = if i = j then 1 else 0 := by
  let e : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (EuclideanSpace ℝ (Fin 3)) :=
    (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.reindex (finCongr finrank_euclideanSpace_fin.symm)
  have he (i : Fin 3) : e (i.cast finrank_euclideanSpace_fin.symm) = EuclideanSpace.single i 1 := by
    simp [e]
  refine ⟨e, dualFrame, ?_, ?_, ?_, fun i j => ?_⟩
  · refine (Manifold.orientation_eq_euclidean_iff e _).2 ?_
    rw [show (Matrix.of fun a c : Fin 3 =>
      e (finCongr finrank_euclideanSpace_fin.symm c) a) = 1 from Matrix.ext fun a c => by
        rw [Matrix.of_apply, Matrix.one_apply]
        exact (congrFun (congrArg WithLp.ofLp (he c)) a).trans (by simp)]
    simp
  · refine (Manifold.orientation_eq_euclidean_iff dualFrame 0).2 ?_
    rw [show (Matrix.of fun a c : Fin 4 =>
      dualFrame (finCongr finrank_euclideanSpace_fin.symm c) a) =
        !![0, 0, 1, 0; 0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1] from Matrix.ext fun a c => by
      refine (congrFun (congrArg WithLp.ofLp (dualFrame_apply c)) a).trans ?_
      fin_cases a <;> fin_cases c <;> simp]
    simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Fin.succAbove]
  · have h0 : dualFrame (Fin.cast finrank_three_add_one 0) = EuclideanSpace.single 2 (-1) :=
      (congrArg dualFrame (Fin.ext rfl)).trans (dualFrame_apply 0)
    have h1 := mfderiv_crossed s (crossingPoint (q.val 1))
      (dualFrame (Fin.cast finrank_three_add_one 0))
    rw [h0] at h1
    refine ((congrArg _ h0).trans h1).trans (Eq.trans ?_ ((mfderiv_real _ _).trans
      (congrArg real (mfderiv_filmMap q (EuclideanSpace.single 1 1)))).symm)
    funext k
    rw [real_apply, filmLinear_apply]
    fin_cases k <;> apply Complex.ext <;> simp
  · let i' : Fin 3 := i.cast finrank_euclideanSpace_fin
    let j' : Fin 3 := j.cast finrank_euclideanSpace_fin
    have hi : e i = EuclideanSpace.single i' 1 := (congrArg e (Fin.ext rfl)).trans (he i')
    have hj : dualFrame (Fin.cast finrank_three_add_one j.succ) = _ :=
      (congrArg dualFrame (Fin.ext rfl)).trans (dualFrame_apply j'.succ)
    have hij : i = j ↔ i' = j' := by simp [i', j']
    have h1 : (show Fin 3 → ℂ from mfderiv (𝓡 3) 𝓘(ℝ, Fin 3 → ℂ) real (filmMap q) (e i)) =
        real (EuclideanSpace.single i' 1) := (mfderiv_real _ _).trans (congrArg real hi)
    have h2 := mfderiv_crossed s (crossingPoint (q.val 1))
      (dualFrame (Fin.cast finrank_three_add_one j.succ))
    rw [hj] at h2
    refine (congrArg₂ (fun a b => form ![a, b]) h1 ((congrArg _ hj).trans h2)).trans ?_
    rw [form_apply, if_congr hij rfl rfl]
    generalize i' = i'
    generalize j' = j'
    fin_cases i' <;> fin_cases j' <;> simp [real_apply, crossingPoint]

/-- If a positive frame of the chain at `γ` begins with `γ`, and its other vectors are dual to a
positive frame of `ℝ³`, then it begins with `γ` downwards. -/
theorem neg_of_dual {x : Fin 3 → Fin 3 → ℝ} {u : Fin 4 → Fin 4 → ℝ} {r t : ℝ} (hr : 0 < r)
    (hu : u 0 = ![0, 0, t, 0]) (hd : ∀ i j : Fin 3,
      x i 0 * u j.succ 1 + x i 1 * (r * u j.succ 0) + x i 2 * u j.succ 3 = if i = j then 1 else 0)
    (hx : 0 < (Matrix.of x).det) (hU : 0 < (Matrix.of u).det) : t < 0 := by
  let Y : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun k j =>
    ![u j.succ 1, r * u j.succ 0, u j.succ 3] k
  have hY : Matrix.of x * Y = 1 := Matrix.ext fun i j => by
    rw [Matrix.mul_apply, Fin.sum_univ_three, Matrix.one_apply, ← hd i j]
    rfl
  have h1 : (Matrix.of x).det * Y.det = 1 := by rw [← Matrix.det_mul, hY, Matrix.det_one]
  have h2 : r * (Matrix.of u).det = -t * Y.det := by
    rw [Matrix.det_succ_row_zero, Fin.sum_univ_four, Matrix.det_fin_three Y]
    simp only [Matrix.of_apply, hu]
    simp [Matrix.det_fin_three, Y, Fin.succAbove]
    ring
  have h3 : 0 < Y.det := pos_of_mul_pos_right (h1 ▸ one_pos) hx.le
  exact neg_pos.1 (pos_of_mul_pos_left (h2 ▸ mul_pos hr hU) h3.le)

end SkeinsOnBranes.Flat
