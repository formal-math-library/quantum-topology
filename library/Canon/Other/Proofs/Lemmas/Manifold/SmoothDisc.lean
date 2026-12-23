import Canon.Other.Proofs.Manifold.StandardOrientation
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The closed unit disc as an oriented surface with boundary

`SmoothDisc` is the closed unit disc of the plane with an atlas of five charts in the half-plane:
a translate of the open disc and four boundary charts, each the map
`(x, y) ↦ (√(1 - y²) - x, -y)` after a quarter turn. All of these have Jacobian determinant one,
so the standard orientation of the plane is an orientation of the disc.
-/

noncomputable section

open scoped Manifold ContDiff Topology
open Set Filter Module

namespace Canon

/-- A point of the plane by its coordinates. -/
def planePoint (a b : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[a, b]

@[simp] lemma planePoint_zero (a b : ℝ) : planePoint a b 0 = a := rfl

@[simp] lemma planePoint_one (a b : ℝ) : planePoint a b 1 = b := rfl

lemma plane_ext {v w : EuclideanSpace ℝ (Fin 2)} (h₀ : v 0 = w 0) (h₁ : v 1 = w 1) : v = w := by
  ext i; fin_cases i <;> assumption

lemma norm_sq_plane (v : EuclideanSpace ℝ (Fin 2)) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, sq_abs]

lemma continuous_planePoint {X : Type*} [TopologicalSpace X] {f g : X → ℝ} (hf : Continuous f)
    (hg : Continuous g) : Continuous fun x => planePoint (f x) (g x) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
  fin_cases i <;> assumption

lemma contDiffAt_planePoint {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {f g : X → ℝ}
    {n : ℕ∞ω} {x : X} (hf : ContDiffAt ℝ n f x) (hg : ContDiffAt ℝ n g x) :
    ContDiffAt ℝ n (fun x => planePoint (f x) (g x)) x := by
  rw [contDiffAt_piLp]
  intro i; fin_cases i <;> assumption

/-- The linear map of the plane with the given rows. -/
def planeMap (a b c d : ℝ) : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := planePoint (a * v 0 + b * v 1) (c * v 0 + d * v 1)
  map_add' v w := plane_ext (by simp; ring) (by simp; ring)
  map_smul' r v := plane_ext (by simp; ring) (by simp; ring)

lemma planeMap_apply (a b c d : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeMap a b c d v = planePoint (a * v 0 + b * v 1) (c * v 0 + d * v 1) := rfl

lemma det_plane (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) :
    LinearMap.det L = L (planePoint 1 0) 0 * L (planePoint 0 1) 1 -
      L (planePoint 0 1) 0 * L (planePoint 1 0) 1 := by
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis, Matrix.det_fin_two]
  have h₀ : EuclideanSpace.basisFun (Fin 2) ℝ 0 = planePoint 1 0 := plane_ext (by simp) (by simp)
  have h₁ : EuclideanSpace.basisFun (Fin 2) ℝ 1 = planePoint 0 1 := plane_ext (by simp) (by simp)
  simp [LinearMap.toMatrix_apply, h₀, h₁]

lemma det_planeMap (a b c d : ℝ) : LinearMap.det (planeMap a b c d) = a * d - b * c := by
  simp [det_plane, planeMap_apply]

/-! ### The four turns and the boundary fold -/

/-- The linear map multiplying, as complex numbers, by `p + q i`. -/
def planeTurn (p q : ℝ) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap (planeMap p (-q) q p)

lemma planeTurn_apply (p q : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planeTurn p q v = planePoint (p * v 0 + -q * v 1) (q * v 0 + p * v 1) := rfl

/-- The map `(x, y) ↦ (√(1 - y²) - x, -y)`, an involution on the strip `|y| < 1`. -/
def boundaryFold (v : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  planePoint (√(1 - v 1 ^ 2) - v 0) (-v 1)

lemma boundaryFold_boundaryFold (v : EuclideanSpace ℝ (Fin 2)) :
    boundaryFold (boundaryFold v) = v :=
  plane_ext (by simp [boundaryFold]) (by simp [boundaryFold])

lemma continuous_boundaryFold : Continuous boundaryFold :=
  continuous_planePoint (by fun_prop) (by fun_prop)

lemma contDiffAt_boundaryFold {n : ℕ∞ω} {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 ^ 2 < 1) :
    ContDiffAt ℝ n boundaryFold v := by
  have h₀ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 0) v :=
    (contDiff_piLp_apply 2 (i := 0)).contDiffAt
  have h₁ : ContDiffAt ℝ n (fun v : EuclideanSpace ℝ (Fin 2) => v 1) v :=
    (contDiff_piLp_apply 2 (i := 1)).contDiffAt
  exact contDiffAt_planePoint (((contDiffAt_const.sub (h₁.pow 2)).sqrt (by linarith)).sub h₀)
    h₁.neg

lemma det_fderiv_boundaryFold {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 ^ 2 < 1) :
    LinearMap.det (fderiv ℝ boundaryFold v : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) = 1 := by
  set L := fderiv ℝ boundaryFold v
  have hL : HasFDerivAt boundaryFold L v :=
    ((contDiffAt_boundaryFold (n := 1) hv).differentiableAt one_ne_zero).hasFDerivAt
  have p₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt.comp v hL
  have p₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.comp v hL
  have q₁ := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := v)
  have q₀ := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := v)
  have e₀ := p₀.unique (((q₁.pow 2).const_sub 1).sqrt (by simp; linarith) |>.sub q₀)
  have e₁ := p₁.unique q₁.neg
  rw [det_plane]
  have a₀ := DFunLike.congr_fun e₀ (planePoint 1 0)
  have a₁ := DFunLike.congr_fun e₁ (planePoint 1 0)
  have b₁ := DFunLike.congr_fun e₁ (planePoint 0 1)
  simp at a₀ a₁ b₁ ⊢
  simp [a₀, a₁, b₁]

/-! ### Maps with Jacobian determinant one -/

/-- A map of the plane is differentiable at a point with Jacobian determinant one. -/
def HasUnitJacobian (f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (v : EuclideanSpace ℝ (Fin 2)) : Prop :=
  DifferentiableAt ℝ f v ∧ LinearMap.det (fderiv ℝ f v : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
      EuclideanSpace ℝ (Fin 2)) = 1

lemma HasUnitJacobian.comp {f g : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} (hg : HasUnitJacobian g (f v)) (hf : HasUnitJacobian f v) :
    HasUnitJacobian (g ∘ f) v := by
  refine ⟨hg.1.comp v hf.1, ?_⟩
  rw [fderiv_comp v hg.1 hf.1]
  exact (LinearMap.det_comp _ _).trans (by rw [hg.2, hf.2, one_mul])

lemma hasUnitJacobian_planeTurn {p q : ℝ} (h : p ^ 2 + q ^ 2 = 1) (v : EuclideanSpace ℝ (Fin 2)) :
    HasUnitJacobian (planeTurn p q) v := by
  refine ⟨(planeTurn p q).differentiableAt, ?_⟩
  rw [(planeTurn p q).fderiv]
  simp [planeTurn, det_planeMap]
  linarith

lemma hasUnitJacobian_boundaryFold {v : EuclideanSpace ℝ (Fin 2)} (hv : v 1 ^ 2 < 1) :
    HasUnitJacobian boundaryFold v :=
  ⟨(contDiffAt_boundaryFold (n := 1) hv).differentiableAt one_ne_zero,
    det_fderiv_boundaryFold hv⟩

/-! ### The disc and its charts -/

/-- The closed unit disc of the plane, a type of its own so that it can carry its atlas. -/
def SmoothDisc : Type := {v : EuclideanSpace ℝ (Fin 2) // ‖v‖ ≤ 1}

namespace SmoothDisc

/-- A point of the disc as a point of the plane. -/
def val (z : SmoothDisc) : EuclideanSpace ℝ (Fin 2) := Subtype.val z

lemma norm_val_le (z : SmoothDisc) : ‖z.val‖ ≤ 1 := Subtype.property z

lemma val_injective : Function.Injective val := Subtype.val_injective

lemma sq_add_sq_le (z : SmoothDisc) : z.val 0 ^ 2 + z.val 1 ^ 2 ≤ 1 := by
  rw [← norm_sq_plane]; nlinarith [z.norm_val_le, norm_nonneg z.val]

instance : TopologicalSpace SmoothDisc :=
  inferInstanceAs (TopologicalSpace {v : EuclideanSpace ℝ (Fin 2) // ‖v‖ ≤ 1})

instance : T2Space SmoothDisc :=
  inferInstanceAs (T2Space {v : EuclideanSpace ℝ (Fin 2) // ‖v‖ ≤ 1})

instance : CompactSpace SmoothDisc := by
  have h : IsCompact {v : EuclideanSpace ℝ (Fin 2) | ‖v‖ ≤ 1} := by
    simpa [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1
  exact isCompact_iff_compactSpace.1 h

lemma continuous_val : Continuous val := continuous_subtype_val

lemma isEmbedding_val : Topology.IsEmbedding val := Topology.IsEmbedding.subtypeVal

/-- The radial retraction of the plane onto the disc. -/
def clamp (v : EuclideanSpace ℝ (Fin 2)) : SmoothDisc :=
  ⟨(max 1 ‖v‖)⁻¹ • v, by
    rw [norm_smul, norm_inv, Real.norm_of_nonneg (le_max_of_le_left zero_le_one)]
    exact inv_mul_le_one_of_le₀ (le_max_right _ _) (le_max_of_le_left zero_le_one)⟩

lemma val_clamp {v : EuclideanSpace ℝ (Fin 2)} (hv : ‖v‖ ≤ 1) : (clamp v).val = v := by
  show (max 1 ‖v‖)⁻¹ • v = v
  rw [max_eq_left hv, inv_one, one_smul]

lemma clamp_val (z : SmoothDisc) : clamp z.val = z := val_injective (val_clamp z.norm_val_le)

lemma continuous_clamp : Continuous clamp :=
  (Continuous.smul (Continuous.inv₀ (continuous_const.max continuous_norm)
    fun _ => (lt_max_of_lt_left one_pos).ne') continuous_id).subtype_mk _

/-- The point of the half-plane with the given coordinates, cut off below at the axis. -/
def halfPoint (v : EuclideanSpace ℝ (Fin 2)) : EuclideanHalfSpace 2 :=
  ⟨planePoint (max (v 0) 0) (v 1), le_max_right (v 0) 0⟩

lemma val_halfPoint {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 ≤ v 0) : (halfPoint v).1 = v :=
  plane_ext (max_eq_left hv) rfl

lemma continuous_halfPoint : Continuous halfPoint :=
  (continuous_planePoint ((PiLp.continuous_apply 2 _ 0).max continuous_const)
    (PiLp.continuous_apply 2 _ 1)).subtype_mk _

/-- Cosine and sine of the turn before each boundary chart. -/
def turnCos : Fin 4 → ℝ := ![1, 0, -1, 0]

/-- Sine of the turn before each boundary chart. -/
def turnSin : Fin 4 → ℝ := ![0, -1, 0, 1]

lemma turnCos_sq_add (k : Fin 4) : turnCos k ^ 2 + turnSin k ^ 2 = 1 := by
  fin_cases k <;> simp [turnCos, turnSin]

lemma planeTurn_neg_planeTurn (k : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) :
    planeTurn (turnCos k) (-turnSin k) (planeTurn (turnCos k) (turnSin k) v) = v := by
  fin_cases k <;> exact plane_ext (by simp [planeTurn_apply, turnCos, turnSin])
    (by simp [planeTurn_apply, turnCos, turnSin])

lemma planeTurn_planeTurn_neg (k : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) :
    planeTurn (turnCos k) (turnSin k) (planeTurn (turnCos k) (-turnSin k) v) = v := by
  fin_cases k <;> exact plane_ext (by simp [planeTurn_apply, turnCos, turnSin])
    (by simp [planeTurn_apply, turnCos, turnSin])

lemma norm_planeTurn (k : Fin 4) (v : EuclideanSpace ℝ (Fin 2)) :
    ‖planeTurn (turnCos k) (turnSin k) v‖ = ‖v‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [norm_sq_plane, norm_sq_plane]
  fin_cases k <;> simp [planeTurn_apply, turnCos, turnSin, add_comm]

/-- The coordinates of the charts, as maps of the plane. -/
def chartFun : Option (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | none => fun v => v + planePoint 2 0
  | some k => boundaryFold ∘ planeTurn (turnCos k) (turnSin k)

/-- The inverses of the coordinates of the charts, as maps of the plane. -/
def chartInv : Option (Fin 4) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | none => fun v => v - planePoint 2 0
  | some k => planeTurn (turnCos k) (-turnSin k) ∘ boundaryFold

/-- The open set of the plane where each chart is defined. -/
def chartDomain : Option (Fin 4) → Set (EuclideanSpace ℝ (Fin 2))
  | none => {v | ‖v‖ < 1}
  | some k => {v | 0 < planeTurn (turnCos k) (turnSin k) v 0}

/-- The open set of the plane where the inverse of each chart is defined. -/
def chartImage : Option (Fin 4) → Set (EuclideanSpace ℝ (Fin 2))
  | none => {w | ‖w - planePoint 2 0‖ < 1}
  | some _ => {w | w 1 ^ 2 < 1 ∧ w 0 < √(1 - w 1 ^ 2)}

lemma isOpen_chartDomain : ∀ i, IsOpen (chartDomain i)
  | none => isOpen_lt continuous_norm continuous_const
  | some _ => isOpen_lt continuous_const
      ((PiLp.continuous_apply 2 _ 0).comp (ContinuousLinearMap.continuous _))

lemma isOpen_chartImage : ∀ i, IsOpen (chartImage i)
  | none => isOpen_lt (continuous_norm.comp (continuous_id.sub continuous_const)) continuous_const
  | some _ => by
    have h₀ := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 0
    have h₁ := PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1
    exact (isOpen_lt (h₁.pow 2) continuous_const).and
      (isOpen_lt h₀ ((continuous_const.sub (h₁.pow 2)).sqrt))

lemma continuous_chartFun : ∀ i, Continuous (chartFun i)
  | none => continuous_id.add continuous_const
  | some _ => continuous_boundaryFold.comp (ContinuousLinearMap.continuous _)

lemma continuous_chartInv : ∀ i, Continuous (chartInv i)
  | none => continuous_id.sub continuous_const
  | some _ => (ContinuousLinearMap.continuous _).comp continuous_boundaryFold

lemma turned_sq_lt {k : Fin 4} {z : SmoothDisc} (hz : z.val ∈ chartDomain (some k)) :
    planeTurn (turnCos k) (turnSin k) z.val 1 ^ 2 < 1 := by
  have h := norm_sq_plane (planeTurn (turnCos k) (turnSin k) z.val)
  rw [norm_planeTurn] at h
  have h₁ : 0 < planeTurn (turnCos k) (turnSin k) z.val 0 := hz
  nlinarith [z.norm_val_le, norm_nonneg z.val]

lemma chartFun_nonneg : ∀ {i} {z : SmoothDisc}, z.val ∈ chartDomain i → 0 ≤ chartFun i z.val 0
  | none, z, _ => by
    simp only [chartFun, PiLp.add_apply, planePoint_zero]
    nlinarith [z.sq_add_sq_le, sq_nonneg (z.val 1)]
  | some k, z, hz => by
    have h := norm_sq_plane (planeTurn (turnCos k) (turnSin k) z.val)
    rw [norm_planeTurn] at h
    show 0 ≤ √(1 - _) - _
    rw [sub_nonneg]
    exact Real.le_sqrt_of_sq_le (by nlinarith [z.norm_val_le, norm_nonneg z.val])

lemma chartFun_mem : ∀ {i} {z : SmoothDisc}, z.val ∈ chartDomain i →
    chartFun i z.val ∈ chartImage i
  | none, z, hz => by simpa [chartFun, chartImage, chartDomain] using hz
  | some k, z, hz => by
    have h₁ : 0 < planeTurn (turnCos k) (turnSin k) z.val 0 := hz
    refine ⟨by simpa [chartFun, boundaryFold] using turned_sq_lt hz, ?_⟩
    simp [chartFun, boundaryFold]
    linarith

lemma chartInv_norm_le : ∀ {i} {w : EuclideanSpace ℝ (Fin 2)}, w ∈ chartImage i → 0 ≤ w 0 →
    ‖chartInv i w‖ ≤ 1
  | none, w, hw, _ => le_of_lt hw
  | some k, w, hw, h₀ => by
    have hn : ‖chartInv (some k) w‖ = ‖boundaryFold w‖ := by
      rw [← norm_planeTurn k (chartInv (some k) w)]
      exact congrArg _ (planeTurn_planeTurn_neg k _)
    rw [hn, ← sq_le_one_iff₀ (norm_nonneg _), norm_sq_plane]
    obtain ⟨h₁, h₂⟩ := hw
    simp [boundaryFold]
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ 1 - w 1 ^ 2), Real.sqrt_nonneg (1 - w 1 ^ 2)]

lemma chartInv_mem : ∀ {i} {w : EuclideanSpace ℝ (Fin 2)}, w ∈ chartImage i →
    chartInv i w ∈ chartDomain i
  | none, _, hw => hw
  | some k, w, hw => by
    show 0 < planeTurn (turnCos k) (turnSin k) (planeTurn (turnCos k) (-turnSin k) _) 0
    rw [planeTurn_planeTurn_neg]
    simpa [boundaryFold] using hw.2

lemma chartInv_chartFun : ∀ i (v : EuclideanSpace ℝ (Fin 2)), chartInv i (chartFun i v) = v
  | none, v => add_sub_cancel_right v _
  | some k, v => by
    show planeTurn _ _ (boundaryFold (boundaryFold _)) = v
    rw [boundaryFold_boundaryFold, planeTurn_neg_planeTurn]

lemma chartFun_chartInv : ∀ i (w : EuclideanSpace ℝ (Fin 2)), chartFun i (chartInv i w) = w
  | none, w => sub_add_cancel w _
  | some k, w => by
    show boundaryFold (planeTurn _ _ (planeTurn _ _ (boundaryFold w))) = w
    rw [planeTurn_planeTurn_neg, boundaryFold_boundaryFold]

/-- The five charts of the disc. -/
def chart (i : Option (Fin 4)) : OpenPartialHomeomorph SmoothDisc (EuclideanHalfSpace 2) where
  toFun z := halfPoint (chartFun i z.val)
  invFun w := clamp (chartInv i w.1)
  source := val ⁻¹' chartDomain i
  target := Subtype.val ⁻¹' chartImage i
  map_source' z hz := by
    show (halfPoint _).1 ∈ chartImage i
    rw [val_halfPoint (chartFun_nonneg hz)]
    exact chartFun_mem hz
  map_target' w hw := by
    show (clamp _).val ∈ chartDomain i
    rw [val_clamp (chartInv_norm_le hw w.2)]
    exact chartInv_mem hw
  left_inv' z hz := by
    simp only [val_halfPoint (chartFun_nonneg hz), chartInv_chartFun, clamp_val]
  right_inv' w hw := by
    apply Subtype.ext
    simp only [val_clamp (chartInv_norm_le hw w.2), chartFun_chartInv, val_halfPoint w.2]
  open_source := (isOpen_chartDomain i).preimage continuous_val
  open_target := (isOpen_chartImage i).preimage continuous_subtype_val
  continuousOn_toFun :=
    (continuous_halfPoint.comp ((continuous_chartFun i).comp continuous_val)).continuousOn
  continuousOn_invFun :=
    (continuous_clamp.comp ((continuous_chartInv i).comp continuous_subtype_val)).continuousOn

open Classical in
/-- The chart preferred at a point. -/
def chartIndex (z : SmoothDisc) : Option (Fin 4) :=
  if ‖z.val‖ < 1 then none
  else if 0 < z.val 0 then some 0
  else if z.val 0 < 0 then some 2
  else if 0 < z.val 1 then some 1
  else some 3

lemma mem_chartDomain_chartIndex (z : SmoothDisc) : z.val ∈ chartDomain (chartIndex z) := by
  unfold chartIndex
  split_ifs with h h₁ h₂ h₃
  · exact h
  all_goals simp [chartDomain, planeTurn_apply, turnCos, turnSin]
  · exact h₁
  · linarith
  · exact h₃
  · have h0 : z.val 0 = 0 := le_antisymm (not_lt.1 h₁) (not_lt.1 h₂)
    have := norm_sq_plane z.val
    rw [show ‖z.val‖ = 1 from le_antisymm z.norm_val_le (not_lt.1 h), h0] at this
    nlinarith

instance : ChartedSpace (EuclideanHalfSpace 2) SmoothDisc where
  atlas := range chart
  chartAt z := chart (chartIndex z)
  mem_chart_source := mem_chartDomain_chartIndex
  chart_mem_atlas _ := mem_range_self _

lemma contDiffAt_chartFun {n : ℕ∞ω} : ∀ {i} {z : SmoothDisc}, z.val ∈ chartDomain i →
    ContDiffAt ℝ n (chartFun i) z.val
  | none, _, _ => contDiffAt_id.add contDiffAt_const
  | some _, _, hz => (contDiffAt_boundaryFold (turned_sq_lt hz)).comp _
      (ContinuousLinearMap.contDiff _).contDiffAt

lemma contDiffAt_chartInv {n : ℕ∞ω} : ∀ {i} {w : EuclideanSpace ℝ (Fin 2)}, w ∈ chartImage i →
    ContDiffAt ℝ n (chartInv i) w
  | none, _, _ => contDiffAt_id.sub contDiffAt_const
  | some _, _, hw => (ContinuousLinearMap.contDiff _).contDiffAt.comp _
      (contDiffAt_boundaryFold hw.1)

lemma hasUnitJacobian_chartFun : ∀ {i} {z : SmoothDisc}, z.val ∈ chartDomain i →
    HasUnitJacobian (chartFun i) z.val
  | none, _, _ => by
    refine ⟨differentiableAt_id.add (differentiableAt_const _), ?_⟩
    simp [chartFun, fderiv_add_const]
  | some k, _, hz => (hasUnitJacobian_boundaryFold (turned_sq_lt hz)).comp
      (hasUnitJacobian_planeTurn (turnCos_sq_add k) _)

lemma hasUnitJacobian_chartInv : ∀ {i} {w : EuclideanSpace ℝ (Fin 2)}, w ∈ chartImage i →
    HasUnitJacobian (chartInv i) w
  | none, _, _ => by
    refine ⟨differentiableAt_id.sub (differentiableAt_const _), ?_⟩
    simp [chartInv, fderiv_sub_const]
  | some k, _, hw => (hasUnitJacobian_planeTurn (by simpa using turnCos_sq_add k) _).comp
      (hasUnitJacobian_boundaryFold hw.1)

lemma chart_symm_val {i} {w : EuclideanSpace ℝ (Fin 2)} (hw : w ∈ chartImage i) (h₀ : 0 ≤ w 0) :
    ((chart i).symm ((𝓡∂ 2).symm w)).val = chartInv i w := by
  have : ((𝓡∂ 2).symm w).1 = w := plane_ext (by simp [modelWithCornersEuclideanHalfSpace,
    max_eq_left h₀]) (by simp [modelWithCornersEuclideanHalfSpace])
  show (clamp (chartInv i _)).val = _
  rw [this, val_clamp (chartInv_norm_le hw h₀)]

lemma chart_val {i} {z : SmoothDisc} (hz : z.val ∈ chartDomain i) :
    (𝓡∂ 2) (chart i z) = chartFun i z.val :=
  val_halfPoint (chartFun_nonneg hz)

lemma mem_chartImage_of {i} {w : EuclideanSpace ℝ (Fin 2)} (h₀ : 0 ≤ w 0)
    (hw : (𝓡∂ 2).symm w ∈ (chart i).target) : w ∈ chartImage i := by
  have : ((𝓡∂ 2).symm w).1 = w := plane_ext (by simp [modelWithCornersEuclideanHalfSpace,
    max_eq_left h₀]) (by simp [modelWithCornersEuclideanHalfSpace])
  exact this ▸ hw

instance : IsManifold (𝓡∂ 2) ∞ SmoothDisc :=
  isManifold_of_contDiffOn _ _ _ fun e e' he he' => by
    obtain ⟨j, rfl⟩ := he
    obtain ⟨i, rfl⟩ := he'
    intro w hw
    have h₀ : 0 ≤ w 0 := by
      have := hw.2
      rwa [range_modelWithCornersEuclideanHalfSpace] at this
    have hj : w ∈ chartImage j := mem_chartImage_of h₀ hw.1.1
    have hi : ((chart j).symm ((𝓡∂ 2).symm w)).val ∈ chartDomain i := hw.1.2
    have hc : ContDiffAt ℝ ∞ (chartFun i ∘ chartInv j) w := by
      refine ContDiffAt.comp w ?_ (contDiffAt_chartInv hj)
      have h := contDiffAt_chartFun (n := ∞) hi
      rwa [chart_symm_val hj h₀] at h
    refine hc.contDiffWithinAt.congr (fun u hu => ?_) ?_
    · have hu₀ : 0 ≤ u 0 := by
        have := hu.2
        rwa [range_modelWithCornersEuclideanHalfSpace] at this
      show (𝓡∂ 2) (chart i ((chart j).symm ((𝓡∂ 2).symm u))) = chartFun i (chartInv j u)
      exact (chart_val hu.1.2).trans
        (congrArg _ (chart_symm_val (mem_chartImage_of hu₀ hu.1.1) hu₀))
    · show (𝓡∂ 2) (chart i ((chart j).symm ((𝓡∂ 2).symm w))) = chartFun i (chartInv j w)
      exact (chart_val hi).trans (congrArg _ (chart_symm_val hj h₀))

lemma coe_extChartAt {z x : SmoothDisc} (hz : z.val ∈ chartDomain (chartIndex x)) :
    extChartAt (𝓡∂ 2) x z = chartFun (chartIndex x) z.val :=
  chart_val hz

lemma hasUnitJacobian_transition {x y : SmoothDisc} (hy : y.val ∈ chartDomain (chartIndex x)) :
    HasUnitJacobian (chartFun (chartIndex x) ∘ chartInv (chartIndex y))
      (chartFun (chartIndex y) y.val) := by
  refine HasUnitJacobian.comp ?_
    (hasUnitJacobian_chartInv (chartFun_mem (mem_chartDomain_chartIndex y)))
  rw [chartInv_chartFun]
  exact hasUnitJacobian_chartFun hy

lemma tangentCoordChange_eq {x y : SmoothDisc} (hy : y.val ∈ chartDomain (chartIndex x)) :
    tangentCoordChange (𝓡∂ 2) y x y = fderiv ℝ (chartFun (chartIndex x) ∘ chartInv (chartIndex y))
      (chartFun (chartIndex y) y.val) := by
  set j := chartIndex y
  set w := chartFun j y.val
  have hyj : y.val ∈ chartDomain j := mem_chartDomain_chartIndex y
  have hw₀ : 0 ≤ w 0 := chartFun_nonneg hyj
  have hwI : w ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hw₀
  rw [tangentCoordChange_def, coe_extChartAt hyj]
  have he : extChartAt (𝓡∂ 2) x ∘ (extChartAt (𝓡∂ 2) y).symm =ᶠ[𝓝[range (𝓡∂ 2)] w]
      chartFun (chartIndex x) ∘ chartInv j := by
    have h₁ : ∀ᶠ u in 𝓝[range (𝓡∂ 2)] w, u ∈ chartImage j :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_chartImage j).mem_nhds (chartFun_mem hyj))
    have h₂ : ∀ᶠ u in 𝓝[range (𝓡∂ 2)] w, chartInv j u ∈ chartDomain (chartIndex x) :=
      mem_nhdsWithin_of_mem_nhds
        (((isOpen_chartDomain (chartIndex x)).preimage (continuous_chartInv j)).mem_nhds
          (show chartInv j w ∈ _ by rw [chartInv_chartFun]; exact hy))
    filter_upwards [h₁, h₂, self_mem_nhdsWithin] with u hu₁ hu₂ hu
    rw [range_modelWithCornersEuclideanHalfSpace] at hu
    show extChartAt (𝓡∂ 2) x ((chart j).symm ((𝓡∂ 2).symm u)) = _
    have hs : ((chart j).symm ((𝓡∂ 2).symm u)).val = chartInv j u := chart_symm_val hu₁ hu
    rw [coe_extChartAt (by rw [hs]; exact hu₂), hs]
    rfl
  rw [he.fderivWithin_eq_of_mem hwI]
  exact (hasUnitJacobian_transition hy).1.fderivWithin
    ((𝓡∂ 2).uniqueDiffOn.uniqueDiffWithinAt hwI)

/-- The disc oriented as a subset of the plane: every chart preserves orientation. -/
def orientation : ManifoldOrientation (𝓡∂ 2) SmoothDisc where
  orient _ := (euclideanOrientation 2)
  eventually_preserves x := by
    filter_upwards [((isOpen_chartDomain (chartIndex x)).preimage continuous_val).mem_nhds
      (mem_chartDomain_chartIndex x)] with y hy
    rw [preservesOrientation_self_iff_det_pos, tangentCoordChange_eq hy,
      (hasUnitJacobian_transition hy).2]
    exact one_pos

lemma mem_boundary_iff {z : SmoothDisc} :
    z ∈ (𝓡∂ 2).boundary SmoothDisc ↔ ‖z.val‖ = 1 := by
  show extChartAt (𝓡∂ 2) z z ∈ frontier (range (𝓡∂ 2)) ↔ _
  rw [coe_extChartAt (mem_chartDomain_chartIndex z),
    frontier_range_modelWithCornersEuclideanHalfSpace]
  have hsq := norm_sq_plane z.val
  have hle := z.norm_val_le
  have hnn := norm_nonneg z.val
  show 0 = chartFun (chartIndex z) z.val 0 ↔ _
  unfold chartIndex
  split_ifs with h h₁ h₂ h₃
  · refine ⟨fun h' => ?_, fun h' => absurd h' h.ne⟩
    simp [chartFun] at h'
    nlinarith [z.sq_add_sq_le, sq_nonneg (z.val 1)]
  all_goals
    have h1 : ‖z.val‖ = 1 := le_antisymm hle (not_lt.1 h)
    rw [h1] at hsq
    simp only [h1, iff_true]
    simp [chartFun, boundaryFold, planeTurn_apply, turnCos, turnSin]
  · rw [show 1 - z.val 1 ^ 2 = z.val 0 ^ 2 by linarith, Real.sqrt_sq h₁.le, sub_self]
  · rw [show 1 - z.val 1 ^ 2 = z.val 0 ^ 2 by linarith, Real.sqrt_sq_eq_abs, abs_of_neg h₂]
    ring
  · rw [show 1 - z.val 0 ^ 2 = z.val 1 ^ 2 by linarith, Real.sqrt_sq h₃.le, sub_self]
  · rw [show 1 - z.val 0 ^ 2 = z.val 1 ^ 2 by linarith, Real.sqrt_sq_eq_abs,
      abs_of_nonpos (not_lt.1 h₃)]
    ring

lemma mem_interior_iff {z : SmoothDisc} :
    z ∈ (𝓡∂ 2).interior SmoothDisc ↔ ‖z.val‖ < 1 := by
  show (𝓡∂ 2).IsInteriorPoint z ↔ _
  rw [ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint]
  exact (not_congr mem_boundary_iff).trans
    ⟨fun h => lt_of_le_of_ne (norm_val_le z) h, ne_of_lt⟩

/-! ### Maps into and between discs -/

section Maps

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The derivative, at a point of the disc, of its preferred chart as a map of the plane. -/
def chartJac (z : SmoothDisc) : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  fderiv ℝ (chartFun (chartIndex z)) z.val

lemma eventually_extChartAt_comp {Y : Type*} [TopologicalSpace Y] {f : Y → SmoothDisc} {y : Y}
    (hf : ContinuousAt f y) : extChartAt (𝓡∂ 2) (f y) ∘ f =ᶠ[𝓝 y]
      chartFun (chartIndex (f y)) ∘ val ∘ f := by
  filter_upwards [(continuous_val.continuousAt.comp hf).preimage_mem_nhds
    ((isOpen_chartDomain _).mem_nhds (mem_chartDomain_chartIndex (f y)))] with u hu
  exact coe_extChartAt hu

lemma continuousAt_of_plane {Y : Type*} [TopologicalSpace Y] {f : Y → SmoothDisc} {y : Y}
    (h : ContinuousAt (val ∘ f) y) : ContinuousAt f y :=
  isEmbedding_val.isInducing.continuousAt_iff.2 h

/-- A map into the disc is smooth when it is smooth as a map into the plane. -/
lemma contMDiffAt_of_plane {n : ℕ∞ω} {f : X → SmoothDisc} {x : X}
    (h : ContDiffAt ℝ n (val ∘ f) x) : ContMDiffAt 𝓘(ℝ, X) (𝓡∂ 2) n f x := by
  have hc := continuousAt_of_plane h.continuousAt
  refine contMDiffAt_iff_target.2 ⟨hc, ?_⟩
  exact ((contDiffAt_chartFun (mem_chartDomain_chartIndex (f x))).comp x h).contMDiffAt
    |>.congr_of_eventuallyEq (eventually_extChartAt_comp hc)

lemma mfderiv_of_plane {f : X → SmoothDisc} {x : X} (h : DifferentiableAt ℝ (val ∘ f) x) :
    mfderiv 𝓘(ℝ, X) (𝓡∂ 2) f x = (chartJac (f x)).comp (fderiv ℝ (val ∘ f) x) := by
  have hc := continuousAt_of_plane h.continuousAt
  have hd : DifferentiableAt ℝ (chartFun (chartIndex (f x))) (f x).val :=
    (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex _)).1
  have he : writtenInExtChartAt 𝓘(ℝ, X) (𝓡∂ 2) x f =ᶠ[𝓝 x]
      chartFun (chartIndex (f x)) ∘ val ∘ f := by
    simpa [writtenInExtChartAt, chartAt_self_eq] using eventually_extChartAt_comp hc
  have hm : MDifferentiableAt 𝓘(ℝ, X) (𝓡∂ 2) f x := by
    refine (mdifferentiableAt_iff _ _).2 ⟨hc, ?_⟩
    exact ((hd.comp x h).differentiableWithinAt).congr_of_eventuallyEq
      (he.filter_mono nhdsWithin_le_nhds) he.self_of_nhds
  rw [hm.mfderiv, chartJac]
  simp only [modelWithCornersSelf_coe, range_id, fderivWithin_univ, extChartAt_model_space_eq_id,
    PartialEquiv.refl_coe, id]
  rw [he.fderiv_eq]
  exact fderiv_comp x hd h

/-- The determinant of two vectors of the plane. -/
def cross (v w : EuclideanSpace ℝ (Fin 2)) : ℝ := v 0 * w 1 - v 1 * w 0

lemma cross_map (L : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2))
    (v w : EuclideanSpace ℝ (Fin 2)) : cross (L v) (L w) = LinearMap.det L * cross v w := by
  have hv : v = v 0 • planePoint 1 0 + v 1 • planePoint 0 1 := plane_ext (by simp) (by simp)
  have hw : w = w 0 • planePoint 1 0 + w 1 • planePoint 0 1 := plane_ext (by simp) (by simp)
  rw [det_plane, hv, hw]
  simp [cross]
  ring

lemma det_chartJac (z : SmoothDisc) : LinearMap.det (chartJac z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
    EuclideanSpace ℝ (Fin 2)) = 1 :=
  (hasUnitJacobian_chartFun (mem_chartDomain_chartIndex z)).2

lemma cross_chartJac (z : SmoothDisc) (v w : EuclideanSpace ℝ (Fin 2)) :
    cross (chartJac z v) (chartJac z w) = cross v w :=
  (cross_map (chartJac z : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) v w).trans
    (by rw [det_chartJac, one_mul])

/-- A frame is positive for the standard orientation exactly when its determinant is positive. -/
lemma isPositiveFrame_euclideanOrientation (v w : EuclideanSpace ℝ (Fin 2)) :
    IsPositiveFrame (euclideanOrientation 2)
        (fun i => ![v, w] (Fin.cast finrank_euclideanSpace_fin i)) ↔
      0 < cross v w := by
  rw [euclideanOrientation, Basis.isPositiveFrame_orientation]
  set b : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
    (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
  have hd : (b.reindex (finCongr (finrank_euclideanSpace_fin (𝕜 := ℝ)).symm)).det
      (fun i => ![v, w] (Fin.cast finrank_euclideanSpace_fin i)) = b.det ![v, w] := by
    rw [Basis.det_reindex]
    congr 1
  rw [hd, Basis.det_apply, Matrix.det_fin_two]
  simp [b, Basis.toMatrix_apply, cross, mul_comm (w 0)]

/-- Between discs, a map that near a point is given by a smooth map of the plane is smooth
there. -/
lemma contMDiffAt_of_map {n : ℕ∞ω} {f : SmoothDisc → SmoothDisc}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {z : SmoothDisc}
    (he : ∀ᶠ y in 𝓝 z, (f y).val = φ y.val) (hφ : ContDiffAt ℝ n φ z.val) :
    ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) n f z ∧
      (n ≠ 0 → differential (𝓡∂ 2) (𝓡∂ 2) f z = fderiv ℝ
        (chartFun (chartIndex (f z)) ∘ φ ∘ chartInv (chartIndex z))
        (chartFun (chartIndex z) z.val)) := by
  set j := chartIndex z
  set w := chartFun j z.val
  set i := chartIndex (f z)
  have hzj : z.val ∈ chartDomain j := mem_chartDomain_chartIndex z
  have hwj : w ∈ chartImage j := chartFun_mem hzj
  have hw₀ : 0 ≤ w 0 := chartFun_nonneg hzj
  have hwI : w ∈ range (𝓡∂ 2) := by
    rw [range_modelWithCornersEuclideanHalfSpace]; exact hw₀
  have hcf : ContinuousAt f z := continuousAt_of_plane
    ((hφ.continuousAt.comp continuous_val.continuousAt).congr
      (he.mono fun y hy => hy.symm))
  have hF : ContDiffAt ℝ n (chartFun i ∘ φ ∘ chartInv j) w := by
    refine ContDiffAt.comp w ?_ (ContDiffAt.comp w ?_ (contDiffAt_chartInv hwj))
    · show ContDiffAt ℝ n (chartFun i) (φ (chartInv j w))
      rw [chartInv_chartFun, ← he.self_of_nhds]
      exact contDiffAt_chartFun (mem_chartDomain_chartIndex (f z))
    · rwa [chartInv_chartFun]
  have hsym : Tendsto (fun u => (chart j).symm ((𝓡∂ 2).symm u)) (𝓝[range (𝓡∂ 2)] w) (𝓝 z) := by
    have hc : Continuous fun u => (chart j).symm ((𝓡∂ 2).symm u) :=
      continuous_clamp.comp ((continuous_chartInv j).comp
        (continuous_subtype_val.comp (𝓡∂ 2).continuous_symm))
    have hz : (chart j).symm ((𝓡∂ 2).symm w) = z := val_injective (by
      rw [chart_symm_val hwj hw₀, chartInv_chartFun])
    exact (hz ▸ hc.tendsto w).mono_left nhdsWithin_le_nhds
  have heq : extChartAt (𝓡∂ 2) (f z) ∘ f ∘ (extChartAt (𝓡∂ 2) z).symm =ᶠ[𝓝[range (𝓡∂ 2)] w]
      chartFun i ∘ φ ∘ chartInv j := by
    filter_upwards [hsym.eventually he, hsym.eventually (eventually_extChartAt_comp hcf),
      mem_nhdsWithin_of_mem_nhds ((isOpen_chartImage j).mem_nhds hwj), self_mem_nhdsWithin]
      with u h₁ h₂ hu₁ hu
    rw [range_modelWithCornersEuclideanHalfSpace] at hu
    show extChartAt (𝓡∂ 2) (f z) (f ((chart j).symm ((𝓡∂ 2).symm u))) = _
    refine h₂.trans ?_
    show chartFun i (f _).val = chartFun i (φ (chartInv j u))
    rw [h₁, chart_symm_val hu₁ hu]
  have hext : extChartAt (𝓡∂ 2) z z = w := coe_extChartAt hzj
  have hcm : ContMDiffAt (𝓡∂ 2) (𝓡∂ 2) n f z := by
    refine contMDiffAt_iff.2 ⟨hcf, ?_⟩
    rw [hext]
    exact hF.contDiffWithinAt.congr_of_eventuallyEq heq (heq.self_of_nhdsWithin hwI)
  refine ⟨hcm, fun hn => ?_⟩
  rw [differential, (hcm.mdifferentiableAt hn).mfderiv, hext]
  show fderivWithin ℝ (extChartAt (𝓡∂ 2) (f z) ∘ f ∘ (extChartAt (𝓡∂ 2) z).symm) _ _ = _
  rw [heq.fderivWithin_eq_of_mem hwI]
  exact (hF.differentiableAt hn).fderivWithin ((𝓡∂ 2).uniqueDiffOn.uniqueDiffWithinAt hwI)

/-- A map between discs given by a plane map with positive Jacobian preserves orientation. -/
lemma preservesOrientation_of_map {f : SmoothDisc → SmoothDisc}
    {φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {z : SmoothDisc}
    (he : ∀ᶠ y in 𝓝 z, (f y).val = φ y.val) (hφ : ContDiffAt ℝ 1 φ z.val) :
    PreservesOrientation (differential (𝓡∂ 2) (𝓡∂ 2) f z).toLinearMap (euclideanOrientation 2)
        (euclideanOrientation 2) ↔
      0 < LinearMap.det (fderiv ℝ φ z.val : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ]
        EuclideanSpace ℝ (Fin 2)) := by
  have hzj := mem_chartDomain_chartIndex z
  obtain ⟨hd₁, hj₁⟩ := hasUnitJacobian_chartInv (chartFun_mem hzj)
  obtain ⟨hd₂, hi₁⟩ := hasUnitJacobian_chartFun (mem_chartDomain_chartIndex (f z))
  rw [he.self_of_nhds] at hd₂ hi₁
  rw [preservesOrientation_self_iff_det_pos, (contMDiffAt_of_map he hφ).2 one_ne_zero]
  have hφd : DifferentiableAt ℝ φ z.val := hφ.differentiableAt one_ne_zero
  set g := chartInv (chartIndex z)
  set w := chartFun (chartIndex z) z.val
  have hgw : g w = z.val := chartInv_chartFun _ _
  have hφd' : DifferentiableAt ℝ φ (g w) := hgw.symm ▸ hφd
  have hd₂' : DifferentiableAt ℝ (chartFun (chartIndex (f z))) ((φ ∘ g) w) := by
    simpa only [Function.comp_apply, hgw] using hd₂
  rw [fderiv_comp w hd₂' (hφd'.comp w hd₁), fderiv_comp w hφd' hd₁]
  simp only [Function.comp_apply, hgw]
  erw [LinearMap.det_comp, LinearMap.det_comp, hj₁, hi₁, one_mul, mul_one]

end Maps

end SmoothDisc

end Canon
