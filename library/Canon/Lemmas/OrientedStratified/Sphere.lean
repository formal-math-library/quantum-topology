/-
The oriented two-sphere as a smooth manifold.
-/
import Canon.Geometry.Manifold.Stratified.Oriented.Cone
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# The oriented sphere

The sphere in three-space, oriented as the boundary of the ball with the outward vector last in a
frame, by central projections: for a linear automorphism `A` of positive determinant the open
hemisphere `0 < (A p)₂` has the coordinates `(A p)₀ / (A p)₂` and `(A p)₁ / (A p)₂`.

* `OrientedStratified.Sphere.chart`, `OrientedStratified.Sphere.atlas`: these charts and atlas.
* `OrientedStratified.Sphere.isIsoAt_radial`: radially the atlas extends to the oriented space.
-/

open Set Filter Topology TopologicalSpace SignedModel
open scoped ContDiff Manifold

noncomputable section

namespace OrientedStratified.Sphere

/-- A linear automorphism of space of positive determinant. -/
abbrev Frame : Type :=
  {A : (Fin 3 → ℝ) ≃L[ℝ] (Fin 3 → ℝ) // 0 < (A : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det}

/-- The Euclidean length. -/
def len (y : Fin 3 → ℝ) : ℝ := Real.sqrt (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2)

theorem len_eq_norm (y : Euc 3) : len y.ofLp = ‖y‖ := by
  simp [len, EuclideanSpace.norm_eq, Fin.sum_univ_three]

theorem sum_sq_pos {y : Fin 3 → ℝ} (h : y ≠ 0) : 0 < y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 h
  have : 0 < y i ^ 2 := sq_pos_of_ne_zero hi
  fin_cases i <;> simp at this <;> nlinarith [sq_nonneg (y 0), sq_nonneg (y 1), sq_nonneg (y 2)]

theorem len_pos {y : Fin 3 → ℝ} (h : y ≠ 0) : 0 < len y := Real.sqrt_pos.2 (sum_sq_pos h)

theorem contDiffAt_len {y : Fin 3 → ℝ} (h : y ≠ 0) : ContDiffAt ℝ ∞ len y :=
  (Real.contDiffAt_sqrt (sum_sq_pos h).ne').comp y
    ((((contDiff_apply ℝ ℝ (0 : Fin 3)).pow 2).add ((contDiff_apply ℝ ℝ (1 : Fin 3)).pow 2)).add
      ((contDiff_apply ℝ ℝ (2 : Fin 3)).pow 2)).contDiffAt

theorem len_smul (c : ℝ) (y : Fin 3 → ℝ) (hc : 0 ≤ c) : len (c • y) = c * len y := by
  simp only [len, Pi.smul_apply, smul_eq_mul]
  rw [show (c * y 0) ^ 2 + (c * y 1) ^ 2 + (c * y 2) ^ 2 =
    c ^ 2 * (y 0 ^ 2 + y 1 ^ 2 + y 2 ^ 2) by ring, Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc]

/-- The coordinates of the line through a vector. -/
def project (x : Fin 3 → ℝ) : Fin 2 → ℝ := ![x 0 / x 2, x 1 / x 2]

/-- The vector over given coordinates. -/
def lift (z : Fin 2 → ℝ) : Fin 3 → ℝ := ![z 0, z 1, 1]

variable (A : Frame)

theorem symm_lift_ne_zero (z : Fin 2 → ℝ) : A.1.symm (lift z) ≠ 0 := fun h => by
  have := congrFun (congrArg A.1 h) 2
  simp [lift] at this

theorem contDiff_lift : ContDiff ℝ ∞ lift := contDiff_pi.2 fun i => by
  fin_cases i
  exacts [contDiff_apply ℝ ℝ (0 : Fin 2), contDiff_apply ℝ ℝ (1 : Fin 2), contDiff_const]

/-- The first two coordinates. -/
def head : (Fin 3 → ℝ) →L[ℝ] Fin 2 → ℝ :=
  ContinuousLinearMap.pi ![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1]

/-- The logarithm of the length of the vector over given coordinates. -/
def height (z : Fin 2 → ℝ) : ℝ := Real.log (len (A.1.symm (lift z)))

theorem contDiffAt_height (z : Fin 2 → ℝ) : ContDiffAt ℝ ∞ (height A) z :=
  (Real.contDiffAt_log.2 (len_pos (symm_lift_ne_zero A z)).ne').comp z
    (ContDiffAt.comp (g := len) (f := fun z => A.1.symm (lift z)) z
      (contDiffAt_len (symm_lift_ne_zero A z)) (A.1.symm.contDiff.comp contDiff_lift).contDiffAt)

/-- Coordinates and the logarithm of the distance, with that logarithm taken from the vector over
the coordinates. -/
def shift (v : Fin 3 → ℝ) : Fin 3 → ℝ := ![v 0, v 1, v 2 - height A (head v)]

/-- Coordinates and logarithmic scale to the vector. -/
def scale (v : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![Real.exp (v 2) * v 0, Real.exp (v 2) * v 1, Real.exp (v 2)]

/-- The point with given coordinates and logarithm of the distance. -/
def fromCoord (v : Fin 3 → ℝ) : Fin 3 → ℝ := A.1.symm (scale (shift A v))

/-- Coordinates and logarithm of the distance of a point. -/
def toCoord (y : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![A.1 y 0 / A.1 y 2, A.1 y 1 / A.1 y 2, Real.log (len y)]

theorem fromCoord_eq (v : Fin 3 → ℝ) :
    fromCoord A v = (Real.exp (v 2) / len (A.1.symm (lift (head v)))) • A.1.symm (lift (head v)) := by
  rw [fromCoord, ← A.1.symm.map_smul]
  refine congrArg _ (funext fun i => ?_)
  have he : Real.exp (v 2 - height A (head v)) = Real.exp (v 2) / len (A.1.symm (lift (head v))) := by
    rw [height, Real.exp_sub, Real.exp_log (len_pos (symm_lift_ne_zero A _))]
  have h0 : head v 0 = v 0 := rfl
  have h1 : head v 1 = v 1 := rfl
  rw [Pi.smul_apply, smul_eq_mul, ← he]
  fin_cases i <;> simp [scale, shift, lift, h0, h1]

theorem apply_fromCoord (v : Fin 3 → ℝ) :
    A.1 (fromCoord A v) =
      (Real.exp (v 2) / len (A.1.symm (lift (head v)))) • lift (head v) := by
  rw [fromCoord_eq, A.1.map_smul, A.1.apply_symm_apply]

theorem fromCoord_pos (v : Fin 3 → ℝ) : 0 < A.1 (fromCoord A v) 2 := by
  rw [apply_fromCoord, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (div_pos (Real.exp_pos _) (len_pos (symm_lift_ne_zero A _))) one_pos

theorem toCoord_fromCoord (v : Fin 3 → ℝ) : toCoord A (fromCoord A v) = v := by
  have hl := len_pos (symm_lift_ne_zero A (head v))
  have hlen : len (fromCoord A v) = Real.exp (v 2) := by
    rw [fromCoord_eq, len_smul _ _ (div_pos (Real.exp_pos _) hl).le, div_mul_cancel₀ _ hl.ne']
  set c := Real.exp (v 2) / len (A.1.symm (lift (head v))) with hc
  have hc0 : c ≠ 0 := (div_pos (Real.exp_pos _) hl).ne'
  have ha : A.1 (fromCoord A v) = c • lift (head v) := apply_fromCoord A v
  funext i
  fin_cases i
  · show A.1 (fromCoord A v) 0 / A.1 (fromCoord A v) 2 = v 0
    rw [ha]
    show c * v 0 / (c * 1) = v 0
    field_simp
  · show A.1 (fromCoord A v) 1 / A.1 (fromCoord A v) 2 = v 1
    rw [ha]
    show c * v 1 / (c * 1) = v 1
    field_simp
  · show Real.log (len (fromCoord A v)) = v 2
    rw [hlen, Real.log_exp]

theorem fromCoord_toCoord {y : Fin 3 → ℝ} (h : 0 < A.1 y 2) : fromCoord A (toCoord A y) = y := by
  have hy : y ≠ 0 := fun h0 => by simp [h0] at h
  have he : lift (head (toCoord A y)) = (A.1 y 2)⁻¹ • A.1 y := by
    funext i
    fin_cases i <;> simp [lift, head, toCoord, h.ne', div_eq_inv_mul]
  rw [fromCoord_eq, he, A.1.symm.map_smul, A.1.symm_apply_apply,
    len_smul _ _ (inv_nonneg.2 h.le), smul_smul]
  have hexp : Real.exp (toCoord A y 2) = len y := by simp [toCoord, Real.exp_log (len_pos hy)]
  rw [hexp, show len y / ((A.1 y 2)⁻¹ * len y) * (A.1 y 2)⁻¹ = 1 by
    field_simp [h.ne', (len_pos hy).ne'], one_smul]

theorem contDiffAt_shift (v : Fin 3 → ℝ) : ContDiffAt ℝ ∞ (shift A) v := contDiffAt_pi.2 fun i => by
  fin_cases i
  exacts [(contDiff_apply ℝ ℝ (0 : Fin 3)).contDiffAt, (contDiff_apply ℝ ℝ (1 : Fin 3)).contDiffAt,
    (contDiff_apply ℝ ℝ (2 : Fin 3)).contDiffAt.sub
      ((contDiffAt_height A (head v)).comp v head.contDiff.contDiffAt)]

theorem contDiff_scale : ContDiff ℝ ∞ scale := contDiff_pi.2 fun i => by
  fin_cases i
  exacts [(contDiff_apply ℝ ℝ (2 : Fin 3)).exp.mul (contDiff_apply ℝ ℝ (0 : Fin 3)),
    (contDiff_apply ℝ ℝ (2 : Fin 3)).exp.mul (contDiff_apply ℝ ℝ (1 : Fin 3)),
    (contDiff_apply ℝ ℝ (2 : Fin 3)).exp]

theorem contDiffAt_fromCoord (v : Fin 3 → ℝ) : ContDiffAt ℝ ∞ (fromCoord A) v :=
  A.1.symm.contDiff.contDiffAt.comp v (contDiff_scale.contDiffAt.comp v (contDiffAt_shift A v))

theorem contDiffAt_toCoord {y : Fin 3 → ℝ} (h : 0 < A.1 y 2) : ContDiffAt ℝ ∞ (toCoord A) y := by
  have hA : ∀ i, ContDiffAt ℝ ∞ (fun y => A.1 y i) y := fun i =>
    ((contDiff_apply ℝ ℝ i).comp A.1.contDiff).contDiffAt
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  exacts [(hA 0).div (hA 2) h.ne', (hA 1).div (hA 2) h.ne',
    (Real.contDiffAt_log.2 (len_pos fun h0 => by simp [h0] at h).ne').comp y
      (contDiffAt_len fun h0 => by simp [h0] at h)]

theorem det_fromCoord (v : Fin 3 → ℝ) : 0 < (fderiv ℝ (fromCoord A) v).det := by
  have hp := fun i => hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i v
  have hh := ((contDiffAt_height A (head v)).differentiableAt (by simp)).hasFDerivAt.comp v
    head.hasFDerivAt
  have hR : HasFDerivAt (shift A) (ContinuousLinearMap.pi (φ := fun _ : Fin 3 => ℝ)
      (![ContinuousLinearMap.proj 0, ContinuousLinearMap.proj 1,
        ContinuousLinearMap.proj 2 - (fderiv ℝ (height A) (head v)).comp head] :
        Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)) v := hasFDerivAt_pi'' fun i => by
    fin_cases i
    exacts [hp 0, hp 1, (hp 2).sub hh]
  set w := shift A v
  have hq := fun i => hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : Fin 3 => ℝ) i w
  have hK : HasFDerivAt scale (ContinuousLinearMap.pi (φ := fun _ : Fin 3 => ℝ)
      (![Real.exp (w 2) • ContinuousLinearMap.proj 0 +
          w 0 • Real.exp (w 2) • ContinuousLinearMap.proj 2,
        Real.exp (w 2) • ContinuousLinearMap.proj 1 +
          w 1 • Real.exp (w 2) • ContinuousLinearMap.proj 2,
        Real.exp (w 2) • ContinuousLinearMap.proj 2] :
        Fin 3 → (Fin 3 → ℝ) →L[ℝ] ℝ)) w := hasFDerivAt_pi'' fun i => by
    fin_cases i
    exacts [(hq 2).exp.mul (hq 0), (hq 2).exp.mul (hq 1), (hq 2).exp]
  have h := (A.1.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).hasFDerivAt.comp v (hK.comp v hR)
  have heq : fderiv ℝ (fromCoord A) v = _ := h.fderiv
  rw [heq]
  have hcomp : ∀ L M : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ, (L.comp M).det = L.det * M.det :=
    fun L M => LinearMap.det_comp _ _
  rw [hcomp, hcomp]
  have hA : 0 < (A.1.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det := by
    have h1 : (A.1.symm : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det *
        (A.1 : (Fin 3 → ℝ) →L[ℝ] Fin 3 → ℝ).det = 1 := by
      rw [← hcomp]
      convert LinearMap.det_id (A := ℝ) (M := Fin 3 → ℝ) using 2
      exact LinearMap.ext fun u => A.1.symm_apply_apply u
    exact (pos_iff_pos_of_mul_pos (h1 ▸ one_pos)).2 A.2
  have hk : head (Pi.single (2 : Fin 3) (1 : ℝ)) = 0 := funext fun i => by
    fin_cases i <;> simp [head]
  refine mul_pos hA (mul_pos ?_ ?_) <;>
    rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_three] <;>
    simp [LinearMap.toMatrix'_apply, hk, Pi.single_apply] <;>
    positivity

theorem det_toCoord {y : Fin 3 → ℝ} (h : 0 < A.1 y 2) : 0 < (fderiv ℝ (toCoord A) y).det := by
  have hev : fromCoord A ∘ toCoord A =ᶠ[𝓝 y] id :=
    ((isOpen_lt continuous_const ((continuous_apply 2).comp A.1.continuous)).eventually_mem h).mono
      fun w hw => fromCoord_toCoord A hw
  have hd := ((contDiffAt_fromCoord A _).differentiableAt (by simp)).hasFDerivAt.comp y
    ((contDiffAt_toCoord A h).differentiableAt (by simp)).hasFDerivAt
  have heq := hd.unique ((hasFDerivAt_id (𝕜 := ℝ) y).congr_of_eventuallyEq hev)
  have hdet : (fderiv ℝ (fromCoord A) (toCoord A y)).det * (fderiv ℝ (toCoord A) y).det = 1 :=
    (LinearMap.det_comp _ _).symm.trans
      ((congrArg ContinuousLinearMap.det heq).trans LinearMap.det_id)
  exact (pos_iff_pos_of_mul_pos (hdet ▸ one_pos)).1 (det_fromCoord A _)

/-- The change from coordinates and logarithmic distance to the coordinates of space. -/
def spaceChange :
    OpenPartialHomeomorph (SignedModel (fullSpace 3)) (SignedModel (fullSpace 3)) where
  toFun q := (q.1, ⟨fromCoord A q.2.1, trivial⟩)
  invFun q := (q.1, ⟨toCoord A q.2.1, trivial⟩)
  source := univ
  target := {q | 0 < A.1 q.2.1 2}
  map_source' q _ := fromCoord_pos A q.2.1
  map_target' _ _ := trivial
  left_inv' q _ := Prod.ext rfl (Subtype.ext (toCoord_fromCoord A q.2.1))
  right_inv' _ hq := Prod.ext rfl (Subtype.ext (fromCoord_toCoord A hq))
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const ((continuous_apply 2).comp
    (A.1.continuous.comp (continuous_subtype_val.comp continuous_snd)))
  continuousOn_toFun := (continuous_fst.prodMk ((Continuous.comp
    (continuous_iff_continuousAt.2 fun v => (contDiffAt_fromCoord A v).continuousAt)
    (continuous_subtype_val.comp continuous_snd)).subtype_mk _)).continuousOn
  continuousOn_invFun := fun q hq => ContinuousAt.continuousWithinAt (continuousAt_fst.prodMk
    (IsInducing.subtypeVal.continuousAt_iff.2 (ContinuousAt.comp (x := q)
      (f := fun q : SignedModel (fullSpace 3) => q.2.1) (contDiffAt_toCoord A hq).continuousAt
      (continuous_subtype_val.comp continuous_snd).continuousAt)))

theorem isExtendedBy_map {j : ℕ} (g : (Fin j → ℝ) → Fin j → ℝ) (p : SignedModel (fullSpace j)) :
    IsExtendedBy (fun q : SignedModel (fullSpace j) => (q.1, (⟨g q.2.1, trivial⟩ : fullSpace j)))
      p g := by
  filter_upwards [continuous_fst.continuousAt.preimage_mem_nhds
    ((isOpen_discrete {p.1}).mem_nhds rfl)] with q hq
  exact ⟨hq, rfl⟩

theorem spaceChange_mem : spaceChange A ∈ smoothGroupoid (fullSpace 3) := by
  refine ⟨fun p _ => ⟨by simp [KeepsInterior, fullSpace], fromCoord A, isExtendedBy_map _ p,
    contDiffAt_fromCoord A _, ?_⟩, fun p hp => ⟨by simp [KeepsInterior, fullSpace], toCoord A,
    isExtendedBy_map _ p, contDiffAt_toCoord A hp, ?_⟩⟩
  · show 0 < sign (1 * (p.1 * p.1)) * _
    rw [one_mul, Int.units_mul_self, sign_one, one_mul]
    exact det_fromCoord A _
  · show 0 < sign (1 * (p.1 * p.1)) * _
    rw [one_mul, Int.units_mul_self, sign_one, one_mul]
    exact det_toCoord A hp

/-- The point of the sphere with given coordinates. -/
def point (z : Fin 2 → ℝ) : UnitSphere 2 :=
  ⟨(len (A.1.symm (lift z)))⁻¹ • WithLp.toLp 2 (A.1.symm (lift z)), by
    have hl := len_pos (symm_lift_ne_zero A z)
    rw [mem_sphere_zero_iff_norm, norm_smul, ← len_eq_norm, Real.norm_of_nonneg (inv_nonneg.2 hl.le)]
    exact inv_mul_cancel₀ hl.ne'⟩

theorem continuous_point : Continuous (point A) := by
  have h : Continuous fun z => A.1.symm (lift z) := A.1.symm.continuous.comp contDiff_lift.continuous
  refine Continuous.subtype_mk ((Continuous.inv₀ ?_ fun z => (len_pos (symm_lift_ne_zero A z)).ne').smul
    ((PiLp.continuous_toLp 2 _).comp h)) _
  exact continuous_iff_continuousAt.2 fun z =>
    ContinuousAt.comp (g := len) (f := fun z => A.1.symm (lift z))
      (contDiffAt_len (symm_lift_ne_zero A z)).continuousAt h.continuousAt

theorem apply_point (z : Fin 2 → ℝ) :
    A.1 (point A z : Euc 3).ofLp = (len (A.1.symm (lift z)))⁻¹ • lift z := by
  show A.1 ((len (A.1.symm (lift z)))⁻¹ • A.1.symm (lift z)) = _
  rw [A.1.map_smul, A.1.apply_symm_apply]

theorem project_point (z : Fin 2 → ℝ) : project (A.1 (point A z : Euc 3).ofLp) = z := by
  have hl := len_pos (symm_lift_ne_zero A z)
  rw [apply_point]
  funext i
  fin_cases i
  · show (len (A.1.symm (lift z)))⁻¹ * z 0 / ((len (A.1.symm (lift z)))⁻¹ * 1) = z 0
    field_simp
  · show (len (A.1.symm (lift z)))⁻¹ * z 1 / ((len (A.1.symm (lift z)))⁻¹ * 1) = z 1
    field_simp

theorem point_project {p : UnitSphere 2} (h : 0 < A.1 (p : Euc 3).ofLp 2) :
    point A (project (A.1 (p : Euc 3).ofLp)) = p := by
  set x := A.1 (p : Euc 3).ofLp
  have he : lift (project x) = (x 2)⁻¹ • x := by
    funext i
    fin_cases i <;> simp [lift, project, h.ne', div_eq_inv_mul]
  have hl : len (p : Euc 3).ofLp = 1 := (len_eq_norm _).trans (norm_eq_of_mem_sphere p)
  refine Subtype.ext (PiLp.ext fun i => ?_)
  show (len (A.1.symm (lift (project x))))⁻¹ * A.1.symm (lift (project x)) i = _
  rw [he, A.1.symm.map_smul, A.1.symm_apply_apply, len_smul _ _ (inv_nonneg.2 h.le), hl]
  simp [h.ne']

/-- The chart of a hemisphere by central projection. -/
def chart : OpenPartialHomeomorph (UnitSphere 2) (SignedModel (fullSpace 2)) where
  toFun p := (1, ⟨project (A.1 (p : Euc 3).ofLp), trivial⟩)
  invFun q := point A q.2.1
  source := {p | 0 < A.1 (p : Euc 3).ofLp 2}
  target := {q | q.1 = 1}
  map_source' _ _ := rfl
  map_target' q _ := by
    show 0 < A.1 (point A q.2.1 : Euc 3).ofLp 2
    rw [apply_point, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (inv_pos.2 (len_pos (symm_lift_ne_zero A _))) one_pos
  left_inv' _ hp := point_project A hp
  right_inv' q hq := Prod.ext hq.symm (Subtype.ext (project_point A q.2.1))
  open_source := isOpen_lt continuous_const ((continuous_apply 2).comp
    (A.1.continuous.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val)))
  open_target := (isOpen_discrete {(1 : ℤˣ)}).preimage continuous_fst
  continuousOn_toFun := by
    have hc : ∀ i, Continuous fun p : UnitSphere 2 => A.1 (p : Euc 3).ofLp i := fun i =>
      (continuous_apply i).comp
        (A.1.continuous.comp ((PiLp.continuous_ofLp 2 _).comp continuous_subtype_val))
    refine continuousOn_const.prodMk (IsInducing.subtypeVal.continuousOn_iff.2 ?_)
    refine continuousOn_pi.2 fun i => ?_
    fin_cases i
    exacts [(hc 0).continuousOn.div (hc 2).continuousOn fun p hp => ne_of_gt hp,
      (hc 1).continuousOn.div (hc 2).continuousOn fun p hp => ne_of_gt hp]
  continuousOn_invFun :=
    ((continuous_point A).comp (continuous_subtype_val.comp continuous_snd)).continuousOn

theorem point_mem_source (z : Fin 2 → ℝ) : point A z ∈ (chart A).source := by
  show 0 < A.1 (point A z : Euc 3).ofLp 2
  rw [apply_point, Pi.smul_apply, smul_eq_mul]
  exact mul_pos (inv_pos.2 (len_pos (symm_lift_ne_zero A _))) one_pos

theorem chart_point (z : Fin 2 → ℝ) : chart A (point A z) = (1, ⟨z, trivial⟩) :=
  Prod.ext rfl (Subtype.ext (project_point A z))

theorem project_smul {c : ℝ} (hc : c ≠ 0) (x : Fin 3 → ℝ) : project (c • x) = project x := by
  funext i
  fin_cases i <;> simp [project, mul_div_mul_left _ _ hc]

/-- Two central projections differ by a smooth change of positive Jacobian. -/
theorem isSmoothChangeAt_transition (A B : Frame) {q : SignedModel (fullSpace 2)}
    (hq : q ∈ ((chart A).symm ≫ₕ chart B).source) :
    IsSmoothChangeAt 1 ((chart A).symm ≫ₕ chart B) q := by
  have h1 : q.1 = 1 := hq.1
  have hpos : 0 < B.1 (point A q.2.1 : Euc 3).ofLp 2 := hq.2
  let g : (Fin 2 → ℝ) → Fin 2 → ℝ := fun z => project (B.1 (A.1.symm (lift z)))
  have hB2 : ∀ z, 0 < B.1 (point A z : Euc 3).ofLp 2 ↔ 0 < B.1 (A.1.symm (lift z)) 2 := fun z => by
    show 0 < B.1 ((len (A.1.symm (lift z)))⁻¹ • A.1.symm (lift z)) 2 ↔ _
    rw [B.1.map_smul]
    exact mul_pos_iff_of_pos_left (inv_pos.2 (len_pos (symm_lift_ne_zero A z)))
  have hg : ∀ z, project (B.1 (point A z : Euc 3).ofLp) = g z := fun z => by
    show project (B.1 ((len (A.1.symm (lift z)))⁻¹ • A.1.symm (lift z))) = _
    rw [B.1.map_smul, project_smul (inv_ne_zero (len_pos (symm_lift_ne_zero A z)).ne')]
  have hgs : ContDiffAt ℝ ∞ g q.2.1 := by
    have hA : ∀ i, ContDiffAt ℝ ∞ (fun z => B.1 (A.1.symm (lift z)) i) q.2.1 := fun i =>
      ((contDiff_apply ℝ ℝ i).comp (B.1.contDiff.comp
        (A.1.symm.contDiff.comp contDiff_lift))).contDiffAt
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    exacts [(hA 0).div (hA 2) ((hB2 _).1 hpos).ne', (hA 1).div (hA 2) ((hB2 _).1 hpos).ne']
  refine ⟨by simp [KeepsInterior, fullSpace], g, ?_, hgs, ?_⟩
  · exact Eventually.of_forall fun r => ⟨rfl, hg r.2.1⟩
  · show 0 < sign (1 * (q.1 * 1)) * _
    rw [h1, one_mul, one_mul, sign_one, one_mul]
    -- the lifted change is the composite of the two changes with space
    let v : Fin 3 → ℝ := snocEquiv 2 (q.2.1, 0)
    let G := snocEquiv 2 ∘ Prod.map g id ∘ (snocEquiv 2).symm
    have hv : head v = q.2.1 := funext fun i => by fin_cases i <;> rfl
    have hposv : 0 < B.1 (fromCoord A v) 2 := by
      rw [fromCoord_eq, B.1.map_smul, hv]
      exact mul_pos (div_pos (Real.exp_pos _) (len_pos (symm_lift_ne_zero A _))) ((hB2 _).1 hpos)
    have hGeq : toCoord B ∘ fromCoord A = G := funext fun w => by
      have hl := len_pos (symm_lift_ne_zero A (head w))
      have hc : Real.exp (w 2) / len (A.1.symm (lift (head w))) ≠ 0 :=
        (div_pos (Real.exp_pos _) hl).ne'
      have hlen : len (fromCoord A w) = Real.exp (w 2) := by
        rw [fromCoord_eq, len_smul _ _ (div_pos (Real.exp_pos _) hl).le, div_mul_cancel₀ _ hl.ne']
      have hi : Fin.init w = head w := funext fun i => by fin_cases i <;> rfl
      funext i
      refine Fin.lastCases ?_ (fun k => ?_) i
      · show Real.log (len (fromCoord A w)) =
          (Fin.snoc (g (Fin.init w)) (w 2) : Fin 3 → ℝ) (Fin.last 2)
        rw [Fin.snoc_last, hlen, Real.log_exp]
      · show _ = (Fin.snoc (g (Fin.init w)) (w 2) : Fin 3 → ℝ) k.castSucc
        rw [Fin.snoc_castSucc, hi, ← show project (B.1 (fromCoord A w)) = g (head w) by
          rw [fromCoord_eq, B.1.map_smul, project_smul hc]]
        fin_cases k <;> rfl
    have hcomp := ((contDiffAt_toCoord B hposv).differentiableAt (by simp)).hasFDerivAt.comp v
      ((contDiffAt_fromCoord A v).differentiableAt (by simp)).hasFDerivAt
    rw [hGeq] at hcomp
    have hv' : (snocEquiv 2).symm v = (q.2.1, 0) := (snocEquiv 2).symm_apply_apply _
    have hgs' : ContDiffAt ℝ ∞ g ((snocEquiv 2).symm v).1 := by rw [hv']; exact hgs
    have hd := (hgs'.differentiableAt (by simp)).hasFDerivAt.prodMap
      (((snocEquiv 2).symm v).1, ((snocEquiv 2).symm v).2) (hasFDerivAt_id (𝕜 := ℝ) _)
    have hG := (snocEquiv 2).hasFDerivAt.comp v (hd.comp v (snocEquiv 2).symm.hasFDerivAt)
    have heq := congrArg ContinuousLinearMap.det (hG.unique hcomp)
    rw [det_prodMap_id, hv'] at heq
    rw [heq]
    exact (mul_pos (det_toCoord B hposv) (det_fromCoord A v)).trans_eq
      (LinearMap.det_comp _ _).symm

theorem compatible_chart : ∀ e ∈ range chart, ∀ e' ∈ range chart,
    e.symm ≫ₕ e' ∈ smoothGroupoid (fullSpace 2) := by
  rintro _ ⟨A, rfl⟩ _ ⟨B, rfl⟩
  refine ⟨fun q hq => isSmoothChangeAt_transition A B hq, fun q hq => ?_⟩
  have h := isSmoothChangeAt_transition B A (q := q)
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
    OpenPartialHomeomorph.symm_symm] at *
  exact h ⟨hq.1, hq.2⟩

/-- The frame with a given matrix. -/
def frameOfMatrix (M : Matrix (Fin 3) (Fin 3) ℝ) (h : 0 < M.det) : Frame :=
  ⟨((Matrix.toLin' M).equivOfDetNeZero (by rw [LinearMap.det_toLin']; exact h.ne')).toContinuousLinearEquiv,
    by
      show 0 < LinearMap.det (Matrix.toLin' M)
      rw [LinearMap.det_toLin']
      exact h⟩

theorem exists_mem_chart (p : UnitSphere 2) : ∃ e ∈ range chart, p ∈ e.source := by
  set x : Fin 3 → ℝ := (p : Euc 3).ofLp
  have hx : x ≠ 0 := fun h => by
    have := norm_eq_of_mem_sphere p
    rw [← len_eq_norm, show (p : Euc 3).ofLp = 0 from h] at this
    simp [len] at this
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨c, hc, hci⟩ : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ 0 < c * x i := by
    rcases lt_or_gt_of_ne hi with h | h
    exacts [⟨-1, Or.inr rfl, by simpa using h⟩, ⟨1, Or.inl rfl, by simpa using h⟩]
  have hcc : c * c = 1 := by rcases hc with rfl | rfl <;> norm_num
  refine ⟨_, mem_range_self (frameOfMatrix
    (![!![0, c, 0; 0, 0, 1; c, 0, 0], !![0, 0, c; 1, 0, 0; 0, c, 0], !![c, 0, 0; 0, 1, 0; 0, 0, c]]
      i) ?_), ?_⟩
  · fin_cases i <;> simp [Matrix.det_fin_three, hcc]
  · show 0 < (Matrix.toLin' _ x) 2
    fin_cases i <;> simpa [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
      using hci

/-- The smooth structure of the oriented sphere. -/
def atlas : MaximalAtlas (smoothGroupoid (fullSpace 2)) (UnitSphere 2) :=
  MaximalAtlas.generate (range chart) exists_mem_chart compatible_chart

/-- The orientation of the sphere. -/
def orientation : MaximalAtlas (degreeGroupoid (fullSpace 2)) (UnitSphere 2) :=
  MaximalAtlas.generate (range chart) exists_mem_chart
    fun e he e' he' => smoothGroupoid_le_degreeGroupoid (compatible_chart e he e' he')

theorem chart_mem_atlas : chart A ∈ atlas.charts := by
  unfold atlas
  exact MaximalAtlas.subset_generate _ _ (mem_range_self A)

theorem atlas_subset : atlas.charts ⊆ orientation.charts := fun e he => by
  unfold orientation
  unfold atlas at he
  exact fun g hg => smoothGroupoid_le_degreeGroupoid (he g hg)

/-- A stratification with the orientation of the sphere is oriented as the boundary of the ball:
radially its product with the line is oriented isomorphic to space. -/
theorem isIsoAt_radial (S : Stratification fullSpace 2 (UnitSphere 2))
    (hS : S.orientation = orientation) (p : UnitSphere 2 × (univ : Set ℝ)) :
    S.prodLine.orientation.IsIsoAt (eucAtlas 3 _)
      (fun q => Real.exp q.2.1 • (q.1 : Euc 3)) p := by
  obtain ⟨_, ⟨A, rfl⟩, hpA⟩ := exists_mem_chart p.1
  let E := MaximalAtlas.prodChart (univ : Set ℝ) (chart A)
  have hE : E ∈ S.prodLine.orientation.charts :=
    MaximalAtlas.prodChart_mem_prod (G' := degreeGroupoid (lastIn 2 univ)) S.orientation
      (fun _ => liftPartial_mem_degreeGroupoid univ) (hS ▸ atlas_subset (chart_mem_atlas A))
  have he : eucChart 3 ∈ (eucAtlas 3 (degreeGroupoid (fullSpace 3))).charts := by
    unfold eucAtlas singleChartAtlas
    exact MaximalAtlas.subset_generate _ _ rfl
  refine ⟨E ≫ₕ spaceChange A, MaximalAtlas.trans_mem _ hE
    (smoothGroupoid_le_degreeGroupoid (spaceChange_mem A)), eucChart 3, he,
    ⟨⟨⟨hpA, trivial⟩, trivial⟩, trivial⟩, fun _ _ => mem_univ _, fun q hq => ?_⟩
  refine Prod.ext rfl (Subtype.ext ?_)
  have hpos : 0 < A.1 (q.1 : Euc 3).ofLp 2 := hq.1.1.1
  show (Real.exp q.2.1 • (q.1 : Euc 3)).ofLp =
    fromCoord A (Fin.snoc (project (A.1 (q.1 : Euc 3).ofLp)) q.2.1)
  refine (fromCoord_toCoord A (y := Real.exp q.2.1 • (q.1 : Euc 3).ofLp) ?_).symm.trans
    (congrArg _ ?_)
  · rw [A.1.map_smul, Pi.smul_apply, smul_eq_mul]
    exact mul_pos (Real.exp_pos _) hpos
  · funext i
    have hl : len (Real.exp q.2.1 • (q.1 : Euc 3).ofLp) = Real.exp q.2.1 := by
      rw [len_smul _ _ (Real.exp_pos _).le, len_eq_norm, norm_eq_of_mem_sphere, mul_one]
    fin_cases i
    · show A.1 (Real.exp q.2.1 • (q.1 : Euc 3).ofLp) 0 / A.1 (Real.exp q.2.1 • (q.1 : Euc 3).ofLp) 2
        = project (A.1 (q.1 : Euc 3).ofLp) 0
      simp [project, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
    · show A.1 (Real.exp q.2.1 • (q.1 : Euc 3).ofLp) 1 / A.1 (Real.exp q.2.1 • (q.1 : Euc 3).ofLp) 2
        = project (A.1 (q.1 : Euc 3).ofLp) 1
      simp [project, mul_div_mul_left _ _ (Real.exp_ne_zero _)]
    · show Real.log (len (Real.exp q.2.1 • (q.1 : Euc 3).ofLp)) = q.2.1
      rw [hl, Real.log_exp]

end OrientedStratified.Sphere

end
