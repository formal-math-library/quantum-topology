/-
The complex line bundle of the planes orthogonal to a map to the two-sphere.
-/
import Canon.Lemmas.SeibergWitten.PlaneField.ChernClass

/-!
# The plane field orthogonal to a map to the two-sphere

The planes of `ℝ³` orthogonal to the values of a map `n` to the unit sphere, with the rotation by a
right angle about `n` as the multiplication by `i`, form a complex line bundle. It has two charts,
where `n` is not the south pole and where it is not the north pole.

## Main definitions

* `SeibergWitten.PlaneField.orthogonalCore`: the line bundle.
* `SeibergWitten.PlaneField.orthogonalMap`: its vectors as vectors of `ℝ³`.

## Main results

* `SeibergWitten.PlaneField.isChernClass_one_orthogonal`: its first Chern class.
-/

open AlgebraicTopology ComparisonTheorems.FramingNumber Manifold Module Set
open Bundle hiding projection

noncomputable section

namespace SeibergWitten.PlaneField

variable {B : Type} [TopologicalSpace B]

/-- The sum of the squares of the coordinates. -/
theorem sum_sq (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    y.1 0 ^ 2 + y.1 1 ^ 2 + y.1 2 ^ 2 = 1 := by
  have h := EuclideanSpace.norm_sq_eq y.1
  rw [norm_eq_of_mem_sphere, Fin.sum_univ_three] at h
  simp only [Real.norm_eq_abs, sq_abs] at h
  linarith

/-- The points of the sphere other than one of the poles. -/
def baseSet (i : Bool) : Set (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
  {y | y.1 2 ≠ bif i then 1 else -1}

/-- The change of coordinates between the two charts. -/
def transition : Bool → Bool → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → ℂ
  | false, true, y =>
    ⟨(y.1 1 ^ 2 - y.1 0 ^ 2) / (1 - y.1 2) ^ 2, 2 * y.1 0 * y.1 1 / (1 - y.1 2) ^ 2⟩
  | true, false, y =>
    ⟨(y.1 1 ^ 2 - y.1 0 ^ 2) / (1 + y.1 2) ^ 2, -2 * y.1 0 * y.1 1 / (1 + y.1 2) ^ 2⟩
  | _, _, _ => 1

/-- The vectors of a plane orthogonal to a point `y` of the sphere in one of the two charts. -/
def frame (i : Bool) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : ℂ) :
    EuclideanSpace ℝ (Fin 3) :=
  bif i then
    !₂[(1 - y.1 2) * v.re - (y.1 0 * v.re - y.1 1 * v.im) * y.1 0,
      -(1 - y.1 2) * v.im - (y.1 0 * v.re - y.1 1 * v.im) * y.1 1,
      (y.1 0 * v.re - y.1 1 * v.im) * (1 - y.1 2)]
  else
    !₂[(1 + y.1 2) * v.re - (y.1 0 * v.re + y.1 1 * v.im) * y.1 0,
      (1 + y.1 2) * v.im - (y.1 0 * v.re + y.1 1 * v.im) * y.1 1,
      -(y.1 0 * v.re + y.1 1 * v.im) * (1 + y.1 2)]

/-- The determinant of a point of the sphere, a vector of its plane and `i` times the vector. -/
theorem det_frame (i : Bool) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) (v : ℂ) :
    det y (frame i y v) (frame i y (Complex.I * v)) =
      (y.1 2 - bif i then 1 else -1) ^ 2 * Complex.normSq v := by
  have h := sum_sq y
  rw [det_eq, Complex.normSq_apply]
  cases i
  · simp [frame]
    linear_combination (1 + y.1 2) * (v.re * v.re + v.im * v.im) * h
  · simp [frame]
    linear_combination (1 - y.1 2) * (v.re * v.re + v.im * v.im) * h

/-- The two charts give the same vectors. -/
theorem frame_transition {i j : Bool} {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hj : y ∈ baseSet j) (v : ℂ) : frame j y (transition i j y * v) = frame i y v := by
  have h := sum_sq y
  cases i <;> cases j
  · simp [transition]
  · have h1 : 1 - y.1 2 ≠ 0 := sub_ne_zero.2 (Ne.symm hj)
    ext k
    fin_cases k
    · simp [frame, transition]
      field_simp
      linear_combination (y.1 0 ^ 2 * v.re + y.1 0 * y.1 1 * v.im - y.1 2 * v.re + v.re) * h
    · simp [frame, transition]
      field_simp
      linear_combination (y.1 0 * y.1 1 * v.re + y.1 1 ^ 2 * v.im - y.1 2 * v.im + v.im) * h
    · simp [frame, transition]
      field_simp
      linear_combination -(y.1 0 * v.re + y.1 1 * v.im) * h
  · have h1 : 1 + y.1 2 ≠ 0 := fun h0 => hj (eq_neg_of_add_eq_zero_right h0)
    ext k
    fin_cases k
    · simp [frame, transition]
      field_simp
      linear_combination (y.1 0 ^ 2 * v.re - y.1 0 * y.1 1 * v.im + y.1 2 * v.re + v.re) * h
    · simp [frame, transition]
      field_simp
      linear_combination (y.1 0 * y.1 1 * v.re - y.1 1 ^ 2 * v.im - y.1 2 * v.im - v.im) * h
    · simp [frame, transition]
      field_simp
      linear_combination (y.1 0 * v.re - y.1 1 * v.im) * h
  · simp [transition]

/-- The frames are linear over the real numbers. -/
theorem isLinearMap_frame (i : Bool) (y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    IsLinearMap ℝ (frame i y) where
  map_add v w := by
    ext k
    cases i <;> fin_cases k <;> simp [frame] <;> ring
  map_smul r v := by
    ext k
    cases i <;> fin_cases k <;> simp [frame] <;> ring

/-- The frames are continuous. -/
theorem continuous_frame (i : Bool) :
    Continuous fun q : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℂ => frame i q.1 q.2 := by
  cases i
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop
  · refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => ?_)
    fin_cases k <;> simp <;> fun_prop

/-- A frame at a point of its chart kills no vector. -/
theorem det_frame_pos {i : Bool} {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hi : y ∈ baseSet i) {v : ℂ} (hv : v ≠ 0) :
    0 < det y (frame i y v) (frame i y (Complex.I * v)) := by
  rw [det_frame]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.2 hi)) (Complex.normSq_pos.2 hv)

/-- A frame at a point of its chart is injective. -/
theorem injective_frame {i : Bool} {y : Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hi : y ∈ baseSet i) : Function.Injective (frame i y) := fun v w h => by
  by_contra hv
  have h0 : frame i y (v - w) = 0 := by
    rw [(isLinearMap_frame i y).map_sub, h, sub_self]
  have h1 := det_frame_pos hi (sub_ne_zero.2 hv)
  rw [h0, det_eq] at h1
  simp at h1

/-- The transition functions are continuous. -/
theorem continuousOn_transition (i j : Bool) :
    ContinuousOn (transition i j) (baseSet i ∩ baseSet j) := by
  cases i <;> cases j
  · exact continuousOn_const
  · refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (.prodMk ?_ ?_) <;>
      exact .div (by fun_prop) (by fun_prop) fun y hy =>
        pow_ne_zero 2 (sub_ne_zero.2 (Ne.symm hy.2))
  · refine Complex.equivRealProdCLM.symm.continuous.comp_continuousOn (.prodMk ?_ ?_) <;>
      exact .div (by fun_prop) (by fun_prop) fun y hy => pow_ne_zero 2 fun h0 =>
        hy.2 (eq_neg_of_add_eq_zero_right h0)
  · exact continuousOn_const

/-- The complex line bundle of the planes orthogonal to a map to the sphere. -/
def orthogonalCore (n : C(B, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    VectorBundleCore ℂ B ℂ Bool where
  baseSet i := n ⁻¹' baseSet i
  isOpen_baseSet i := (isOpen_ne_fun (by fun_prop) continuous_const).preimage n.continuous
  indexAt b := decide ((n b).1 2 ≤ 0)
  mem_baseSet_at b := by
    by_cases h : (n b).1 2 ≤ 0 <;> simp [baseSet, h] <;> linarith
  coordChange i j b := transition i j (n b) • ContinuousLinearMap.id ℂ ℂ
  coordChange_self i b _ v := by cases i <;> simp [transition]
  continuousOn_coordChange i j := ((continuousOn_transition i j).comp n.continuous.continuousOn
    fun _ hb => hb).smul continuousOn_const
  coordChange_comp i j k b hb v := injective_frame hb.2 (by
    simp only [smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
    rw [frame_transition hb.2, frame_transition hb.1.2, frame_transition hb.2])

/-- The vectors of the line bundle, as vectors of `ℝ³`. -/
def orthogonalMap (n : C(B, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) :
    C(TotalSpace ℂ (orthogonalCore n).Fiber, EuclideanSpace ℝ (Fin 3)) where
  toFun x := frame ((orthogonalCore n).indexAt x.1) (n x.1) x.2
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro x
    set i := (orthogonalCore n).indexAt x.1 with hi
    have hx : ((orthogonalCore n).localTriv i).source ∈ nhds x :=
      ((orthogonalCore n).localTriv i).open_source.mem_nhds ((orthogonalCore n).mem_baseSet_at x.1)
    have h := (continuous_frame i).comp_continuousOn (((n.continuous.comp
      continuous_fst).prodMk continuous_snd).comp_continuousOn
        ((orthogonalCore n).localTriv i).continuousOn)
    refine (h.continuousAt hx).congr (Filter.eventually_of_mem hx fun y hy => ?_)
    exact frame_transition hy _

/-- The vectors of a fibre go linearly to the vectors of `ℝ³`. -/
theorem isLinearMap_orthogonalMap (n : C(B, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    (b : B) : IsLinearMap ℝ fun v : (orthogonalCore n).Fiber b => orthogonalMap n ⟨b, v⟩ where
  map_add v w := (isLinearMap_frame ((orthogonalCore n).indexAt b) (n b)).map_add v w
  map_smul r v := (congrArg (frame ((orthogonalCore n).indexAt b) (n b))
    (Complex.real_smul (x := r) (z := v)).symm).trans
      ((isLinearMap_frame ((orthogonalCore n).indexAt b) (n b)).map_smul r v)

/-- The multiplication by `i` turns the planes positively about `n`. -/
theorem det_orthogonalMap_pos (n : C(B, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)) (b : B)
    (v : (orthogonalCore n).Fiber b) (hv : v ≠ 0) :
    0 < det (n b) (orthogonalMap n ⟨b, v⟩) (orthogonalMap n ⟨b, Complex.I • v⟩) :=
  det_frame_pos ((orthogonalCore n).mem_baseSet_at b) hv

/-- **The first Chern class of the plane field orthogonal to a map to the sphere.** -/
theorem isChernClass_one_orthogonal [CompactSpace B] [Nonempty B]
    (n : C(B, Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    {c : singularCohomologyB ℤ (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) ℤ 2}
    (hc : ∀ m z, Submodule.Quotient.mk m = c → IsFundamentalCycle (sphereOrientation 2) z →
      Finsupp.linearCombination ℤ m.1 z = 1) :
    IsChernClass ℂ (orthogonalCore n).Fiber 1
      (singularCohomologyB.map ℤ ℤ 2 n c - singularCohomologyB.map ℤ ℤ 2 (antipode.comp n) c) :=
  isChernClass_one HasCountableCover.of_compactSpace (finrank_self ℂ)
    (isLinearMap_orthogonalMap n) (det_orthogonalMap_pos n) hc

end SeibergWitten.PlaneField
