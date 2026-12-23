/-
Swirls of an embedded plane in a surface.
-/
import Canon.Lemmas.FactorizationHomology.PlaneModelMap
import Canon.Lemmas.Manifold.CollaredDomain
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.Manifold.InteriorInverse
import Canon.Lemmas.Manifold.Orientation.Family
import Canon.Lemmas.Surface.TypeCircle
import Canon.Surface.MappingClassGroup
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Swirls of an embedded plane

The swirl by `s` turns of a surface along an embedded plane `D` rotates the middle of the plane,
up to radius `2`, by the angle `2π s` and is the identity outside radius `4`.  For integral `s` it
is the identity on the middle as well, and is the twist about a circle of the plane.

## Main definitions

* `StableMappingClass.planeSwirl s`: the swirl of the plane.
* `StableMappingClass.swirl D s`: the swirl implanted along `D`.
* `StableMappingClass.swirlHomeo`: the swirl as a homeomorphism.

## Main results

* `StableMappingClass.swirlHomeo_mem_diffeoGroup`: swirls are orientation-preserving
  diffeomorphisms fixing the centre.
-/

open Set Function Metric Topology Filter Manifold FactorizationHomology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

/-- The swirl of the plane by `s` turns: the circle of radius `r` is rotated by the angle `2π s`
times a profile which is `1` up to radius `2` and vanishes from radius `4` on. -/
def planeSwirl (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  PlaneMap.rot (2 * Real.pi * s * Real.smoothTransition (2 - 3 * (‖z‖ / 4) ^ 2)) z

/-- Swirls preserve the norm. -/
theorem norm_planeSwirl (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ‖planeSwirl s z‖ = ‖z‖ := by
  have h : ∀ θ, ‖PlaneMap.rot θ z‖ = ‖z‖ := fun θ => by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs, PlaneMap.rot]
    simp
    linear_combination (z 0 ^ 2 + z 1 ^ 2) * Real.sin_sq_add_cos_sq θ
  exact h _

/-- Swirls compose by adding the numbers of turns. -/
theorem planeSwirl_add (s s' : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    planeSwirl (s + s') z = planeSwirl s (planeSwirl s' z) := by
  have h : planeSwirl s (planeSwirl s' z) = PlaneMap.rot
      (2 * Real.pi * s * Real.smoothTransition (2 - 3 * (‖z‖ / 4) ^ 2)) (planeSwirl s' z) := by
    rw [planeSwirl, norm_planeSwirl]
  rw [h, planeSwirl, planeSwirl, mul_add (2 * Real.pi), add_mul]
  ext i
  fin_cases i <;> simp [PlaneMap.rot, Real.cos_add, Real.sin_add] <;> ring

/-- The swirl by no turn is the identity. -/
theorem planeSwirl_zero (z : EuclideanSpace ℝ (Fin 2)) : planeSwirl 0 z = z := by
  rw [planeSwirl, mul_zero, zero_mul, PlaneMap.rot_zero, id]

/-- Swirls fix the points outside radius `4`. -/
theorem planeSwirl_of_four_le (s : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (h : 4 ≤ ‖z‖) :
    planeSwirl s z = z := by
  rw [planeSwirl, Real.smoothTransition.zero_of_nonpos (by nlinarith), mul_zero,
    PlaneMap.rot_zero, id]

/-- Up to radius `2` the swirl is a rotation. -/
theorem planeSwirl_of_le_two (s : ℝ) {z : EuclideanSpace ℝ (Fin 2)} (h : ‖z‖ ≤ 2) :
    planeSwirl s z = PlaneMap.rot (2 * Real.pi * s) z := by
  rw [planeSwirl, Real.smoothTransition.one_of_one_le (by nlinarith [norm_nonneg z]), mul_one]

/-- The swirl by an integral number of turns fixes the middle. -/
theorem planeSwirl_intCast_of_le_two (k : ℤ) {z : EuclideanSpace ℝ (Fin 2)} (h : ‖z‖ ≤ 2) :
    planeSwirl k z = z := by
  rw [planeSwirl_of_le_two _ h, show 2 * Real.pi * (k : ℝ) = k * (2 * Real.pi) by ring]
  have hs : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
    have := Real.sin_int_mul_pi (2 * k)
    rwa [Int.cast_mul, Int.cast_ofNat, show (2 * k : ℝ) * Real.pi = k * (2 * Real.pi) by ring]
      at this
  ext i
  fin_cases i <;> simp [PlaneMap.rot, Real.cos_int_mul_two_pi, hs]

/-- Swirls fix the centre. -/
theorem planeSwirl_apply_zero (s : ℝ) : planeSwirl s 0 = 0 :=
  norm_eq_zero.1 (by rw [norm_planeSwirl, norm_zero])

/-- The swirl is smooth in the number of turns and the point together. -/
theorem contDiff_planeSwirl :
    ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => planeSwirl p.1 p.2 := by
  have hsq : ∀ p : ℝ × EuclideanSpace ℝ (Fin 2), (‖p.2‖ / 4) ^ 2 = ‖p.2‖ ^ 2 / 16 := fun p => by
    ring
  have ha : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) =>
      2 * Real.pi * p.1 * Real.smoothTransition (2 - 3 * (‖p.2‖ / 4) ^ 2) := by
    simp only [hsq]
    exact (contDiff_const.mul contDiff_fst).mul (Real.smoothTransition.contDiff.comp
      (contDiff_const.sub (contDiff_const.mul (((contDiff_norm_sq ℝ).comp contDiff_snd).div_const
        16))))
  have h0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp contDiff_snd
  have h1 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => p.2 1 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp contDiff_snd
  have hc := Real.contDiff_cos.comp ha
  have hs := Real.contDiff_sin.comp ha
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · simpa [planeSwirl, PlaneMap.rot] using (hc.mul h0).sub (hs.mul h1)
  · simpa [planeSwirl, PlaneMap.rot] using (hs.mul h0).add (hc.mul h1)

/-- The point of the unit circle at angle `θ`. -/
theorem circlePlane_exp (θ : ℝ) :
    Surface.circlePlane (Circle.exp θ) = !₂[Real.cos θ, Real.sin θ] := by
  simp [Surface.circlePlane, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

/-- On a polar circle the swirl adds turns. -/
theorem planeSwirl_smul_circlePlane (s u : ℝ) {r : ℝ} (hr : 0 ≤ r) :
    planeSwirl s (r • Surface.circlePlane (Circle.exp (2 * Real.pi * u))) =
      r • Surface.circlePlane (Circle.exp (2 * Real.pi * (u + s *
        Real.smoothTransition (2 - 3 * (r / 4) ^ 2)))) := by
  have hn : ‖r • Surface.circlePlane (Circle.exp (2 * Real.pi * u))‖ = r := by
    rw [norm_smul, Surface.norm_circlePlane, Real.norm_of_nonneg hr, mul_one]
  rw [planeSwirl, hn, circlePlane_exp,
    circlePlane_exp, mul_add, ← mul_assoc (2 * Real.pi) s, Real.cos_add, Real.sin_add]
  ext i
  fin_cases i <;> simp [PlaneMap.rot] <;> ring

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  {D : EuclideanSpace ℝ (Fin 2) → X}

/-- The swirl of the surface along the plane `D`. -/
def swirl (D : EuclideanSpace ℝ (Fin 2) → X) (s : ℝ) : X → X :=
  implantOn D univ (planeSwirl s)

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The swirl in the plane. -/
theorem swirl_apply (hD : Injective D) (s : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    swirl D s (D z) = D (planeSwirl s z) :=
  implantOn_apply hD.injOn _ (mem_univ z)

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The swirl outside the disc of radius `4`. -/
theorem swirl_of_notMem (hD : Injective D) (s : ℝ) {x : X} (hx : x ∉ D '' ball 0 4) :
    swirl D s x = x :=
  implantOn_of_notMem_image hD.injOn (fun _ hz => planeSwirl_of_four_le s (by simpa using hz)) hx

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- Swirls along one plane compose by adding the numbers of turns. -/
theorem swirl_add (hD : Injective D) (s s' : ℝ) (x : X) :
    swirl D (s + s') x = swirl D s (swirl D s' x) := by
  by_cases hx : x ∈ range D
  · obtain ⟨z, rfl⟩ := hx
    rw [swirl_apply hD, swirl_apply hD, swirl_apply hD, planeSwirl_add]
  · have h : x ∉ D '' univ := by rwa [image_univ]
    simp only [swirl, implantOn_of_notMem _ h]

omit [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X] in
/-- The swirl by no turn. -/
theorem swirl_zero (hD : Injective D) (x : X) : swirl D 0 x = x := by
  rw [swirl, show planeSwirl 0 = fun z => z from funext planeSwirl_zero, implantOn_id hD.injOn]

variable [IsManifold (𝓡 2) ∞ X] [T2Space X]

/-- The swirl is smooth in the number of turns and the point together. -/
theorem contMDiff_swirl (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D) (hD : Injective D)
    (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z)) :
    ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => swirl D p.1 p.2) :=
  contMDiff_implantOn (q := D) (W := univ) (C := closedBall 0 4) isOpen_univ
    (fun z _ => isLocalDiffeomorphAt_of_bijective_mfderiv (by simp)
      BoundarylessManifold.isInteriorPoint (Eventually.of_forall fun y => hDs y) (hDd z))
    hD.injOn (isCompact_closedBall _ _) (subset_univ _)
    (h := fun p => planeSwirl p.1 p.2) contDiff_planeSwirl
    (fun s z hz => planeSwirl_of_four_le s (by simp at hz; linarith)) fun _ _ _ => mem_univ _

/-- Each swirl is continuous. -/
theorem continuous_swirl (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D) (hD : Injective D)
    (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z)) (s : ℝ) : Continuous (swirl D s) :=
  Continuous.comp (g := fun p : ℝ × X => swirl D p.1 p.2) (f := fun x : X => (s, x))
    (contMDiff_swirl hDs hD hDd).continuous (Continuous.prodMk continuous_const continuous_id)

/-- The swirl as a homeomorphism. -/
def swirlHomeo (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D) (hD : Injective D)
    (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z)) (s : ℝ) : X ≃ₜ X where
  toFun := swirl D s
  invFun := swirl D (-s)
  left_inv x := by rw [← swirl_add hD, neg_add_cancel, swirl_zero hD]
  right_inv x := by rw [← swirl_add hD, add_neg_cancel, swirl_zero hD]
  continuous_toFun := continuous_swirl hDs hD hDd s
  continuous_invFun := continuous_swirl hDs hD hDd (-s)

/-- Swirls are orientation-preserving diffeomorphisms fixing the centre. -/
theorem swirlHomeo_mem_diffeoGroup (o : Manifold.Orientation (𝓡 2) X)
    (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D) (hD : Injective D)
    (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z)) (s : ℝ) :
    swirlHomeo hDs hD hDd s ∈ Surface.diffeoGroup o ({D 0} : Set X) := by
  have : IsManifold (𝓡 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hj := contMDiff_swirl hDs hD hDd
  have hsm : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (swirl D t) := fun t =>
    ContMDiff.comp (g := fun p : ℝ × X => swirl D p.1 p.2) (f := fun x : X => (t, x)) hj
      (ContMDiff.prodMk contMDiff_const contMDiff_id)
  have hp : o.Preserves o (swirl D s) := Manifold.Orientation.preserves_of_family o
    (F := fun t => swirl D t) hj
    (fun t x => Manifold.bijective_mfderiv_of_inverse (g := swirl D (-t))
      ((hsm t).mdifferentiableAt (by simp)) ((hsm _).mdifferentiableAt (by simp))
      (Eventually.of_forall fun y => by rw [← swirl_add hD, neg_add_cancel, swirl_zero hD])
      (Eventually.of_forall fun y => by rw [← swirl_add hD, add_neg_cancel, swirl_zero hD]))
    (by
      rw [show swirl D 0 = id from funext (swirl_zero hD)]
      exact Manifold.Orientation.Preserves.id o) s
  refine ⟨⟨⟨hsm s, hsm (-s), hp⟩, fun x hx => ?_⟩, ?_⟩
  · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
    exact hx.elim
  · change swirlHomeo hDs hD hDd s '' {D 0} = {D 0}
    rw [image_singleton]
    exact congrArg (fun x : X => ({x} : Set X))
      ((swirl_apply hD s 0).trans (congrArg D (planeSwirl_apply_zero s)))

end StableMappingClass
