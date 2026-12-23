/-
The length of the unit circle for its rotation field.
-/
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Canon.Lemmas.Manifold.CircleVelocity
import Canon.Lemmas.Manifold.FrameVolumeParametrisation

/-!
# The length of the unit circle

The unit circle `Circle` of the complex plane is a manifold with the stereographic charts.  Its
rotation field `Manifold.circleRotationField` is the velocity of the rotations
`t ↦ z * exp (i t)`.  The volume measure of this field, as a frame of the circle, gives the image
under `t ↦ exp (i t)` of a measurable set of angles on which this map is injective the Lebesgue
measure of the set (`Manifold.frameVolume_circleRotationField_image`), and the whole circle the
length `2 π` (`Manifold.frameVolume_circleRotationField_univ`).
-/

open scoped Manifold ContDiff ENNReal Topology Real
open MeasureTheory Module Set Filter Metric

noncomputable section

namespace Manifold

attribute [local instance] finrank_real_complex_fact'

/-- A point `w` of the unit circle lies in the domain of the stereographic chart at `z` exactly
when it is not the antipode of `z`. -/
theorem mem_chartAt_source_circle_iff (z w : Circle) :
    w ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) z).source ↔ (w : ℂ) ≠ -(z : ℂ) := by
  have key : ∀ z' w' : sphere (0 : ℂ) 1,
      w' ∈ (chartAt (EuclideanSpace ℝ (Fin 1)) z').source ↔ (w' : ℂ) ≠ -(z' : ℂ) := by
    intro z' w'
    show w' ∈ (stereographic' 1 (-z')).source ↔ _
    rw [stereographic'_source]
    simp [Subtype.ext_iff]
  exact key z w

/-- The rotation field of the unit circle: at the point `z`, the velocity at time `0` of the
rotation `t ↦ z * exp (i t)`. -/
def circleRotationField (z : Circle) : TangentSpace (𝓡 1) z :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 1) (fun t : ℝ => z * Circle.exp t) 0 (1 : ℝ)

/-- The rotation field at the point `exp (i s)` is the velocity of `t ↦ exp (i t)` at time
`s`. -/
theorem circleRotationField_circleExp (s : ℝ) :
    (circleRotationField (Circle.exp s) : EuclideanSpace ℝ (Fin 1)) = circleExpVelocity s := by
  have h := mfderiv_circleExp_mul_circleExp s 1
  have hfun : (fun t : ℝ => Circle.exp s * Circle.exp (1 * t)) =
      fun t : ℝ => Circle.exp s * Circle.exp t := by
    funext t
    rw [one_mul]
  rw [hfun, one_smul] at h
  exact h

/-- The angle parametrisation of the unit circle by its model vector space: the point with
coordinate `t` goes to `exp (i t)`. -/
def circleAngleMap (y : EuclideanSpace ℝ (Fin 1)) : Circle :=
  Circle.exp (y 0)

/-- The coordinate of the model vector space of the circle is differentiable. -/
theorem mdifferentiableAt_euclideanSpace_fin_one (y : EuclideanSpace ℝ (Fin 1)) :
    MDifferentiableAt (𝓡 1) 𝓘(ℝ, ℝ) (fun y : EuclideanSpace ℝ (Fin 1) => y 0) y :=
  ((EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).differentiableAt
    (x := y)).mdifferentiableAt

/-- The angle parametrisation of the circle is differentiable. -/
theorem mdifferentiableAt_circleAngleMap (y : EuclideanSpace ℝ (Fin 1)) :
    MDifferentiableAt (𝓡 1) (𝓡 1) circleAngleMap y :=
  (mdifferentiableAt_circleExp (y 0)).comp y (mdifferentiableAt_euclideanSpace_fin_one y)

/-- The differential of the angle parametrisation of the circle: the vector `w` goes to its
coordinate times the velocity of `t ↦ exp (i t)`. -/
theorem mfderiv_circleAngleMap (y w : EuclideanSpace ℝ (Fin 1)) :
    (mfderiv (𝓡 1) (𝓡 1) circleAngleMap y w : EuclideanSpace ℝ (Fin 1)) =
      w 0 • circleExpVelocity (y 0) := by
  have h := mfderiv_comp (I := 𝓡 1) (I' := 𝓘(ℝ, ℝ)) (I'' := 𝓡 1) y
    (g := Circle.exp) (f := fun y : EuclideanSpace ℝ (Fin 1) => y 0)
    (mdifferentiableAt_circleExp (y 0)) (mdifferentiableAt_euclideanSpace_fin_one y)
  have h2 : mfderiv (𝓡 1) 𝓘(ℝ, ℝ) (fun y : EuclideanSpace ℝ (Fin 1) => y 0) y =
      EuclideanSpace.proj (0 : Fin 1) := by
    rw [mfderiv_eq_fderiv]
    exact (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).fderiv
  have h3 : mfderiv (𝓡 1) (𝓡 1) circleAngleMap y =
      (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (y 0)).comp (EuclideanSpace.proj (0 : Fin 1)) := by
    rw [← h2]
    exact h
  rw [h3]
  exact mfderiv_circleExp_apply (y 0) (w 0)

/-- The coordinate of the model vector space of the circle carries its Lebesgue measure to that
of the real line. -/
theorem measurePreserving_euclideanSpace_fin_one :
    MeasurePreserving (fun y : EuclideanSpace ℝ (Fin 1) => y 0) volume volume :=
  (volume_preserving_funUnique (Fin 1) ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 1))

/-- **The rotation field measures angles.**  For the volume of the rotation field of the unit
circle, the image under `t ↦ exp (i t)` of a measurable set `A` of real numbers on which this
map is injective has the Lebesgue measure of `A`, provided the image is measurable and lies in
the domain of one stereographic chart. -/
theorem frameVolume_circleRotationField_image [MeasurableSpace Circle] [BorelSpace Circle]
    {A : Set ℝ} (hA : MeasurableSet A) (hinj : InjOn Circle.exp A) (x₀ : Circle)
    (hsub : Circle.exp '' A ⊆ (chartAt (EuclideanSpace ℝ (Fin 1)) x₀).source)
    (hm : MeasurableSet (Circle.exp '' A)) :
    frameVolume (I := 𝓡 1) (fun (_ : Fin 1) (z : Circle) => circleRotationField z)
      (Circle.exp '' A) = volume A := by
  set s : Set (EuclideanSpace ℝ (Fin 1)) := (fun y => y 0) ⁻¹' A with hs
  have himg : circleAngleMap '' s = Circle.exp '' A := by
    ext z
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨y 0, hy, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      refine ⟨EuclideanSpace.single 0 t, ?_, ?_⟩
      · show (EuclideanSpace.single (0 : Fin 1) t) 0 ∈ A
        simpa using ht
      · show Circle.exp ((EuclideanSpace.single (0 : Fin 1) t) 0) = Circle.exp t
        simp
  have hsm : MeasurableSet s := measurePreserving_euclideanSpace_fin_one.measurable hA
  have hV : ∀ t : ℝ, Function.Injective fun c : ℝ => c • circleExpVelocity t := fun t =>
    smul_left_injective ℝ (circleExpVelocity_ne_zero t)
  have key := frameVolume_image_of_mfderiv (I := 𝓡 1)
    (fun (_ : Fin 1) (z : Circle) => circleRotationField z)
    (fun i => (EuclideanSpace.basisFun (Fin 1) ℝ) i) (f := circleAngleMap) (s := s) x₀ hsm
    (himg ▸ hm) ?_ (himg ▸ hsub) (fun t _ => mdifferentiableAt_circleAngleMap t) ?_ ?_
  · rw [himg] at key
    rw [key, frameVolume_vectorSpace_const volume,
      (EuclideanSpace.basisFun (Fin 1) ℝ).volume_parallelepiped, inv_one, one_smul]
    exact measurePreserving_euclideanSpace_fin_one.measure_preimage hA.nullMeasurableSet
  · intro y hy y' hy' h
    have h0 : y 0 = y' 0 := hinj hy hy' h
    ext i
    rw [Subsingleton.elim i 0]
    exact h0
  · intro t _
    have hi : ∀ w w' : EuclideanSpace ℝ (Fin 1),
        (mfderiv (𝓡 1) (𝓡 1) circleAngleMap t w : EuclideanSpace ℝ (Fin 1)) =
          mfderiv (𝓡 1) (𝓡 1) circleAngleMap t w' → w = w' := by
      intro w w' h
      have h1 : w 0 • circleExpVelocity (t 0) = w' 0 • circleExpVelocity (t 0) := by
        rw [← mfderiv_circleAngleMap, ← mfderiv_circleAngleMap]
        exact h
      have h0 : w 0 = w' 0 := hV (t 0) h1
      ext i
      rw [Subsingleton.elim i 0]
      exact h0
    exact fun w w' h => hi w w' h
  · intro t _ i
    have h1 := mfderiv_circleAngleMap t ((EuclideanSpace.basisFun (Fin 1) ℝ) i)
    have h2 : ((EuclideanSpace.basisFun (Fin 1) ℝ) i) 0 = 1 := by
      rw [Subsingleton.elim i 0]
      simp
    rw [h2, one_smul] at h1
    exact (circleRotationField_circleExp (t 0)).trans h1.symm

/-- **The unit circle has length `2 π`.**  The volume measure of the rotation field of the unit
circle, a closed manifold with the two kinds of stereographic charts, has total mass `2 π`. -/
theorem frameVolume_circleRotationField_univ [MeasurableSpace Circle] [BorelSpace Circle] :
    frameVolume (I := 𝓡 1) (fun (_ : Fin 1) (z : Circle) => circleRotationField z) univ =
      ENNReal.ofReal (2 * π) := by
  have hπ := Real.pi_pos
  have hinj : InjOn Circle.exp (Ioc (-π) π) := Circle.exp_injOn_Ioc (by linarith)
  have h2 : Circle.exp '' {π} = {Circle.exp π} := image_singleton
  have hpt : frameVolume (I := 𝓡 1) (fun (_ : Fin 1) (z : Circle) => circleRotationField z)
      {Circle.exp π} = 0 := by
    have h := frameVolume_circleRotationField_image (A := {π}) (measurableSet_singleton π)
      (injOn_singleton _ _) (Circle.exp π)
      (by rw [h2]; exact singleton_subset_iff.2 (mem_chart_source _ _))
      (by rw [h2]; exact measurableSet_singleton _)
    rw [h2] at h
    rw [h, Real.volume_singleton]
  have h1 : Circle.exp '' Ioo (-π) π = {Circle.exp π}ᶜ := by
    ext z
    constructor
    · rintro ⟨t, ht, rfl⟩ heq
      exact ht.2.ne (hinj ⟨ht.1, ht.2.le⟩ ⟨by linarith, le_rfl⟩ heq)
    · intro hz
      refine ⟨Complex.arg (z : ℂ), ⟨Complex.neg_pi_lt_arg _,
        lt_of_le_of_ne (Complex.arg_le_pi _) fun h => hz ?_⟩, Circle.exp_arg z⟩
      rw [mem_singleton_iff, ← Circle.exp_arg z, h]
  have hrest : frameVolume (I := 𝓡 1)
      (fun (_ : Fin 1) (z : Circle) => circleRotationField z) {Circle.exp π}ᶜ =
      ENNReal.ofReal (2 * π) := by
    have h := frameVolume_circleRotationField_image (A := Ioo (-π) π) measurableSet_Ioo
      (hinj.mono Ioo_subset_Ioc_self) 1 ?_
      (by rw [h1]; exact (measurableSet_singleton _).compl)
    · rw [h1] at h
      rw [h, Real.volume_Ioo]
      congr 1
      ring
    · rw [h1]
      intro z hz
      rw [mem_chartAt_source_circle_iff]
      intro hneg
      apply hz
      rw [mem_singleton_iff]
      apply Circle.ext
      rw [hneg, Circle.coe_exp]
      simp
  rw [← measure_add_measure_compl (measurableSet_singleton (Circle.exp π)), hpt, hrest, zero_add]

end Manifold
