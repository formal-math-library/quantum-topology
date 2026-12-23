/-
The frame of a three-manifold in the coordinates of a linear tube.
-/
import Canon.Lemmas.SeibergWitten.VortexLine.Tube

/-!
# The frame in a linear tube

In the coordinates of a linear tube the frame consists of the fields `∂ₜ + A(t) z`, `1` and `i`, so
derivatives along the frame are those of functions on the product of a line and the plane, and the
structure functions are the coefficients of `A`.

## Main definitions

* `SeibergWitten.VortexLine.LinearTube.field`: the fields in the coordinates.
-/

open Complex Manifold
open scoped ComplexConjugate ContDiff Manifold Topology

noncomputable section

namespace SeibergWitten.VortexLine.LinearTube

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

section Coordinates

variable {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e} {p : ℝ × ℂ}

variable (T) in
/-- The frame in the coordinates of the tube. -/
def field (k : Fin 3) (p : ℝ × ℂ) : ℝ × ℂ :=
  ![(1, flow (T.rotation p.1) (T.shear p.1) p.2), (0, 1), (0, I)] k

theorem mfderiv_field (hp : ‖p.2‖ < T.radius) (k : Fin 3) :
    mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p (T.field k p) = e k (T p) := by
  fin_cases k
  exacts [T.mfderiv_line p hp, T.mfderiv_one p hp, T.mfderiv_I p hp]

theorem eventually_lt (hp : ‖p.2‖ < T.radius) : ∀ᶠ p' in 𝓝 p, ‖p'.2‖ < T.radius :=
  (isOpen_lt continuous_snd.norm continuous_const).mem_nhds hp

theorem contMDiffAt (hp : ‖p.2‖ < T.radius) : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ T p :=
  T.contMDiffOn.contMDiffAt (eventually_lt hp)

/-- **Derivatives along the frame** in the coordinates of the tube. -/
theorem frameDeriv_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (T p)) (hp : ‖p.2‖ < T.radius) (k : Fin 3) :
    frameDeriv e k f (T p) = fderiv ℝ (fun p => f (T p)) p (T.field k p) := by
  have h := mfderiv_comp p hf ((contMDiffAt hp).mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at h
  unfold frameDeriv
  rw [← mfderiv_field hp k]
  exact (congrArg (fun L : ℝ × ℂ →L[ℝ] V => L (T.field k p)) h).symm

/-- Functions that are constant in the tube have no derivative there. -/
theorem frameDeriv_eq_zero {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {f : Y → V} {c : V}
    (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) f (T p))
    (hc : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → f (T p) = c) (hp : ‖p.2‖ < T.radius) (k : Fin 3) :
    frameDeriv e k f (T p) = 0 := by
  have h : (fun p => f (T p)) =ᶠ[𝓝 p] fun _ => c := by
    filter_upwards [eventually_lt hp] with p' hp' using hc p' hp'
  rw [frameDeriv_apply hf hp, h.fderiv_eq, fderiv_const_apply]
  rfl

theorem contDiff_field (k : Fin 3) : ContDiff ℝ ∞ (T.field k) := by
  have h0 : ContDiff ℝ ∞ fun p : ℝ × ℂ => flow (T.rotation p.1) (T.shear p.1) p.2 := by
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (T.rotation p.1 : ℂ) :=
      ofRealCLM.contDiff.comp (T.contDiff_rotation.comp contDiff_fst)
    have h2 : ContDiff ℝ ∞ fun p : ℝ × ℂ => conj p.2 := conjCLE.contDiff.comp contDiff_snd
    exact ((contDiff_const.mul h1).mul contDiff_snd).add
      ((T.contDiff_shear.comp contDiff_fst).mul h2)
  fin_cases k
  exacts [contDiff_const.prodMk h0, contDiff_const, contDiff_const]

/-- The field `∂ₜ + A(t) z` is linear in `z`. -/
theorem fderiv_field_apply (p : ℝ × ℂ) (z : ℂ) :
    fderiv ℝ (T.field 0) p (0, z) = (0, flow (T.rotation p.1) (T.shear p.1) z) := by
  have h1 := ((contDiff_field (T := T) 0).differentiable
    (by simp) p).hasFDerivAt.comp_hasDerivAt_of_eq
    (0 : ℝ) (f := fun s : ℝ => p + s • ((0, z) : ℝ × ℂ))
    (((hasDerivAt_id (0 : ℝ)).smul_const _).const_add p) (by simp)
  have h2 : HasDerivAt (fun s : ℝ => T.field 0 p +
      s • ((0, flow (T.rotation p.1) (T.shear p.1) z) : ℝ × ℂ))
      ((1 : ℝ) • ((0, flow (T.rotation p.1) (T.shear p.1) z) : ℝ × ℂ)) 0 :=
    ((hasDerivAt_id (0 : ℝ)).smul_const _).const_add _
  rw [one_smul] at h1 h2
  refine h1.unique (h2.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_))
  refine Prod.ext ?_ ?_
  · simp [field]
  · simp [field, flow]
    ring

end Coordinates

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} {T : LinearTube e} {p : ℝ × ℂ}

include he in
theorem isInvertible_mfderiv (hp : ‖p.2‖ < T.radius) :
    (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p).IsInvertible := by
  set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p with hL
  have hs : Function.Surjective L := by
    refine (LinearMap.range_eq_top (f := L.toLinearMap)).1 (top_le_iff.1 ?_)
    refine (he.toBasisAt (Set.mem_univ (T p))).span_eq.ge.trans (Submodule.span_le.2 ?_)
    rintro _ ⟨k, rfl⟩
    exact ⟨T.field k p, (mfderiv_field hp k).trans
      (IsLocalFrameOn.toBasisAt_coe he (Set.mem_univ _) k).symm⟩
  have hd : Module.finrank ℝ (ℝ × ℂ) = Module.finrank ℝ (EuclideanSpace ℝ (Fin 3)) := by
    simp
  have hi : Function.Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := L.toLinearMap) hd).2 hs
  exact ⟨(LinearEquiv.ofBijective L.toLinearMap ⟨hi, hs⟩).toContinuousLinearEquiv, rfl⟩

/-- **The structure functions** of the frame are the coefficients of brackets in the
coordinates. -/
theorem structureFunction_eq (hp : ‖p.2‖ < T.radius) (i j k : Fin 3) :
    structureFunction he i j k (T p) = he.coeff k (T p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p
      (VectorField.lieBracket (E := ℝ × ℂ) ℝ (T.field i) (T.field j) p)) := by
  have hpull : ∀ m, VectorField.mpullback 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (e m) =ᶠ[𝓝 p] T.field m :=
    fun m => by
      filter_upwards [eventually_lt hp] with p' hp'
      rw [VectorField.mpullback_apply, ← mfderiv_field hp' m]
      exact (isInvertible_mfderiv (he := he) hp').inverse_apply_self _
  have hd : ∀ m, MDifferentiableAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)))
      (fun y => (⟨y, e m y⟩ : TangentBundle (𝓡 3) Y)) (T p) := fun m =>
    ((he.contMDiffAt isOpen_univ (Set.mem_univ _) m).mdifferentiableAt (by simp))
  have : IsManifold (𝓡 3) (minSmoothness ℝ 2) Y := by
    rw [minSmoothness_of_isRCLikeNormedField]
    exact IsManifold.of_le (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h := VectorField.mpullback_mlieBracket (hd i) (hd j) (contMDiffAt hp)
    (by rw [minSmoothness_of_isRCLikeNormedField]; exact WithTop.coe_le_coe.2 le_top)
  rw [(hpull i).mlieBracket_vectorField_eq (hpull j), VectorField.mpullback_apply] at h
  have h' : VectorField.mlieBracket 𝓘(ℝ, ℝ × ℂ) (T.field i) (T.field j) p =
      VectorField.lieBracket (E := ℝ × ℂ) ℝ (T.field i) (T.field j) p :=
    (congrFun (VectorField.mlieBracketWithin_eq_lieBracketWithin (𝕜 := ℝ)
      (V := T.field i) (W := T.field j) (s := Set.univ)) p).trans
        (congrFun (VectorField.lieBracketWithin_univ (𝕜 := ℝ) (E := ℝ × ℂ)) p)
  rw [← h', ← h, structureFunction, (isInvertible_mfderiv (he := he) hp).self_apply_inverse]

theorem coeff_mfderiv (hp : ‖p.2‖ < T.radius) (z : ℂ) (k : Fin 3) :
    he.coeff k (T p) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p ((0, z) : ℝ × ℂ)) = ![0, z.re, z.im] k := by
  have h : mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p ((0, z) : ℝ × ℂ) =
      z.re • e 1 (T p) + z.im • e 2 (T p) := by
    rw [← mfderiv_field hp 1, ← mfderiv_field hp 2]
    set L : ℝ × ℂ →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T p
    change L (0, z) = z.re • L (0, 1) + z.im • L (0, I)
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    refine Prod.ext (by simp) (Complex.ext (by simp) (by simp))
  rw [h, map_add, map_smul, map_smul, he.coeff_self (Set.mem_univ _),
    he.coeff_self (Set.mem_univ _)]
  fin_cases k <;> simp

/-- The structure functions in terms of the linear vector field. -/
theorem structureFunction_apply (hp : ‖p.2‖ < T.radius) (i j k : Fin 3) :
    structureFunction he i j k (T p) =
      ![0, (![![0, -flow (T.rotation p.1) (T.shear p.1) 1, -flow (T.rotation p.1) (T.shear p.1) I],
          ![flow (T.rotation p.1) (T.shear p.1) 1, 0, 0],
          ![flow (T.rotation p.1) (T.shear p.1) I, 0, 0]] i j).re,
        (![![0, -flow (T.rotation p.1) (T.shear p.1) 1, -flow (T.rotation p.1) (T.shear p.1) I],
          ![flow (T.rotation p.1) (T.shear p.1) 1, 0, 0],
          ![flow (T.rotation p.1) (T.shear p.1) I, 0, 0]] i j).im] k := by
  rw [structureFunction_eq hp, ← coeff_mfderiv (he := he) hp]
  congr 2
  have h1 : fderiv ℝ (T.field 1) p = 0 := fderiv_const_apply _
  have h2 : fderiv ℝ (T.field 2) p = 0 := fderiv_const_apply _
  have h3 : fderiv ℝ (T.field 0) p (T.field 1 p) = _ := fderiv_field_apply p 1
  have h4 : fderiv ℝ (T.field 0) p (T.field 2 p) = _ := fderiv_field_apply p I
  rw [VectorField.lieBracket]
  fin_cases i <;> fin_cases j <;> refine Prod.ext ?_ ?_ <;> simp [h1, h2, h3, h4]

end SeibergWitten.VortexLine.LinearTube
