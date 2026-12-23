/-
Fields with the direction of the field of the necks on the collars of the seams.
-/
import Canon.Lemmas.SeibergWitten.ConjugationHomologous
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndExtension
import Canon.Lemmas.SeibergWitten.Cylinder.AdaptedData.EndFrame
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Horizontal
import Canon.Lemmas.SeibergWitten.FrameTransport.Path
import Canon.Lemmas.SeibergWitten.TorsionSide.GeometricSystem.Classes
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamLift
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Cap.SeamMap
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.CutDatum.Identification

/-!
# Fields with given direction on the seams

When the degree of a field against the map dual to a seam is zero, so is the area which its
direction pulls back to the torus of the seam, and near the seam the direction lifts to the unit
quaternions with the periods of the seam.  The quotient of the lifts of two directions, read on
the middle torus, misses a quaternion, so it extends to the manifold.  Hence a field without
zeros of degree zero against all seams is homologous to one with the direction of the field of
the necks on the collars.

## Main results

* `SeibergWitten.TorsionSide.TorusCut.exists_seam_lift`: **lifts along a seam**.
* `SeibergWitten.TorsionSide.TorusCut.Neck.integral_seamTurn_direction`: the field of the necks
  has no area along the seams.
* `SeibergWitten.TorsionSide.TorusCut.Neck.exists_homologous_direction_eq`: **the field**.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Function Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.TorsionSide.TorusCut

open Cylinder

variable {M : TorusManifold} {ι : Type} {P : ι → TorusManifold} {C : TorusCut M P}
  {n : ι → ℕ} {b : ∀ a, Basis (Fin (n a)) ℤ (P a).H} {d : ∀ a, (P a).Data (b a)} {r : ℝ}

/-- The angle of the map dual to a seam, in turns. -/
private def turnAngle (t : ℝ) : ℝ :=
  Real.smoothTransition (4 * t + 1 / 2)

private theorem contDiff_turnAngle : ContDiff ℝ ∞ turnAngle :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).add contDiff_const)

private theorem turnAngle_of_le {t : ℝ} (ht : t ≤ -1 / 8) : turnAngle t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

private theorem turnAngle_of_ge {t : ℝ} (ht : 1 / 8 ≤ t) : turnAngle t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- Off the middle of its collar the map dual to a seam is one. -/
theorem seamTurn_eq_one {k : Fin C.numSeams} {z : M.carrier}
    (hz : z ∉ C.seamCollar d k '' {y | |y 2| ≤ 1 / 8}) : C.seamTurn d k z = 1 := by
  by_cases hz' : z ∈ C.seamCollar d k '' slab 1
  · obtain ⟨y, hy, rfl⟩ := hz'
    rw [C.seamTurn_seamCollar d k hy]
    have hy8 : 1 / 8 < |y 2| := not_le.1 fun hle => hz ⟨y, hle, rfl⟩
    rcases lt_abs.1 hy8 with hy8 | hy8
    · rw [Real.smoothTransition.one_of_one_le (by linarith)]
      simp
    · rw [Real.smoothTransition.zero_of_nonpos (by linarith)]
      simp
  · exact collarExtend_of_notMem _ _ hz'

/-- Along an adapted frame the pairing of the map dual to a seam with the area form of a map is
the area in the coordinates of the collar. -/
private theorem sum_angularForm_mul_areaComponent {e : Fin 3 → M.Field} {k : Fin C.numSeams}
    {φ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hA : IsAdaptedFrame (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 e φ) {y : Fin 3 → ℝ}
    (hy : y ∈ slab 1) {m : M.carrier → Fin 3 → ℝ}
    (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m) :
    ∑ i, angularForm (𝓡 3) (C.seamTurn d k) (C.seamCollar d k y)
          (fun _ => e i (C.seamCollar d k y)) *
        areaComponent e m (i + 1) (i + 2) (C.seamCollar d k y) =
      deriv turnAngle (y 2) * (m (C.seamCollar d k y) ⬝ᵥ
        (fderiv ℝ (m ∘ C.seamCollar d k) y (Pi.single 0 1) ⨯₃
          fderiv ℝ (m ∘ C.seamCollar d k) y (Pi.single 1 1))) := by
  have hΦ : IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 :=
    IsMatched.isTorusCollar_seamCollar k 1
  set Φ := C.seamCollar d k
  set g : (Fin 3 → ℝ) → ℝ := fun z => turnAngle (z 2)
  set R := axisRotation (φ y)
  have hp : HasFDerivAt (fun z : Fin 3 → ℝ => z 2)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) y := hasFDerivAt_apply 2 y
  have hgd : HasFDerivAt g (deriv turnAngle (y 2) •
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)) y :=
    ((contDiff_turnAngle.differentiable (by simp)) (y 2)).hasDerivAt.comp_hasFDerivAt
      (f := fun z : Fin 3 → ℝ => z 2) y hp
  have hη : ∀ i, angularForm (𝓡 3) (C.seamTurn d k) (Φ y) (fun _ => e i (Φ y)) =
      deriv turnAngle (y 2) * R i 2 := fun i => by
    have hev : (C.seamTurn d k ∘ Φ) =ᶠ[𝓝 y]
        fun z => Complex.exp (2 * Real.pi * g z * Complex.I) := by
      filter_upwards [(isOpen_slab 1).mem_nhds hy] with z hz
      simp [Φ, g, turnAngle, C.seamTurn_seamCollar d k hz]
    have hcongr : angularForm 𝓘(ℝ, Fin 3 → ℝ) (C.seamTurn d k ∘ Φ) y =
        angularForm 𝓘(ℝ, Fin 3 → ℝ) (fun z => Complex.exp (2 * Real.pi * g z * Complex.I)) y := by
      unfold Manifold.angularForm
      rw [hev.mfderiv_eq, hev.self_of_nhds]
    set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv 𝓘(ℝ, Fin 3 → ℝ) (𝓡 3) Φ y
    have hei : (e i (Φ y) : EuclideanSpace ℝ (Fin 3)) = D (R i) := by
      rw [pi_eq_sum_univ' (R i), map_sum]
      simp only [map_smul]
      exact hA.apply_eq y hy i
    have e1 := CircleLattice.angularForm_comp_mfderiv
      ((C.contMDiff_seamTurn d k).mdifferentiableAt (by simp))
      ((hΦ.contMDiffAt hy).mdifferentiableAt (by simp)) (R i : Fin 3 → ℝ)
    rw [hcongr, Manifold.angularForm_exp_apply 𝓘(ℝ, Fin 3 → ℝ) (g := g)
      hgd.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hgd.fderiv] at e1
    refine Eq.trans ?_ e1
    congr 1
    funext z
    fin_cases z
    exact hei
  simp only [areaComponent, hA.frameDeriv_apply hΦ hy (hm.mdifferentiableAt (by simp)), hη, R]
  simp [Fin.sum_univ_three, axisRotation_eq, cross_apply, dotProduct]
  left
  linear_combination (norm := (simp only [cross_apply, dotProduct, Fin.sum_univ_three,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring))
    (m (Φ y) ⬝ᵥ (fderiv ℝ (m ∘ Φ) y (Pi.single 0 1) ⨯₃
      fderiv ℝ (m ∘ Φ) y (Pi.single 1 1))) * Real.cos_sq_add_sin_sq (φ y)

/-- **Lifts along a seam.**  A smooth unit map whose area against the map dual to a seam
integrates to zero is conjugate to the first unit near the seam by a map to the unit quaternions
with the periods of the seam. -/
theorem exists_seam_lift [CompactSpace M.carrier] {e : Fin 3 → M.Field}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {k : Fin C.numSeams}
    {φ : (Fin 3 → ℝ) →L[ℝ] ℝ}
    (hA : IsAdaptedFrame (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 e φ)
    {m : M.carrier → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ)) ∞ m)
    (hm1 : ∀ x, m x ⬝ᵥ m x = 1) [MeasurableSpace M.carrier] [BorelSpace M.carrier]
    (h0 : ∫ x, ∑ i, angularForm (𝓡 3) (C.seamTurn d k) x (fun _ => e i x) *
      areaComponent e m (i + 1) (i + 2) x ∂frameVolume e = 0) :
    ∃ g : (Fin 3 → ℝ) → ℍ[ℝ], ContDiff ℝ ∞ g ∧ (∀ y, ∀ l ∈ C.seamPeriods d k, g (y + l) = g y) ∧
      ∀ y, normSq (g y) = 1 ∧ (|y 2| ≤ 1 →
        imQ (m (C.seamCollar d k y)) = star (g y) * imQ (Pi.single 0 1) * g y) := by
  classical
  set Φ := C.seamCollar d k
  set L := C.seamPeriods d k
  have hΦ : ∀ ℓ, IsTorusCollar (𝓡 3) Φ L ℓ := IsMatched.isTorusCollar_seamCollar k
  have hsm : ∀ y, ContMDiffAt 𝓘(ℝ, (Fin 3 → ℝ)) (𝓡 3) ∞ Φ y := fun y =>
    (hΦ _).contMDiffAt (mem_slab_abs_add_one y)
  obtain ⟨β, hβ, hL⟩ := (hΦ 1).exists_basis
  have hβL : ∀ a, β a ∈ L := fun a => (hL _).2 ⟨Pi.single a 1, by fin_cases a <;> simp⟩
  obtain ⟨T, hT0, hT1, hT2, hTy, hTdet⟩ := exists_planeEquiv (β 0) (β 1)
    ((hΦ 1).horizontal _ (hβL 0)) ((hΦ 1).horizontal _ (hβL 1)) hβ
  have hTexp : ∀ z, T z = z 0 • β 0 + z 1 • β 1 + z 2 • Pi.single 2 1 := fun z => by
    conv_lhs => rw [pi_eq_sum_univ' z]
    simp [Fin.sum_univ_three, hT0, hT1, hT2]
  have hper : ∀ y, ∀ l ∈ L, Φ (y + l) = Φ y := fun y l hl =>
    (hΦ _).apply_add hl (mem_slab_abs_add_one y)
  set F : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => m (Φ y) with hFdef
  have hF : ContDiff ℝ ∞ F :=
    contMDiff_iff_contDiff.1 (fun y => (hm _).comp y (hsm y))
  -- the integrand
  set κ : Fin 3 → M.carrier → ℝ := fun i => areaComponent e m (i + 1) (i + 2)
  set θ := C.seamTurn d k
  set G : M.carrier → ℝ := fun x => ∑ i, angularForm (𝓡 3) θ x (fun _ => e i x) * κ i x with hG
  have hGc : Continuous G := continuous_finsetSum _ fun i _ =>
    (contMDiff_angularForm_frame he (C.contMDiff_seamTurn d k) i).continuous.mul
      (contMDiff_areaComponent he hm _ _).continuous
  set shift : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => T z - (1 / 2 : ℝ) • Pi.single 2 1 with hshift
  have hsh2 : ∀ z, shift z 2 = z 2 - 1 / 2 := fun z => by simp [hshift, hTy]
  set s : Set (Fin 3 → ℝ) := shift '' cube 3
  have hsmeas : MeasurableSet s := by
    rw [show s = (Homeomorph.addRight (-((1 / 2 : ℝ) • (Pi.single 2 1 : Fin 3 → ℝ)))) ''
      (T '' cube 3) by simp [s, hshift, image_image, sub_eq_add_neg]]
    exact (Homeomorph.addRight _).measurableEmbedding.measurableSet_image.2
      (T.toHomeomorph.measurableEmbedding.measurableSet_image.2 (measurableSet_cube 3))
  have hsO : s ⊆ slab 1 := by
    rintro _ ⟨z, hz, rfl⟩
    have := hz 2 (mem_univ _)
    rw [mem_slab, hsh2, abs_lt]
    constructor <;> linarith [this.1, this.2]
  have hinj : InjOn Φ s := by
    rintro _ ⟨z, hz, rfl⟩ _ ⟨z', hz', rfl⟩ e
    obtain ⟨c, hc⟩ := (hL _).1 (sub_mem_periods hΦ e)
    rw [hshift, sub_sub_sub_cancel_right, ← map_sub] at hc
    have hd : z' - z = ![(c 0 : ℝ), c 1, 0] := T.injective (by rw [hc, hTexp]; simp)
    have hint : ∀ (a : Fin 3) (c : ℤ), z' a - z a = c → z' a = z a := fun a c hc => by
      have h1 := hz a (mem_univ _)
      have h2 := hz' a (mem_univ _)
      have : |(c : ℝ)| < 1 := by
        rw [← hc, abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      rw [← Int.cast_abs] at this
      have hc0 : c = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast this)
      rw [hc0] at hc
      simpa [sub_eq_zero] using hc
    refine congrArg shift (funext fun a => (hint a (![c 0, c 1, 0] a) ?_).symm)
    have := congrFun hd a
    fin_cases a <;> simpa using this
  have hzero : ∀ y ∈ slab 1, 1 / 8 < |y 2| → G (Φ y) = 0 := fun y hy hy8 => by
    simp only [hG, κ, θ, Φ, sum_angularForm_mul_areaComponent hA hy hm]
    refine mul_eq_zero_of_left ?_ _
    rcases lt_abs.1 hy8 with hy8 | hy8
    · rw [EventuallyEq.deriv_eq (f := fun _ => (1 : ℝ)), deriv_const]
      filter_upwards [lt_mem_nhds hy8] with t ht using turnAngle_of_ge ht.le
    · rw [EventuallyEq.deriv_eq (f := fun _ => (0 : ℝ)), deriv_const]
      filter_upwards [gt_mem_nhds (show y 2 < -1 / 8 by linarith)] with t ht using
        turnAngle_of_le ht.le
  have hout : ∀ x ∉ Φ '' s, G x = 0 := fun x hx => by
    by_cases hx' : x ∈ Φ '' slab 1
    · obtain ⟨y, hy, rfl⟩ := hx'
      refine hzero y hy (not_le.1 fun hle => hx ?_)
      set z := T.symm (y + (1 / 2 : ℝ) • Pi.single 2 1) with hz
      have hyz : y = shift z := by simp [hshift, hz]
      have hz2 : z 2 = y 2 + 1 / 2 := by rw [hyz, hsh2]; ring
      refine ⟨shift ![Int.fract (z 0), Int.fract (z 1), z 2], ⟨_, fun a _ => ?_, rfl⟩, ?_⟩
      · fin_cases a
        · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        · exact ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩
        · obtain ⟨h1, h2⟩ := abs_le.1 hle
          exact ⟨by show (0 : ℝ) ≤ z 2; linarith, by show z 2 < 1; linarith⟩
      · rw [← hper y _ ((hL ((-⌊z 0⌋ : ℝ) • β 0 + (-⌊z 1⌋ : ℝ) • β 1)).2
          ⟨![-⌊z 0⌋, -⌊z 1⌋], by simp⟩)]
        congr 1
        simp only [hyz, hshift]
        rw [hTexp, hTexp z]
        simp [← Int.self_sub_floor, sub_smul]
        abel
    · have hev : θ =ᶠ[𝓝 x] fun _ => 1 := by
        filter_upwards [((hΦ 1).isClosed_core
            (show (1 / 8 : ℝ) < 1 by norm_num)).isOpen_compl.mem_nhds
          fun hm' => hx' (image_mono (fun y hy => by
            simp only [mem_slab]; linarith [show |y 2| ≤ 1 / 8 from hy]) hm')] with z hz
        exact seamTurn_eq_one hz
      refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _
      unfold Manifold.angularForm
      rw [hev.mfderiv_eq, mfderiv_const]
      show (2 * Real.pi)⁻¹ * (starRingEnd ℂ _ * (0 : ℂ)).im = 0
      simp
  -- the coordinates
  let A : M.carrier → Matrix (Fin 3) (Fin 3) ℝ := fun x =>
    if hx : ∃ y, Φ y = x then (axisRotation (φ hx.choose))ᵀ else 1
  have hAy : ∀ y, A (Φ y) = (axisRotation (φ y))ᵀ := fun y => by
    have hx : ∃ z, Φ z = Φ y := ⟨y, rfl⟩
    obtain ⟨c, hc⟩ := hA.angle_period _ (sub_mem_periods hΦ hx.choose_spec)
    simp only [A, dif_pos hx]
    rw [map_sub, sub_eq_iff_eq_add] at hc
    rw [hc, add_comm, axisRotation_add_int_mul_two_pi]
  have hAdet : ∀ x, |(A x).det| = 1 := fun x => by
    by_cases hx : ∃ y, Φ y = x
    · obtain ⟨y, rfl⟩ := hx
      simp [hAy, axisRotation_eq, Matrix.det_fin_three, ← sq]
    · simp [A, dif_neg hx]
  have hcoord : ∀ y ∈ slab 1, ∀ a,
      mfderiv 𝓘(ℝ, (Fin 3 → ℝ)) (𝓡 3) Φ y (Pi.single a 1) = ∑ j, A (Φ y) a j • e j (Φ y) := by
    intro y hy a
    rw [hAy]
    set D : (Fin 3 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv 𝓘(ℝ, (Fin 3 → ℝ)) (𝓡 3) Φ y
    have hx := Real.cos_sq_add_sin_sq (φ y)
    have key : ∀ (v : Fin 3 → EuclideanSpace ℝ (Fin 3)) (a : Fin 3), v a =
        ∑ j, axisRotation (φ y) j a • ∑ l, axisRotation (φ y) j l • v l := fun v a => by
      simp only [Fin.sum_univ_three, axisRotation_eq]
      fin_cases a <;> simp [smul_add, smul_smul]
      · match_scalars <;> first | ring1 | linear_combination -hx
      · match_scalars <;> first | ring1 | linear_combination -hx
    have h1 : D (Pi.single a 1) = ∑ j, axisRotation (φ y) j a •
        (e j (Φ y) : EuclideanSpace ℝ (Fin 3)) :=
      (key (fun l => D (Pi.single l 1)) a).trans (Finset.sum_congr rfl fun j _ =>
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => axisRotation (φ y) j a • v)
          (hA.apply_eq y hy j).symm)
    exact h1
  have hshd : ∀ z, HasFDerivAt shift (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)) z := fun z =>
    (T.hasFDerivAt (x := z)).sub_const _
  have hint : |(T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).det| * ∫ z in cube 3, G (Φ (shift z)) = 0 := by
    rw [← integral_const_mul, ← h0]
    change _ = ∫ x, G x ∂frameVolume e
    rw [
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Φ '' s) hout,
      Manifold.setIntegral_image_of_coordinateMap he (isOpen_slab 1)
        (fun y _ => (hsm y).mdifferentiableAt (by simp)) hAdet hcoord hsmeas hsO hinj
        hGc.aestronglyMeasurable,
      integral_image_eq_integral_abs_det_fderiv_smul volume (measurableSet_cube 3)
        (fun z _ => (hshd z).hasFDerivWithinAt)
        (fun z _ z' _ hzz => T.injective (sub_left_inj.1 hzz))]
    rfl
  have hdetT : |(T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).det| ≠ 0 := by
    rw [show (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ)).det = _ from hTdet]
    exact abs_ne_zero.2 hβ
  -- the periodic map
  set u : (Fin 3 → ℝ) → Fin 3 → ℝ := fun z => F (shift z) with hudef
  have hu : ContDiff ℝ ∞ u := hF.comp (T.contDiff.sub contDiff_const)
  have hup : ∀ a : Fin 2, ∀ c : Fin 3, T (Pi.single c 1) = β a → Periodic u (Pi.single c 1) :=
    fun a c hc z => by
      simp only [hudef, hFdef, hshift, map_add, hc, add_sub_right_comm, hper _ _ (hβL a)]
  have hud : ∀ z w, fderiv ℝ u z w = fderiv ℝ F (shift z) (T w) := fun z w => by
    have e : HasFDerivAt u ((fderiv ℝ F (shift z)).comp (T : (Fin 3 → ℝ) →L[ℝ] (Fin 3 → ℝ))) z :=
      ((hF.differentiable (by simp)) (shift z)).hasFDerivAt.comp z (hshd z)
    rw [e.fderiv]
    rfl
  have hpt : ∀ z ∈ cube 3,
      u z ⬝ᵥ (fderiv ℝ u z (Pi.single 0 1) ⨯₃ fderiv ℝ u z (Pi.single 1 1)) *
          deriv turnAngle (z 2 - 1 / 2) =
        (β 0 0 * β 1 1 - β 0 1 * β 1 0) * G (Φ (shift z)) := fun z hz => by
    have hexp : ∀ a, β a = β a 0 • Pi.single 0 1 + β a 1 • Pi.single 1 1 := fun a => by
      funext j
      fin_cases j <;> simp [(hΦ 1).horizontal _ (hβL a)]
    rw [hG]
    simp only [κ, θ, Φ, sum_angularForm_mul_areaComponent hA (hsO (mem_image_of_mem shift hz)) hm,
      hsh2, hud, hT0, hT1]
    rw [hexp 0, hexp 1]
    simp only [hudef, hFdef, map_add, map_smul, comp_def, Φ]
    simp [cross_apply, dotProduct, Fin.sum_univ_three]
    ring
  obtain ⟨g, hg, hg0, hg1, hgc⟩ := exists_periodic_lift hu (fun z => hm1 _) (hup 0 0 hT0)
    (hup 1 1 hT1) ((contDiff_turnAngle.continuous_deriv (by simp)).comp
      (continuous_id.sub (continuous_const (y := (1 / 2 : ℝ)))))
    (by
      simp only [Function.comp_apply, id, Pi.sub_apply]
      rw [intervalIntegral.integral_comp_sub_right (deriv turnAngle) (1 / 2 : ℝ),
        intervalIntegral.integral_deriv_eq_sub
          (fun t _ => (contDiff_turnAngle.differentiable (by simp)) t)
          ((contDiff_turnAngle.continuous_deriv (by simp)).intervalIntegrable _ _),
        turnAngle_of_ge (by norm_num), turnAngle_of_le (by norm_num)]
      norm_num)
    (by
      simp only [Function.comp_apply, id, Pi.sub_apply]
      rw [setIntegral_congr_fun (measurableSet_cube 3) hpt, integral_const_mul,
        (mul_eq_zero.1 hint).resolve_left hdetT, mul_zero])
  refine ⟨fun y => g (T.symm (y + (1 / 2 : ℝ) • Pi.single 2 1)),
    hg.comp (T.symm.contDiff.comp (contDiff_id.add contDiff_const)), fun y l hl => ?_,
    fun y => ⟨(hgc _).1, fun hy => ?_⟩⟩
  · obtain ⟨c, rfl⟩ := (hL l).1 hl
    show g (T.symm _) = g (T.symm _)
    rw [add_right_comm, ← hT0, ← hT1, ← map_smul, ← map_smul, ← map_add, map_add,
      T.symm_apply_apply, ← add_assoc, Int.cast_smul_eq_zsmul, Int.cast_smul_eq_zsmul]
    rw [(hg1.zsmul (c 1)) _, (hg0.zsmul (c 0)) _]
  · set z := T.symm (y + (1 / 2 : ℝ) • Pi.single 2 1) with hz
    have hyz : shift z = y := by simp [hshift, hz]
    have e := (hgc z).2 (by
      rw [show z 2 = y 2 + 1 / 2 by rw [← hyz, hsh2]; ring]
      obtain ⟨h1, h2⟩ := abs_le.1 hy
      rw [abs_le]
      constructor <;> linarith)
    simp only [hudef, hFdef] at e
    rw [hyz] at e
    exact e

/-- **A map on the collars of the seams extends to the manifold** when, far across, it is one
quaternion. -/
theorem IsMatched.exists_extension_seams (h : C.IsMatched d r) [CompactSpace M.carrier] {q : ℍ[ℝ]}
    {f : Fin C.numSeams → (Fin 3 → ℝ) → ℍ[ℝ]} (hf : ∀ k, ContDiff ℝ ∞ (f k))
    (hfL : ∀ k y, ∀ l ∈ C.seamPeriods d k, f k (y + l) = f k y)
    (hfar : ∀ k (y : Fin 3 → ℝ), 2 ≤ |y 2| → f k y = q) (s : Finset (Fin C.numSeams)) :
    ∃ g : M.carrier → ℍ[ℝ], ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧
      (∀ k ∈ s, ∀ y ∈ slab 3, g (C.seamCollar d k y) = f k y) ∧
      ∀ x, (∀ k ∈ s, x ∉ C.seamCollar d k '' slab 3) → g x = q := by
  classical
  induction s using Finset.induction with
  | empty => exact ⟨fun _ => q, contMDiff_const, by simp, fun _ _ => rfl⟩
  | insert k s hk ih =>
    obtain ⟨g, hg, hgs, hgq⟩ := ih
    have hΦ : IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 3 :=
      isTorusCollar_seamCollar k 3
    have hoff : ∀ y, ∀ l ∈ s, C.seamCollar d k y ∉ C.seamCollar d l '' slab 3 :=
      fun y l hl hm => hk (by
        obtain ⟨z, -, e⟩ := hm
        rwa [h.eq_of_seamCollar_eq e.symm])
    refine ⟨collarExtend (C.seamCollar d k) 3 g (f k),
      hΦ.contMDiff_collarExtend hg (fun y _ => hfL k y) (fun y _ => (hf k).contDiffAt)
        (show (2 : ℝ) < 3 by norm_num)
        fun y _ hy => by rw [hfar k y hy.le, hgq _ (hoff y)],
      fun l hl y hy => ?_, fun x hx => ?_⟩
    · rcases Finset.mem_insert.1 hl with rfl | hl
      · exact hΦ.collarExtend_apply (fun z _ => hfL l z) hy
      · rw [collarExtend_of_notMem _ _ fun hm => ?_, hgs l hl y hy]
        obtain ⟨z, -, e⟩ := hm
        exact hk (by rwa [h.eq_of_seamCollar_eq e])
    · rw [collarExtend_of_notMem _ _ (hx k (Finset.mem_insert_self k s)),
        hgq x fun l hl => hx l (Finset.mem_insert_of_mem hl)]

/-- The field of the necks has no area along the seams. -/
theorem Neck.integral_seamTurn_direction [MeasurableSpace M.carrier] [BorelSpace M.carrier]
    (N : C.Neck d) (k : Fin C.numSeams) :
    ∫ x, ∑ i, angularForm (𝓡 3) (C.seamTurn d k) x (fun _ => N.frame i x) *
      areaComponent N.frame (direction N.isFrame N.field) (i + 1) (i + 2) x
        ∂frameVolume N.frame = 0 := by
  refine integral_eq_zero_of_ae (Eventually.of_forall fun x => ?_)
  by_cases hx : x ∈ C.seamCollar d k '' slab 1
  · have hU : x ∈ C.seamRegion d 1 := mem_iUnion.2 ⟨k, hx⟩
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ ?_
    refine areaComponent_eq_zero_of_horizontal ((N.contMDiff_direction x).mdifferentiableAt
      (by simp)) ?_ _ _
    filter_upwards [(IsMatched.isOpen_seamRegion 1).mem_nhds hU] with z hz
    exact N.isRotatedFlatRegion.direction_two z hz
  · have hev : C.seamTurn d k =ᶠ[𝓝 x] fun _ => 1 := by
      have hΦ : IsTorusCollar (𝓡 3) (C.seamCollar d k) (C.seamPeriods d k) 1 :=
        IsMatched.isTorusCollar_seamCollar k 1
      filter_upwards [(hΦ.isClosed_core (show (1 / 8 : ℝ) < 1 by norm_num)).isOpen_compl.mem_nhds
        fun hm => hx (image_mono (fun y hy => by
          simp only [mem_slab]; linarith [show |y 2| ≤ 1 / 8 from hy]) hm)] with z hz
      exact seamTurn_eq_one hz
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_left ?_ _
    unfold Manifold.angularForm
    rw [hev.mfderiv_eq, mfderiv_const]
    show (2 * Real.pi)⁻¹ * (starRingEnd ℂ _ * (0 : ℂ)).im = 0
    simp

/-- **A field without zeros of degree zero against the seams is homologous to one with the
direction of the field of the necks on the collars**, the directions being conjugate. -/
theorem Neck.exists_homologous_direction_eq [CompactSpace M.carrier] (N : C.Neck d)
    (h : C.IsMatched d r) {v : M.Field}
    (hv : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, v x⟩ : TangentBundle (𝓡 3) M.carrier))
    (hv0 : ∀ x, v x ≠ 0)
    (hdeg : ∀ k, IsTuraevClass.degree M.orientation N.isFrame (C.seamTurn d k) v = 0) :
    ∃ (w : M.Field) (g : M.carrier → ℍ[ℝ]),
      (ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M.carrier)) ∧
      (∀ x, w x ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g ∧ (∀ x, normSq (g x) = 1) ∧
      (∀ x, imQ (direction N.isFrame w x) =
        star (g x) * imQ (direction N.isFrame v x) * g x) ∧
      SmoothEulerStructure.Homologous (𝓡 3) w v ∧
      ∀ x ∈ C.seamRegion d 1, direction N.isFrame w x = direction N.isFrame N.field x := by
  classical
  set nv := direction N.isFrame v
  set nu := direction N.isFrame N.field
  have hnv : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ)) ∞ nv :=
    SeibergWitten.contMDiff_direction _ _ hv hv0
  have hnv1 : ∀ x, nv x ⬝ᵥ nv x = 1 := fun x => dotProduct_direction_self _ _ (hv0 x)
  have hnu1 : ∀ x, nu x ⬝ᵥ nu x = 1 := fun x => by
    simpa [nu, dotProduct, sq] using N.sum_direction_sq x
  borelize M.carrier
  choose gv hgv hgvL hgvc using fun k =>
    exists_seam_lift N.isFrame (N.isAdaptedFrame k) hnv hnv1 (by
      have e := degree_eq_integral_of_horizontal M.orientation N.isFrame N.orientation_eq N.isFrame
        (C.contMDiff_seamTurn d k) hv hv0 isCompact_univ fun x hx => absurd (mem_univ x) hx
      rw [hdeg k, eq_comm, mul_eq_zero] at e
      exact e.resolve_left (by positivity))
  choose gu hgu hguL hguc using fun k =>
    exists_seam_lift N.isFrame (N.isAdaptedFrame k) N.contMDiff_direction hnu1
      (N.integral_seamTurn_direction k)
  -- the quotient of the lifts, constant across outside the slab of width three halves
  let χ : ContDiffBump (0 : ℝ) := ⟨1, 3 / 2, by norm_num, by norm_num⟩
  let ψ : ContDiffBump (0 : ℝ) := ⟨3 / 2, 2, by norm_num, by norm_num⟩
  set c : (Fin 3 → ℝ) → Fin 3 → ℝ := fun y => ![y 0, y 1, y 2 * χ (y 2)] with hcdef
  have hc : ContDiff ℝ ∞ c := contDiff_pi.2 fun i => by
    fin_cases i
    · exact contDiff_apply ℝ ℝ 0
    · exact contDiff_apply ℝ ℝ 1
    · exact (contDiff_apply ℝ ℝ 2).mul (χ.contDiff.comp (contDiff_apply ℝ ℝ 2))
  set G : Fin C.numSeams → (Fin 3 → ℝ) → ℍ[ℝ] := fun k y => star (gv k (c y)) * gu k (c y)
  have hG : ∀ k, ContDiff ℝ ∞ (G k) := fun k =>
    (contMDiff_star_quaternion ((hgv k).comp hc).contMDiff).contDiff.mul ((hgu k).comp hc)
  have hG1 : ∀ k y, normSq (G k y) = 1 := fun k y => by
    simp only [G, map_mul, normSq_star, (hgvc k _).1, (hguc k _).1, one_mul]
  have hGL : ∀ k y, ∀ l ∈ C.seamPeriods d k, G k (y + l) = G k y := fun k y l hl => by
    have e : c (y + l) = c y + l := funext fun j => by
      have hl2 := (IsMatched.isTorusCollar_seamCollar (C := C) (d := d) k 1).horizontal l hl
      fin_cases j <;> simp [hcdef, hl2]
    simp only [G, e, hgvL k _ l hl, hguL k _ l hl]
  have hGc : ∀ k, ∀ y ∈ slab 1, imQ (nu (C.seamCollar d k y)) =
      star (G k y) * imQ (nv (C.seamCollar d k y)) * G k y := fun k y hy => by
    have hcy : c y = y := funext fun j => by
      fin_cases j <;> simp [hcdef]
      rw [χ.one_of_mem_closedBall (by simpa using (le_of_lt hy)), mul_one]
    have h2 : |y 2| ≤ 1 := le_of_lt hy
    have hu' : gv k y * star (gv k y) = 1 := by
      rw [Quaternion.self_mul_star, (hgvc k y).1, Quaternion.coe_one]
    simp only [G, hcy]
    rw [(hgvc k y).2 h2, (hguc k y).2 h2, star_mul, star_star]
    calc star (gu k y) * imQ (Pi.single 0 1) * gu k y
        = star (gu k y) * (gv k y * star (gv k y)) * imQ (Pi.single 0 1)
            * (gv k y * star (gv k y)) * gu k y := by rw [hu', mul_one, mul_one]
      _ = _ := by noncomm_ring
  -- a quaternion which all the middle tori miss
  obtain ⟨x, hx⟩ := (dense_compl_of_dimH_lt_finrank (E := ℍ[ℝ])
    (s := ⋃ k, range fun p : (Fin 3 → ℝ) => p 2 • G k ![p 0, p 1, 0]) (by
      rw [dimH_iUnion]
      refine (iSup_le fun k => ?_).trans_lt (show ((3 : ℕ) : ENNReal) < finrank ℝ ℍ[ℝ] by
        rw [Quaternion.finrank_eq_four]
        norm_num)
      refine (ContDiff.dimH_range_le (((contDiff_apply ℝ ℝ 2).smul ((hG k).comp
        (contDiff_pi.2 fun i => by
          fin_cases i <;> [exact contDiff_apply ℝ ℝ 0; exact contDiff_apply ℝ ℝ 1;
            exact contDiff_const]))).of_le (WithTop.coe_le_coe.2 le_top) :
          ContDiff ℝ 1 fun p : (Fin 3 → ℝ) => p 2 • G k ![p 0, p 1, 0])).trans ?_
      simp)).inter_open_nonempty {p | p ≠ 0} isOpen_ne ⟨1, one_ne_zero⟩
  obtain ⟨hx0, hxG⟩ := hx
  simp only [mem_compl_iff, mem_iUnion, mem_range, not_exists] at hxG
  have hxn : 0 < normSq x :=
    lt_of_le_of_ne normSq_nonneg (Ne.symm fun e => hx0 (normSq_eq_zero.1 e))
  set q : ℍ[ℝ] := (Real.sqrt (normSq x))⁻¹ • x with hqdef
  have hq : normSq q = 1 := by
    rw [Quaternion.normSq_smul, inv_pow, Real.sq_sqrt hxn.le, inv_mul_cancel₀ hxn.ne']
  have hqG : ∀ k (y : Fin 3 → ℝ), G k ![y 0, y 1, 0] ≠ q := fun k y e =>
    hxG k ![y 0, y 1, Real.sqrt (normSq x)] (by
      simp [e, hqdef, smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hxn).ne'])
  set F : Fin C.numSeams → (Fin 3 → ℝ) → ℍ[ℝ] := fun k y => ψ (y 2) • G k y + (1 - ψ (y 2)) • (-q)
  have hF : ∀ k, ContDiff ℝ ∞ (F k) := fun k =>
    ((ψ.contDiff.comp (contDiff_apply ℝ ℝ 2)).smul (hG k)).add
      ((contDiff_const.sub (ψ.contDiff.comp (contDiff_apply ℝ ℝ 2))).smul contDiff_const)
  have hF0 : ∀ k y, F k y ≠ 0 := fun k y e => by
    have e' : ψ (y 2) • G k y = (1 - ψ (y 2)) • q := by
      simp only [F, smul_neg, ← sub_eq_add_neg, sub_eq_zero] at e
      exact e
    have hn := congrArg normSq e'
    rw [Quaternion.normSq_smul, Quaternion.normSq_smul, hG1, hq, mul_one, mul_one,
      sq_eq_sq₀ ψ.nonneg (sub_nonneg.2 ψ.le_one)] at hn
    have hψ : ψ (y 2) = 1 / 2 := by linarith
    have hy2 : 3 / 2 ≤ |y 2| := by
      by_contra hlt
      rw [ψ.one_of_mem_closedBall (by simpa using (not_le.1 hlt).le)] at hψ
      norm_num at hψ
    have hcy : c y = ![y 0, y 1, 0] := funext fun j => by
      fin_cases j <;> simp [hcdef]
      exact Or.inr (χ.zero_of_le_dist (by simpa using hy2))
    have hc0 : c ![y 0, y 1, 0] = ![y 0, y 1, 0] := funext fun j => by
      fin_cases j <;> simp [hcdef]
    rw [hψ, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num] at e'
    refine hqG k y ?_
    rw [← smul_right_injective ℍ[ℝ] (show (1 / 2 : ℝ) ≠ 0 by norm_num) e']
    simp only [G, hcy, hc0]
  set f : Fin C.numSeams → (Fin 3 → ℝ) → ℍ[ℝ] := fun k y => (Real.sqrt (normSq (F k y)))⁻¹ • F k y
  have hpos : ∀ k y, 0 < normSq (F k y) := fun k y =>
    lt_of_le_of_ne normSq_nonneg (Ne.symm fun e => hF0 k y (normSq_eq_zero.1 e))
  have hns : ContDiff ℝ ∞ fun p : ℍ[ℝ] => normSq p := by
    simp only [Quaternion.normSq_eq_norm_mul_self, ← sq]
    exact contDiff_norm_sq ℝ
  have hf : ∀ k, ContDiff ℝ ∞ (f k) := fun k =>
    (((hns.comp (hF k)).sqrt fun y => (hpos k y).ne').inv fun y =>
      (Real.sqrt_pos.2 (hpos k y)).ne').smul (hF k)
  have hfL : ∀ k y, ∀ l ∈ C.seamPeriods d k, f k (y + l) = f k y := fun k y l hl => by
    simp [f, F, hGL k y l hl,
      (IsMatched.isTorusCollar_seamCollar (C := C) (d := d) k 1).horizontal l hl]
  have hfar : ∀ k (y : Fin 3 → ℝ), 2 ≤ |y 2| → f k y = -q := fun k y hy => by
    simp [f, F, ψ.zero_of_le_dist (show (2 : ℝ) ≤ dist (y 2) 0 by simpa using hy), hq]
  have hfG : ∀ k, ∀ y ∈ slab 1, f k y = G k y := fun k y hy => by
    rw [mem_slab] at hy
    simp [f, F, ψ.one_of_mem_closedBall (show y 2 ∈ Metric.closedBall (0 : ℝ) (3 / 2) by
      simp only [mem_closedBall_zero_iff, Real.norm_eq_abs]; linarith), hG1]
  obtain ⟨g, hg, hgf, hgq⟩ := h.exists_extension_seams hf hfL hfar Finset.univ
  have hg1 : ∀ x, normSq (g x) = 1 := fun x => by
    by_cases hx : ∀ k ∈ (Finset.univ : Finset (Fin C.numSeams)), x ∉ C.seamCollar d k '' slab 3
    · rw [hgq x hx, normSq_neg, hq]
    · push Not at hx
      obtain ⟨k, hk, y, hy, rfl⟩ := hx
      rw [hgf k hk y hy, Quaternion.normSq_smul, inv_pow, Real.sq_sqrt (hpos k y).le,
        inv_mul_cancel₀ (hpos k y).ne']
  -- the field
  set nw : M.carrier → Fin 3 → ℝ := fun x => conjVec (g x) (nv x)
  have hnw : ContMDiff (𝓡 3) 𝓘(ℝ, (Fin 3 → ℝ)) ∞ nw :=
    imVecCLM.contMDiff.comp ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiff
      (((contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiff
          ((contMDiff_star_quaternion hg).prodMk_space
        (imQCLM.contMDiff.comp hnv))).prodMk_space hg))
  have hnw1 : ∀ x, ∑ j, nw x j ^ 2 = 1 := fun x => by
    have e := conjVec_dotProduct_conjVec (g x) (nv x) (nv x)
    rw [hg1, hnv1, one_pow, one_mul] at e
    simpa [nw, dotProduct, sq] using e
  set w : M.Field := fun x => ∑ j, nw x j • N.frame j x
  have hwd : ∀ x, direction N.isFrame w x = nw x := fun x =>
    direction_sum_smul N.isFrame (hnw1 x)
  have hw : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, w x⟩ : TangentBundle (𝓡 3) M.carrier) :=
    ContMDiff.sum_section fun j _ => (contMDiff_pi_space.1 hnw j).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn N.isFrame j)
  have hw0 : ∀ x, w x ≠ 0 := fun x e => by
    have e1 := hwd x
    simp [direction, e] at e1
    simpa [← e1] using hnw1 x
  have hconj : ∀ x, imQ (direction N.isFrame w x) =
      star (g x) * imQ (direction N.isFrame v x) * g x := fun x => by
    rw [hwd, imQ_conjVec]
  refine ⟨w, g, hw, hw0, hg, hg1, hconj,
    homologous_of_conjugation N.isFrame hv hv0 hw hw0 hg.continuous hg1 hconj, fun x hx => ?_⟩
  obtain ⟨k, y, hy, rfl⟩ := mem_iUnion.1 hx |>.imp fun k hk => hk
  rw [hwd]
  have hy3 : y ∈ slab 3 := by
    rw [mem_slab] at hy ⊢
    linarith
  have e := congrArg imVec (hGc k y hy)
  simp only [nu, imVec_imQ] at e
  show _ = nu _
  rw [show nu (C.seamCollar d k y) = _ from e]
  simp only [nw, conjVec, hgf k (Finset.mem_univ k) y hy3, hfG k y hy]

end SeibergWitten.TorsionSide.TorusCut

end
