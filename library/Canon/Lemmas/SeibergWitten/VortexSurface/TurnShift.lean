/-
The energy of the connection zero in a turned frame, for a turned field.
-/
import Canon.Lemmas.EmbeddedContact.Flat.Turn
import Canon.Lemmas.Manifold.FrameHodge.Primitive
import Canon.Lemmas.MonopoleFloer.Levels.Value
import Canon.Lemmas.SeibergWitten.FlowAsymptotics.ChangeOfFrame
import Canon.Lemmas.SeibergWitten.LargeField.Conjugate
import Canon.Lemmas.SeibergWitten.LargeField.RotatedVacuum
import Canon.Lemmas.SeibergWitten.LargeField.VacuumCurvature
import Canon.Lemmas.SeibergWitten.VortexSurface.ReebFramePath
import Canon.Lemmas.SeibergWitten.VortexSurface.UnitHomotopies

/-!
# The energy of the connection zero in a turned frame

A frame and the field of a spin-c structure may be turned by unit quaternions.  The vacua and their
curvature stay the same, but not the connection zero.  Its energy changes by the limit of the change
of the functional.

## Main definition

* `SeibergWitten.VortexSurface.turnShift`: the change of the functional for a turned field.

## Main results

* `SeibergWitten.VortexSurface.energy_zero_turnedFrame`: the energy in the turned frame.
* `SeibergWitten.VortexSurface.tendsto_turnShift`: the change of the functional.
* `SeibergWitten.VortexSurface.IsZeroEnergy.tendsto_sub_turnShift`: the limit.
-/

open EmbeddedContact.Flat Filter Manifold MeasureTheory MonopoleFloer Set Topology
open FurtherProofs.MonopoleKnot
open FurtherProofs.PropertyP (frameDeriv_neg_frame frameVolume_neg_frame)
open scoped ContDiff Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexSurface

/-- Conjugate vectors have conjugate directions. -/
theorem imQ_inv_sqrt_smul {q : ℍ[ℝ]} (hq : ‖q‖ = 1) {n m : Fin 3 → ℝ}
    (h : imQ m = star q * imQ n * q) :
    imQ ((√(∑ j, m j ^ 2))⁻¹ • m) = star q * imQ ((√(∑ j, n j ^ 2))⁻¹ • n) * q := by
  have h1 : m = conjVec q n := by
    rw [← imVec_imQ m, h]
    rfl
  have h2 := conjVec_dotProduct_conjVec q n n
  rw [Quaternion.normSq_eq_norm_mul_self, hq, one_mul, one_pow, one_mul, ← h1] at h2
  have h3 : ∑ j, m j ^ 2 = ∑ j, n j ^ 2 := by simpa only [dotProduct, sq] using h2
  rw [h3, imQ_smul, imQ_smul, h, mul_smul_comm, smul_mul_assoc]

/-- The curvature of the connection zero for a turned field. -/
theorem starCurvature_zero_of_conjugate {Y : Type*} [TopologicalSpace Y]
    [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {u u' : (y : Y) → TangentSpace (𝓡 3) y} {h : Y → ℍ[ℝ]}
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hu : ∀ y, u y ≠ 0)
    (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h) (hh1 : ∀ y, Quaternion.normSq (h y) = 1)
    (hd : ∀ y, imQ (direction he u' y) = star (h y) * imQ (direction he u y) * h y) (y : Y)
    (j : Fin 3) : starCurvature he u' 0 y j =
      starCurvature he u 0 y j - frameCurl he (fun i y => conjugationForm he u h y i) j y := by
  have h1 := congrFun (starCurvature_conjugateField (v := u') (x := 0) hn hu hh hh1 hd
    mdifferentiableAt_const (y := y)) j
  have h2 : frameCurl he (fun i y => (0 : Y → Fin 3 → ℝ) y i) j y = 0 := by
    simp [frameCurl, frameDeriv_fun_const]
  rw [show (conjugateField he u h 0).1 = conjugationForm he u h from zero_add _,
    starCurvature_eq_frameCurl_sub] at h1
  change _ = starCurvature he u 0 y j at h1
  rw [starCurvature_eq_frameCurl_sub, h2]
  linarith

section

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y]
  {e e' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {k h : Y → ℍ[ℝ]} {v W W' : Y → Fin 3 → ℝ}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y)) (hu0 : ∀ y, u y ≠ 0)
  (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k) (hk1 : ∀ y, ‖k y‖ = 1) (hke : e' = turnedFrame k e)
  (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h) (hh1 : ∀ y, ‖h y‖ = 1)
  (hd : ∀ y, imQ (direction he' u' y) = star (h y) * imQ (direction he u y) * h y)

omit [CompactSpace Y] [T2Space Y] in
include hke in
/-- The matrix of the turned frame. -/
theorem frameMatrix_turnedFrame (y : Y) (w : Fin 3 → ℝ) :
    frameMatrix he e' y *ᵥ w = conjVec (k y) w := by
  rw [frameMatrix_eq_of_forall_eq_sum_smul he (A := .of fun i => imVec (k y * imQ (Pi.single i 1) *
    star (k y))) fun i => congrFun (congrFun hke i) y]
  ext i
  fin_cases i <;> simp [conjVec, imVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, imQ_re,
    imQ_imI, imQ_imJ, imQ_imK] <;> ring

omit [CompactSpace Y] [T2Space Y] in
include hke hk1 in
/-- The matrix of the turned frame is a rotation. -/
theorem frameMatrix_turnedFrame_mul (y : Y) :
    frameMatrix he e' y * (frameMatrix he e' y)ᵀ = 1 ∧ (frameMatrix he e' y).det = 1 := by
  rw [frameMatrix_eq_of_forall_eq_sum_smul he (A := .of fun i => imVec (k y * imQ (Pi.single i 1) *
    star (k y))) fun i => congrFun (congrFun hke i) y]
  exact mul_transpose_of_norm_eq_one (hk1 y)

include he hu hu0 hk hk1 hke hh hh1 hd in
/-- The curvature of the vacua in the turned frame. -/
theorem vacuumCurvature_turnedFrame (hv : LargeField.IsStableField he v)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x →
      ∀ y ∈ U, starCurvature he u x.1 y = W y)
    (hW' : ∀ U : Set Y, IsOpen U → ∀ x,
      LargeField.IsVacuum he' u' (fun y => frameMatrix he e' y *ᵥ v y) Uᶜ x →
        ∀ y ∈ U, starCurvature he' u' x.1 y = W' y) (y : Y) :
    W' y = frameMatrix he e' y *ᵥ W y := by
  have hA (y : Y) := (frameMatrix_turnedFrame_mul he hk1 hke y).1
  have hdet (y : Y) := (frameMatrix_turnedFrame_mul he hk1 hke y).2
  have hk2 (y : Y) : k y * star (k y) = 1 := by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, hk1, mul_one,
      Quaternion.coe_one]
  obtain ⟨U, hU, hy, x, hx⟩ := LargeField.exists_isVacuum (contMDiff_direction he u hu hu0)
    (fun y => dotProduct_direction_self he u (hu0 y)) hv.smooth hv.dotProduct_self
    (fun y => neg_eq_zero.1 (hv.codifferential_eq_zero y)) y
  have hn := contMDiff_direction he' u hu hu0
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => star (k y) * h y :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) (contMDiff_star_quaternion hk) hh
  have hg1 (y : Y) : Quaternion.normSq (star (k y) * h y) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, norm_mul, norm_star, hk1, hh1, one_mul, one_mul]
  have hd' (y : Y) : imQ (direction he' u' y) =
      star (star (k y) * h y) * imQ (direction he' u y) * (star (k y) * h y) := by
    rw [direction_eq_mulVec he he' (hA y) u, frameMatrix_turnedFrame he hke, imQ_conjVec, hd,
      star_mul, star_star]
    have h1 (q : ℍ[ℝ]) : k y * (star (k y) * q) = q := by rw [← mul_assoc, hk2, one_mul]
    simp only [mul_assoc, h1]
  have h1 := hx.rotatedField he he' hA hdet hu hu0 hU.isClosed_compl
  have h2 := hx.contMDiffOn_form.contMDiffAt (hU.isClosed_compl.isOpen_compl.mem_nhds
    (notMem_compl_iff.2 hy))
  have h3 := h1.contMDiffOn_form.contMDiffAt (hU.isClosed_compl.isOpen_compl.mem_nhds
    (notMem_compl_iff.2 hy))
  rw [← hW' U hU _ (h1.conjugateField hn hu0 hg hg1 hd' hU.isClosed_compl) y hy,
    starCurvature_conjugateField hn hu0 hg hg1 hd' (h3.mdifferentiableAt (by simp)),
    LargeField.starCurvature_rotatedField he he' hA hdet hu hu0 h2, hW U hU x hx y hy]

omit [CompactSpace Y] [T2Space Y] in
include he hu hu0 hk1 hke hh hh1 hd in
/-- The curvature of the connection zero in the turned frame. -/
theorem starCurvature_zero_turnedFrame (y : Y) :
    starCurvature he' u' 0 y = frameMatrix he e' y *ᵥ fun j => starCurvature he u 0 y j -
      frameCurl he (fun i y => conjugationForm he u h y i) j y := by
  obtain ⟨hA, hdet⟩ := frameMatrix_turnedFrame_mul he hk1 hke y
  have hn := contMDiff_direction he u hu hu0
  have hh2 (y : Y) : Quaternion.normSq (h y) = 1 := by
    rw [Quaternion.normSq_eq_norm_mul_self, hh1, one_mul]
  have hm (y : Y) : direction he' u' y = conjVec (h y) (direction he u y) := by
    rw [← imVec_imQ (direction he' u' y), hd]
    rfl
  -- a field with this direction in the old frame
  set u₁ : (y : Y) → TangentSpace (𝓡 3) y := fun y => ∑ j, direction he' u' y j • e j y
  have hu₁ : direction he u₁ = direction he' u' := funext fun y => by
    refine direction_sum_smul he ?_
    have h1 := conjVec_dotProduct_conjVec (h y) (direction he u y) (direction he u y)
    rw [hh2, one_pow, one_mul, dotProduct_direction_self he u (hu0 y), ← hm] at h1
    simpa [dotProduct, sq] using h1
  have h1 : starCurvature he' u' 0 y = frameMatrix he e' y *ᵥ starCurvature he u₁ 0 y := by
    funext j
    have h2 := FlowAsymptotics.starCurvature_mulVec he he' hu₁.symm (contMDiff_const (c := 0)) y j
    simp only [Matrix.mulVec_zero] at h2
    refine h2.trans ?_
    refine (sum_mul_mul_of_rotation hA hdet (fun i l => curvature_swap ..) j).trans ?_
    rfl
  rw [h1]
  congr 1
  exact funext (starCurvature_zero_of_conjugate he hn hu0 hh hh2 (fun y => by rw [hu₁, hd]) y)

include he hu hu0 hk hk1 hke hh hh1 hd in
/-- **The energy of the connection zero** in the turned frame. -/
theorem energy_zero_turnedFrame [MeasurableSpace Y] [BorelSpace Y]
    (hv : LargeField.IsStableField he v) {l : Y → Fin 3 → ℝ}
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x →
      ∀ y ∈ U, starCurvature he u x.1 y = W y)
    (hW' : ∀ U : Set Y, IsOpen U → ∀ x,
      LargeField.IsVacuum he' u' (fun y => frameMatrix he e' y *ᵥ v y) Uᶜ x →
        ∀ y ∈ U, starCurvature he' u' x.1 y = W' y) :
    VortexLine.energy he' u' (fun y => frameMatrix he e' y *ᵥ l y) W' 0 =
      VortexLine.energy he u l W 0 + (4 * Real.pi)⁻¹ * ∫ y, ∑ j,
        conjugationForm he u h y j * frameCurl he (fun i y => l y i) j y ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have hA (y : Y) := mul_eq_one_comm.1 (frameMatrix_turnedFrame_mul he hk1 hke y).1
  have hn := contMDiff_direction he u hu hu0
  have hn1 (y : Y) := dotProduct_direction_self he u (hu0 y)
  have hdiv (y : Y) := neg_eq_zero.1 (hv.codifferential_eq_zero y)
  have hθ := contMDiff_conjugationForm hn hh
  have hWs : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ W := by
    obtain ⟨W₀, h1, h2⟩ := LargeField.exists_vacuumCurvature hn hn1 hv.smooth hv.dotProduct_self
      hdiv
    refine h1.congr fun y => ?_
    obtain ⟨U, hU, hy, x, hx⟩ := LargeField.exists_isVacuum hn hn1 hv.smooth hv.dotProduct_self
      hdiv y
    rw [← hW U hU x hx y hy, h2 U hU x hx y hy]
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (starCurvature he u 0) :=
    contMDiff_pi_space.2 fun k => (LargeField.isSmoothFunctionFamily_starCurvature (he := he) hn
      (isSmoothFunctionFamily_const (P := ℝ) (contMDiff_const (c := 0))) k).contMDiff 0
  have hi {a b : Y → Fin 3 → ℝ} (ha : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a)
      (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) :
      Integrable (fun y => a y ⬝ᵥ b y) (frameVolume e) :=
    (ha.continuous.dotProduct hb.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h1 (y : Y) : (frameMatrix he e' y *ᵥ l y) ⬝ᵥ (W' y - starCurvature he' u' 0 y) =
      l y ⬝ᵥ (W y - starCurvature he u 0 y) +
        l y ⬝ᵥ fun j => frameCurl he (fun i y => conjugationForm he u h y i) j y := by
    rw [vacuumCurvature_turnedFrame he he' hu hu0 hk hk1 hke hh hh1 hd hv hW hW',
      starCurvature_zero_turnedFrame he he' hu hu0 hk1 hke hh hh1 hd, ← Matrix.mulVec_sub,
      dotProduct_mulVec_mulVec (hA y), ← dotProduct_add]
    congr 1
    funext j
    simp only [Pi.sub_apply, Pi.add_apply]
    ring
  have h2 := frameVolume_eq_of_det_eq_one he he' fun y =>
    (frameMatrix_turnedFrame_mul he hk1 hke y).2
  rw [VortexLine.energy, VortexLine.energy, h2, ← mul_add,
    FrameHodge.integral_sum_mul_frameCurl_comm he hθ hl]
  change _ * ∫ y, _ ⬝ᵥ (W' y - starCurvature he' u' 0 y) ∂frameVolume e = _
  simp only [h1]
  rw [integral_add (hi hl (hWs.sub hF)) (hi hl (FrameHodge.contMDiff_frameCurl_pi he hθ))]
  rfl

end

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  {o : Manifold.Orientation (𝓡 3) Y} {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {v : Y → Fin 3 → ℝ} {P : DataPath Y} {h k : Y → ℍ[ℝ]}

/-- The change of the value of the functional at the pair zero if the field is turned by `h`. -/
def turnShift (P P' : DataPath Y) (h : Y → ℍ[ℝ]) (t : ℝ) : ℝ :=
  let x : MonopoleFloer.Field Y := conjugateField (P.isLocalFrameOn t)
    (fun y => ∑ k, P.direction y k • P.frame t k y) h 0
  (P'.datum t).functional x - (P'.datum t).functional 0

/-- The form of a conjugation for the opposite frame is the opposite one. -/
private theorem conjugationForm_opposite {s t : ℝ} (hf : P.frame t = P.frame s) :
    conjugationForm (P.opposite.isLocalFrameOn t)
      (fun y => ∑ k, P.opposite.direction y k • P.opposite.frame t k y) h =
        -conjugationForm (P.isLocalFrameOn s) (P.datum s).field h := by
  funext y i
  have h1 := P.opposite.direction_datum t y
  have h2 := P.direction_datum s y
  have h3 : mulFrameVec (P.opposite.frame t) h i y = -mulFrameVec (P.frame s) h i y := by
    rw [← hf]
    refine (congrArg (fun q => imVec (q * star (h y))) (frameDeriv_neg_frame i h y)).trans ?_
    rw [neg_mul]
    exact map_neg imVecCLM _
  refine (congrArg₂ (fun a b => 2 * (a ⬝ᵥ b)) h3 (h1.trans h2.symm)).trans ?_
  rw [neg_dotProduct, mul_neg]
  rfl

/-- **The change of the functional** for a turned field, if the perturbations are the multiples of a
field `v`. -/
theorem tendsto_turnShift [MeasurableSpace Y] [BorelSpace Y] {P₁ : DataPath Y}
    (hP : ∀ t, P.frame t = P.frame 0) (hv : ∀ t y, P.form t y = t • v y)
    (hf : P₁.frame = P.frame) (hp : P₁.form = P.form) (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ h) :
    Tendsto (fun r => (Real.pi * r)⁻¹ * turnShift P.opposite P₁.opposite h r) atTop
      (𝓝 (-((4 * Real.pi)⁻¹ * ∫ y, ∑ j,
        conjugationForm (P.isLocalFrameOn 0) (P.datum 0).field h y j * v y j
          ∂frameVolume (P.frame 0)))) := by
  borelize Y
  have he := P.isLocalFrameOn 0
  set θ : Y → Fin 3 → ℝ := conjugationForm he (P.datum 0).field h
  set I := ∫ y, ∑ j, θ y j * v y j ∂frameVolume (P.frame 0)
  have hθ : IsSmoothField ((-θ, 0) : MonopoleFloer.Field Y) :=
    ⟨(contMDiff_conjugationForm (contMDiff_direction he _ (P.datum 0).contMDiff_field
      (P.datum 0).field_ne_zero) hh).neg, contMDiff_const⟩
  have hfr (r : ℝ) : P₁.opposite.frame r = fun i y => -P.frame 0 i y := by
    change (fun i y => -P₁.frame r i y) = _
    rw [hf, hP]
  obtain ⟨C, hC⟩ : ∃ C, ∀ r, turnShift P.opposite P₁.opposite h r = C - r / 4 * I := by
    have h2 {F F' : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        (hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ)
        (hF' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F' univ) (h : F = F') :
        chernSimonsDirac hF (fun y => ∑ k, P₁.direction y k • F k y) (-θ, 0) =
          chernSimonsDirac hF' (fun y => ∑ k, P₁.direction y k • F' k y) (-θ, 0) := by
      subst h
      rfl
    refine ⟨chernSimonsDirac (P₁.opposite.isLocalFrameOn 0)
      (fun y => ∑ k, P₁.direction y k • P₁.opposite.frame 0 k y) (-θ, 0), fun r => ?_⟩
    have h3 : conjugateField (P.opposite.isLocalFrameOn r)
        (fun y => ∑ k, P.opposite.direction y k • P.opposite.frame r k y) h 0 = (-θ, 0) :=
      Prod.ext ((zero_add _).trans (conjugationForm_opposite (hP r)))
        (funext fun y => zero_mul _)
    rw [turnShift, h3]
    refine ((P₁.opposite.datum r).functional_sub_functional_zero (c := (P₁.opposite.form r, 0))
      (fun _ => rfl) hθ).trans ?_
    rw [sub_eq_add_neg]
    refine congrArg₂ (· + ·) (h2 _ _ ((hfr r).trans (hfr 0).symm)) ?_
    have h4 (y : Y) : ⟪(0 : Y → ℍ[ℝ]) y, (0 : Y → ℍ[ℝ]) y⟫ + 1 / 4 * ∑ k, P₁.form r y k * (-θ) y k =
        -(r / 4) * ∑ j, θ y j * v y j := by
      rw [hp, hv]
      simp only [Pi.zero_apply, inner_zero_left, zero_add, Finset.mul_sum, Pi.smul_apply,
        Pi.neg_apply, smul_eq_mul]
      exact Finset.sum_congr rfl fun j _ => by ring
    rw [← neg_mul, ← integral_const_mul]
    change ∫ y, ⟪(0 : Y → ℍ[ℝ]) y, (0 : Y → ℍ[ℝ]) y⟫ + 1 / 4 * ∑ k, P₁.form r y k * (-θ) y k
      ∂frameVolume (P₁.opposite.frame r) = _
    simp only [h4]
    rw [hfr, frameVolume_neg_frame he]
  have h2 : Tendsto (fun r : ℝ => C / Real.pi * r⁻¹ - (4 * Real.pi)⁻¹ * I) atTop
      (𝓝 (-((4 * Real.pi)⁻¹ * I))) := by
    have h3 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (C / Real.pi)
    simpa using h3.sub_const ((4 * Real.pi)⁻¹ * I)
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with r hr
  rw [hC]
  field_simp

/-- **The energy of the connection zero** in a turned frame, for a turned field. -/
theorem IsZeroEnergy.tendsto_sub_turnShift {P₁ P₂ : DataPath Y} {v₂ : Y → Fin 3 → ℝ} {c c₂ : ℝ}
    (hP : IsReebPath P o α v) (hc : IsZeroEnergy P α v c)
    (hf : P₁.frame = P.frame) (hp : P₁.form = P.form) (hh : IsUnitHomotopic h)
    (hd : ∀ y, imQ (P₁.direction y) = star (h y) * imQ (P.direction y) * h y)
    (hP₂ : IsReebPath P₂ o α v₂) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k) (hk1 : ∀ y, ‖k y‖ = 1)
    (hf₂ : P₂.frame 0 = turnedFrame k (P.frame 0)) (hd₂ : P₂.direction = P₁.direction)
    (hc₂ : IsZeroEnergy P₂ α v₂ c₂) :
    Tendsto (fun r => c - (Real.pi * r)⁻¹ * turnShift P.opposite P₁.opposite h r) atTop (𝓝 c₂) := by
  borelize Y
  obtain ⟨W, hW, hc⟩ := hc
  obtain ⟨W₂, hW₂, hc₂⟩ := hc₂
  have hh1 := hh.norm_eq
  replace hh := hh.contMDiff
  have he := P.isLocalFrameOn 0
  have he₂ := P₂.isLocalFrameOn 0
  have hu := (P.datum 0).contMDiff_field
  have hu0 := (P.datum 0).field_ne_zero
  set l : Y → Fin 3 → ℝ := fun y k => α y fun _ => P.frame 0 k y
  have hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l :=
    contMDiff_pi_space.2 hP.isReebFrame.contMDiff_apply
  have hv : LargeField.IsStableField he v := ⟨hP.isReebFrame.contMDiff,
    hP.isReebFrame.dotProduct_self, hP.isReebFrame.codifferential_eq_zero⟩
  have hd' (y : Y) : imQ (direction he₂ (P₂.datum 0).field y) =
      star (h y) * imQ (direction he (P.datum 0).field y) * h y := by
    have h1 := P₂.direction_datum 0 y
    have h2 := P.direction_datum 0 y
    exact (congrArg imQ h1).trans ((imQ_inv_sqrt_smul (hh1 y) (hd₂ ▸ hd y)).trans
      (congrArg (fun w => star (h y) * imQ w * h y) h2).symm)
  have hv₂ : v₂ = fun y => frameMatrix he (P₂.frame 0) y *ᵥ v y := by
    obtain ⟨he', hR, -⟩ := isReebFrame_turnedFrame hP.isReebFrame hk hk1
    have h1 {F : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
        {hF : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ F univ} {w : Y → Fin 3 → ℝ}
        (h : IsReebFrame o hF α w) (hFk : F = turnedFrame k (P.frame 0)) :
        w = fun y => conjVec (k y) (v y) := by
      subst hFk
      funext y j
      rw [← h.frameCurl_eq]
      exact hR.frameCurl_eq j y
    rw [h1 hP₂.isReebFrame hf₂]
    exact funext fun y => (frameMatrix_turnedFrame he hf₂ y (v y)).symm
  have hl₂ : (fun y k => α y fun _ => P₂.frame 0 k y) =
      fun y => frameMatrix he (P₂.frame 0) y *ᵥ l y :=
    funext fun y => funext fun j => apply_eq_sum_frameMatrix_mul he (P₂.frame 0) (α y) j
  have h1 := energy_zero_turnedFrame he he₂ hu hu0 hk hk1 hf₂ hh hh1 hd' hv hl hW (hv₂ ▸ hW₂)
  rw [← hl₂] at h1
  simp only [l, hP.isReebFrame.frameCurl_eq] at h1
  have h2 := (tendsto_turnShift hP.frame_eq hP.form_eq hf hp hh).const_sub c
  rw [sub_neg_eq_add] at h2
  rwa [show c₂ = c + _ by rw [← hc₂, ← hc]; exact h1]

end SeibergWitten.VortexSurface
