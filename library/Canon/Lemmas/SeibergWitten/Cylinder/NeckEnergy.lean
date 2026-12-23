/-
The energy of a monopole on a flat neck, bounded by its level.
-/
import Canon.Lemmas.Manifold.FrameHodge.Harmonic
import Canon.Lemmas.Manifold.SobolevEmbedding.Coefficients
import Canon.Lemmas.SeibergWitten.AreaPrimitive
import Canon.Lemmas.SeibergWitten.Compactness.APriori
import Canon.Lemmas.SeibergWitten.Cylinder.FlatEstimate
import Canon.Lemmas.SeibergWitten.Cylinder.ModelAlgebra
import Canon.Lemmas.SeibergWitten.Cylinder.NeckRemainder
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.SpinorMaximum

/-!
# The energy of a monopole on a flat neck

Let `U` be an energy region of a closed framed three-manifold, for example a long neck which is
flat up to a rotation of the frame about it: the Weitzenböck remainder vanishes on `U`, the smooth
closed one-form `θ` is there dual to the direction `n` of the field and the perturbation is
`r ⋆θ`.  Write `|β|²` for the part of `|ψ|²` normal to `n`.  The level of the spin-c structure is `A = ∫ ∑ area_k θ_k`, which is `4π` times the
pairing of the half Chern form with `θ`.  The curvature of every configuration pairs to `-A` with
`θ`.  Adding `2r` times the curvature equation paired with `θ` to the integrated Weitzenböck
formula, the integrand over `U` becomes minus
`∑ |∇ψ|² + (|ψ|² - 4r)² / 8 + 2r |β|²`, and outside `U` the quartic term absorbs everything
else.  So the energy of the neck is at most `2r A` plus a constant which only sees the complement
of `U`: the length of the neck does not enter and no bound on the spinor is assumed.

## Main results

* `SeibergWitten.Cylinder.IsEnergyRegion`, `SeibergWitten.Cylinder.normalBetaSq`: the regions
  and `|β|²`.
* `SeibergWitten.Cylinder.IsRotatedFlatRegion.isEnergyRegion`: regions flat up to rotation.
* `SeibergWitten.integral_sum_curvature_mul`: the pairing of the curvature with a closed form.
* `SeibergWitten.Cylinder.IsEnergyRegion.sum_curvature_mul`: the curvature equation paired with
  `θ` on the neck.
* `SeibergWitten.IsMonopole.neck_energy_le`: the energy identity as a bound.
* `SeibergWitten.IsMonopole.abs_neck_deficit_le`: the deficit `4r - |ψ|² + 2|β|²` on the neck.
* `SeibergWitten.IsMonopole.neck_energy_le_level`: both are bounded by `C (1 + |A|)`.
* `SeibergWitten.IsMonopole.integral_comp_curvature_sq_le`: the square of the curvature along the
  neck, read in coordinates of the neck.
-/

open scoped Manifold ContDiff RealInnerProductSpace Topology
open Set Quaternion Manifold Manifold.FrameHodge Manifold.SobolevEmbedding MeasureTheory Filter
  Module

noncomputable section

namespace SeibergWitten

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M}

namespace Cylinder

/-- The square of the norm of the part of a spinor normal to the direction `n`: `|β|²`. -/
def normalBetaSq (n : Fin 3 → ℝ) (p : ℍ[ℝ]) : ℝ :=
  p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2 - (n 0 * p.imI + n 1 * p.imJ + n 2 * p.imK) ^ 2

/-- Along the first field it is `|β|²` of the model. -/
theorem normalBetaSq_single (p : ℍ[ℝ]) : normalBetaSq (Pi.single 0 1) p = betaSq p := by
  simp [normalBetaSq, betaSq]
  ring

/-- Along a horizontal direction it is `|β|²` of the turned spinor. -/
theorem betaSq_rotQ_axisTurn {n : Fin 3 → ℝ} (h2 : n 2 = 0) (h : ∑ i, n i ^ 2 = 1) (p : ℍ[ℝ]) :
    betaSq (rotQ (axisTurn n) p) = normalBetaSq n p := by
  rw [Fin.sum_univ_three, h2] at h
  simp [normalBetaSq, betaSq, rotQ, imVec, axisTurn,
    Matrix.mulVec, dotProduct, Fin.sum_univ_three, h2]
  linear_combination (p.imI ^ 2 + p.imJ ^ 2) * h

theorem normalBetaSq_nonneg {n : Fin 3 → ℝ} (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) (p : ℍ[ℝ]) :
    0 ≤ normalBetaSq n p := by
  have e : normalBetaSq n p = (n 0 * p.imJ - n 1 * p.imI) ^ 2 + (n 1 * p.imK - n 2 * p.imJ) ^ 2
      + (n 2 * p.imI - n 0 * p.imK) ^ 2 := by
    unfold normalBetaSq
    linear_combination -(p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2) * h
  rw [e]
  positivity

theorem normalBetaSq_le (n : Fin 3 → ℝ) (p : ℍ[ℝ]) : normalBetaSq n p ≤ ‖p‖ ^ 2 := by
  rw [sq ‖p‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', normalBetaSq]
  nlinarith [sq_nonneg p.re, sq_nonneg (n 0 * p.imI + n 1 * p.imJ + n 2 * p.imK)]

/-- The pairings along the direction give `|β|²`. -/
theorem sum_direction_mul_cliffordCLM {n : Fin 3 → ℝ} (h : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1)
    (p : ℍ[ℝ]) : ∑ k, n k * cliffordCLM k p (p * imQ n) = 2 * normalBetaSq n p - ‖p‖ ^ 2 := by
  rw [sq ‖p‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', normalBetaSq]
  simp only [cliffordCLM_apply, Quaternion.inner_def, Fin.sum_univ_three]
  simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK]
  linear_combination -(p.re ^ 2 + p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2
    - 2 * (p.imI ^ 2 + p.imJ ^ 2 + p.imK ^ 2)) * h

/-- A region where the Weitzenböck remainder vanishes, the form `θ` is dual to the direction and
the perturbation is `r ⋆θ`. -/
structure IsEnergyRegion [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (θ : M → Fin 3 → ℝ) (r : ℝ) (U : Set M) :
    Prop where
  isOpen : IsOpen U
  remainder_eq : ∀ x ∈ U, ∀ (f : ℍ[ℝ]) (W : Fin 3 → ℍ[ℝ]),
    ∑ k, ⟪f, spinorRemainder he u k x (f, W)⟫ = 0
  form_eq : ∀ x ∈ U, θ x = direction he u x
  perturbation_eq : ∀ x ∈ U, ∀ k : Fin 3,
    η x ![e (k + 1) x, e (k + 2) x] = r * direction he u x k

/-- A turning region with `θ` and `r ⋆θ` along the direction is an energy region. -/
theorem IsTurningRegion.isEnergyRegion [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M] (hU : IsTurningRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {θ : M → Fin 3 → ℝ} {r : ℝ}
    (hθ : ∀ x ∈ U, θ x = direction he u x)
    (hη : ∀ x ∈ U, ∀ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] = r * direction he u x k) :
    IsEnergyRegion he u η θ r U :=
  ⟨hU.isOpen, fun _ hx => hU.sum_inner_spinorRemainder hdir hn hx, hθ, hη⟩

/-- A region flat up to rotation with `θ` and `r ⋆θ` along the direction is an energy region. -/
theorem IsRotatedFlatRegion.isEnergyRegion [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] [MeasurableSpace M] [BorelSpace M] [BoundarylessManifold I M]
    (hU : IsRotatedFlatRegion he u U)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {θ : M → Fin 3 → ℝ} {r : ℝ}
    (hθ : ∀ x ∈ U, θ x = direction he u x)
    (hη : ∀ x ∈ U, ∀ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] = r * direction he u x k) :
    IsEnergyRegion he u η θ r U :=
  (hU.isTurningRegion hdir).isEnergyRegion hdir hn hθ hη

/-- The two parts make up the square of the norm. -/
theorem alphaSq_add_betaSq (p : ℍ[ℝ]) : alphaSq p + betaSq p = ‖p‖ ^ 2 := by
  rw [sq ‖p‖, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def', alphaSq, betaSq]
  ring

/-- On a spinor bounded by `√m` the square of the curvature along the neck is controlled by the
energy density. -/
theorem curvature_sq_le_energy {r m : ℝ} (hr : 0 < r) {n : Fin 3 → ℝ}
    (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) {p : ℍ[ℝ]} (hp : ‖p‖ ^ 2 ≤ m) :
    ((‖p‖ ^ 2 - 2 * normalBetaSq n p) / 4 - r) ^ 2 ≤
      (1 + m / (4 * r)) * ((‖p‖ ^ 2 - 4 * r) ^ 2 / 8 + 2 * r * normalBetaSq n p) := by
  have hb := normalBetaSq_nonneg hn p
  have hbm := (normalBetaSq_le n p).trans hp
  have hm : 0 ≤ m / (4 * r) := by
    have : 0 ≤ m := (sq_nonneg _).trans hp
    positivity
  have key : (1 + m / (4 * r)) * ((‖p‖ ^ 2 - 4 * r) ^ 2 / 8 + 2 * r * normalBetaSq n p) =
      (‖p‖ ^ 2 - 4 * r) ^ 2 / 8 + 2 * r * normalBetaSq n p
        + m / (4 * r) * ((‖p‖ ^ 2 - 4 * r) ^ 2 / 8) + m * normalBetaSq n p / 2 := by
    field_simp
    ring
  rw [key]
  nlinarith [sq_nonneg (‖p‖ ^ 2 - 4 * r + 2 * normalBetaSq n p),
    mul_nonneg hm (sq_nonneg (‖p‖ ^ 2 - 4 * r)), mul_nonneg hr.le hb,
    mul_le_mul_of_nonneg_left hbm hb]

/-- With `|β|²` the norm gives `|α|² - |β|²`. -/
theorem alphaSq_sub_betaSq (p : ℍ[ℝ]) :
    alphaSq p - betaSq p = ‖p‖ ^ 2 - 2 * normalBetaSq (Pi.single 0 1) p := by
  rw [normalBetaSq_single]
  linarith [alphaSq_add_betaSq p]

end Cylinder

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M]

/-- **The curvature pairs topologically with a closed one-form**: minus the pairing of the area
form of the direction, whatever the configuration. -/
theorem integral_sum_curvature_mul (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (c : Configuration he)
    {θ : M → Fin 3 → ℝ} (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0) :
    Integrable (fun x => ∑ k : Fin 3,
        curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) * θ x k)
        (frameVolume e) ∧
      ∫ x, ∑ k : Fin 3, curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2)
          * θ x k ∂frameVolume e =
        -∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
          ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  obtain ⟨-, -, hF, -⟩ := memLp_configuration_fields hE hdir c
  have hθi : ∀ k, MemLp (fun x => θ x k) 2 (frameVolume e) := fun k =>
    ((continuous_apply k).comp hθ.continuous).memLp_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have iF : Integrable (fun x => ∑ k : Fin 3,
      curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) * θ x k)
      (frameVolume e) := integrable_finsetSum _ fun k _ => (hF _ _).integrable_mul (hθi k)
  have iA : Integrable (fun x => ∑ k : Fin 3,
      areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k) (frameVolume e) :=
    ((continuous_finsetSum _ fun k _ => (contMDiff_areaComponent he hdir _ _).continuous.mul
      ((continuous_apply k).comp hθ.continuous))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  refine ⟨iF, ?_⟩
  obtain ⟨T, hT⟩ := exists_jetComp he (imQCLM ∘L ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
  have h := integral_inner_signatureAt he (T c) (contMDiff_imQCLM hθ)
  have hr : ∫ x, ⟪((T c).1 x).1, signature he (fun y => imQCLM (θ y)) x⟫ ∂frameVolume e = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [hT c] with x hx
    rw [hx, signature_imQCLM he (hθ.mdifferentiableAt (by simp))]
    simp [inner_eq_coord, hθc]
  rw [hr] at h
  rw [eq_neg_iff_add_eq_zero, ← integral_add iF iA, ← h]
  refine integral_congr_ae ?_
  filter_upwards [hT c] with x hx
  rw [hx, inner_eq_coord, ← Finset.sum_add_distrib]
  simp only [reCoord_imQCLM, mul_zero, zero_add, imCoord_imQCLM, imCoord_signatureAt,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_snd', curvature, areaComponent]
  exact Finset.sum_congr rfl fun k _ => by ring

variable {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} {θ : M → Fin 3 → ℝ}
  {r K Θ : ℝ} {c : Configuration he}

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M] in
/-- The Weitzenböck integrand on a monopole, by the equations. -/
theorem weitzenbockDensity_of_seibergWittenAt {x : M}
    {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (hJ : seibergWittenAt he u η x J = 0) :
    weitzenbockDensity he u x J =
      -(∑ i, ‖spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i‖ ^ 2)
        + (1 / 2) * (∑ k : Fin 3, (-η x ![e (k + 1) x, e (k + 2) x]
            - (1 / 4) * cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)))
          * cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)))
        - ∑ k, ⟪J.1.1, spinorRemainder he u k x
            (J.1.1, fun i => spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i)⟫ := by
  have hd : dirac he u x J.1.2 J.1.1 (fun j => (J.2 j).1) = 0 := congrArg Prod.fst hJ
  simp only [weitzenbockDensity, hd, curvature_eq_of_seibergWittenAt hJ, norm_zero]
  ring

omit [CompactSpace M] [T2Space M] in
/-- **The curvature equation paired with the form** at a point of the neck. -/
theorem Cylinder.IsEnergyRegion.sum_curvature_mul (hU : Cylinder.IsEnergyRegion he u η θ r U)
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {x : M} (hxU : x ∈ U) {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (hJ : seibergWittenAt he u η x J = 0) :
    ∑ k : Fin 3, curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2) * θ x k =
      (‖J.1.1‖ ^ 2 - 2 * Cylinder.normalBetaSq (direction he u x) J.1.1) / 4 - r := by
  have h := Cylinder.sum_direction_mul_cliffordCLM (hn x) J.1.1
  simp only [curvature_eq_of_seibergWittenAt hJ, hU.form_eq x hxU, hU.perturbation_eq x hxU,
    Fin.sum_univ_three] at h ⊢
  linear_combination (-1 / 4 : ℝ) * h - r * hn x

omit [CompactSpace M] [T2Space M] in
/-- The combined integrand on the neck is minus the energy. -/
theorem neck_integrand_eq (hU : Cylinder.IsEnergyRegion he u η θ r U)
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {x : M} (hxU : x ∈ U) {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (hJ : seibergWittenAt he u η x J = 0) :
    ∑ i, ‖spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i‖ ^ 2
        + (‖J.1.1‖ ^ 2 - 4 * r) ^ 2 / 8
        + 2 * r * Cylinder.normalBetaSq (direction he u x) J.1.1 =
      -(weitzenbockDensity he u x J + 2 * r * ∑ k : Fin 3,
        curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2) * θ x k) := by
  rw [hU.sum_curvature_mul hn hxU hJ, weitzenbockDensity_of_seibergWittenAt hJ,
    hU.remainder_eq x hxU]
  have h := Cylinder.sum_direction_mul_cliffordCLM (hn x) J.1.1
  have h4 := sum_cliffordCLM_sq (hn x) J.1.1
  simp only [hU.perturbation_eq x hxU, Fin.sum_univ_three] at h h4 ⊢
  linear_combination (-1 / 8 : ℝ) * h4 - (r / 2) * h

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [CompactSpace M] [T2Space M] in
/-- Outside the neck the quartic term absorbs the combined integrand. -/
theorem outside_integrand_le
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {x : M} (hK0 : 0 ≤ K) (hK : ∀ k, ‖spinorRemainder he u k x‖ ≤ K) (hΘ : ∀ k, |θ x k| ≤ Θ)
    {J : (ℍ[ℝ] × (Fin 3 → ℝ)) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ))}
    (hJ : seibergWittenAt he u η x J = 0) :
    (1 / 2) * ∑ i, ‖spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i‖ ^ 2
        + ‖J.1.1‖ ^ 4 / 16 ≤
      8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2
        + 3 * ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2
        - (weitzenbockDensity he u x J + 2 * r * ∑ k : Fin 3,
          curvature he u x J.1.2 (fun i => (J.2 i).2) (k + 1) (k + 2) * θ x k) := by
  rw [weitzenbockDensity_of_seibergWittenAt hJ]
  simp only [curvature_eq_of_seibergWittenAt hJ]
  have h4 := sum_cliffordCLM_sq (hn x) J.1.1
  generalize hV : (fun i => spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i) = V
  have hV' : ∀ i, spinorDeriv he u x J.1.2 J.1.1 (fun j => (J.2 j).1) i = V i := congrFun hV
  simp only [hV']
  generalize hβ : (fun k => cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x))) = β
  have hβ' : ∀ k, cliffordCLM k J.1.1 (J.1.1 * imQ (direction he u x)) = β k := congrFun hβ
  simp only [hβ'] at h4 ⊢
  generalize hη' : (fun k : Fin 3 => η x ![e (k + 1) x, e (k + 2) x]) = q
  have hq' : ∀ k : Fin 3, η x ![e (k + 1) x, e (k + 2) x] = q k := congrFun hη'
  simp only [hq']
  have hR : ∀ k, -⟪J.1.1, spinorRemainder he u k x (J.1.1, V)⟫ ≤
      K * ‖J.1.1‖ * (‖J.1.1‖ + ∑ i, ‖V i‖) := fun k => by
    refine (neg_le_abs _).trans ((abs_real_inner_le_norm _ _).trans ?_)
    rw [mul_comm K, mul_assoc]
    refine mul_le_mul_of_nonneg_left (((spinorRemainder he u k x).le_opNorm _).trans
      (mul_le_mul (hK k) ?_ (norm_nonneg _) hK0)) (norm_nonneg _)
    refine norm_prod_le_iff.2 ⟨le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => norm_nonneg _),
      (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_⟩
    exact (Finset.single_le_sum (fun i _ => norm_nonneg (V i)) (Finset.mem_univ i)).trans
      (le_add_of_nonneg_left (norm_nonneg _))
  have key := weitzenbock_pointwise_le (V := fun i => ‖V i‖) (η := fun k => q k + r * θ x k)
    (β := β) (p := ‖J.1.1‖) (K := K) h4
  have hsq : ∀ k, 2 * (q k + r * θ x k) ^ 2 - 2 * r * θ x k * q k ≤
      3 * q k ^ 2 + 3 * r ^ 2 * Θ ^ 2 := fun k => by
    have ht : θ x k ^ 2 ≤ Θ ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (hΘ k) 2
    nlinarith [sq_nonneg (q k - r * θ x k), mul_le_mul_of_nonneg_left ht (sq_nonneg r)]
  have hR0 := hR 0; have hR1 := hR 1; have hR2 := hR 2
  have ha0 := neg_le_abs ((q 0 + r * θ x 0) * β 0)
  have ha1 := neg_le_abs ((q 1 + r * θ x 1) * β 1)
  have ha2 := neg_le_abs ((q 2 + r * θ x 2) * β 2)
  have hs0 := hsq 0; have hs1 := hsq 1; have hs2 := hsq 2
  simp only [Fin.sum_univ_three] at key h4 hR0 hR1 hR2 ⊢
  linarith

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [BoundarylessManifold I M]
  [T2Space M] [CompactSpace M] in
/-- `|β|²` of a measurable spinor is measurable. -/
theorem aestronglyMeasurable_two_mul_normalBetaSq
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {μ : Measure M} {ψ : M → ℍ[ℝ]}
    (hψ : AEStronglyMeasurable ψ μ) (r : ℝ) :
    AEStronglyMeasurable (fun x => 2 * r * Cylinder.normalBetaSq (direction he u x) (ψ x)) μ := by
  have hn : ∀ k, AEStronglyMeasurable (fun x => direction he u x k) μ := fun k =>
    ((continuous_apply k).comp hdir.continuous).aestronglyMeasurable
  have hI := Quaternion.continuous_imI.comp_aestronglyMeasurable hψ
  have hJ := Quaternion.continuous_imJ.comp_aestronglyMeasurable hψ
  have hK := Quaternion.continuous_imK.comp_aestronglyMeasurable hψ
  exact ((((hI.pow 2).add (hJ.pow 2)).add (hK.pow 2)).sub
    (((((hn 0).mul hI).add ((hn 1).mul hJ)).add ((hn 2).mul hK)).pow 2)).const_mul (2 * r)

/-- **The energy of the neck.**  The bound sees the neck through the level only. -/
theorem IsMonopole.neck_energy_le (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hU : Cylinder.IsEnergyRegion he u η θ r U) (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hr : 0 ≤ r)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hK0 : 0 ≤ K) (hK : ∀ x ∉ U, ∀ k, ‖spinorRemainder he u k x‖ ≤ K)
    (hΘ : ∀ x ∉ U, ∀ k, |θ x k| ≤ Θ) (hc : IsMonopole he u η c) :
    (∫ x in U, (∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
            (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + (‖(c.1 x).1.1‖ ^ 2 - 4 * r) ^ 2 / 8
          + 2 * r * Cylinder.normalBetaSq (direction he u x) (c.1 x).1.1) ∂frameVolume e)
        + ∫ x in Uᶜ, ((1 / 2) * ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
            (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + ‖(c.1 x).1.1‖ ^ 4 / 16) ∂frameVolume e ≤
      2 * r * (∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
          ∂frameVolume e)
        + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2) * (frameVolume e).real Uᶜ
        + 3 * ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨hψ, hV, -, hβ⟩ := memLp_configuration_fields hE hdir c
  obtain ⟨hwi, hw0⟩ := integral_weitzenbockDensity hE hdir hn c
  obtain ⟨hFi, hF0⟩ := integral_sum_curvature_mul hE hdir c hθ hθc
  set ψ : M → ℍ[ℝ] := fun x => (c.1 x).1.1
  set V : Fin 3 → M → ℍ[ℝ] := fun i x =>
    spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1 (fun j => ((c.1 x).2 j).1) i
  set η' : Fin 3 → M → ℝ := fun k x => η x ![e (k + 1) x, e (k + 2) x]
  set β : Fin 3 → M → ℝ := fun k x => cliffordCLM k (ψ x) (ψ x * imQ (direction he u x))
  have hψ4 : ∀ x, ∑ k, β k x ^ 2 = ‖ψ x‖ ^ 4 := fun x => sum_cliffordCLM_sq (hn x) _
  set A := ∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
    ∂frameVolume e
  set Φ : M → ℝ := fun x => weitzenbockDensity he u x (c.1 x) + 2 * r * ∑ k : Fin 3,
    curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) * θ x k with hΦ
  have iΦ : Integrable Φ (frameVolume e) := hwi.add (hFi.const_mul _)
  have hΦ0 : ∫ x, Φ x ∂frameVolume e = -(2 * r * A) := by
    rw [hΦ, integral_add hwi (hFi.const_mul _), hw0, integral_const_mul, hF0, zero_add]
    ring
  -- integrability
  have iη : Integrable (fun x => ∑ k, η' k x ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun k _ => (hη k).integrable_sq
  have i4 : Integrable (fun x => ‖ψ x‖ ^ 4) (frameVolume e) :=
    (integrable_finsetSum Finset.univ fun k _ => (hβ k).integrable_sq).congr (ae_of_all _ hψ4)
  have iV : Integrable (fun x => ∑ i, ‖V i x‖ ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun i _ => (hV i).norm.integrable_sq
  have hψm : AEStronglyMeasurable ψ (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).continuous.comp_aestronglyMeasurable
      hψ.aestronglyMeasurable
  have iq : Integrable (fun x => (‖ψ x‖ ^ 2 - 4 * r) ^ 2 / 8) (frameVolume e) := by
    refine ((i4.const_mul (1 / 4)).add (integrable_const (4 * r ^ 2))).mono'
      ((Continuous.comp_aestronglyMeasurable (g := fun p : ℍ[ℝ] => (‖p‖ ^ 2 - 4 * r) ^ 2 / 8)
        (by fun_prop) hψm)) ?_
    refine ae_of_all _ fun x => ?_
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [sq_nonneg (‖ψ x‖ ^ 2 + 4 * r)]
  have ib : Integrable (fun x => 2 * r * Cylinder.normalBetaSq (direction he u x) (ψ x))
      (frameVolume e) := by
    refine ((i4.add (integrable_const (1 : ℝ))).const_mul r).mono'
      (aestronglyMeasurable_two_mul_normalBetaSq hdir hψm r) (ae_of_all _ fun x => ?_)
    have h0 := Cylinder.normalBetaSq_nonneg (hn x) (ψ x)
    have h1 := Cylinder.normalBetaSq_le (direction he u x) (ψ x)
    simp only [Pi.add_apply, Real.norm_eq_abs]
    rw [abs_of_nonneg (by positivity)]
    nlinarith [mul_nonneg hr (sq_nonneg (‖ψ x‖ ^ 2 - 1))]
  -- the neck
  have hin : ∫ x in U, (∑ i, ‖V i x‖ ^ 2 + (‖ψ x‖ ^ 2 - 4 * r) ^ 2 / 8
      + 2 * r * Cylinder.normalBetaSq (direction he u x) (ψ x)) ∂frameVolume e = -∫ x in U, Φ x ∂frameVolume e := by
    rw [← integral_neg]
    refine setIntegral_congr_ae hU.isOpen.measurableSet ?_
    filter_upwards [hc] with x hx hxU
    exact neck_integrand_eq hU hn hxU hx
  -- the complement
  have hout : ∫ x in Uᶜ, ((1 / 2) * ∑ i, ‖V i x‖ ^ 2 + ‖ψ x‖ ^ 4 / 16) ∂frameVolume e ≤
      ∫ x in Uᶜ, ((8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2
        + 3 * ∑ k, η' k x ^ 2) - Φ x) ∂frameVolume e := by
    refine setIntegral_mono_on_ae ((iV.const_mul _).add (i4.div_const _)).integrableOn
      (((integrable_const _).add (iη.const_mul 3)).sub iΦ).integrableOn
      hU.isOpen.measurableSet.compl ?_
    filter_upwards [hc] with x hx hxU
    exact outside_integrand_le hn hK0 (hK x hxU) (hΘ x hxU) hx
  have i0 : Integrable (fun x => 8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2
      + 3 * ∑ k, η' k x ^ 2) (frameVolume e) := (integrable_const _).add (iη.const_mul 3)
  have hsplit := integral_add_compl hU.isOpen.measurableSet iΦ
  rw [integral_sub i0.integrableOn iΦ.integrableOn,
    integral_add (integrable_const _) (iη.const_mul 3).integrableOn, setIntegral_const,
    integral_const_mul, smul_eq_mul] at hout
  simp only [η'] at hout
  change _ + (∫ x in Uᶜ, ((1 / 2) * ∑ i, ‖V i x‖ ^ 2 + ‖ψ x‖ ^ 4 / 16) ∂frameVolume e) ≤ _
  rw [hin]
  linarith [hΦ0, hsplit, hout]

/-- **The deficit of the neck** is four times the level up to the complement of the neck. -/
theorem IsMonopole.abs_neck_deficit_le (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hU : Cylinder.IsEnergyRegion he u η θ r U) (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hΘ : ∀ x ∉ U, ∀ k, |θ x k| ≤ Θ) (hc : IsMonopole he u η c) :
    |(∫ x in U, (4 * r - ‖(c.1 x).1.1‖ ^ 2 + 2 * Cylinder.normalBetaSq (direction he u x) (c.1 x).1.1) ∂frameVolume e)
        - 4 * ∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
          ∂frameVolume e| ≤
      (∫ x in Uᶜ, ‖(c.1 x).1.1‖ ^ 4 / 16 ∂frameVolume e)
        + 18 * Θ ^ 2 * (frameVolume e).real Uᶜ
        + 2 * ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨-, -, -, hβ⟩ := memLp_configuration_fields hE hdir c
  obtain ⟨hFi, hF0⟩ := integral_sum_curvature_mul hE hdir c hθ hθc
  set G : M → ℝ := fun x => ∑ k : Fin 3,
    curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) * θ x k with hG
  set β : Fin 3 → M → ℝ := fun k x =>
    cliffordCLM k (c.1 x).1.1 ((c.1 x).1.1 * imQ (direction he u x))
  have hψ4 : ∀ x, ∑ k, β k x ^ 2 = ‖(c.1 x).1.1‖ ^ 4 := fun x => sum_cliffordCLM_sq (hn x) _
  have iη : Integrable (fun x => ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun k _ => (hη k).integrable_sq
  have i4 : Integrable (fun x => ‖(c.1 x).1.1‖ ^ 4) (frameVolume e) :=
    (integrable_finsetSum Finset.univ fun k _ => (hβ k).integrable_sq).congr (ae_of_all _ hψ4)
  have hin : ∫ x in U, (4 * r - ‖(c.1 x).1.1‖ ^ 2 + 2 * Cylinder.normalBetaSq (direction he u x) (c.1 x).1.1)
      ∂frameVolume e = -4 * ∫ x in U, G x ∂frameVolume e := by
    rw [← integral_const_mul]
    refine setIntegral_congr_ae hU.isOpen.measurableSet ?_
    filter_upwards [hc] with x hx hxU
    simp only [hG, hU.sum_curvature_mul hn hxU hx]
    ring
  have hbound : ∫ x in Uᶜ, 4 * |G x| ∂frameVolume e ≤ ∫ x in Uᶜ, (‖(c.1 x).1.1‖ ^ 4 / 16
      + (18 * Θ ^ 2 + 2 * ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2)) ∂frameVolume e := by
    refine setIntegral_mono_on_ae (hFi.abs.const_mul 4).integrableOn
      ((i4.div_const _).add ((integrable_const _).add (iη.const_mul 2))).integrableOn
      hU.isOpen.measurableSet.compl ?_
    filter_upwards [hc] with x hx hxU
    have hk : ∀ k : Fin 3,
        4 * |curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (k + 1) (k + 2) * θ x k| ≤
          β k x ^ 2 / 16 + 6 * Θ ^ 2 + 2 * η x ![e (k + 1) x, e (k + 2) x] ^ 2 := fun k => by
      set q := η x ![e (k + 1) x, e (k + 2) x]
      rw [curvature_eq_of_seibergWittenAt hx k, abs_mul]
      change 4 * (|-q - 1 / 4 * β k x| * |θ x k|) ≤ _
      have h1 : |-q - 1 / 4 * β k x| ≤ |q| + |β k x| / 4 :=
        (abs_sub _ _).trans (by rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; linarith)
      have h2 := mul_le_mul h1 (hΘ x hxU k) (abs_nonneg _) (by positivity)
      nlinarith [sq_nonneg (|β k x| - 8 * Θ), sq_nonneg (|q| - Θ), sq_abs (β k x), sq_abs q]
    have h4 := hψ4 x
    have hk0 := hk 0; have hk1 := hk 1; have hk2 := hk 2
    simp only [hG, Fin.sum_univ_three] at h4 ⊢
    have ht := abs_add_three
      (curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (0 + 1) (0 + 2) * θ x 0)
      (curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (1 + 1) (1 + 2) * θ x 1)
      (curvature he u x (c.1 x).1.2 (fun m => ((c.1 x).2 m).2) (2 + 1) (2 + 2) * θ x 2)
    linarith
  have iη2 : Integrable (fun x => 18 * Θ ^ 2
      + 2 * ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2) (frameVolume e) :=
    (integrable_const _).add (iη.const_mul 2)
  rw [integral_add (i4.div_const _).integrableOn iη2.integrableOn,
    integral_add (integrable_const _) (iη.const_mul 2).integrableOn, setIntegral_const,
    integral_const_mul, integral_const_mul, smul_eq_mul] at hbound
  have hsplit : (∫ x in U, G x ∂frameVolume e) + ∫ x in Uᶜ, G x ∂frameVolume e =
      -∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
        ∂frameVolume e := (integral_add_compl hU.isOpen.measurableSet hFi).trans hF0
  have habs := abs_integral_le_integral_abs (μ := (frameVolume e).restrict Uᶜ) (f := G)
  rw [hin, abs_le]
  obtain ⟨ha, hb⟩ := abs_le.1 habs
  constructor <;> linarith

/-- **The energy of the neck per level.**  With bounds on the volume of the complement and on the
perturbation there, the energy and the deficit of the neck grow at most linearly in the level,
with a constant that does not depend on the length of the neck. -/
theorem IsMonopole.neck_energy_le_level (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hU : Cylinder.IsEnergyRegion he u η θ r U) (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hr : 0 ≤ r)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hK0 : 0 ≤ K) (hK : ∀ x ∉ U, ∀ k, ‖spinorRemainder he u k x‖ ≤ K)
    (hΘ : ∀ x ∉ U, ∀ k, |θ x k| ≤ Θ) {v N : ℝ} (hv : (frameVolume e).real Uᶜ ≤ v)
    (hN : ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e ≤ N)
    (hc : IsMonopole he u η c) :
    let A := ∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
      ∂frameVolume e
    let C := 8 * (2 * r + 4 + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2 + 18 * Θ ^ 2) * v
      + 5 * N)
    (∫ x in U, (∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
            (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + (‖(c.1 x).1.1‖ ^ 2 - 4 * r) ^ 2 / 8
          + 2 * r * Cylinder.normalBetaSq (direction he u x) (c.1 x).1.1) ∂frameVolume e) ≤ C * (1 + |A|) ∧
      |∫ x in U, (4 * r - ‖(c.1 x).1.1‖ ^ 2 + 2 * Cylinder.normalBetaSq (direction he u x) (c.1 x).1.1) ∂frameVolume e| ≤
        C * (1 + |A|) ∧
      ∫ x in Uᶜ, ‖(c.1 x).1.1‖ ^ 4 ∂frameVolume e ≤ 2 * C * (1 + |A|) := by
  intro A C
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨-, hV, -, hβ⟩ := memLp_configuration_fields hE hdir c
  have hEn := hc.neck_energy_le hE hdir hn hU hθ hθc hr hη hK0 hK hΘ
  have hX := hc.abs_neck_deficit_le hE hdir hn hU hθ hθc hη hΘ
  have i4 : Integrable (fun x => ‖(c.1 x).1.1‖ ^ 4) (frameVolume e) :=
    (integrable_finsetSum Finset.univ fun k _ => (hβ k).integrable_sq).congr
      (ae_of_all _ fun x => sum_cliffordCLM_sq (hn x) _)
  have iV : Integrable (fun x => ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
      (fun j => ((c.1 x).2 j).1) i‖ ^ 2) (frameVolume e) :=
    integrable_finsetSum _ fun i _ => (hV i).norm.integrable_sq
  have hsum : 0 ≤ ∫ x in U, (∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
      (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + (‖(c.1 x).1.1‖ ^ 2 - 4 * r) ^ 2 / 8
      + 2 * r * Cylinder.normalBetaSq (direction he u x) (c.1 x).1.1) ∂frameVolume e :=
    integral_nonneg fun x => by
      have := Cylinder.normalBetaSq_nonneg (hn x) (c.1 x).1.1
      positivity
  have hout : (∫ x in Uᶜ, ‖(c.1 x).1.1‖ ^ 4 ∂frameVolume e) / 16 ≤
      ∫ x in Uᶜ, ((1 / 2) * ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
        (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + ‖(c.1 x).1.1‖ ^ 4 / 16) ∂frameVolume e := by
    rw [← integral_div]
    exact integral_mono (i4.div_const _).integrableOn
      (((iV.const_mul _).add (i4.div_const _)).integrableOn)
      fun x => le_add_of_nonneg_left (by positivity)
  have h4 : 0 ≤ ∫ x in Uᶜ, ‖(c.1 x).1.1‖ ^ 4 ∂frameVolume e :=
    integral_nonneg fun x => by positivity
  have hN0 : 0 ≤ ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e :=
    integral_nonneg fun x => by positivity
  rw [integral_div] at hX
  have ha : (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2) * (frameVolume e).real Uᶜ ≤
      (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2) * v :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have hb : 18 * Θ ^ 2 * (frameVolume e).real Uᶜ ≤ 18 * Θ ^ 2 * v :=
    mul_le_mul_of_nonneg_left hv (by positivity)
  have hv0 : 0 ≤ v := measureReal_nonneg.trans hv
  have hA : 2 * r * A ≤ 2 * r * |A| := mul_le_mul_of_nonneg_left (le_abs_self A) (by positivity)
  have hp1 : 0 ≤ (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2 + 18 * Θ ^ 2) * v := by
    positivity
  have hr' : 0 ≤ r * |A| := by positivity
  have hA0 := abs_nonneg A
  have hN' : 0 ≤ N := hN0.trans hN
  have hCA : 8 * (2 * r * |A| + 4 * |A|
      + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2 + 18 * Θ ^ 2) * v + 5 * N) ≤
      C * (1 + |A|) := by
    simp only [C]
    nlinarith [mul_nonneg hp1 hA0, mul_nonneg hN' hA0]
  have hAdef : A = ∫ x, ∑ k : Fin 3,
      areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k ∂frameVolume e := rfl
  rw [← hAdef] at hEn hX
  obtain ⟨hX1, hX2⟩ := abs_le.1 hX
  have hb0 : 0 ≤ 18 * Θ ^ 2 * v := by positivity
  have hA1 := neg_abs_le A
  have hA2 := le_abs_self A
  refine ⟨?_, abs_le.2 ⟨?_, ?_⟩, ?_⟩ <;> linarith

/-- **The curvature along the neck in coordinates.**  For a map `φ` of a box of coordinates to
the neck which covers no more than `n` times, the square of the curvature along the neck has
integral bounded by the level, whatever the length of the box. -/
theorem IsMonopole.integral_comp_curvature_sq_le (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hU : Cylinder.IsEnergyRegion he u η θ r U) (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hr : 0 < r)
    (hη : ∀ k : Fin 3, MemLp (fun x => η x ![e (k + 1) x, e (k + 2) x]) 2 (frameVolume e))
    (hK0 : 0 ≤ K) (hK : ∀ x ∉ U, ∀ k, ‖spinorRemainder he u k x‖ ≤ K)
    (hΘ : ∀ x ∉ U, ∀ k, |θ x k| ≤ Θ) {v N : ℝ} (hv : (frameVolume e).real Uᶜ ≤ v)
    (hN : ∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e ≤ N)
    (hc : IsMonopole he u η c) {m : ℝ} (hm0 : 0 ≤ m)
    (hm : ∀ᵐ x ∂frameVolume e, x ∈ U → ‖(c.1 x).1.1‖ ^ 2 ≤ m)
    {φ : (Fin 3 → ℝ) → M} {B : Set (Fin 3 → ℝ)} {n : NNReal}
    (hφm : AEMeasurable φ (volume.restrict B))
    (hφ : (volume.restrict B).map φ ≤ n • (frameVolume e).restrict U) :
    ∫ y in B, ((‖(c.1 (φ y)).1.1‖ ^ 2
        - 2 * Cylinder.normalBetaSq (direction he u (φ y)) (c.1 (φ y)).1.1) / 4 - r) ^ 2 ≤
      n * (1 + m / (4 * r)) * (8 * (2 * r + 4
        + (8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * r ^ 2 * Θ ^ 2 + 18 * Θ ^ 2) * v + 5 * N)) *
        (1 + |∫ x, ∑ k : Fin 3, areaComponent e (direction he u) (k + 1) (k + 2) x * θ x k
          ∂frameVolume e|) := by
  have := isLocallyFiniteMeasure_frameVolume he
  have : IsFiniteMeasure (frameVolume e) := CompactSpace.isFiniteMeasure
  obtain ⟨hψ, hV, -, hβ⟩ := memLp_configuration_fields hE hdir c
  have hψm : AEStronglyMeasurable (fun x => (c.1 x).1.1) (frameVolume e) :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).continuous.comp_aestronglyMeasurable
      hψ.aestronglyMeasurable
  set F : M → ℝ := fun x =>
    ((‖(c.1 x).1.1‖ ^ 2 - 2 * Cylinder.normalBetaSq (direction he u x) (c.1 x).1.1) / 4 - r) ^ 2
  have hFm0 : AEStronglyMeasurable F (frameVolume e) := by
    have hb := (aestronglyMeasurable_two_mul_normalBetaSq hdir hψm (r := 1)).congr
      (ae_of_all _ fun x => by rw [mul_one])
    exact ((Continuous.comp_aestronglyMeasurable (g := fun t : ℝ => t / 4 - r) (by fun_prop)
      ((hψm.norm.pow 2).sub hb)).pow 2)
  have hFm : AEStronglyMeasurable F (n • (frameVolume e).restrict U) :=
    hFm0.restrict.mono_ac Measure.smul_absolutelyContinuous
  have hFi : Integrable F ((frameVolume e).restrict U) := by
    refine (integrable_const ((m / 4 + r) ^ 2)).mono' hFm0.restrict ?_
    rw [ae_restrict_iff' hU.isOpen.measurableSet]
    filter_upwards [hm] with x hx hxU
    have h1 := Cylinder.normalBetaSq_nonneg (hn x) (c.1 x).1.1
    have h2 := Cylinder.normalBetaSq_le (direction he u x) (c.1 x).1.1
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    exact sq_le_sq' (by linarith [hx hxU]) (by linarith [hx hxU])
  have i4 : Integrable (fun x => ‖(c.1 x).1.1‖ ^ 4) (frameVolume e) :=
    (integrable_finsetSum Finset.univ fun k _ => (hβ k).integrable_sq).congr
      (ae_of_all _ fun x => sum_cliffordCLM_sq (hn x) _)
  set G : M → ℝ := fun x => ∑ i, ‖spinorDeriv he u x (c.1 x).1.2 (c.1 x).1.1
      (fun j => ((c.1 x).2 j).1) i‖ ^ 2 + (‖(c.1 x).1.1‖ ^ 2 - 4 * r) ^ 2 / 8
      + 2 * r * Cylinder.normalBetaSq (direction he u x) (c.1 x).1.1 with hG
  have hGi : Integrable G ((frameVolume e).restrict U) := by
    refine (Integrable.add ?_ ?_).add ?_
    · exact (integrable_finsetSum _ fun i _ => (hV i).norm.integrable_sq).restrict
    · refine (((i4.const_mul (1 / 4)).add (integrable_const (4 * r ^ 2))).mono'
        (Continuous.comp_aestronglyMeasurable
          (g := fun p : ℍ[ℝ] => (‖p‖ ^ 2 - 4 * r) ^ 2 / 8) (by fun_prop) hψm)
        (ae_of_all _ fun x => ?_)).restrict
      simp only [Pi.add_apply, Real.norm_eq_abs]
      rw [abs_of_nonneg (by positivity)]
      nlinarith [sq_nonneg (‖(c.1 x).1.1‖ ^ 2 + 4 * r)]
    · refine (integrable_const (2 * r * m)).mono'
        (aestronglyMeasurable_two_mul_normalBetaSq hdir hψm r).restrict ?_
      rw [ae_restrict_iff' hU.isOpen.measurableSet]
      filter_upwards [hm] with x hx hxU
      have h1 := Cylinder.normalBetaSq_nonneg (hn x) (c.1 x).1.1
      have h2 := Cylinder.normalBetaSq_le (direction he u x) (c.1 x).1.1
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (by linarith [hx hxU]) (by positivity)
  have hle : ∫ x in U, F x ∂frameVolume e ≤
      (1 + m / (4 * r)) * ∫ x in U, G x ∂frameVolume e := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on_ae hFi (hGi.const_mul _) hU.isOpen.measurableSet ?_
    filter_upwards [hm] with x hx hxU
    refine (Cylinder.curvature_sq_le_energy hr (hn x) (hx hxU)).trans
      (mul_le_mul_of_nonneg_left ?_ (by positivity))
    simp only [hG, add_assoc]
    exact le_add_of_nonneg_left (by positivity)
  have hmap : ∫ y in B, F (φ y) ≤ n * ∫ x in U, F x ∂frameVolume e := by
    rw [← integral_map hφm (hFm.mono_measure hφ)]
    refine (integral_mono_measure hφ (ae_of_all _ fun x => sq_nonneg _)
      hFi.smul_measure_nnreal).trans ?_
    rw [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul]
  have h := (hc.neck_energy_le_level hE hdir hn hU hθ hθc hr.le hη hK0 hK hΘ hv hN).1
  refine hmap.trans ((mul_le_mul_of_nonneg_left (hle.trans
    (mul_le_mul_of_nonneg_left h (by positivity))) n.coe_nonneg).trans_eq ?_)
  ring

end SeibergWitten
