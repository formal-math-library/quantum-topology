/-
The monopoles near the vortices of a model.
-/
import Canon.Lemmas.MonopoleFloer.ConjugateHessian
import Canon.Lemmas.FurtherProofs.MonopoleKnot.BlowDown.Classes
import Canon.Lemmas.SeibergWitten.LargeField.Conjugate
import Canon.Lemmas.SeibergWitten.VortexLine.Degrees
import Canon.Lemmas.SeibergWitten.VortexLine.GaugedComponent
import Canon.Lemmas.SeibergWitten.VortexLine.NearApproximate
import Canon.Lemmas.SeibergWitten.VortexLine.OrbitEnergy
import Canon.Lemmas.SeibergWitten.VortexLine.VacuumDistance
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.Admissible
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.Kernel

/-!
# Monopoles near the vortices of a model

A model of an orbit set consists of a conjugate field, vortices along the orbits and a vacuum. The
solutions near its vortices give monopoles for the field itself.

## Main results

* `SeibergWitten.VortexLine.VortexModel.exists_isMonopole`: these monopoles.
* `SeibergWitten.VortexLine.VortexModel.exists_forall_isNear`: their spinors and their energy.
* `SeibergWitten.VortexLine.VortexModel.exists_gaugeField_eq`: monopoles whose spinors have the
  length of the vortices are gauge equivalent to them.
-/

open Complex Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot Set
open SeibergWitten.PlaneVortex SeibergWitten.LargeField SeibergWitten.SpinorFlow
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : ℕ → ℂ → ℝ}
  {ι : Type*} {T : ι → LinearTube e} {m : ι → ℕ} {δ ρ : ℝ} {α β : Y → ℍ[ℝ]}

theorem HasVortexNorm.congr (h : HasVortexNorm T g m δ ρ α) (hαβ : ∀ y, ‖β y‖ = ‖α y‖) :
    HasVortexNorm T g m δ ρ β := fun i p hp => by
  rw [hαβ]
  exact h i p hp

theorem HasVortexNorm.mono (h : HasVortexNorm T g m δ ρ α) {δ' : ℝ} (hδ : δ ≤ δ') :
    HasVortexNorm T g m δ' ρ α := fun i p hp => (h i p hp).trans hδ

variable [IsManifold (𝓡 3) ∞ Y] {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u X : (y : Y) → TangentSpace (𝓡 3) y} {v b l W : Y → Fin 3 → ℝ} {κ E L : ℝ} {σ k : Y → ℍ[ℝ]}

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Pairs near vortices are so for larger bounds. -/
theorem IsNear.mono {q α : ι → ℂ → ℂ} {x w : MonopoleFloer.Field Y} (h : IsNear T κ q α x δ ρ w)
    (hρ : 0 ≤ ρ) {δ' : ℝ} (hδ : δ ≤ δ') : IsNear T κ q α x δ' ρ w where
  smooth := h.smooth
  norm_sub_le i p hp := (h.norm_sub_le i p hp).trans (by gcongr)
  norm_vacuum_le y hy := ⟨(h.norm_vacuum_le y hy).1.trans (by gcongr),
    (h.norm_vacuum_le y hy).2.trans (by gcongr)⟩

/-- The part `α` of a multiple. -/
theorem alphaPath_smul (x : MonopoleFloer.Field Y) (c : ℝ) :
    alphaPath he u v (fun _ => (x.1, c • x.2)) 0 = c • alphaPath he u v (fun _ => x) 0 := by
  funext y
  simp only [alphaPath, alphaPart, Pi.smul_apply, mul_smul_comm, smul_mul_assoc, ← smul_sub]
  exact smul_comm _ _ _

/-- Zeros of the gradient give solutions with spinors of bounded length. -/
theorem isPath_of_gradient_eq_zero {r : ℝ} (hr : 0 < r) {x : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (h : gradient he u (perturbation v b r) x = 0) :
    IsPath he u v b r fun _ => (x.1, (√r)⁻¹ • x.2) := by
  rw [isPath_const_iff_gradient hr]
  have h1 : √r • (√r)⁻¹ • x.2 = x.2 := by
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hr).ne', one_smul]
  exact ⟨⟨hx.1, ((√r)⁻¹ • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hx.2⟩, by rwa [h1]⟩

/-- The curvature of the vacua for a conjugate field. -/
theorem starCurvature_eq_of_conjugate
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) (hX0 : ∀ y, X y ≠ 0)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k) (hk1 : ∀ y, Quaternion.normSq (k y) = 1)
    (hX : ∀ y, imQ (direction he X y) = star (k y) * imQ (direction he u y) * k y)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y) {U : Set Y} (hU : IsOpen U) {x : MonopoleFloer.Field Y}
    (hx : LargeField.IsVacuum he X v Uᶜ x) {y : Y} (hy : y ∈ U) :
    starCurvature he X x.1 y = W y := by
  have hk' := contMDiff_star_quaternion hk
  have hk1' (y : Y) : Quaternion.normSq (star (k y)) = 1 := by rw [Quaternion.normSq_star, hk1]
  have hXu := imQ_direction_eq_star hk1 hX
  have hn' := contMDiff_direction_conj hn hk hX
  rw [← hW U hU _ (hx.conjugateField hn' hX0 hk' hk1' hXu hU.isClosed_compl) y hy]
  exact (starCurvature_conjugateField hn' hX0 hk' hk1' hXu
    ((hx.contMDiffOn_form.contMDiffAt (by simpa using hU.mem_nhds hy)).mdifferentiableAt
      (by simp))).symm

omit [IsManifold (𝓡 3) ∞ Y] in
/-- There are points off the smaller tubes. -/
theorem exists_forall_notMem_image [Nonempty Y]
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius)) :
    ∃ y, ∀ i, y ∉ (T i).image ((T i).radius / 4) := by
  obtain hι | ⟨⟨i⟩⟩ := isEmpty_or_nonempty ι
  · exact ⟨Classical.arbitrary Y, fun i => hι.elim i⟩
  · have h := (T i).radius_pos
    refine ⟨T i (0, (((T i).radius / 2 : ℝ) : ℂ)), notMem_image hd ?_ (fun j => ?_) ?_⟩
    · rw [norm_real, Real.norm_of_nonneg (by positivity)]
      linarith
    · have := (T j).radius_pos
      linarith
    · rw [norm_real, Real.norm_of_nonneg (by positivity)]
      linarith

/-- The tubes of a model are adapted to its field. -/
theorem VortexModel.isAdapted (D : VortexModel he u v T κ g m)
    (hT : ∀ i, (T i).IsAdapted he u v b) (i : ι) : (T i).IsAdapted he D.field v b :=
  ⟨(D.isVortexSet.isAdapted i).direction_eq, (hT i).field_eq, (hT i).perturbation_eq⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Conjugate pairs have the same energy. -/
theorem energy_conjugateField (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hu0 : ∀ y, u y ≠ 0) (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ k)
    (hk1 : ∀ y, Quaternion.normSq (k y) = 1)
    (hX : ∀ y, imQ (direction he X y) = star (k y) * imQ (direction he u y) * k y)
    {x : MonopoleFloer.Field Y} (hx : IsSmoothField x) :
    energy he X l W (conjugateField he u k x) = energy he u l W x := by
  simp only [energy,
    starCurvature_conjugateField hn hu0 hk hk1 hX (hx.1.mdifferentiableAt (by simp))]

variable [T2Space Y] [CompactSpace Y]

/-- The solutions near the vortices of a model give monopoles for the field itself. -/
theorem VortexModel.exists_isMonopole [ConnectedSpace Y] (hκ : 0 < κ)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hu0 : ∀ y, u y ≠ 0)
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hq : ∀ r, IsTame he u (perturbation v b r)) (D : VortexModel he u v T κ g m) {C ρ₀ : ℝ}
    (h : ∀ ρ, ρ₀ ≤ ρ → ∃ w, IsApproximate T κ (fun i => realConnection (g (m i)))
          (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum D.correction C ρ w ∧
        gradient he D.field (perturbation v b (2 * κ * ρ ^ 2)) w = 0 ∧
        ∀ hn hs, Function.Bijective
          (sliceOperator (he := he) (u := D.field) (x := w) hn isSmoothMap_zero hs)) :
    ∃ ρ₁, ∀ ρ, ρ₁ ≤ ρ → ∃ w,
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) w ∧
      MonopoleFloer.IsNondegenerate he u (perturbation v b (2 * κ * ρ ^ 2)) (blowUp e w) ∧
      IsApproximate T κ (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum D.correction C ρ
        (conjugateField he u D.turn w) := by
  obtain ⟨y₀, hy₀⟩ := exists_forall_notMem_image hd
  refine ⟨max ρ₀ (max 1 (C / √(2 * κ) + 1)), fun ρ hρ => ?_⟩
  obtain ⟨w, hw, hw0, hwb⟩ := h ρ ((le_max_left _ _).trans hρ)
  have hn := contMDiff_direction he u hu hu0
  have hn' := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  have hk := contMDiff_star_quaternion D.contMDiff_turn
  have hk1 (y : Y) : Quaternion.normSq (star (D.turn y)) = 1 := by
    rw [Quaternion.normSq_star, D.normSq_turn]
  have hku := imQ_direction_eq_star D.normSq_turn D.imQ_direction
  have h1 := conjugateField_star hk hk1 hku w
  simp only [star_star] at h1
  have hs := hw.smooth.conjugateField hn' hk
  have hmon : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2))
      (conjugateField he D.field (fun y => star (D.turn y)) w) := by
    refine ⟨⟨hs, ?_⟩, fun h0 => ?_⟩
    · rw [gradient_perturbation_conjugateField hn' D.field_ne_zero hk hk1 hku hw.smooth, hw0]
      exact Prod.ext rfl (funext fun _ => zero_mul _)
    · have h2 : w.2 y₀ * star (D.turn y₀) = 0 := congrFun h0 y₀
      have h3 : w.2 y₀ = 0 := by
        have h4 := congrArg (· * D.turn y₀) h2
        simpa only [mul_assoc, Quaternion.star_mul_self, D.normSq_turn, Quaternion.coe_one, mul_one,
          zero_mul] using h4
      have h4 := notMem_iUnion_orbit hy₀
      have h5 := (hw.norm_vacuum_le y₀ hy₀).2
      have h6 : 0 < √(2 * κ) := Real.sqrt_pos.2 (by positivity)
      have h7 := (le_max_right _ _).trans hρ
      have h8 : 0 < ρ := one_pos.trans_le ((le_max_left _ _).trans h7)
      rw [h3, zero_sub, norm_neg, norm_smul, D.isVortexSet.isVacuum.norm_eq_one y₀ h4, mul_one,
        Real.norm_of_nonneg (by positivity), ← le_div_iff₀ h6] at h5
      linarith [(le_max_right _ _).trans h7]
  refine ⟨_, hmon, (hmon.isNondegenerate_blowUp_iff hu hu0 (hq _)).2 ?_, by rwa [h1]⟩
  exact bijective_sliceOperator_conjugateField hn' D.field_ne_zero hk hk1 hku (c := 0) rfl rfl
    isSmoothMap_zero _ _ hw.smooth _ (hwb _ _)

variable [Fintype ι]

/-- **The energy of the monopoles near the vortices of a model** is the action of the orbits. -/
theorem VortexModel.exists_abs_energy_sub_le (hκ : 0 < κ) (hg : ∀ d, IsRadialVortex κ d (g d))
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y)
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (D : VortexModel he u v T κ g m) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ρ₀ : ℝ, 0 < δ ∧ ∀ ρ, ρ₀ ≤ ρ → ∀ w,
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) w →
      IsNear T κ (fun i => realConnection (g (m i))) (fun i z => z ^ m i * Real.exp (g (m i) z))
        D.vacuum δ ρ (conjugateField he u D.turn w) →
      |energy he u l W w - ∑ i, m i * (T i).period| ≤ ε := by
  have hn := contMDiff_direction he u hu hu0
  have hn' := contMDiff_direction he D.field D.contMDiff_field D.field_ne_zero
  obtain ⟨N, hN⟩ := (finite_range m).bddAbove
  obtain ⟨η, ρ₁, hη, h1⟩ := VortexLine.exists_abs_energy_sub_le hκ D.contMDiff_field
    D.field_ne_zero hv hb hl hlv (fun U hU x hx y hy => starCurvature_eq_of_conjugate hn
      D.field_ne_zero D.contMDiff_turn D.normSq_turn D.imQ_direction hW hU hx hy) (D.isAdapted hT)
    hd N hε
  obtain ⟨r, hr, hrT⟩ := Pi.exists_forall_pos_add_lt fun i => half_pos (T i).radius_pos
  simp only [zero_add] at hrT
  obtain ⟨δ, ρ₂, hδ, h2⟩ := exists_norm_alphaPath_sub_le hκ hg m D.field_ne_zero
    hv.dotProduct_self (D.isAdapted hT) D.isVortexSet.isVacuum D.isVortexSet.eq_orbitSpinor
    (lt_min hη hr) (ε := 1 / 8) (by norm_num)
  refine ⟨δ, max 1 (max ρ₁ ρ₂), hδ, fun ρ hρ w hw hwn => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ0, hρ1, hρ2⟩ := hρ
  have hr0 : 0 < 2 * κ * ρ ^ 2 := by positivity
  have h3 := h2 ρ hρ2 _ hwn
  have h4 := isPath_of_gradient_eq_zero (he := he) (u := D.field) (v := v) (b := b) hr0 hwn.smooth
    (by
      rw [gradient_perturbation_conjugateField hn hu0 D.contMDiff_turn D.normSq_turn
        D.imQ_direction hw.smooth, hw.gradient_eq_zero]
      exact Prod.ext rfl (funext fun _ => zero_mul _))
  rw [← alphaPath_smul] at h3
  have h5 := h1 ρ hρ1 _ h4 (fun y hy => ?_) m (fun i => hN ⟨i, rfl⟩) fun i => ?_
  · rw [← energy_conjugateField hn hu0 D.contMDiff_turn D.normSq_turn D.imQ_direction hw.smooth]
    exact h5
  · have hsub (i : ι) : (T i).image (min η r) ⊆ (T i).image η :=
      image_mono fun p hp => show ‖p.2‖ < η from lt_of_lt_of_le hp (min_le_left η r)
    have hy' (i : ι) : y ∉ (T i).image (min η r) := fun h => hy i (hsub i h)
    have h6 := h3 y hy'
    have h7 : ‖D.vacuum.2 y‖ = 1 := D.isVortexSet.isVacuum.norm_eq_one y fun h => by
      obtain ⟨i, p, hp, rfl⟩ := mem_iUnion.1 h
      refine hy' i ⟨p, ?_, rfl⟩
      rw [mem_ofPred_eq, (hp : p.2 = 0), norm_zero]
      exact lt_min hη hr
    have h8 := norm_sub_norm_le (D.vacuum.2 y) (alphaPath he D.field v (fun _ =>
      ((conjugateField he u D.turn w).1, (√(2 * κ * ρ ^ 2))⁻¹ • (conjugateField he u D.turn w).2))
      0 y)
    rw [norm_sub_rev, h7] at h8
    nlinarith
  · have h6 := (T i).radius_pos
    obtain ⟨f, hf, h7⟩ := exists_hasTurns_of_norm_sub_lt (i := i) (s := (T i).radius / 2)
      ((isSmoothFunctionFamily_alphaPath hn' hv.smooth h4.smooth).contMDiff 0).continuous
      (fun y => imQ_mul_alphaPart (hv.dotProduct_self y)
        (dotProduct_direction_self he D.field (D.field_ne_zero y))) (D.isAdapted hT)
      D.isVortexSet.eq_orbitSpinor (by positivity) (by linarith) fun z hz =>
        (h3 _ fun j => notMem_image hd (s := fun _ => min η r) (by simpa [hz] using h6) (fun j => by
          have := (T j).radius_pos
          exact (min_le_right _ _).trans ((hrT j).le.trans (by linarith)))
          (by simpa only [hz] using (min_le_right _ _).trans (hrT i).le) j).trans_lt (by norm_num)
    refine ⟨f, hf, fun t => ?_⟩
    rw [← h7 t]
    push_cast
    rfl

/-- Monopoles near the vortices of a model have spinors of the same length, and their energy is the
action of the orbits. -/
theorem VortexModel.exists_forall_isNear (hκ : 0 < κ)
    (hg : ∀ d, IsRadialVortex κ d (g d))
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y)
    (hT : ∀ i, (T i).IsAdapted he u v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (D : VortexModel he u v T κ g m) (C : ℝ) (hδ : 0 < δ) :
    ∃ ρ₀, ∀ ρ, ρ₀ ≤ ρ → ∀ w,
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) w →
      IsApproximate T κ (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum D.correction C ρ
        (conjugateField he u D.turn w) →
      IsNear T κ (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum δ ρ (conjugateField he u D.turn w) ∧
      HasVortexNorm T g m δ ρ ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => w) 0) ∧
      |energy he u l W w - ∑ i, m i * (T i).period| ≤ δ := by
  obtain ⟨δ₂, ρ₂, hδ₂, h2⟩ := D.exists_abs_energy_sub_le hκ hg hu hu0 hv hb hl hlv hW hT hd hδ
  obtain ⟨δ₃, ρ₃, hδ₃, h3⟩ := exists_hasVortexNorm hκ hg m D.field_ne_zero hv.dotProduct_self
    (D.isAdapted hT) hd D.isVortexSet.isVacuum hδ
  obtain ⟨ρ₄, h4⟩ := exists_isNear_of_isApproximate (T := T) (x := D.vacuum)
    (fun i => isFramed_pow hκ (hg (m i)).contDiff (hg (m i)).isVortex)
    (fun i => (D.isVortexSet.isCorrection i).isDecaying) C (δ := min δ (min δ₂ δ₃)) (by positivity)
  refine ⟨max 1 (max ρ₂ (max ρ₃ ρ₄)), fun ρ hρ w hw hwa => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨hρ0, hρ2, hρ3, hρ4⟩ := hρ
  have h5 := h4 ρ hρ4 _ hwa
  have h6 : 0 ≤ ρ := by linarith
  refine ⟨h5.mono h6 (min_le_left _ _), (h3 ρ hρ3 _ (h5.mono h6
    ((min_le_right _ _).trans (min_le_right _ _)))).1.congr fun y => ?_,
    h2 ρ hρ2 w hw (h5.mono h6 ((min_le_right _ _).trans (min_le_left _ _)))⟩
  rw [Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul,
    norm_alphaPath_conjugateField D.normSq_turn D.imQ_direction]

/-- **Monopoles with the length of the vortices of a model** are gauge equivalent to the monopole
near them. -/
theorem VortexModel.exists_gaugeField_eq [ConnectedSpace Y] (hκ : 0 < κ)
    (hg : ∀ d, IsRadialVortex κ d (g d))
    (hu : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))
    (hu0 : ∀ y, u y ≠ 0) (hv : IsStableField he v) (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hq : ∀ r, IsTame he u (perturbation v b r))
    (hl : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ l) (hlv : ∀ y, l y ⬝ᵥ v y = 1)
    (hcurl : ∀ y k, frameCurl he (fun i y => l y i) k y = v y k)
    (hW : ∀ U : Set Y, IsOpen U → ∀ x, LargeField.IsVacuum he u v Uᶜ x → ∀ y ∈ U,
      starCurvature he u x.1 y = W y)
    (hT : ∀ i, (T i).IsAdapted he u v b) (hL : IsFlatBelow v L T) (hE : E < L)
    (D : VortexModel he u v T κ g m) {δ₀ ρ₀ : ℝ} (hδ₀ : 0 < δ₀) (hD : ∀ ρ, ρ₀ ≤ ρ → ∀ w w',
      IsNear T κ (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum δ₀ ρ w →
      IsNear T κ (fun i => realConnection (g (m i)))
        (fun i z => z ^ m i * Real.exp (g (m i) z)) D.vacuum δ₀ ρ w' →
      gradient he D.field (perturbation v b (2 * κ * ρ ^ 2)) w = 0 →
      gradient he D.field (perturbation v b (2 * κ * ρ ^ 2)) w' = 0 →
      ∃ γ ∈ gaugeGroup Y, gaugeField he D.field γ w = w') :
    ∃ δ ρ₁ : ℝ, 0 < δ ∧ ∀ ρ, ρ₁ ≤ ρ → ∀ x w,
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) x →
      energy he u l W x ≤ E →
      HasVortexNorm T g m δ ρ ((√(2 * κ * ρ ^ 2))⁻¹ • alphaPath he u v (fun _ => x) 0) →
      FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) w →
      IsNear T κ (fun i => realConnection (g (m i))) (fun i z => z ^ m i * Real.exp (g (m i) z))
        D.vacuum δ₀ ρ (conjugateField he u D.turn w) →
      ∃ γ ∈ gaugeGroup Y, gaugeField he u γ w = x := by
  have hn := contMDiff_direction he u hu hu0
  obtain ⟨N, hN⟩ := exists_degrees hκ hg D.contMDiff_field D.field_ne_zero hv hb hl hlv hcurl
    (fun U hU x hx y hy => starCurvature_eq_of_conjugate hn D.field_ne_zero D.contMDiff_turn
      D.normSq_turn D.imQ_direction hW hU hx hy) (D.isAdapted hT) hL hE
  obtain ⟨M, hM⟩ := (finite_range m).bddAbove
  obtain ⟨δ₁, ρ₁, hδ₁, h1⟩ := exists_eq_of_hasVortexNorm T hg (max N M)
  obtain ⟨ρ₂, h2⟩ := hN (min δ₀ δ₁) (by positivity)
  refine ⟨δ₁, max (max ρ₀ 1) (max ρ₁ ρ₂), hδ₁, fun ρ hρ x w hx hxE hxm hw hwn => ?_⟩
  simp only [max_le_iff] at hρ
  obtain ⟨⟨hρ0, hρ1⟩, hρ2, hρ3⟩ := hρ
  have hr : 0 < 2 * κ * ρ ^ 2 := by positivity
  have hgr {z : MonopoleFloer.Field Y}
      (hz : FurtherProofs.MonopoleKnot.IsMonopole he u (perturbation v b (2 * κ * ρ ^ 2)) z) :
      gradient he D.field (perturbation v b (2 * κ * ρ ^ 2))
        (conjugateField he u D.turn z) = 0 := by
    rw [gradient_perturbation_conjugateField hn hu0 D.contMDiff_turn D.normSq_turn D.imQ_direction
      hz.smooth, hz.gradient_eq_zero]
    exact Prod.ext rfl (funext fun _ => zero_mul _)
  set x' := conjugateField he u D.turn x with hx'
  obtain ⟨d, hdN, hdn, -, -, hd⟩ := h2 ρ hρ3 _
    (isPath_of_gradient_eq_zero hr (hx.smooth.conjugateField hn D.contMDiff_turn) (hgr hx))
    ((energy_conjugateField hn hu0 D.contMDiff_turn D.normSq_turn D.imQ_direction
      hx.smooth).trans_le hxE)
  have hdm : d = m := by
    refine h1 ρ hρ2 _ d m (fun i =>
      ⟨(hdN i).1.trans (le_max_left _ _), (hM ⟨i, rfl⟩).trans (le_max_right _ _)⟩)
      ((hdn.mono (min_le_right _ _)).congr fun y => ?_) hxm
    rw [alphaPath_smul, Pi.smul_apply, Pi.smul_apply, norm_smul, norm_smul,
      norm_alphaPath_conjugateField D.normSq_turn D.imQ_direction]
  subst hdm
  obtain ⟨γ, hγ, hγn⟩ := hd D.vacuum D.isVortexSet.isVacuum D.isVortexSet.eq_orbitSpinor
  have h3 : ((x'.1, √(2 * κ * ρ ^ 2) • (√(2 * κ * ρ ^ 2))⁻¹ • x'.2) : MonopoleFloer.Field Y) =
      x' := by
    rw [smul_smul, mul_inv_cancel₀ (Real.sqrt_pos.2 hr).ne', one_smul]
  rw [h3, hx', ← conjugateField_gaugeField D.normSq_turn D.imQ_direction] at hγn
  obtain ⟨γ', hγ', h4⟩ := hD ρ hρ0 _ _ hwn (hγn.mono (one_pos.trans_le hρ1).le (min_le_left _ _))
    (hgr hw) (hgr (hx.gaugeField (hq _) hu0 hn hγ))
  rw [← conjugateField_gaugeField D.normSq_turn D.imQ_direction] at h4
  have h5 := congrArg (conjugateField he D.field fun y => star (D.turn y)) h4
  rw [conjugateField_star D.contMDiff_turn D.normSq_turn D.imQ_direction,
    conjugateField_star D.contMDiff_turn D.normSq_turn D.imQ_direction] at h5
  refine ⟨_, mul_mem_gaugeGroup hγ' (inv_mem_gaugeGroup hγ), ?_⟩
  rw [← gaugeField_gaugeField hu0 (inv_mem_gaugeGroup hγ) hγ', h5, gaugeField_inv_gaugeField hu0 hγ]

end SeibergWitten.VortexLine
