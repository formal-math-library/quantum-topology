/-
The zeros of a section that follows surfaces and of a second section.
-/
import Canon.Lemmas.Manifold.SignedZeros.Polydisc
import Canon.Lemmas.SeibergWitten.SpinorFlow.CrossingPoints

/-!
# Zeros of a section that follows surfaces

Let `a` be sections of the first line bundle that follow surfaces with multiplicities, and `b` a
section of the second one with regular zeros.  The common zeros of `a` and `b` lie near the zeros of
`b` on the surfaces, and their number there is minus the multiplicity times the sign of the zero
of `b`.

## Main results

* `SeibergWitten.SpinorFlow.eventually_hasZeroNumber_add`: the number of common zeros.
-/

open Complex EmbeddedContact Filter Manifold Manifold3 Module Set Topology
open InstantonFloer.Closed (OrientedFrame)
open FurtherProofs.PropertyP (quaternionBasis)
open SeibergWitten.VortexLine (LinearTube)
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {o : Manifold.Orientation (𝓡 3) Y} (e : OrientedFrame o) [T2Space Y]
  {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ} {v n : Y → Fin 3 → ℝ}
  {ψ : (y : Y) → TangentSpace (𝓡 3) y} {K : Type*} [Finite K] {u : K → Parametrisation Y}
  {b : ℝ × Y → ℍ[ℝ]} {N : Type*} {l : Filter N} {a : N → ℝ × Y → ℍ[ℝ]}

omit [Finite K] [T2Space Y] in
/-- The sections `a` on the boundary of a small disc across one of the surfaces. -/
theorem eventually_hasWinding_crossing (hα : IsContactForm o α) {d : K → ℕ}
    (ha : Follows α v n d u l a) {k : K} {z : (u k).Domain} (hz : z ∈ (u k).interior)
    (hg : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (u k).map z)
    {ν : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {L : (ℂ × ℂ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hL : (quaternionBasis.map realAndVector).det (L ∘ pairBasis) < 0)
    (hν : ((crossingDeriv e (u k).map z ν).comp
      (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).det ≠ 0) {φ : ℍ[ℝ]} {r : ℝ} (hr : 0 < r)
    (h : ∀ w : ℂ × ℂ, ‖w‖ ≤ 2 * r →
      crossingMap e (u k).map z ν w ∈ (cylinderChart e ((u k).map z)).target ∧
      (∀ x ∈ fibre u (crossingPoint e (u k).map z ν w), w.1 = 0 ∧ x = ⟨k, chartPoint z w.2⟩) ∧
      LargeField.alphaPart (v (crossingPoint e (u k).map z ν w).2)
        (n (crossingPoint e (u k).map z ν w).2) φ ≠ 0) :
    ∀ᶠ j in l, Ends.HasWinding (fun t =>
      spinorInner (n (crossingPoint e (u k).map z ν (r * exp (2 * Real.pi * t * I), 0)).2)
        (a j (crossingPoint e (u k).map z ν (r * exp (2 * Real.pi * t * I), 0))) φ) 1
          (d k * -(SignType.sign ((crossingDeriv e (u k).map z ν).comp
            (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).det : ℤ)) := by
  let χ : ContDiffBump (0 : ℂ) := ⟨1, 2, one_pos, one_lt_two⟩
  let f : ℂ → ℝ × Y := fun w => crossingPoint e (u k).map z ν (r • χ w • w, 0)
  have hχ (w : ℂ) : ‖((r • χ w • w, 0) : ℂ × ℂ)‖ ≤ 2 * r := by
    have h1 : ‖r • χ w • w‖ ≤ 2 * r := by
      rw [norm_smul, norm_smul, Real.norm_of_nonneg hr.le, Real.norm_of_nonneg χ.nonneg]
      rcases lt_or_ge ‖w‖ 2 with h2 | h2
      · have h3 := mul_le_mul (χ.le_one (x := w)) h2.le (norm_nonneg w) zero_le_one
        nlinarith
      · rw [χ.zero_of_le_dist (by simpa using h2)]
        nlinarith
    rw [Prod.norm_def, norm_zero]
    exact max_le h1 (by positivity)
  have hχ1 {w : ℂ} (hw : ‖w‖ ≤ 1) : f w = crossingPoint e (u k).map z ν (r • w, 0) := by
    simp only [f]
    rw [χ.one_of_mem_closedBall (by simpa using hw), one_smul]
  have hf0 : f =ᶠ[𝓝 0] fun w => crossingPoint e (u k).map z ν (r • w, 0) := by
    filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) one_pos] with w hw
    exact hχ1 (by simpa using hw)
  have hσ := intersectionSign_crossingPoint e ν hα hg hL hr hf0
  have h1 := ha.eventually_hasWinding f φ ⟨k, z⟩ ?_ ?_ ?_ ?_ ?_
  · refine h1.mono fun j hj => ?_
    rw [hσ] at hj
    refine (congrArg (fun F => Ends.HasWinding F 1 _) (funext fun t => ?_)).mp hj
    have h2 : ‖exp (2 * Real.pi * t * I)‖ ≤ 1 := by
      simpa using (norm_exp_ofReal_mul_I (2 * Real.pi * t)).le
    rw [hχ1 h2, real_smul]
  · intro w
    have h2 := (h _ (hχ w)).1
    have h3 := (cylinderChart e ((u k).map z)).map_target h2
    have h4 := contMDiffAt_cylinderChart_symm e h3
    rw [(cylinderChart e ((u k).map z)).right_inv h2] at h4
    refine ContMDiffAt.comp (g := (cylinderChart e ((u k).map z)).symm) w h4 ?_
    refine ContDiffAt.contMDiffAt ?_
    have h5 : ContDiffAt ℝ ∞ (fun w : ℂ => r • χ w • w) w :=
      (χ.contDiffAt.smul contDiffAt_id).const_smul r
    change ContDiffAt ℝ ∞ (fun w => chartSurface e (u k).map z 0 + ν (r • χ w • w)) w
    exact contDiffAt_const.add (ν.contDiff.contDiffAt.comp w h5)
  · exact fun w _ => (h _ (hχ w)).2.2
  · refine ⟨hz, ?_⟩
    rw [hχ1 (by simp), smul_zero]
    exact (crossingPoint_zero e ν).symm
  · intro w hw x hx
    obtain ⟨h2, h3⟩ := (h _ (hχ w)).2.1 x hx
    have h4 : χ w = 1 := χ.one_of_mem_closedBall (by simpa using hw)
    rw [h4, one_smul] at h2
    exact ⟨(smul_eq_zero.1 h2).resolve_left hr.ne', h3.trans (by rw [chartPoint_zero])⟩
  · rw [hσ, neg_ne_zero]
    exact fun h2 => hν (sign_eq_zero_iff.1 ((by decide : ∀ s : SignType, (s : ℤ) = 0 → s = 0) _ h2))

/-- Sections of the two line bundles have only common zeros. -/
theorem eq_zero_of_add_eq_zero {v n : Fin 3 → ℝ} {a b : ℍ[ℝ]} (hn : n ⬝ᵥ n = 1)
    (ha : imQ v * a = a * imQ n) (hb : imQ v * b = -(b * imQ n)) (h : a + b = 0) : a = 0 := by
  rw [eq_neg_of_add_eq_zero_right h, mul_neg, neg_mul, neg_neg, ha, neg_eq_iff_add_eq_zero,
    ← two_smul ℝ, smul_eq_zero] at hb
  have h1 := congrArg (· * imQ n) (hb.resolve_left two_ne_zero)
  simpa [mul_assoc, imQ_mul_self_of_dotProduct_self hn] using h1

/-- The common zeros in a polydisc. -/
theorem hasZeroNumber_polydisc {D : Type*} [TopologicalSpace D] [ChartedSpace ℂ D] {g : D → ℝ × Y}
    {z : D} {ν : ℂ →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    (hn : Continuous n) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    {L : (ℂ × ℂ) ≃L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)} {e₁ e₂ : ℍ[ℝ]}
    (hL : ∀ c, L c = realAndVector (spinorSMul (n (g z).2) c.1 e₁ + spinorSMul (n (g z).2) c.2 e₂))
    {a b : ℝ × Y → ℍ[ℝ]} (ha : Continuous a) (hb : Continuous b)
    (hav : ∀ q, imQ (v q.2) * a q = a q * imQ (n q.2))
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2))) {r : ℝ} (hr : 0 < r)
    {s : SignType} (hs : s ≠ 0)
    (h : ∀ w : ℂ × ℂ, ‖w‖ ≤ r → ContDiffAt ℝ ∞ (crossingMap e g z ν) w ∧
      crossingMap e g z ν w ∈ (cylinderChart e (g z)).target ∧
      SignType.sign ((fderiv ℝ (crossingMap e g z ν) w).comp
        (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).det = s ∧
      ∀ a b : ℍ[ℝ], imQ (v (crossingPoint e g z ν w).2) * a =
          a * imQ (n (crossingPoint e g z ν w).2) →
        imQ (v (crossingPoint e g z ν w).2) * b = -(b * imQ (n (crossingPoint e g z ν w).2)) →
        a + b ≠ 0 → ‖spinorSMul (n (g z).2) (spinorInner (n (crossingPoint e g z ν w).2) a e₁) e₁ +
          spinorSMul (n (g z).2) (spinorInner (n (crossingPoint e g z ν w).2) b e₂) e₂ - (a + b)‖ <
            ‖a + b‖)
    (hi : InjOn (crossingMap e g z ν) (Metric.closedBall 0 r))
    (ha0 : ∀ w : ℂ × ℂ, ‖w.1‖ = r → ‖w.2‖ ≤ r → a (crossingPoint e g z ν w) ≠ 0)
    (hb0 : ∀ w : ℂ × ℂ, ‖w.1‖ ≤ r → ‖w.2‖ = r → b (crossingPoint e g z ν w) ≠ 0) {m m' : ℤ}
    (hm : Ends.HasWinding (fun t =>
      spinorInner (n (crossingPoint e g z ν (r * exp (2 * Real.pi * t * I), 0)).2)
        (a (crossingPoint e g z ν (r * exp (2 * Real.pi * t * I), 0))) e₁) 1 m)
    (hm' : Ends.HasWinding (fun t =>
      spinorInner (n (crossingPoint e g z ν (0, r * exp (2 * Real.pi * t * I))).2)
        (b (crossingPoint e g z ν (0, r * exp (2 * Real.pi * t * I)))) e₂) 1 m') :
    SignedZeros.HasZeroNumber (cylinderChart e) (crossingPoint e g z ν '' Metric.ball 0 r)
      (fun q => realAndVector (a q + b q)) (s * (m * m')) := by
  have hκ := isOrientedAtlas_cylinderChart e
  let κ := cylinderChart e (g z)
  let q := crossingPoint e g z ν
  let Φ : ℂ × ℂ → ℝ × EuclideanSpace ℝ (Fin 3) := fun p => crossingMap e g z ν (r • p)
  let V₀ : Set (ℂ × ℂ) := {p | ‖p.1‖ < 1 ∧ ‖p.2‖ < 1}
  have hV₀ : IsOpen V₀ := (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.norm continuous_const)
  have hrp {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) : ‖r • p‖ ≤ r := by
    rw [norm_smul, Real.norm_of_nonneg hr.le]
    exact mul_le_of_le_one_right hr.le (max_le hp.1 hp.2)
  have hV₀' {p : ℂ × ℂ} (hp : p ∈ V₀) : ‖r • p‖ ≤ r := hrp ⟨hp.1.le, hp.2.le⟩
  have hV : κ.symm '' (Φ '' V₀) = q '' Metric.ball 0 r := by
    have h1 : V₀ = Metric.ball 0 1 := by
      ext p
      simp [V₀, Prod.norm_def]
    have h2 := smul_unitBall (E := ℂ × ℂ) hr.ne'
    rw [Real.norm_of_nonneg hr.le] at h2
    rw [h1, ← h2, image_image, ← image_smul, image_image]
    rfl
  have hΦ : ContDiffOn ℝ ∞ Φ V₀ := fun p hp =>
    ((h _ (hV₀' hp)).1.comp p (contDiff_id.const_smul r).contDiffAt).contDiffWithinAt
  have hdet : ∀ p ∈ V₀, SignType.sign ((fderiv ℝ Φ p).comp
      (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).det = s := fun p hp => by
    have h1 := (((h _ (hV₀' hp)).1.differentiableAt (by simp)).hasFDerivAt.comp p
      ((hasFDerivAt_id p).const_smul r)).fderiv
    have h2 : (fderiv ℝ Φ p).comp (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ) =
        r • (fderiv ℝ (crossingMap e g z ν) (r • p)).comp
          (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ) := by
      refine (congrArg (fun M : ℂ × ℂ →L[ℝ] _ => M.comp
        (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)) h1).trans ?_
      ext <;> simp
    rw [h2, ← (h _ (hV₀' hp)).2.2.1]
    refine (congrArg SignType.sign (LinearMap.det_smul r _)).trans ?_
    rw [sign_mul, sign_pos (pow_pos hr _), one_mul]
  have hΦt : MapsTo Φ V₀ κ.target := fun p hp => (h _ (hV₀' hp)).2.1
  have hVo : IsOpen (κ.symm '' (Φ '' V₀)) :=
    SignedZeros.isOpen_image_of_det_ne_zero L hV₀ hΦ (fun p hp h0 => hs (by
      rw [← hdet p hp, h0, sign_zero])) hΦt
  -- the coordinates of the sections in the unit spinors
  have hq {p : ℂ × ℂ} (hp : ‖p.1‖ ≤ 1 ∧ ‖p.2‖ ≤ 1) : ContinuousAt (fun p => q (r • p)) p :=
    ContinuousAt.comp (g := κ.symm) (f := Φ) (κ.continuousAt_symm (h _ (hrp hp)).2.1)
      ((h _ (hrp hp)).1.continuousAt.comp (continuous_const_smul r).continuousAt)
  have hc (φ : ℍ[ℝ]) {c : ℝ × Y → ℍ[ℝ]} (hc : Continuous c) : Continuous fun x : ℝ × Y =>
      spinorInner (n x.2) (c x) φ := by
    simp only [← spinorForm_apply]
    exact ((continuous_spinorForm φ).comp (hn.comp continuous_snd)).clm_apply hc
  let A : ℝ × Y → ℂ := fun x => spinorInner (n x.2) (a x) e₁
  let B : ℝ × Y → ℂ := fun x => spinorInner (n x.2) (b x) e₂
  have h00 (φ : ℍ[ℝ]) (n : Fin 3 → ℝ) : spinorInner n 0 φ = 0 := by
    rw [← spinorForm_apply, map_zero]
  have hA0 {w : ℂ × ℂ} (hw : ‖w‖ ≤ r) (h0 : a (q w) ≠ 0) : A (q w) ≠ 0 := fun h1 => by
    have h2 := (h w hw).2.2.2 (a (q w)) 0 (hav _) (by simp) (by simpa using h0)
    simp only [A] at h1
    simp [q, h1, h00, spinorSMul_eq_sub] at h2
  have hB0 {w : ℂ × ℂ} (hw : ‖w‖ ≤ r) (h0 : b (q w) ≠ 0) : B (q w) ≠ 0 := fun h1 => by
    have h2 := (h w hw).2.2.2 0 (b (q w)) (by simp) (hbv _) (by simpa using h0)
    simp only [B] at h1
    simp [q, h1, h00, spinorSMul_eq_sub] at h2
  have h1 : SignedZeros.HasZeroNumber (fun _ => OpenPartialHomeomorph.refl (ℂ × ℂ)) V₀
      (fun p => (A (q (r • p)), B (q (r • p)))) (m * m') := by
    refine SignedZeros.hasZeroNumber_mul (a := fun p => A (q (r • p))) (b := fun p => B (q (r • p)))
      (fun p hp => ?_) (fun p hp => ?_) (fun p h1 h2 => ?_) (fun p h1 h2 => ?_) ?_ ?_
    · exact ((hc e₁ ha).continuousAt.comp (hq hp)).continuousWithinAt
    · exact ((hc e₂ hb).continuousAt.comp (hq hp)).continuousWithinAt
    · refine hA0 (hrp ⟨h1.le, h2⟩) (ha0 _ ?_ ?_)
      · simp [h1, abs_of_pos hr]
      · simpa [norm_smul, abs_of_pos hr] using mul_le_of_le_one_right hr.le h2
    · refine hB0 (hrp ⟨h1, h2.le⟩) (hb0 _ ?_ ?_)
      · simpa [norm_smul, abs_of_pos hr] using mul_le_of_le_one_right hr.le h1
      · simp [h2, abs_of_pos hr]
    · simpa [Prod.smul_mk] using hm
    · simpa [Prod.smul_mk] using hm'
  have h2 := hκ.hasZeroNumber_image (f := fun x => L (A x, B x)) (g z) L hV₀ hΦ ?_ hΦt hs hdet
    (fun p _ => rfl) h1
  · refine hV ▸ hκ.hasZeroNumber_of_segment hVo ?_ ?_ h2 fun x hx t ht => ?_
    · exact (L.continuous.comp ((hc e₁ ha).prodMk (hc e₂ hb))).continuousOn
    · exact (realAndVector.toLinearMap.continuous_of_finiteDimensional.comp
        (ha.add hb)).continuousOn
    · obtain ⟨w, hw, rfl⟩ : x ∈ q '' Metric.ball 0 r := hV ▸ hx
      have hw' : ‖w‖ ≤ r := (by simpa using hw : ‖w‖ < r).le
      let F := spinorSMul (n (g z).2) (A (q w)) e₁ + spinorSMul (n (g z).2) (B (q w)) e₂
      have h3 : L (A (q w), B (q w)) = realAndVector F := hL _
      rw [h3, ← map_smul, ← map_smul, ← map_add, map_eq_zero_iff _ realAndVector.injective,
        map_eq_zero_iff _ realAndVector.injective]
      by_cases h0 : a (q w) + b (q w) = 0
      · have h4 := eq_zero_of_add_eq_zero (hn1 _) (hav _) (hbv _) h0
        have h5 : b (q w) = 0 := by rwa [h4, zero_add] at h0
        have h6 : F = 0 := by simp [F, A, B, h4, h5, h00, spinorSMul_eq_sub]
        simp [h6, h0]
      · have h4 : ‖F - (a (q w) + b (q w))‖ < ‖a (q w) + b (q w)‖ :=
          (h w hw').2.2.2 _ _ (hav _) (hbv _) h0
        refine iff_of_false (fun h5 => ?_) fun h5 => ?_
        · have h6 : a (q w) + b (q w) = -((1 - t) • (F - (a (q w) + b (q w)))) := by
            rw [← sub_eq_zero, ← h5]
            module
          rw [h6, norm_neg, norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2), ← h6] at h4
          nlinarith [ht.1, norm_nonneg (F - (a (q w) + b (q w)))]
        · rw [h5, zero_sub, norm_neg] at h4
          exact lt_irrefl _ h4
  · intro p hp p' hp' he
    have h3 := hi (by simpa using hV₀' hp) (by simpa using hV₀' hp') he
    exact smul_right_injective _ hr.ne' h3

/-- **The common zeros near a zero of `b` on one of the surfaces.** -/
theorem exists_hasZeroNumber_crossing (hα : IsContactForm o α) (hv : Continuous v)
    (hn : Continuous n) (hv1 : ∀ y, v y ⬝ᵥ v y = 1) (hn1 : ∀ y, n y ⬝ᵥ n y = 1)
    (hu : ∀ k, IsFramedSurface α ψ (u k)) (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2))) {k : K} {z₀ : (u k).Domain}
    (hz₀ : z₀ ∈ (u k).interior) (hb0 : b ((u k).map z₀) = 0)
    (hf : (fibre u ((u k).map z₀)).Subsingleton) (hc : crossingSign n b (u k) z₀ ≠ 0) {d : K → ℕ}
    (ha : Follows α v n d u l a) {O : Set (ℝ × Y)} (hO : O ∈ 𝓝 ((u k).map z₀)) :
    ∃ V ⊆ O, IsOpen V ∧ (u k).map z₀ ∈ V ∧ ∀ᶠ j in l, SignedZeros.HasZeroNumber (cylinderChart e) V
      (fun q => realAndVector (a j q + b q)) (-(d k * crossingSign n b (u k) z₀)) := by
  obtain ⟨hm, hcomp, ht2, hus, -⟩ := hu k
  set g := (u k).map with hg_def
  set p := g z₀ with hp_def
  let κ := cylinderChart e p
  have hκ := isOrientedAtlas_cylinderChart e
  have hp : p ∈ κ.source := hκ.mem_source p
  have hint := (u k).isOpen_interior
  have hgs : ∀ᶠ y in 𝓝 z₀, ContMDiffAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) ∞ g y :=
    (hint.eventually_mem hz₀).mono fun y hy => hus.contMDiffAt (hint.mem_nhds hy)
  have hgd : MDifferentiableAt 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) g z₀ :=
    hgs.self_of_nhds.mdifferentiableAt (by simp)
  -- unit spinors and the derivative of `b` along the surface
  obtain ⟨e₁, he₁, he₁v⟩ := exists_unit_spinor (hv1 p.2) (hn1 p.2)
  obtain ⟨e₂, he₂, he₂v⟩ := exists_unit_spinor_neg (hv1 p.2) (hn1 p.2)
  obtain ⟨L, hL, hLdet⟩ := exists_lineEquiv (hv1 p.2) (hn1 p.2) he₁v he₂v he₁ he₂
  let D : ℂ →L[ℝ] ℍ[ℝ] := mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℍ[ℝ]) (fun y => b (g y)) z₀
  have hDv (h : ℂ) : imQ (v p.2) * D h = -(D h * imQ (n p.2)) := by
    refine eq_neg_of_add_eq_zero_left (Eq.trans (congrArg (lineMap (v p.2, n p.2))
      (mfderiv_section_eq e hgd hb h)) (lineMap_fderiv_eq_zero e hv hn hb hbv hb0 _))
  let δ : ℂ →L[ℝ] ℂ := (spinorForm e₂ (n p.2)).comp D
  have hδ : (SignType.sign δ.det : ℤ) = crossingSign n b (u k) z₀ := by
    rw [det_spinorForm_comp (hn1 p.2) he₂v he₂ hDv]
    rfl
  have hδ0 : δ.det ≠ 0 := fun h0 => hc (by rw [← hδ, h0, sign_zero]; rfl)
  have hDi : Function.Injective D :=
    Function.Injective.of_comp (f := spinorForm e₂ (n p.2))
      (LinearMap.equivOfDetNeZero _ hδ0).injective
  obtain ⟨ν, hν0, hνi⟩ := exists_crossing_map e hv hn hv1 hn1 hgd hb hbv hb0 hDi
  -- coordinates in which the surface is a plane
  let T := crossingDeriv e g z₀ ν
  let q := crossingPoint e g z₀ ν
  have hT : (T.comp (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).det ≠ 0 :=
    fun h => (LinearMap.bot_lt_ker_of_det_eq_zero h).ne'
      (LinearMap.ker_eq_bot.2 (hνi.comp L.symm.injective))
  have hqc : Tendsto q (𝓝 0) (𝓝 p) := tendsto_crossingPoint e ν hgd
  have h0 := eventually_contDiffAt_crossingMap e ν hgs
  have h1 := SignedZeros.eventually_sign_det_eq L h0.self_of_nhds
    (by rwa [(hasFDerivAt_crossingMap e ν hgd).fderiv])
  rw [(hasFDerivAt_crossingMap e ν hgd).fderiv] at h1
  have h2 := hqc.eventually (eventually_norm_sub_lt (v := fun q : ℝ × Y => v q.2)
    (n := fun q => n q.2) (hv.comp continuous_snd).continuousAt
    (hn.comp continuous_snd).continuousAt
      (hv1 _) (fun q => hn1 q.2) he₁v he₂v he₁ he₂)
  have h3 : ∀ᶠ x in 𝓝 p, LargeField.alphaPart (v x.2) (n x.2) e₁ ≠ 0 := by
    have h : Continuous fun x : ℝ × Y => LargeField.alphaPart (v x.2) (n x.2) e₁ := by
      have h4 := continuous_imQ.comp (hv.comp (continuous_snd (X := ℝ)))
      have h5 := continuous_imQ.comp (hn.comp (continuous_snd (X := ℝ)))
      exact (continuous_const.sub ((h4.mul continuous_const).mul h5)).const_smul (1 / 2 : ℝ)
    refine h.continuousAt.eventually_ne ?_
    have h4 : LargeField.alphaPart (v p.2) (n p.2) e₁ = e₁ := by
      rw [LargeField.alphaPart, he₁v, mul_assoc, imQ_mul_self_of_dotProduct_self (hn1 _),
        mul_neg_one]
      module
    rw [h4]
    exact norm_ne_zero_iff.1 (he₁.trans_ne one_ne_zero)
  have h4 := eventually_fibre_crossingPoint e hα hu hz₀ hf hνi
  have h5 := eventually_eq_zero_of_section_crossingPoint e ν hgd hb hb0 hν0 hDi
  obtain ⟨U, hU, hUi⟩ := exists_injOn_crossingMap e ν hgs hνi
  obtain ⟨ε, hε, h6⟩ := Metric.eventually_nhds_iff.1 (h0.and ((eventually_crossingMap_mem e ν
    hgd).and (h1.and (h2.and ((hqc.eventually (h3.and hO)).and (h4.and (h5.and hU)))))))
  obtain ⟨r, ⟨hr, hrε⟩, hrW⟩ := (Eventually.and (Ioo_mem_nhdsGT (half_pos hε))
    (eventually_hasWinding_section e ν hn hgs hb hb0 hν0 hδ0)).exists
  have h7 (w : ℂ × ℂ) (hw : ‖w‖ ≤ 2 * r) := @h6 w (by rw [dist_zero_right]; linarith)
  have h8 (w : ℂ × ℂ) (hw : ‖w‖ ≤ r) := h7 w (by linarith)
  refine ⟨q '' Metric.ball 0 r, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact (h8 w (by simpa using (mem_ball_zero_iff.1 hw).le)).2.2.2.2.1.2
  · have h9 {w : ℂ × ℂ} (hw : w ∈ Metric.ball 0 r) := h8 w (mem_ball_zero_iff.1 hw).le
    have h10 := SignedZeros.isOpen_image_of_det_ne_zero (φ := κ) L Metric.isOpen_ball
      (fun w hw => (h9 hw).1.contDiffWithinAt) (fun w hw h0 => hT (sign_eq_zero_iff.1
        ((h9 hw).2.2.1.symm.trans (by rw [h0, sign_zero])))) fun w hw => (h9 hw).2.1
    rwa [image_image] at h10
  · exact ⟨0, Metric.mem_ball_self hr, crossingPoint_zero e ν⟩
  -- the sections `a` have no zeros on the sides of the polydisc
  have h9 : ∀ᶠ j in l, ∀ w : ℂ × ℂ, ‖w.1‖ = r → ‖w.2‖ ≤ r → a j (q w) ≠ 0 := by
    let Q : Set (ℂ × ℂ) := Metric.sphere 0 r ×ˢ Metric.closedBall 0 r
    have hQ {w : ℂ × ℂ} (hw : w ∈ Q) : ‖w‖ ≤ r :=
      max_le (mem_sphere_zero_iff_norm.1 hw.1).le (mem_closedBall_zero_iff.1 hw.2)
    let c : ℂ × ℂ → EReal × Y := fun w => Prod.map Real.toEReal id (q w)
    have hc : IsCompact (c '' Q) := by
      refine ((isCompact_sphere _ _).prod (isCompact_closedBall _ _)).image_of_continuousOn
        fun w hw => ContinuousAt.continuousWithinAt ?_
      have h10 : ContinuousAt q w := ContinuousAt.comp (g := κ.symm)
        (κ.continuousAt_symm (h8 w (hQ hw)).2.1) (h8 w (hQ hw)).1.continuousAt
      exact (continuous_coe_real_ereal.prodMap continuous_id).continuousAt.comp h10
    have h10 : (c '' Q)ᶜ ∈ 𝓝ˢ (compactImage u) := by
      refine hc.isClosed.isOpen_compl.mem_nhdsSet.2 fun x hx => ?_
      rintro ⟨w, hw, rfl⟩
      have hC (k) (p) (hp : p ∈ (u k).punctures) :
          ∃ σ, ∃ C ∈ univ, ∃ m, (u k).IsEnd α p σ C m :=
        let ⟨σ, C, m, h, _⟩ := (hu k).2.2.2.2 p hp
        ⟨σ, C, mem_univ C, m, h⟩
      rcases exists_of_mem_compactImage hα hu hC hx with ⟨k', y, hy, h⟩ | h
      · have h11 : (u k').map y = q w := (EReal.coe_injective.prodMap Function.injective_id) h
        have h12 := ((h8 w (hQ hw)).2.2.2.2.2.1 ⟨k', y⟩ ⟨hy, h11⟩).1
        rw [mem_sphere_zero_iff_norm.1 hw.1 |>.symm, h12, norm_zero] at hr
        exact lt_irrefl _ hr
      · exact h.1.elim (EReal.coe_ne_top _) (EReal.coe_ne_bot _)
    filter_upwards [ha.eventually_ne_zero _ h10] with j hj w h1 h2
    exact hj (q w) fun h => h ⟨w, ⟨by simpa using h1, by simpa using h2⟩, rfl⟩
  filter_upwards [h9, eventually_hasWinding_crossing e hα ha hz₀ hgd hLdet hT hr fun w hw =>
    ⟨(h7 w hw).2.1, (h7 w hw).2.2.2.2.2.1, (h7 w hw).2.2.2.2.1.1⟩] with j hj hj'
  have h10 := hasZeroNumber_polydisc e hn hn1 hL (ha.continuous j) hb.continuous (ha.imQ_mul j) hbv
    hr
    (s := SignType.sign (T.comp (L.symm : ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℂ × ℂ)).det)
    (mt sign_eq_zero_iff.1 hT) (fun w hw => ⟨(h8 w hw).1, (h8 w hw).2.1, (h8 w hw).2.2.1,
      (h8 w hw).2.2.2.1⟩) (hUi.mono fun w hw => (h8 w (by simpa using hw)).2.2.2.2.2.2.2) hj
    (fun w h1 h2 h3 => ?_) hj' hrW
  · refine (congrArg (SignedZeros.HasZeroNumber _ _ _) ?_).mp h10
    have h11 := (by decide : ∀ s : SignType, s ≠ 0 → (s : ℤ) * s = 1) _ (mt sign_eq_zero_iff.1 hT)
    rw [← hδ]
    linear_combination -(d k : ℤ) * (SignType.sign δ.det : ℤ) * h11
  · have h11 := (h8 w (max_le h1 h2.le)).2.2.2.2.2.2.1 (h1.trans h2.ge) h3
    rw [h11, Prod.snd_zero, norm_zero] at h2
    exact hr.ne h2

/-- **The common zeros** of sections that follow surfaces and of a second section. -/
theorem eventually_hasZeroNumber_add {ι : Type*} {T : ι → LinearTube e.toFun} [Fintype K]
    (hα : IsContactForm o α) (hv : Continuous v) (hn : Continuous n) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hn1 : ∀ y, n y ⬝ᵥ n y = 1) (hu : ∀ k, IsFramedSurface α ψ (u k))
    (hend : ∀ k, ∀ z ∈ (u k).punctures, ∃ σ i m, (u k).IsEnd α z σ (T i).orbit m)
    (hb : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ b)
    (hbv : ∀ q, imQ (v q.2) * b q = -(b q * imQ (n q.2)))
    (hbT : ∀ i p, ‖p.2‖ ≤ (T i).radius / 2 → ∀ s : ℝ, 1 ≤ |s| → b (s, T i p) ≠ 0)
    (hbs : ∀ q, b q = 0 → (fibre u q).Subsingleton)
    (hbu : ∀ k, ∀ z ∈ (u k).interior, b ((u k).map z) = 0 → crossingSign n b (u k) z ≠ 0)
    {d : K → ℕ} (ha : Follows α v n d u l a) :
    ∀ᶠ j in l, SignedZeros.HasZeroNumber (cylinderChart e) univ (fun q : ℝ × Y =>
      ((a j q + b q).re, (!₂[(a j q + b q).imI, (a j q + b q).imJ, (a j q + b q).imK] :
        EuclideanSpace ℝ (Fin 3)))) (-∑ k, d k * crossingCount n b (u k)) := by
  have hκ := isOrientedAtlas_cylinderChart e
  let Z (k : K) : Set (u k).Domain := {z ∈ (u k).interior | b ((u k).map z) = 0}
  have hZ (k : K) : (Z k).Finite := finite_zeros_of_crossingSign (hu k) hb (fun z hz => by
    obtain ⟨σ, i, m, h⟩ := hend k z hz
    exact eventually_ne_zero_of_isEnd e hα (hbT i) h) (hbu k)
  have (k : K) : Fintype (Z k) := (hZ k).fintype
  -- disjoint neighbourhoods of the common points
  let x : (Σ k, Z k) → ℝ × Y := fun r => (u r.1).map r.2
  have hx : Function.Injective x := by
    rintro ⟨k, z, hz⟩ ⟨k', z', hz'⟩ h
    have h1 := hbs _ hz.2 (show (⟨k, z⟩ : Σ k, (u k).Domain) ∈ _ from ⟨hz.1, rfl⟩)
      (show (⟨k', z'⟩ : Σ k, (u k).Domain) ∈ _ from ⟨hz'.1, h.symm⟩)
    cases h1
    rfl
  obtain ⟨U, hU, hUd⟩ := (finite_range x).t2_separation
  have h1 (r : Σ k, Z k) := exists_hasZeroNumber_crossing e hα hv hn hv1 hn1 hu hb hbv r.2.2.1
    r.2.2.2 (hbs _ r.2.2.2) (hbu r.1 r.2 r.2.2.1 r.2.2.2) ha ((hU (x r)).2.mem_nhds (hU (x r)).1)
  choose V hVU hVo hxV hV using h1
  have hVd : Pairwise (Function.onFun Disjoint V) := fun r r' h =>
    (hUd (mem_range_self r) (mem_range_self r') (hx.ne h)).mono (hVU r) (hVU r')
  -- there are no other common zeros
  have h2 : ∀ᶠ j in l, ∀ q, a j q + b q = 0 → q ∈ ⋃ r, V r := by
    let S : Set (ℝ × Y) := {q | b q = 0 ∧ q ∉ ⋃ r, V r}
    have hS : IsClosed S := (isClosed_singleton.preimage hb.continuous).inter
      (isOpen_iUnion hVo).isClosed_compl
    have h3 : (closure (Prod.map Real.toEReal id '' S))ᶜ ∈ 𝓝ˢ (compactImage u) := by
      refine isClosed_closure.isOpen_compl.mem_nhdsSet.2 fun y hy hyS => ?_
      rcases exists_of_mem_compactImage hα hu (𝒞 := range fun i => (T i).orbit) (fun k z hz => by
        obtain ⟨σ, i, m, h⟩ := hend k z hz
        exact ⟨σ, _, ⟨i, rfl⟩, m, h⟩) hy with ⟨k, z, hz, h⟩ | ⟨h, _, ⟨i, rfl⟩, hi⟩
      · have h4 : (u k).map z ∈ S := by
          rw [← hS.closure_eq,
            (EReal.isEmbedding_coe.prodMap .id).closure_eq_preimage_closure_image]
          exact mem_of_eq_of_mem (x := Prod.map Real.toEReal id ((u k).map z)) h hyS
        exact h4.2 (mem_iUnion.2 ⟨⟨k, z, hz, h4.1⟩, hxV _⟩)
      · -- there are no zeros of `b` near the ends over the orbits
        have h4 : {x : EReal | x < (-1 : ℝ) ∨ (1 : ℝ) < x} ×ˢ (T i).image ((T i).radius / 2) ∈
            𝓝 y := by
          refine prod_mem_nhds ((isOpen_Iio.union isOpen_Ioi).mem_nhds ?_)
            ((VortexLine.LinearTube.isOpen_image (T i) e.isFrame
              (by linarith [(T i).radius_pos])).mem_nhds ?_)
          · rcases h with h | h
            · exact .inr (h ▸ EReal.coe_lt_top 1)
            · exact .inl (h ▸ EReal.bot_lt_coe (-1))
          · obtain ⟨p, hp, h5⟩ := hi
            exact ⟨p, by simpa [show p.2 = 0 from hp] using half_pos (T i).radius_pos, h5⟩
        obtain ⟨_, h5, q, hq, rfl⟩ := mem_closure_iff_nhds.1 hyS _ h4
        obtain ⟨p, hp, hpq⟩ := h5.2
        have h6 : 1 ≤ |q.1| := by
          rcases h5.1 with h6 | h6
          · exact le_abs.2 (.inr (by linarith [EReal.coe_lt_coe_iff.1 h6]))
          · exact le_abs.2 (.inl (EReal.coe_lt_coe_iff.1 h6).le)
        have h7 := hbT i p (le_of_lt hp) _ h6
        rw [hpq] at h7
        exact h7 hq.1
    filter_upwards [ha.eventually_ne_zero _ h3] with j hj q hq
    by_contra hqV
    have h4 := eq_zero_of_add_eq_zero (hn1 _) (ha.imQ_mul j q) (hbv q) hq
    refine hj q (fun h5 => h5 (subset_closure ⟨q, ⟨?_, hqV⟩, rfl⟩)) h4
    rwa [h4, zero_add] at hq
  filter_upwards [h2, eventually_all.2 hV] with j hj hj'
  have h3 := (hκ.hasZeroNumber_iUnion hVd hj').mono (subset_univ _) fun q _ h0 =>
    hj q ((map_eq_zero_iff _ realAndVector.injective).1 h0)
  refine (congrArg (SignedZeros.HasZeroNumber _ _ _) ?_).mp h3
  rw [Fintype.sum_sigma, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [crossingCount, ← finsum_set_coe_eq_finsum_mem, finsum_eq_sum_of_fintype, Finset.mul_sum,
    ← Finset.sum_neg_distrib]

end SeibergWitten.SpinorFlow
