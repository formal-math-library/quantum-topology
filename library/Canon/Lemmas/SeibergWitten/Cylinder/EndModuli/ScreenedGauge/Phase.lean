/-
Phases as gauge transformations of smooth monopoles on a manifold which need not be compact.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.CutOff.Symbol
import Canon.Lemmas.SeibergWitten.Cylinder.EndModuli.LocalConjugation
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.GaugeGroup.Equivariance
import Canon.Lemmas.SeibergWitten.Generic.Coefficients

/-!
# Gauge transformations by phases

A smooth function `k` acts on pairs by the phase of angle `k` about the direction of the field,
`(ψ, a) ↦ (ψ e^{kn}, a + 2 dk)`.  It carries monopoles to conjugate monopoles.  Its effect on the
spinor and on the derivatives of the spinor is bounded by `k` and `dk`, and the quadratic part of
the equations at a pair is bounded by the product of the spinor and the pair.

## Main definitions

* `SeibergWitten.Cylinder.phaseGauge`: the action of a function.

## Main results

* `SeibergWitten.Cylinder.seibergWittenAt_phaseGauge`: the equations turn with the phase.
* `SeibergWitten.Cylinder.isConjugate_phaseGauge`: they are conjugate.
* `SeibergWitten.Cylinder.norm_phaseGauge_fst_sub_le`: the spinor.
* `SeibergWitten.Cylinder.exists_norm_pairPotentialAt_diag_le`: the quadratic part.
-/

open scoped Manifold ContDiff Topology Quaternion Matrix
open Set Filter Quaternion Manifold

noncomputable section

set_option maxSynthPendingDepth 3

namespace SeibergWitten.Cylinder

private abbrev V₈ : Type := ℍ[ℝ] × (Fin 3 → ℝ) × ℝ
private abbrev C₇ : Type := ℍ[ℝ] × (Fin 3 → ℝ)

section Algebra

/-- A phase about a unit vector has norm one. -/
theorem norm_phaseQuat {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ) : ‖phaseQuat n φ‖ = 1 := by
  have h := normSq_phaseQuat hn φ
  rwa [Quaternion.normSq_eq_norm_mul_self, ← sq, sq_eq_one_iff,
    or_iff_left (by linarith [norm_nonneg (phaseQuat n φ)])] at h

/-- The chord is shorter than the angle. -/
theorem norm_phaseQuat_sub_one_le {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) (φ : ℝ) :
    ‖phaseQuat n φ - 1‖ ≤ |φ| := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  have h : ‖phaseQuat n φ - 1‖ ^ 2 = 2 - 2 * Real.cos φ := by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
    simp [phaseQuat, imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linear_combination Real.sin φ ^ 2 * hn + Real.cos_sq_add_sin_sq φ
  refine (pow_le_pow_iff_left₀ (norm_nonneg _) (abs_nonneg φ) two_ne_zero).1 ?_
  rw [h, sq_abs]
  linarith [Real.one_sub_sq_div_two_le_cos (x := φ)]

/-- The quaternion of a unit vector has norm one. -/
theorem norm_imQ {n : Fin 3 → ℝ} (hn : n ⬝ᵥ n = 1) : ‖imQ n‖ = 1 := by
  simp only [dotProduct, Fin.sum_univ_three] at hn
  have h : normSq (imQ n) = 1 := by
    simp [Quaternion.normSq_def', imQ_re, imQ_imI, imQ_imJ, imQ_imK]
    linarith
  rwa [Quaternion.normSq_eq_norm_mul_self, ← sq, sq_eq_one_iff,
    or_iff_left (by linarith [norm_nonneg (imQ n)])] at h

/-- **The quadratic part at a pair** is bounded by the spinor times the pair, for all
directions. -/
theorem exists_norm_pairPotentialAt_diag_le :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ n : Fin 3 → ℝ, ‖n‖ ≤ 1 → ‖pairPotentialAt n‖ ≤ K ∧
      ∀ p : C₇, ‖pairPotentialAt n p (pairToTriple p)‖ ≤ K * ‖p.1‖ * ‖p‖ := by
  obtain ⟨K, hK0, hK⟩ := exists_norm_potentialAt_le
  set P : V₈ →L[ℝ] V₈ := pairToTriple ∘L tripleToPair
  set Q : TripleSpace →L[ℝ] TripleSpace := (tripleEquiv : V₈ →L[ℝ] TripleSpace) ∘L P ∘L
    (tripleEquiv.symm : TripleSpace →L[ℝ] V₈)
  set A := ‖Q‖ * K * ‖P‖ with hA
  have hle : ∀ n : Fin 3 → ℝ, ‖n‖ ≤ 1 → ∀ (c : C₇) (v : V₈),
      ‖pairPotentialAt n c v‖ ≤ A * ‖c‖ * ‖v‖ := fun n hn c v => by
    have h1 : pairPotentialAt n c v = Q (potentialAt n c (P v)) := by
      simp [Q, P, pairPotentialAt_apply, potentialAt_apply]
    rw [h1]
    refine (Q.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ((hK n hn c (P v)).trans
      (mul_le_mul_of_nonneg_left (P.le_opNorm v) (by positivity))) (norm_nonneg Q)).trans_eq ?_)
    rw [hA]
    ring
  have hpair : ∀ p : C₇, ‖pairToTriple p‖ ≤ ‖p‖ := fun p => by
    simp [Prod.norm_def]
  refine ⟨2 * A, by positivity, fun n hn => ⟨ContinuousLinearMap.opNorm_le_bound₂ _
    (by positivity) fun c v => (hle n hn c v).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (by positivity) one_le_two)
        (norm_nonneg c)) (norm_nonneg v)), fun p => ?_⟩⟩
  obtain ⟨φ, b⟩ := p
  have hb : pairPotentialAt n (0, b) (pairToTriple (0, b)) = 0 := by
    simp [pairPotentialAt_apply, linearizationCross_apply, linearizationCrossFun, quadraticPolar_im,
      clifford, spinorSMul, spinorInner, Pi.zero_def]
  have hsplit : pairPotentialAt n (φ, b) (pairToTriple (φ, b)) =
      pairPotentialAt n (φ, 0) (pairToTriple (φ, b)) +
        pairPotentialAt n (φ, 0) (pairToTriple (0, b)) := by
    rw [pairPotentialAt_comm n (φ, 0) (0, b)]
    conv_lhs => rw [show ((φ, b) : C₇) = (φ, 0) + (0, b) by simp]
    simp only [map_add, _root_.add_apply, hb, add_zero]
    rw [show pairPotentialAt n (φ, 0) (pairToTriple (φ, b)) =
      pairPotentialAt n (φ, 0) (pairToTriple ((φ, 0) + (0, b))) by simp]
    simp only [map_add]
    abel
  rw [hsplit]
  have hφ : ‖((φ, 0) : C₇)‖ = ‖φ‖ := by simp [Prod.norm_def]
  have h0b : ‖((0, b) : C₇)‖ ≤ ‖((φ, b) : C₇)‖ := by simp [Prod.norm_def]
  have h1 : ∀ q : C₇, ‖q‖ ≤ ‖((φ, b) : C₇)‖ →
      ‖pairPotentialAt n (φ, 0) (pairToTriple q)‖ ≤ A * ‖φ‖ * ‖((φ, b) : C₇)‖ := fun q hq => by
    refine (hle n hn _ _).trans ?_
    rw [hφ]
    exact mul_le_mul_of_nonneg_left ((hpair q).trans hq) (by positivity)
  calc _ ≤ A * ‖φ‖ * ‖((φ, b) : C₇)‖ + A * ‖φ‖ * ‖((φ, b) : C₇)‖ :=
        (norm_add_le _ _).trans (add_le_add (h1 _ le_rfl) (h1 _ h0b))
    _ = _ := by ring

end Algebra

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u : (x : M) → TangentSpace I x} {f c : M → C₇} {k : M → ℝ}

/-- The action of a function on a pair by phases. -/
def phaseGauge (he : IsLocalFrameOn I E ∞ e univ) (u : (x : M) → TangentSpace I x) (k : M → ℝ)
    (f : M → C₇) (x : M) : C₇ :=
  ((f x).1 * phaseQuat (direction he u x) (k x),
    (f x).2 + (2 : ℝ) • fun i => frameDeriv e i k x)

/-- The spinor moves by at most the function times the reference. -/
theorem norm_phaseGauge_fst_sub_le (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) (x : M) :
    ‖(phaseGauge he u k f x).1 - (c x).1‖ ≤ ‖(f x).1 - (c x).1‖ + |k x| * ‖(c x).1‖ := by
  set g := phaseQuat (direction he u x) (k x) with hg
  have h1 : (phaseGauge he u k f x).1 - (c x).1 =
      ((f x).1 - (c x).1) * g + (c x).1 * (g - 1) := by
    simp only [phaseGauge, ← hg]
    noncomm_ring
  rw [h1]
  refine (norm_add_le _ _).trans (add_le_add (le_of_eq ?_) ?_)
  · rw [norm_mul, norm_phaseQuat (hn x), mul_one]
  · rw [norm_mul, mul_comm]
    exact mul_le_mul_of_nonneg_right (norm_phaseQuat_sub_one_le (hn x) _) (norm_nonneg _)

variable (hu : ContMDiff I I.tangent ∞ (fun x => (⟨x, u x⟩ : TangentBundle I M)) ∧ ∀ x, u x ≠ 0)
include hu

/-- The derivatives of the transformed pair. -/
theorem frameDeriv_phaseGauge [FiniteDimensional ℝ E] (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) (x : M) (i : Fin 3) :
    frameDeriv e i (phaseGauge he u k f) x =
      (frameDeriv e i k x • ((f x).1 *
            (phaseQuat (direction he u x) (k x) * imQ (direction he u x))) +
          ((frameDeriv e i f x).1 * phaseQuat (direction he u x) (k x) +
            Real.sin (k x) • ((f x).1 * imQ (frameDeriv e i (direction he u) x))),
        (frameDeriv e i f x).2 + (2 : ℝ) • fun j => frameDeriv e i (frameDeriv e j k) x) := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  set g : M → ℍ[ℝ] := fun y => phaseQuat (direction he u y) (k y) with hgdef
  have hgs : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ g := contMDiff_phaseQuat hdir hk
  have hf1 : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (f y).1 :=
    (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf
  have hf2 : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => (f y).2 :=
    (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf
  have hdk : ∀ j, ContMDiff I 𝓘(ℝ) ∞ (frameDeriv e j k) := fun j =>
    contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hk
  have hA : ContMDiff I 𝓘(ℝ, ℍ[ℝ]) ∞ fun y => (f y).1 * g y :=
    contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ]) hf1 hgs
  have hD : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ fun y => (2 : ℝ) • fun j => frameDeriv e j k y :=
    (contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => (2 : ℝ)).smul (contMDiff_pi_space.2 hdk)
  have hsplit : phaseGauge he u k f = fun y =>
      ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ) ((f y).1 * g y) +
        ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)
          ((f y).2 + (2 : ℝ) • fun j => frameDeriv e j k y) := funext fun y => by
    simp [phaseGauge, hgdef]
  have hd1 : ∀ {F : M → C₇}, MDifferentiableAt I 𝓘(ℝ, C₇) F x →
      frameDeriv e i (fun y => (F y).1) x = (frameDeriv e i F x).1 := fun hF =>
    frameDeriv_clm_apply e i (ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)) hF
  have hd2 : frameDeriv e i (fun y => (f y).2) x = (frameDeriv e i f x).2 :=
    frameDeriv_clm_apply e i (ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ))
      (hf.mdifferentiableAt (by simp))
  have hA' : ContMDiff I 𝓘(ℝ, C₇) ∞ fun y =>
      ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ) ((f y).1 * g y) :=
    (ContinuousLinearMap.inl ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hA
  have hB' : ContMDiff I 𝓘(ℝ, C₇) ∞ fun y => ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)
      ((f y).2 + (2 : ℝ) • fun j => frameDeriv e j k y) :=
    (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp (hf2.add hD)
  have hBd : MDifferentiableAt I 𝓘(ℝ, Fin 3 → ℝ)
      (fun y => (f y).2 + (2 : ℝ) • fun j => frameDeriv e j k y) x :=
    (hf2.add hD).mdifferentiableAt (by simp)
  have hmul : frameDeriv e i (fun y => (f y).1 * g y) x =
      (f x).1 * frameDeriv e i g x + frameDeriv e i (fun y => (f y).1) x * g x :=
    frameDeriv_fun_mul e i (hf1.mdifferentiableAt (by simp)) (hgs.mdifferentiableAt (by simp))
  rw [hsplit, frameDeriv_fun_add e i (hA'.mdifferentiableAt (by simp))
      (hB'.mdifferentiableAt (by simp)),
    frameDeriv_clm_apply e i _ (hA.mdifferentiableAt (by simp)),
    frameDeriv_clm_apply e i (ContinuousLinearMap.inr ℝ ℍ[ℝ] (Fin 3 → ℝ)) hBd,
    hmul,
    frameDeriv_fun_add e i (hf2.mdifferentiableAt (by simp)) (hD.mdifferentiableAt (by simp)),
    hd1 (hf.mdifferentiableAt (by simp)), hd2,
    frameDeriv_phaseQuat hdir (hk.mdifferentiableAt (by simp)) i]
  have hdd : frameDeriv e i (fun y => (2 : ℝ) • fun j => frameDeriv e j k y) x =
      (2 : ℝ) • fun j => frameDeriv e i (frameDeriv e j k) x := funext fun j => by
    have h1 := frameDeriv_clm_apply e i
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) j)
      (hD.mdifferentiableAt (by simp) (x := x))
    have h2 := frameDeriv_clm_apply e i ((2 : ℝ) • ContinuousLinearMap.id ℝ ℝ)
      ((hdk j).mdifferentiableAt (by simp) (x := x))
    exact h1.symm.trans h2
  rw [hdd]
  have hg' : (-Real.sin (k x) : ℍ[ℝ]) + Real.cos (k x) • imQ (direction he u x) =
      phaseQuat (direction he u x) (k x) * imQ (direction he u x) := by
    rw [phaseQuat, add_mul, smul_mul_assoc, Quaternion.coe_mul_eq_smul,
      imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu.2 x)), smul_neg, add_comm,
      ← mul_one ((Real.sin (k x) : ℝ) : ℍ[ℝ]), Quaternion.coe_mul_eq_smul]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, ContinuousLinearMap.inl_apply, ContinuousLinearMap.inr_apply,
      add_zero, hgdef, ← hg', mul_add, mul_smul_comm, smul_add]
    abel
  · simp

/-- The transformed pair is smooth. -/
theorem contMDiff_phaseGauge [FiniteDimensional ℝ E] (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) : ContMDiff I 𝓘(ℝ, C₇) ∞ (phaseGauge he u k f) :=
  (contMDiff_bilin (ContinuousLinearMap.mul ℝ ℍ[ℝ])
    ((ContinuousLinearMap.fst ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf)
    (contMDiff_phaseQuat (contMDiff_direction he u hu.1 hu.2) hk)).prodMk_space
  (((ContinuousLinearMap.snd ℝ ℍ[ℝ] (Fin 3 → ℝ)).contMDiff.comp hf).add
    ((contMDiff_const : ContMDiff I 𝓘(ℝ) ∞ fun _ : M => (2 : ℝ)).smul (contMDiff_pi_space.2 fun j =>
      contMDiff_frameDeriv (contMDiff_totalSpace_of_isLocalFrameOn he j) hk)))

/-- **The equations turn with the phase**: their spinor row is multiplied by it. -/
theorem seibergWittenAt_phaseGauge [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ} (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) (x : M) :
    seibergWittenAt he u η x
        (phaseGauge he u k f x, fun i => frameDeriv e i (phaseGauge he u k f) x) =
      ((seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)).1 *
          phaseQuat (direction he u x) (k x),
        (seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)).2) := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  set n := direction he u x with hn
  have hNN : imQ n * imQ n = -1 := imQ_mul_imQ_of_unit (direction_sq_add_sq_add_sq he u (hu.2 x))
  set z : ℂ := ⟨Real.cos (k x), -Real.sin (k x)⟩ with hz
  have hcoe : ∀ r : ℝ, (r : ℍ[ℝ]) = r • (1 : ℍ[ℝ]) := fun r => by
    rw [← mul_one (r : ℍ[ℝ]), Quaternion.coe_mul_eq_smul]
  have hzq : ∀ ψ, spinorSMul n z ψ = ψ * phaseQuat n (k x) := fun ψ => by
    simp [spinorSMul, phaseQuat, hz]
  have hθ : ∀ θ : ℝ, spinorSMul n (-Complex.I * θ * z) (f x).1 =
      θ • ((f x).1 * (phaseQuat n (k x) * imQ n)) := fun θ => by
    have h1 : (-Complex.I * (θ : ℂ) * z).re = -(θ * Real.sin (k x)) := by simp [hz]
    have h2 : (-Complex.I * (θ : ℂ) * z).im = -(θ * Real.cos (k x)) := by simp [hz]
    rw [spinorSMul, h1, h2, hcoe, phaseQuat, hcoe]
    simp only [add_mul, smul_mul_assoc, one_mul, hNN, mul_one, mul_add, mul_sub, mul_smul_comm,
      mul_neg]
    module
  have h := seibergWittenAt_gaugeJet he u hu.2 η x z
    (by simp [hz, Real.cos_sq_add_sin_sq]) (fun j => frameDeriv e j k x)
    (fun i j => frameDeriv e i (frameDeriv e j k) x)
    (fun i j => by simpa using frameDeriv_frameDeriv_sub he i j hk x)
    (f x).1 (f x).2 (fun j => (frameDeriv e j f x).1) fun j => (frameDeriv e j f x).2
  refine Eq.trans (congrArg _ ?_) (h.trans (Prod.ext (hzq _) rfl))
  refine Prod.ext (Prod.ext ?_ rfl) (funext fun j => ?_)
  · exact (hzq _).symm
  · dsimp only
    rw [frameDeriv_phaseGauge (he := he) hu hf hk x j]
    refine Prod.ext ?_ rfl
    simp only [hθ, hzq, ← hn, show z.im = -Real.sin (k x) from rfl, neg_smul, sub_neg_eq_add,
      frameDeriv_imQ_direction_of_contMDiff he (hdir.of_le (by simp)) j x]

/-- The size of the equations is kept. -/
theorem norm_seibergWittenAt_phaseGauge [FiniteDimensional ℝ E] [BoundarylessManifold I M]
    {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1) (hf : ContMDiff I 𝓘(ℝ, C₇) ∞ f)
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) (x : M) :
    ‖seibergWittenAt he u η x
        (phaseGauge he u k f x, fun i => frameDeriv e i (phaseGauge he u k f) x)‖ =
      ‖seibergWittenAt he u η x (f x, fun i => frameDeriv e i f x)‖ := by
  rw [seibergWittenAt_phaseGauge hu hf hk x, Prod.norm_def, Prod.norm_def, norm_mul,
    norm_phaseQuat (hn x), mul_one]

/-- **Phases conjugate.** -/
theorem isConjugate_phaseGauge (hn : ∀ x, direction he u x ⬝ᵥ direction he u x = 1)
    (hk : ContMDiff I 𝓘(ℝ) ∞ k) : IsConjugate he (u, f) (u, phaseGauge he u k f) := by
  have hdir := contMDiff_direction he u hu.1 hu.2
  refine ⟨fun y => phaseQuat (direction he u y) (k y), contMDiff_phaseQuat hdir hk,
    fun x => normSq_phaseQuat (hn x) _, fun x => (star_phaseQuat_mul_imQ_mul (hn x) _).symm,
    fun x => Prod.ext rfl ?_⟩
  simp only [conjugationForm_phaseQuat hdir hn (hk.mdifferentiableAt (by simp)), phaseGauge]
  exact funext fun i => by simp

end SeibergWitten.Cylinder

end
