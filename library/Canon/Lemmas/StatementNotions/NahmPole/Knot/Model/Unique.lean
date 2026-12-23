/-
Existence and uniqueness of the model knot solution of a label.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Exists
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Toda

/-!
# The model knot solution of a label

A model solution is given by its potential, which off the knot is `log r · (t₀ + H) + q(σ)` with
a solution `q` of the Toda equation that is asymptotic to `log s · t₀` at zero and has slope
`t₀ + H` at infinity.  So it exists and is the only one.

## Main results

* `KapustinWitten.exists_profile_of_isModelKnotSolution`: the profile of a model solution.
* `KapustinWitten.eq_of_isModelKnotSolution`: two model solutions agree above the boundary.
* `KapustinWitten.exists_canonical_modelKnotSolution`: a model solution with a smooth profile.
* `KapustinWitten.exists_unique_modelKnotSolution`: exactly one model solution.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace KapustinWitten

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}

/-- The point at the angle `s` over `(x¹, x²) = (1, 0)`. -/
def anglePoint (s : ℝ) : Coord := ![0, 1, 0, Real.sinh s]

/-- It lies above the boundary, off the plane of the knot, at the angle `s`. -/
theorem anglePoint_spec {s : ℝ} (hs : 0 < s) :
    0 < anglePoint s 3 ∧ anglePoint s 1 ^ 2 + anglePoint s 2 ^ 2 = 1 ∧
      knotAngle (anglePoint s) = s := by
  have h3 : 0 < anglePoint s 3 := by simpa [anglePoint] using Real.sinh_pos_iff.2 hs
  have h1 : anglePoint s 1 ^ 2 + anglePoint s 2 ^ 2 = 1 := by simp [anglePoint]
  refine ⟨h3, h1, Real.sinh_injective ?_⟩
  rw [sinh_knotAngle h3 (by rw [h1]; exact one_ne_zero), h1, Real.sqrt_one, div_one]
  simp [anglePoint]

/-- The quotient `cosh s / sinh s` tends to one, and `1 / sinh s` to zero. -/
theorem tendsto_coth_atTop :
    Tendsto (fun s => Real.cosh s / Real.sinh s) atTop (𝓝 1) ∧
      Tendsto (fun s => (Real.sinh s)⁻¹) atTop (𝓝 0) := by
  have h2 : Tendsto (fun s => (Real.sinh s)⁻¹) atTop (𝓝 0) :=
    (tendsto_atTop_mono' atTop (eventually_ge_atTop (0 : ℝ) |>.mono fun s hs =>
      Real.self_le_sinh_iff.2 hs) tendsto_id).inv_tendsto_atTop
  have h3 : Tendsto (fun s => Real.exp (-s) * (Real.sinh s)⁻¹) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.mul h2
  refine ⟨?_, h2⟩
  have h4 := h3.const_add 1
  rw [add_zero] at h4
  refine h4.congr' ((eventually_gt_atTop 0).mono fun s hs => ?_)
  have := (Real.sinh_pos_iff.2 hs).ne'
  field_simp
  linarith [Real.cosh_sub_sinh s]

/-- Functions continuous above the boundary that agree off the plane of the knot agree there. -/
theorem eqOn_upper_of_eqOn_offPlane {E : Type*} [TopologicalSpace E] [T2Space E] {f g : Coord → E}
    (hf : ContinuousOn f {z | 0 < z 3}) (hg : ContinuousOn g {z | 0 < z 3})
    (hoff : ∀ z : Coord, 0 < z 3 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 → f z = g z) :
    ∀ z : Coord, 0 < z 3 → f z = g z := by
  intro z hz
  by_cases hr : z 1 ^ 2 + z 2 ^ 2 = 0
  swap; · exact hoff z hz hr
  have hc : Tendsto (fun s : ℝ => z + s • (Pi.single 1 1 : Coord)) (𝓝[≠] 0) (𝓝 z) :=
    (Continuous.tendsto' (by fun_prop) 0 z (by simp)).mono_left nhdsWithin_le_nhds
  have h1 := (hf.continuousAt (isOpen_upper.mem_nhds hz)).tendsto.comp hc
  have h2 := (hg.continuousAt (isOpen_upper.mem_nhds hz)).tendsto.comp hc
  refine tendsto_nhds_unique h1 (h2.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
  refine (hoff _ (by simpa using hz) ?_).symm
  have e1 : z 1 = 0 := by nlinarith [sq_nonneg (z 2)]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
    Pi.single_eq_of_ne (show (2 : Fin 4) ≠ 1 by decide), mul_zero, add_zero, e1, zero_add]
  positivity

/-- The force of the roots, on matrices. -/
def rootForce (e : ι → Matrix n n ℂ) (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (h : ι → Matrix n n ℂ)
    (X : Matrix n n ℂ) : Matrix n n ℂ :=
  -∑ a, (‖e a‖ ^ 2 / 2 * Real.exp (-2 * Λ a X)) • h a

/-- **The profile of a model solution.** -/
theorem exists_profile_of_isModelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (D : RootData G t H e Λ m h) (hH : IsKnotLabel G t H)
    {A Φ : Coord → Fin 4 → Matrix n n ℂ} (hmod : IsModelKnotSolution G t H A Φ) :
    ∃ (Q : Coord → Matrix n n ℂ) (q : ℝ → Matrix n n ℂ), ContDiffOn ℝ ∞ Q {z | 0 < z 3} ∧
      (∀ z : Coord, 0 < z 3 → Q z ∈ knotTorus G t ∧
        (∀ w : Coord, w 3 = z 3 → w 1 ^ 2 + w 2 ^ 2 = z 1 ^ 2 + z 2 ^ 2 → Q w = Q z) ∧
        ∀ c : ℝ, 0 < c → Q (c • z) = Q z + Real.log c • (t 0 + H)) ∧
      (∀ z : Coord, 0 < z 3 → A z = knotConnection Q z ∧ Φ z = knotHiggs e Λ m Q z) ∧
      (∀ z : Coord, 0 < z 3 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 → Q z = profilePotential (t 0 + H) q z) ∧
      (∀ s, 0 < s → q s ∈ knotTorus G t ∧ DifferentiableAt ℝ q s ∧
        HasDerivAt (deriv q) (rootForce e Λ h (q s)) s) ∧
      Tendsto (fun s => q s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (deriv q) atTop (𝓝 (t 0 + H)) := by
  obtain ⟨-, hAs, hΦs, heq, Q, hQ, hprop, hbd, hform⟩ := hmod
  set v := t 0 + H with hv
  have hskew : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), Xᴴ = -X := fun X hX =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
  have hQd : ∀ z : Coord, 0 < z 3 → DifferentiableAt ℝ Q z := fun z hz =>
    (hQ.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp)
  have hfields : ∀ z : Coord, 0 < z 3 → A z = knotConnection Q z ∧ Φ z = knotHiggs e Λ m Q z := by
    intro z hz
    obtain ⟨⟨a0, a3, p3, a1, a2, p0⟩, -⟩ := hform z hz
    refine ⟨funext fun μ => by fin_cases μ <;> simp [knotConnection, a0, a1, a2, a3],
      eqOn_upper_of_eqOn_offPlane hΦs.continuousOn
        (contDiffOn_knotFields isOpen_upper hQ).2.continuousOn (fun w hw hr => ?_) z hz⟩
    obtain ⟨⟨-, -, q3, -, -, q0⟩, hW⟩ := hform w hw
    have hW' : Φ w 1 - Complex.I • Φ w 2 = rootField e Λ m Q w := (hW hr).trans
      (rootField_eq_conj D.eigen D.sum hH.1 hH.2.1 D.weight (hprop w hw).1 (hprop w hw).2.1 hr)
    obtain ⟨h1, h2⟩ := parts_sub (n := n) (hskew _ ((heq w hw).1 1).2) (hskew _ ((heq w hw).1 2).2)
    rw [hW'] at h1 h2
    funext μ
    fin_cases μ <;> simp [knotHiggs, q0, q3, h1, h2]
  set q : ℝ → Matrix n n ℂ := fun s => Q (anglePoint s) with hq
  have hoff : ∀ z : Coord, 0 < z 3 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 → Q z = profilePotential v q z := by
    intro z hz hr
    have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
    have hrr := Real.sqrt_pos.2 hs
    obtain ⟨hp3, hp1, -⟩ := anglePoint_spec (knotAngle_pos hz hr)
    set r := Real.sqrt (z 1 ^ 2 + z 2 ^ 2)
    have e3 : (r • anglePoint (knotAngle z)) 3 = z 3 := by
      simp [anglePoint, sinh_knotAngle hz hr, r]
      field_simp
    have e12 : (r • anglePoint (knotAngle z)) 1 ^ 2 + (r • anglePoint (knotAngle z)) 2 ^ 2 =
        z 1 ^ 2 + z 2 ^ 2 := by simp [anglePoint, r, Real.sq_sqrt hs.le]
    rw [← (hprop z hz).2.2.1 _ e3 e12, (hprop _ hp3).2.2.2 r hrr, profilePotential,
      Real.log_sqrt hs.le]
    exact add_comm _ _
  have hqc : ContDiffOn ℝ ∞ q (Ioi 0) :=
    hQ.comp (contDiff_pi.2 fun μ => by
      fin_cases μ <;> simp [anglePoint]
      exacts [contDiff_const, contDiff_const, contDiff_const, Real.contDiff_sinh]).contDiffOn
      fun s hs => (anglePoint_spec hs).1
  have hq1 : ∀ s, 0 < s → HasDerivAt q (deriv q s) s := fun s hs =>
    ((hqc.contDiffAt (Ioi_mem_nhds hs)).differentiableAt (by simp)).hasDerivAt
  have hq2 : ∀ s, 0 < s → HasDerivAt (deriv q) (deriv (deriv q) s) s := fun s hs =>
    (((hqc.deriv_of_isOpen isOpen_Ioi (m := ∞) le_rfl).contDiffAt (Ioi_mem_nhds hs)
      ).differentiableAt (by simp)).hasDerivAt
  refine ⟨Q, q, hQ, fun z hz => ⟨mem_knotTorus.2 ⟨(hprop z hz).1, (hprop z hz).2.1⟩,
    (hprop z hz).2.2⟩, hfields, hoff,
    fun s hs => ⟨mem_knotTorus.2 ⟨(hprop _ (anglePoint_spec hs).1).1,
      (hprop _ (anglePoint_spec hs).1).2.1⟩, (hq1 s hs).differentiableAt, ?_⟩, ?_, ?_⟩
  · -- the equation
    obtain ⟨hz, hr1, hσ⟩ := anglePoint_spec hs
    set z := anglePoint s
    have hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0 := by rw [hr1]; exact one_ne_zero
    have hjet : ∀ {f g : Coord → Fin 4 → Matrix n n ℂ}, (∀ w : Coord, 0 < w 3 → f w = g w) →
        jet f z = jet g z := fun {f g} hfg => by
      refine Prod.ext (hfg z hz) (funext₂ fun μ ν => ?_)
      have he : (fun w => f w ν) =ᶠ[𝓝 z] fun w => g w ν :=
        eventually_of_mem (isOpen_upper.mem_nhds hz) fun w hw => congrFun (hfg w hw) ν
      exact DFunLike.congr_fun he.fderiv_eq _
    have heq' := (heq z hz).2
    rw [hjet fun w hw => (hfields w hw).1, hjet fun w hw => (hfields w hw).2] at heq'
    have h0 : ∀ w ∈ {w : Coord | 0 < w 3}, fderiv ℝ Q w (Pi.single 0 1) = 0 := fun w hw =>
      fderiv_eq_of_hasDerivAt_coordLine (hQd w hw) ((hasDerivAt_const (0 : ℝ) (Q w)
        ).congr_of_eventuallyEq (Eventually.of_forall fun r =>
          (hprop w hw).2.2.1 _ (by simp) (by simp)))
    have hlap := (jetEquations_knotFields hG ht D.eigen isOpen_upper hQ
      (fun w hw => ⟨(hprop w hw).1, (hprop w hw).2.1⟩) h0 hz).1 heq'
    have hev : ∀ ν, (fun w => fderiv ℝ Q w (Pi.single ν 1)) =ᶠ[𝓝 z]
        fun w => fderiv ℝ (profilePotential v q) w (Pi.single ν 1) := fun ν =>
      eventually_of_mem (isOpen_offPlane.mem_nhds ⟨hz, hr⟩) fun w hw => by
        have he : Q =ᶠ[𝓝 w] profilePotential v q := eventually_of_mem
          (isOpen_offPlane.mem_nhds hw) fun u hu => hoff u hu.1 hu.2
        simp only [he.fderiv_eq]
    simp only [(hev 1).fderiv_eq, (hev 2).fderiv_eq, (hev 3).fderiv_eq] at hlap
    have hlap2 := laplace_profilePotential (v := v) hq1 hq2 hz hr
    rw [hr1, hσ, inv_one, one_smul] at hlap2
    have hd := (hlap2.symm.trans hlap).trans (congrArg Neg.neg (commutator_parts_rootSum hG ht D
      fun a => ((z 1 : ℂ) + z 2 * Complex.I) ^ m a * (Real.exp (-Λ a (Q z)) : ℂ)))
    refine (hq2 s hs).congr_deriv (hd.trans (congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)))
    congr 1
    rw [map_mul, map_pow, Complex.normSq_add_mul_I, hr1, one_pow, one_mul, Complex.normSq_ofReal,
      ← Real.exp_add, show q s = Q z from rfl]
    ring_nf
  · -- at zero
    have hp : Tendsto anglePoint (𝓝[>] 0) (𝓝[{w : Coord | 0 < w 3}] ![0, 1, 0, 0]) := by
      refine tendsto_nhdsWithin_iff.2 ⟨(Continuous.tendsto' (continuous_pi fun μ => by
        fin_cases μ <;> simp [anglePoint]
        exacts [continuous_const, continuous_const, continuous_const, Real.continuous_sinh]) 0 _
          (by simp [anglePoint])).mono_left nhdsWithin_le_nhds,
        eventually_of_mem self_mem_nhdsWithin fun s hs => (anglePoint_spec hs).1⟩
    have h1 := (hbd ![0, 1, 0, 0] (by simp) (by simp)).comp hp
    have h2 := h1.add (tendsto_log_sinh_div.smul_const (t 0))
    rw [zero_smul, add_zero] at h2
    refine h2.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    rw [Real.log_div (Real.sinh_pos_iff.2 hs).ne' hs.ne']
    simp [anglePoint, hq]
    module
  · -- at infinity
    set w : ℝ → Coord := fun s => ![0, (Real.sinh s)⁻¹, 0, 1] with hw
    have hqw : ∀ s, 0 < s → q s = Real.log (Real.sinh s) • v + Q (w s) := by
      intro s hs
      have hsh := Real.sinh_pos_iff.2 hs
      have : anglePoint s = Real.sinh s • w s := by
        funext μ; fin_cases μ <;> simp [anglePoint, w, hsh.ne']
      simp only [hq, this, (hprop (w s) (by simp [w])).2.2.2 _ hsh]
      exact add_comm _ _
    have hder : ∀ s, 0 < s → deriv q s = (Real.cosh s / Real.sinh s) • v +
        (-(Real.cosh s / Real.sinh s * (Real.sinh s)⁻¹)) •
          fderiv ℝ Q (w s) (Pi.single 1 1) := by
      intro s hs
      have hsh := Real.sinh_pos_iff.2 hs
      have hwd : HasDerivAt w ((-(Real.cosh s / Real.sinh s * (Real.sinh s)⁻¹)) •
          (Pi.single 1 1 : Coord)) s := hasDerivAt_pi.2 fun μ => by
        fin_cases μ <;> simp [w]
        · exact hasDerivAt_const _ _
        · exact ((Real.hasDerivAt_sinh s).fun_inv hsh.ne').congr_deriv (by field_simp)
        · exact hasDerivAt_const _ _
        · exact hasDerivAt_const _ _
      have hQw : HasDerivAt (fun s => Q (w s))
          ((-(Real.cosh s / Real.sinh s * (Real.sinh s)⁻¹)) •
            fderiv ℝ Q (w s) (Pi.single 1 1)) s :=
        ((hQd _ (by simp [w])).hasFDerivAt.comp_hasDerivAt s hwd).congr_deriv (map_smul _ _ _)
      refine (((((Real.hasDerivAt_sinh s).log hsh.ne').smul_const v).add hQw
        ).congr_of_eventuallyEq ?_).deriv
      exact eventually_of_mem (Ioi_mem_nhds hs) fun r hr => hqw r hr
    obtain ⟨hco, hsi⟩ := tendsto_coth_atTop
    have hwlim : Tendsto w atTop (𝓝 ![0, 0, 0, 1]) := tendsto_pi_nhds.2 fun μ => by
      fin_cases μ <;> simp [w]
      exact hsi
    have hdQ : Tendsto (fun s => fderiv ℝ Q (w s) (Pi.single 1 1)) atTop
        (𝓝 (fderiv ℝ Q ![0, 0, 0, 1] (Pi.single 1 1))) :=
      (((hQ.fderiv_of_isOpen isOpen_upper (m := ∞) le_rfl).clm_apply contDiffOn_const
        ).continuousOn.continuousAt (isOpen_upper.mem_nhds (by simp))).tendsto.comp hwlim
    have := (hco.smul_const v).add ((hco.mul hsi).neg.smul hdQ)
    rw [mul_zero, neg_zero, zero_smul, add_zero, one_smul] at this
    exact this.congr' ((eventually_gt_atTop 0).mono fun s hs => (hder s hs).symm)

/-- **Uniqueness.**  Two model solutions of a label agree above the boundary. -/
theorem eq_of_isModelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H)
    {A Φ A' Φ' : Coord → Fin 4 → Matrix n n ℂ} (h₁ : IsModelKnotSolution G t H A Φ)
    (h₂ : IsModelKnotSolution G t H A' Φ') {z : Coord} (hz : 0 < z 3) :
    A' z = A z ∧ Φ' z = Φ z := by
  obtain ⟨ι, _, e, Λ, m, h, D⟩ := exists_rootData hG ht hH
  obtain ⟨Q₁, q₁, hQ₁, -, hf₁, hoff₁, hq₁, h0₁, hi₁⟩ :=
    exists_profile_of_isModelKnotSolution hG ht D hH h₁
  obtain ⟨Q₂, q₂, hQ₂, -, hf₂, hoff₂, hq₂, h0₂, hi₂⟩ :=
    exists_profile_of_isModelKnotSolution hG ht D hH h₂
  let _ := Gauge.frobeniusInner n
  let P := (knotTorus G t).orthogonalProjectionOnto
  let h' : ι → knotTorus G t := fun a => ⟨h a, D.vector_mem a⟩
  have hP : ∀ X (hX : X ∈ knotTorus G t), P X = ⟨X, hX⟩ := fun X hX =>
    (Submodule.orthogonalProjectionOnto_mem_subspace_eq_self (K := knotTorus G t) ⟨X, hX⟩ :)
  have hforce : ∀ X (hX : X ∈ knotTorus G t), P (rootForce e Λ h X) =
      todaForce (fun a => ‖e a‖ ^ 2 / 2) h' ⟨X, hX⟩ := fun X hX => by
    simp only [rootForce, todaForce, map_neg, map_sum, map_smul]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    rw [hP _ (D.vector_mem a), ← D.vector a X hX]
    rfl
  have transfer : ∀ {q : ℝ → Matrix n n ℂ}, (∀ s, 0 < s → q s ∈ knotTorus G t ∧
        DifferentiableAt ℝ q s ∧ HasDerivAt (deriv q) (rootForce e Λ h (q s)) s) →
      Tendsto (fun s => q s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0) →
      Tendsto (deriv q) atTop (𝓝 (t 0 + H)) →
      (∀ s > 0, DifferentiableAt ℝ (fun s => P (q s)) s) ∧
      (∀ s > 0, HasDerivAt (deriv fun s => P (q s))
        (todaForce (fun a => ‖e a‖ ^ 2 / 2) h' (P (q s))) s) ∧
      Tendsto (fun s => P (q s) - Real.log s • P (t 0)) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (deriv fun s => P (q s)) atTop (𝓝 (P (t 0 + H))) := by
    intro q hq h0 hi
    have hd : ∀ s, 0 < s → deriv (fun s => P (q s)) s = P (deriv q s) := fun s hs =>
      (P.hasFDerivAt.comp_hasDerivAt s (hq s hs).2.1.hasDerivAt).deriv
    refine ⟨fun s hs => P.differentiableAt.comp s (hq s hs).2.1, fun s hs => ?_, ?_, ?_⟩
    · rw [hP _ (hq s hs).1, ← hforce _ (hq s hs).1]
      exact (P.hasFDerivAt.comp_hasDerivAt s (hq s hs).2.2).congr_of_eventuallyEq
        (eventually_of_mem (Ioi_mem_nhds hs) fun r hr => hd r hr)
    · have h := (P.continuous.tendsto _).comp h0
      simp only [map_zero] at h
      exact h.congr fun s => by simp
    · exact ((P.continuous.tendsto _).comp hi).congr'
        ((eventually_gt_atTop 0).mono fun s hs => (hd s hs).symm)
  obtain ⟨d₁, e₁, l₁, i₁⟩ := transfer hq₁ h0₁ hi₁
  obtain ⟨d₂, e₂, l₂, i₂⟩ := transfer hq₂ h0₂ hi₂
  have heq := todaProfile_unique (fun a => by positivity) d₁ d₂ e₁ e₂ l₁ l₂ i₁ i₂
  have hQ : ∀ w : Coord, 0 < w 3 → Q₂ w = Q₁ w := eqOn_upper_of_eqOn_offPlane hQ₂.continuousOn
    hQ₁.continuousOn fun w hw hr => by
      have hσ := knotAngle_pos hw hr
      have := heq (mem_Ioi.2 hσ)
      simp only [hP _ (hq₁ _ hσ).1, hP _ (hq₂ _ hσ).1, Subtype.mk.injEq] at this
      rw [hoff₁ w hw hr, hoff₂ w hw hr, profilePotential, profilePotential, this]
  have he : Q₂ =ᶠ[𝓝 z] Q₁ := eventually_of_mem (isOpen_upper.mem_nhds hz) hQ
  rw [(hf₁ z hz).1, (hf₁ z hz).2, (hf₂ z hz).1, (hf₂ z hz).2]
  simp only [knotConnection, knotHiggs, rootField, he.fderiv_eq, hQ z hz, and_self]

/-- **Existence.**  A label has a model solution whose potential comes from a smooth profile. -/
theorem exists_canonical_modelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) (D : RootData G t H e Λ m h) :
    ∃ p : ℝ → Matrix n n ℂ, ContDiffOn ℝ ∞ p (Ico 0 1) ∧
      Tendsto (fun s => profileOf (t 0 + H) p s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun s => s • deriv (profileOf (t 0 + H) p) s) (𝓝[>] 0) (𝓝 (t 0)) ∧
      IsModelKnotSolution G t H (knotConnection (knotPotential (t 0 + H) p))
        (knotHiggs e Λ m (knotPotential (t 0 + H) p)) := by
  let _ := Gauge.frobeniusInner n
  let V := knotTorus G t
  let v0 : V := ⟨t 0, mem_knotTorus.2 ⟨Submodule.subset_span (ht.1 0), rfl⟩⟩
  let η : V := ⟨H, mem_knotTorus.2 ⟨hH.1, hH.2.1⟩⟩
  let h' : ι → V := fun a => ⟨h a, D.vector_mem a⟩
  have hh : ∀ a (X : V), inner ℝ (h' a) X = Λ a X := fun a X => D.vector a X X.2
  obtain ⟨p, hp, hq⟩ := exists_todaProfile (c := fun a => ‖e a‖ ^ 2 / 2) (h := h') (m := m)
    (fun a => by positivity) (v0 := v0) (η := η)
    (fun a => (hh a v0).trans (D.degree a)) (fun a => (hh a η).trans (D.weight a))
    (Subtype.ext (by simpa [h', v0] using sum_vector_eq hG ht D))
  set q : ℝ → V := fun s => s • (v0 + η) + p (Real.exp (-2 * s))
  obtain ⟨hode, hl0, hl1⟩ := hq q fun s => rfl
  let ιV : V →L[ℝ] Matrix n n ℂ := V.subtypeL
  set pM : ℝ → Matrix n n ℂ := fun x => ιV (p x)
  have hqM : profileOf (t 0 + H) pM = fun s => ιV (q s) := by
    funext s; simp [profileOf, q, pM, ιV, v0, η, smul_add]
  have hpM : ContDiffOn ℝ ∞ pM (Ico 0 1) := ιV.contDiff.comp_contDiffOn hp
  have hqd : ∀ s, 0 < s → DifferentiableAt ℝ q s := fun s hs => by
    have hx : Real.exp (-2 * s) ∈ Ioo (0 : ℝ) 1 :=
      ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
    exact (differentiableAt_id.smul_const _).add
      (((hp.contDiffAt (Ico_mem_nhds hx.1 hx.2)).differentiableAt (by simp)).comp s
        (by fun_prop : DifferentiableAt ℝ (fun s => Real.exp (-2 * s)) s))
  have hd : ∀ s, 0 < s → deriv (profileOf (t 0 + H) pM) s = ιV (deriv q s) := fun s hs => by
    rw [hqM]; exact (ιV.hasFDerivAt.comp_hasDerivAt s (hqd s hs).hasDerivAt).deriv
  have hlog : Tendsto (fun s => profileOf (t 0 + H) pM s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0) := by
    have := (ιV.continuous.tendsto _).comp hl0
    simpa [hqM, ιV, v0, Function.comp_def] using this
  refine ⟨pM, hpM, hlog, ?_, isModelKnotSolution_of_profile hG ht hH D hpM (fun x _ => (p x).2)
    (fun s hs => ?_) hlog⟩
  · refine ((ιV.continuous.tendsto _).comp hl1).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    simp only [Function.comp_apply, hd s hs]
    exact map_smul ιV s _
  · have h2 := (ιV.hasFDerivAt.comp_hasDerivAt s (hode s hs)).congr_of_eventuallyEq
      (eventually_of_mem (Ioi_mem_nhds hs) fun r hr => hd r hr)
    refine h2.congr_deriv ?_
    rw [todaForce, hqM]
    show ((-∑ a, _ : V) : Matrix n n ℂ) = _
    rw [Submodule.coe_neg, Submodule.coe_sum]
    refine congrArg Neg.neg (Finset.sum_congr rfl fun a _ => ?_)
    rw [Submodule.coe_smul, hh]
    rfl

/-- **Each label has exactly one model solution.** -/
theorem exists_unique_modelKnotSolution (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) :
    ∃ A Φ : (Fin 4 → ℝ) → Fin 4 → Matrix n n ℂ, IsModelKnotSolution G t H A Φ ∧
      ∀ A' Φ' : (Fin 4 → ℝ) → Fin 4 → Matrix n n ℂ, IsModelKnotSolution G t H A' Φ' →
        ∀ z : Fin 4 → ℝ, 0 < z 3 → A' z = A z ∧ Φ' z = Φ z := by
  obtain ⟨ι, _, e, Λ, m, h, D⟩ := exists_rootData hG ht hH
  obtain ⟨p, -, -, -, hmod⟩ := exists_canonical_modelKnotSolution hG ht hH D
  exact ⟨_, _, hmod, fun A' Φ' h' z hz => eq_of_isModelKnotSolution hG ht hH hmod h' hz⟩

end KapustinWitten

end
