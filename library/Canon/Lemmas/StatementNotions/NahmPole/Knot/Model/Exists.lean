/-
Model knot solutions from a profile of the Toda equation.
-/
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Fields
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Model.Profile
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Model knot solutions from a profile

With the roots `e` of `t₁ - i t₂` and the vectors `h` of their eigenvalues in the torus,
`[Φ₁, Φ₂] = ∑ |c|² ‖e‖²/2 · h`, so off the knot the equations are the Toda equation
`q'' = -∑ ‖e‖²/2 · exp(-2 Λ(q)) h` for the profile, and they hold on the axis by continuity.

## Main definitions

* `KapustinWitten.knotPotential`: `log (y + R) · v + p(r² / (y + R)²)`.
* `KapustinWitten.profileOf`: the profile `s v + p(exp (-2 s))` of that potential.

## Main results

* `KapustinWitten.commutator_parts_rootSum`: the commutator of the two parts.
* `KapustinWitten.isModelKnotSolution_of_profile`: the model solution.
-/

open Matrix Set Filter
open scoped Matrix.Norms.Frobenius Topology ContDiff

universe u

noncomputable section

namespace KapustinWitten

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ} {ι : Type u} [Fintype ι]

/-- The torus: the centraliser of `t₀` in the Lie algebra. -/
def knotTorus (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ) :
    Submodule ℝ (Matrix n n ℂ) :=
  Submodule.span ℝ (Gauge.lieAlgebra G) ⊓
    LinearMap.ker (LinearMap.mulRight ℝ (t 0) - LinearMap.mulLeft ℝ (t 0))

/-- Membership in the torus. -/
theorem mem_knotTorus {X : Matrix n n ℂ} :
    X ∈ knotTorus G t ↔ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧ X * t 0 = t 0 * X := by
  simp [knotTorus, sub_eq_zero]

/-- A linear form on the torus is the Frobenius product with an element of it. -/
theorem exists_torus_vector (L : Matrix n n ℂ →ₗ[ℝ] ℝ) :
    ∃ h ∈ knotTorus G t, ∀ X ∈ knotTorus G t, (hᴴ * X).trace.re = L X := by
  let _ := Gauge.frobeniusInner n
  let h := (InnerProductSpace.toDual ℝ (knotTorus G t)).symm
    (LinearMap.toContinuousLinearMap (L.comp (knotTorus G t).subtype))
  exact ⟨h.1, h.2, fun X hX => InnerProductSpace.toDual_symm_apply (x := (⟨X, hX⟩ : knotTorus G t))
    (y := LinearMap.toContinuousLinearMap (L.comp (knotTorus G t).subtype))⟩

/-- The data of the roots of a principal triple at a label, with the vectors of their eigenvalues
in the torus. -/
structure RootData (G : Submonoid (Matrix n n ℂ)) (t : Fin 3 → Matrix n n ℂ) (H : Matrix n n ℂ)
    (e : ι → Matrix n n ℂ) (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ) (m : ι → ℕ)
    (h : ι → Matrix n n ℂ) : Prop where
  /-- The roots lie in the complex span of the Lie algebra. -/
  mem : ∀ a, e a ∈ Submodule.span ℂ (Gauge.lieAlgebra G)
  /-- They are joint eigenvectors of the torus. -/
  eigen : ∀ a, ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), X * t 0 = t 0 * X →
    X * e a - e a * X = ((Λ a X : ℂ) * Complex.I) • e a
  /-- They are orthogonal. -/
  orth : ∀ a b, a ≠ b → ((e a)ᴴ * e b).trace = 0
  /-- They add up to `t₁ - i t₂`. -/
  sum : ∑ a, e a = t 1 - Complex.I • t 2
  /-- They have degree one. -/
  degree : ∀ a, Λ a (t 0) = 1
  /-- Their weights at the label. -/
  weight : ∀ a, Λ a H = m a
  /-- The vectors lie in the torus. -/
  vector_mem : ∀ a, h a ∈ knotTorus G t
  /-- They give the eigenvalues. -/
  vector : ∀ a, ∀ X ∈ knotTorus G t, ((h a)ᴴ * X).trace.re = Λ a X

/-- A principal triple and a label have such data. -/
theorem exists_rootData (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) :
    ∃ (ι : Type u) (_ : Fintype ι) (e : ι → Matrix n n ℂ) (Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ)
      (m : ι → ℕ) (h : ι → Matrix n n ℂ), RootData G t H e Λ m h := by
  obtain ⟨ι, hι, e, Λ, m, he, heig, horth, hsum, hdeg, hwt⟩ := exists_knotRoots hG ht hH
  choose h hh hh' using fun a => exists_torus_vector (G := G) (t := t) (Λ a)
  exact ⟨ι, hι, e, Λ, m, h, fun a => (he a).1, heig, horth, hsum, hdeg, hwt, hh, hh'⟩

/-- Both parts of an element of the complex span lie in the Lie algebra. -/
theorem parts_mem (hG : Gauge.IsCompactSimpleUnitaryGroup G) {W : Matrix n n ℂ}
    (hW : W ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) :
    skewPart n W ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      crossPart n W ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := by
  have hskew : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), Xᴴ = -X := fun X hX =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
  obtain ⟨e, he⟩ := Gauge.exists_pairEquiv (Submodule.span ℝ (Gauge.lieAlgebra G)) hskew
  have hW' : W ∈ Submodule.span ℂ
      (Submodule.span ℝ (Gauge.lieAlgebra G) : Set (Matrix n n ℂ)) :=
    Submodule.span_mono Submodule.subset_span hW
  obtain ⟨⟨a, b⟩, hab⟩ := e.surjective ⟨W, hW'⟩
  have h : (a : Matrix n n ℂ) + Complex.I • (b : Matrix n n ℂ) = W :=
    (he (a, b)).symm.trans (congrArg Subtype.val hab)
  rw [← h, show (a : Matrix n n ℂ) + Complex.I • (b : Matrix n n ℂ) =
    a - Complex.I • -(b : Matrix n n ℂ) by module]
  rw [(parts_sub (hskew _ a.2) (hskew _ (neg_mem b.2))).1,
    (parts_sub (hskew _ a.2) (hskew _ (neg_mem b.2))).2]
  exact ⟨a.2, neg_mem b.2⟩

variable {e : ι → Matrix n n ℂ} {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ}
  {h : ι → Matrix n n ℂ}

/-- **The commutator of the two parts** of a combination of the roots. -/
theorem commutator_parts_rootSum (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (D : RootData G t H e Λ m h) (c : ι → ℂ) :
    skewPart n (∑ a, c a • e a) * crossPart n (∑ a, c a • e a) -
        crossPart n (∑ a, c a • e a) * skewPart n (∑ a, c a • e a) =
      ∑ a, (Complex.normSq (c a) * (‖e a‖ ^ 2 / 2)) • h a := by
  let _ := Gauge.frobeniusInner n
  set W := ∑ a, c a • e a
  have ht0 : t 0 ∈ Submodule.span ℝ (Gauge.lieAlgebra G) := Submodule.subset_span (ht.1 0)
  have hskew : ∀ X ∈ Submodule.span ℝ (Gauge.lieAlgebra G), Xᴴ = -X := fun X hX =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hX)
  have hdeg : t 0 * W - W * t 0 = Complex.I • W := by
    simp only [W, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, Finset.smul_sum,
      mul_smul_comm, smul_mul_assoc, ← smul_sub, D.eigen _ _ ht0 rfl, D.degree]
    exact Finset.sum_congr rfl fun a _ => by simp [smul_smul, mul_comm]
  obtain ⟨hc1, hc2⟩ := parts_commutator (hskew _ ht0) W
  rw [hdeg, (parts_I_smul W).1] at hc1
  rw [hdeg, (parts_I_smul W).2] at hc2
  obtain ⟨ha, hb⟩ := parts_mem hG (sum_mem fun a _ => Submodule.smul_mem _ (c a) (D.mem a) :
    W ∈ Submodule.span ℂ (Gauge.lieAlgebra G))
  set a := skewPart n W
  set b := crossPart n W
  have hab : a * b - b * a ∈ knotTorus G t := by
    refine mem_knotTorus.2 ⟨Submodule.subset_span (Gauge.commutator_mem_lieAlgebra hG.isClosed
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 ha)
      ((Gauge.mem_span_lieAlgebra_iff hG.isClosed).1 hb)), ?_⟩
    have h1 : t 0 * a = b + a * t 0 := by rw [hc1]; abel
    have h2 : t 0 * b = -a + b * t 0 := by rw [hc2]; abel
    simp only [mul_sub, sub_mul, ← mul_assoc, h1, h2, add_mul, neg_mul]
    simp only [mul_assoc, h1, h2, mul_add, mul_neg]
    abel
  have hR : ∑ i, (Complex.normSq (c i) * (‖e i‖ ^ 2 / 2)) • h i ∈ knotTorus G t :=
    sum_mem fun i _ => Submodule.smul_mem _ _ (D.vector_mem i)
  have hnorm : ∀ i, ((e i)ᴴ * e i).trace = ((‖e i‖ ^ 2 : ℝ) : ℂ) := fun i => by
    rw [UnitaryApprox.frobenius_norm_sq, ← UnitaryApprox.coe_sum_normSq_eq_trace]
  have hcomm : a * b - b * a = (Complex.I / 2) • (W * Wᴴ - Wᴴ * W) := by
    simp only [a, b, skewPart_apply, crossPart_apply, mul_smul_comm, smul_mul_assoc, mul_add,
      add_mul, mul_sub, sub_mul]
    module
  have key : ∀ X ∈ knotTorus G t, (Xᴴ * (a * b - b * a)).trace.re =
      ∑ i, Complex.normSq (c i) * (‖e i‖ ^ 2 / 2) * Λ i X := by
    intro X hXm
    have hX := mem_knotTorus.1 hXm
    have hWX : (Wᴴ * (X * W - W * X)).trace =
        Complex.I * ((∑ i, Complex.normSq (c i) * ‖e i‖ ^ 2 * Λ i X : ℝ) : ℂ) := by
      simp only [W, Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib, conjTranspose_sum,
        conjTranspose_smul, mul_smul_comm, smul_mul_assoc, ← smul_sub, D.eigen _ _ hX.1 hX.2,
        trace_sum, trace_smul]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _) fun j _ hj => by simp [D.orth j i hj],
        hnorm]
      simp [Complex.normSq_eq_conj_mul_self]
      ring
    have h1 : (X * (W * Wᴴ)).trace = (Wᴴ * (X * W)).trace := by
      rw [← mul_assoc, trace_mul_comm]
    have h2 : (X * (Wᴴ * W)).trace = (Wᴴ * (W * X)).trace := by
      rw [trace_mul_comm, mul_assoc]
    have : (Xᴴ * (a * b - b * a)).trace =
        (-Complex.I / 2) * (Wᴴ * (X * W - W * X)).trace := by
      rw [hskew _ hX.1, hcomm, mul_smul_comm, trace_smul, neg_mul, trace_neg, mul_sub, trace_sub,
        h1, h2, mul_sub, trace_sub, smul_eq_mul]
      ring
    rw [this, hWX, ← mul_assoc, show -Complex.I / 2 * Complex.I = ((1 / 2 : ℝ) : ℂ) by
      push_cast; linear_combination (-1 / 2 : ℂ) * Complex.I_mul_I, ← Complex.ofReal_mul,
      Complex.ofReal_re, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  refine sub_eq_zero.1 ((inner_self_eq_zero (𝕜 := ℝ)).1 ?_)
  set X := (a * b - b * a) - ∑ i, (Complex.normSq (c i) * (‖e i‖ ^ 2 / 2)) • h i with hXdef
  have hXm : X ∈ knotTorus G t := sub_mem hab hR
  show (Xᴴ * X).trace.re = 0
  calc (Xᴴ * X).trace.re = (Xᴴ * (a * b - b * a)).trace.re -
        (Xᴴ * ∑ i, (Complex.normSq (c i) * (‖e i‖ ^ 2 / 2)) • h i).trace.re := by
        rw [← Complex.sub_re, ← trace_sub, ← mul_sub]
    _ = 0 := by
      rw [key X hXm, Finset.mul_sum, trace_sum, Complex.re_sum, sub_eq_zero]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [mul_smul_comm, trace_smul, Complex.smul_re, ← D.vector i X hXm,
        smul_eq_mul]
      congr 1
      rw [← Complex.conj_re, starRingEnd_apply, ← trace_conjTranspose, conjTranspose_mul,
        conjTranspose_conjTranspose]

/-- The vectors with their weights add up to `t₀`. -/
theorem sum_vector_eq (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (D : RootData G t H e Λ m h) :
    ∑ a, (‖e a‖ ^ 2 / 2) • h a = t 0 := by
  have hskew : ∀ b, (t b)ᴴ = -t b := fun b =>
    Gauge.conjTranspose_eq_neg_of_mem_lieAlgebra hG.mem_unitaryGroup (ht.1 b)
  have h1 := commutator_parts_rootSum hG ht D 1
  simp only [Pi.one_apply, one_smul, D.sum, map_one, one_mul, (parts_sub (hskew 1) (hskew 2)).1,
    (parts_sub (hskew 1) (hskew 2)).2] at h1
  exact h1.symm.trans ht.2.1.2.1

/-- The potential of a profile. -/
def knotPotential (v : Matrix n n ℂ) (p : ℝ → Matrix n n ℂ) (z : Coord) : Matrix n n ℂ :=
  Real.log (z 3 + axisDist z) • v + p ((z 1 ^ 2 + z 2 ^ 2) / (z 3 + axisDist z) ^ 2)

/-- The profile of that potential off the knot. -/
def profileOf (v : Matrix n n ℂ) (p : ℝ → Matrix n n ℂ) (s : ℝ) : Matrix n n ℂ :=
  s • v + p (Real.exp (-2 * s))

omit [DecidableEq n] in
/-- The argument of the profile lies in `[0, 1)`. -/
theorem profileArg_mem {z : Coord} (hz : 0 < z 3) :
    (z 1 ^ 2 + z 2 ^ 2) / (z 3 + axisDist z) ^ 2 ∈ Ico (0 : ℝ) 1 := by
  have hR := axisDist_pos hz
  refine ⟨by positivity, (div_lt_one (by positivity)).2 ?_⟩
  nlinarith [axisDist_sq z, mul_pos hz hR]

omit [DecidableEq n] in
/-- The potential off the knot. -/
theorem knotPotential_eq (v : Matrix n n ℂ) (p : ℝ → Matrix n n ℂ) {z : Coord} (hz : 0 < z 3)
    (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    knotPotential v p z = profilePotential v (profileOf v p) z := by
  have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
  have h1 : 0 < z 3 + axisDist z := add_pos hz (axisDist_pos hz)
  have he : Real.exp (-2 * knotAngle z) = (z 1 ^ 2 + z 2 ^ 2) / (z 3 + axisDist z) ^ 2 := by
    rw [knotAngle, show -2 * (Real.log (z 3 + axisDist z) - Real.log (z 1 ^ 2 + z 2 ^ 2) / 2) =
      Real.log (z 1 ^ 2 + z 2 ^ 2) - Real.log ((z 3 + axisDist z) ^ 2) by
        rw [Real.log_pow]; push_cast; ring,
      Real.exp_sub, Real.exp_log hs, Real.exp_log (pow_pos h1 2)]
  rw [knotPotential, profilePotential, profileOf, he, knotAngle]
  module

omit [DecidableEq n] in
/-- The potential is smooth above the boundary. -/
theorem contDiffOn_knotPotential (v : Matrix n n ℂ) {p : ℝ → Matrix n n ℂ}
    (hp : ContDiffOn ℝ ∞ p (Ico 0 1)) :
    ContDiffOn ℝ ∞ (knotPotential v p) {z | 0 < z 3} := by
  have hy : ContDiffOn ℝ ∞ (fun z : Coord => z 3) {z | 0 < z 3} :=
    (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffOn
  have hr : ContDiff ℝ ∞ fun z : Coord => z 1 ^ 2 + z 2 ^ 2 :=
    ((contDiff_apply ℝ ℝ (1 : Fin 4)).pow 2).add ((contDiff_apply ℝ ℝ (2 : Fin 4)).pow 2)
  have hd : ContDiffOn ℝ ∞ axisDist {z | 0 < z 3} :=
    (hr.contDiffOn.add (hy.pow 2)).sqrt fun z hz => by
      have : 0 < z 3 := hz
      positivity
  refine ((hy.add hd).log fun z hz => (add_pos hz (axisDist_pos hz)).ne').smul contDiffOn_const
    |>.add (hp.comp (hr.contDiffOn.div ((hy.add hd).pow 2) fun z hz => ?_)
      fun z hz => profileArg_mem hz)
  exact pow_ne_zero 2 (add_pos hz (axisDist_pos hz)).ne'

omit [DecidableEq n] in
/-- The hyperbolic sine of the angle is `y / r`. -/
theorem sinh_knotAngle {z : Coord} (hz : 0 < z 3) (hr : z 1 ^ 2 + z 2 ^ 2 ≠ 0) :
    Real.sinh (knotAngle z) = z 3 / Real.sqrt (z 1 ^ 2 + z 2 ^ 2) := by
  have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
  have h1 : 0 < z 3 + axisDist z := add_pos hz (axisDist_pos hz)
  have hq := Real.sqrt_pos.2 hs
  rw [Real.sinh_eq, knotAngle, ← Real.log_sqrt hs.le, Real.exp_neg, Real.exp_sub, Real.exp_log h1,
    Real.exp_log hq, inv_div]
  have := Real.sq_sqrt hs.le
  have := axisDist_sq z
  field_simp
  linarith [this]

/-- The ratio `sinh s / s` tends to one. -/
theorem tendsto_log_sinh_div : Tendsto (fun s => Real.log (Real.sinh s / s)) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun s : ℝ => Real.sinh s / s) (𝓝[>] 0) (𝓝 1) := by
    have h1 : Tendsto (fun s : ℝ => s⁻¹ • (Real.sinh (0 + s) - Real.sinh 0)) (𝓝[>] 0) (𝓝 1) := by
      simpa using (Real.hasDerivAt_sinh 0).tendsto_slope_zero.mono_left
        (nhdsWithin_mono _ fun s hs => ne_of_gt (mem_Ioi.1 hs))
    simpa [div_eq_inv_mul] using h1
  simpa [Function.comp_def] using (Real.continuousAt_log one_ne_zero).tendsto.comp h

/-- **The model solution of a profile.**  A profile `p`, smooth on `[0, 1)`, whose function
`s (t₀ + H) + p(exp (-2 s))` solves the Toda equation and is asymptotic to `log s · t₀` at zero
gives a model solution. -/
theorem isModelKnotSolution_of_profile (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) (D : RootData G t H e Λ m h)
    {p : ℝ → Matrix n n ℂ} (hp : ContDiffOn ℝ ∞ p (Ico 0 1))
    (hpV : ∀ x ∈ Ico (0 : ℝ) 1, p x ∈ knotTorus G t)
    (hode : ∀ s, 0 < s → HasDerivAt (deriv (profileOf (t 0 + H) p))
      (-∑ a, (‖e a‖ ^ 2 / 2 * Real.exp (-2 * Λ a (profileOf (t 0 + H) p s))) • h a) s)
    (hlim : Tendsto (fun s => profileOf (t 0 + H) p s - Real.log s • t 0) (𝓝[>] 0) (𝓝 0)) :
    IsModelKnotSolution G t H (knotConnection (knotPotential (t 0 + H) p))
      (knotHiggs e Λ m (knotPotential (t 0 + H) p)) := by
  set v := t 0 + H with hv
  set Q := knotPotential v p with hQdef
  set q := profileOf v p with hq
  have hvV : v ∈ knotTorus G t :=
    add_mem (mem_knotTorus.2 ⟨Submodule.subset_span (ht.1 0), rfl⟩)
      (mem_knotTorus.2 ⟨hH.1, hH.2.1⟩)
  have hQ : ContDiffOn ℝ ∞ Q {z | 0 < z 3} := contDiffOn_knotPotential v hp
  have hval : ∀ z ∈ {z : Coord | 0 < z 3}, Q z ∈ knotTorus G t := fun z hz =>
    add_mem (Submodule.smul_mem _ _ hvV) (hpV _ (profileArg_mem hz))
  have hQd : ∀ z : Coord, 0 < z 3 → DifferentiableAt ℝ Q z := fun z hz =>
    (hQ.contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp)
  have h0 : ∀ z ∈ {z : Coord | 0 < z 3}, fderiv ℝ Q z (Pi.single 0 1) = 0 := fun z hz =>
    fderiv_eq_of_hasDerivAt_coordLine (hQd z hz)
      ((hasDerivAt_const (0 : ℝ) (Q z)).congr_of_eventuallyEq (Eventually.of_forall fun s => by
        simp [Q, knotPotential, axisDist]))
  have hder : ∀ z : Coord, 0 < z 3 → ∀ μ, fderiv ℝ Q z (Pi.single μ 1) ∈ knotTorus G t := by
    intro z hz μ
    have hc : Continuous fun s : ℝ => z + s • (Pi.single μ 1 : Coord) := by fun_prop
    refine (knotTorus G t).closed_of_finiteDimensional.mem_of_tendsto
      (hasDerivAt_comp_coordLine (hQd z hz) μ).tendsto_slope_zero ?_
    have h1 : ∀ᶠ s : ℝ in 𝓝[≠] 0, z + s • (Pi.single μ 1 : Coord) ∈ {w : Coord | 0 < w 3} :=
      (hc.tendsto' 0 z (by simp)).eventually_mem (isOpen_upper.mem_nhds hz)
        |>.filter_mono nhdsWithin_le_nhds
    filter_upwards [h1] with s hs
    simp only [zero_add, zero_smul, add_zero]
    exact Submodule.smul_mem _ _ (sub_mem (hval _ hs) (hval _ hz))
  have hWmem : ∀ z, rootField e Λ m Q z ∈ Submodule.span ℂ (Gauge.lieAlgebra G) := fun z =>
    sum_mem fun a _ => Submodule.smul_mem _ _ (D.mem a)
  obtain ⟨hAs, hΦs⟩ := contDiffOn_knotFields (e := e) (Λ := Λ) (m := m) isOpen_upper hQ
  have hsplit : ∀ z, knotHiggs e Λ m Q z 1 - Complex.I • knotHiggs e Λ m Q z 2 =
      rootField e Λ m Q z := fun z => skewPart_sub_crossPart _
  -- the equation, first off the axis
  let Δ : Coord → Matrix n n ℂ := fun z =>
    fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 1 1)) z (Pi.single 1 1) +
        fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 2 1)) z (Pi.single 2 1) +
        fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single 3 1)) z (Pi.single 3 1) +
      (knotHiggs e Λ m Q z 1 * knotHiggs e Λ m Q z 2 -
        knotHiggs e Λ m Q z 2 * knotHiggs e Λ m Q z 1)
  have hoff : ∀ z : Coord, 0 < z 3 → z 1 ^ 2 + z 2 ^ 2 ≠ 0 → Δ z = 0 := by
    intro z hz hr
    have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
    have hev : ∀ ν, (fun w => fderiv ℝ Q w (Pi.single ν 1)) =ᶠ[𝓝 z]
        fun w => fderiv ℝ (profilePotential v q) w (Pi.single ν 1) := fun ν =>
      eventually_of_mem (isOpen_offPlane.mem_nhds ⟨hz, hr⟩) fun w hw => by
        have he : Q =ᶠ[𝓝 w] profilePotential v q := eventually_of_mem
          (isOpen_offPlane.mem_nhds hw) fun u hu => knotPotential_eq v p hu.1 hu.2
        simp only [he.fderiv_eq]
    have hqd : ∀ s, 0 < s → HasDerivAt q (deriv q s) s := fun s hs => by
      have hx : Real.exp (-2 * s) ∈ Ioo (0 : ℝ) 1 :=
        ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (by linarith)⟩
      have hpd : DifferentiableAt ℝ p (Real.exp (-2 * s)) :=
        ((hp.contDiffAt (Ico_mem_nhds hx.1 hx.2)).differentiableAt (by simp))
      exact ((differentiableAt_id.smul_const v).add
        (hpd.comp s (by fun_prop : DifferentiableAt ℝ (fun s => Real.exp (-2 * s)) s))).hasDerivAt
    have hlap := laplace_profilePotential (v := v) hqd hode hz hr
    have hb := commutator_parts_rootSum hG ht D
      (fun a => ((z 1 : ℂ) + z 2 * Complex.I) ^ m a * (Real.exp (-Λ a (Q z)) : ℂ))
    show _ + (skewPart n (rootField e Λ m Q z) * crossPart n (rootField e Λ m Q z) -
      crossPart n (rootField e Λ m Q z) * skewPart n (rootField e Λ m Q z)) = 0
    rw [rootField, hb]
    simp only [(hev 1).fderiv_eq, (hev 2).fderiv_eq, (hev 3).fderiv_eq]
    erw [hlap]
    rw [smul_neg, neg_add_eq_zero, Finset.smul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [smul_smul]
    congr 1
    have hΛ : Λ a (Q z) = Real.log (z 1 ^ 2 + z 2 ^ 2) / 2 * (1 + m a) + Λ a (q (knotAngle z)) := by
      rw [show Q z = profilePotential v q z from knotPotential_eq v p hz hr, profilePotential,
        map_add, map_smul, smul_eq_mul, hv, map_add, D.degree, D.weight]
    have hexp : Real.exp (-Λ a (Q z)) * Real.exp (-Λ a (Q z)) =
        ((z 1 ^ 2 + z 2 ^ 2) ^ (m a + 1))⁻¹ * Real.exp (-2 * Λ a (q (knotAngle z))) := by
      rw [← Real.exp_add, ← Real.exp_log (pow_pos hs (m a + 1)), ← Real.exp_neg, ← Real.exp_add,
        Real.log_pow, hΛ]
      push_cast
      ring_nf
    rw [map_mul, map_pow, Complex.normSq_add_mul_I, Complex.normSq_ofReal, hexp, pow_succ]
    field_simp
    ring
  have hΔc : ContinuousOn Δ {z : Coord | 0 < z 3} := by
    have hd : ∀ ν, ContinuousOn (fun w => fderiv ℝ (fun u => fderiv ℝ Q u (Pi.single ν 1)) w
        (Pi.single ν 1)) {z : Coord | 0 < z 3} := fun ν =>
      ((((hQ.fderiv_of_isOpen isOpen_upper (m := ∞) le_rfl).clm_apply
        contDiffOn_const).fderiv_of_isOpen isOpen_upper (m := ∞) le_rfl).clm_apply
          contDiffOn_const).continuousOn
    have hc : ∀ μ, ContinuousOn (fun w => knotHiggs e Λ m Q w μ) {z : Coord | 0 < z 3} :=
      fun μ => (contDiffOn_pi.1 hΦs μ).continuousOn
    exact (((hd 1).add (hd 2)).add (hd 3)).add (((hc 1).mul (hc 2)).sub ((hc 2).mul (hc 1)))
  have hall : ∀ z : Coord, 0 < z 3 → Δ z = 0 := by
    intro z hz
    by_cases hr : z 1 ^ 2 + z 2 ^ 2 = 0
    swap; · exact hoff z hz hr
    have hc : Continuous fun s : ℝ => z + s • (Pi.single 1 1 : Coord) := by fun_prop
    have hlim' : Tendsto (fun s : ℝ => Δ (z + s • (Pi.single 1 1 : Coord))) (𝓝[≠] 0) (𝓝 (Δ z)) :=
      ((hΔc.continuousAt (isOpen_upper.mem_nhds hz)).tendsto.comp
        (hc.tendsto' 0 z (by simp))).mono_left nhdsWithin_le_nhds
    refine tendsto_nhds_unique hlim' ((tendsto_congr' ?_).2 tendsto_const_nhds)
    filter_upwards [self_mem_nhdsWithin] with s (hs : s ≠ 0)
    refine hoff _ (by simpa using hz) ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_eq_same, mul_one,
      Pi.single_eq_of_ne (show (2 : Fin 4) ≠ 1 by decide), mul_zero, add_zero]
    have e1 : z 1 = 0 := by nlinarith [sq_nonneg (z 2)]
    rw [e1, zero_add]
    positivity
  refine ⟨⟨ht, hH⟩, hAs, hΦs, fun z hz => ⟨fun μ => ⟨?_, ?_⟩, ?_⟩, Q, hQ, fun z hz => ?_, ?_,
    fun z hz => ?_⟩
  · fin_cases μ <;> simp [knotConnection]
    exacts [(mem_knotTorus.1 (hder z hz 2)).1, (mem_knotTorus.1 (hder z hz 1)).1]
  · fin_cases μ <;> simp [knotHiggs]
    exacts [(mem_knotTorus.1 (hder z hz 3)).1, (parts_mem hG (hWmem z)).1,
      (parts_mem hG (hWmem z)).2]
  · exact (jetEquations_knotFields hG ht D.eigen isOpen_upper hQ
      (fun w hw => mem_knotTorus.1 (hval w hw)) h0 hz).2 (eq_neg_of_add_eq_zero_left (hall z hz))
  · refine ⟨(mem_knotTorus.1 (hval z hz)).1, (mem_knotTorus.1 (hval z hz)).2,
      fun w h1 h2 => by simp [Q, knotPotential, axisDist, h1, h2], fun c hc => ?_⟩
    have hd : axisDist (c • z) = c * axisDist z := by
      simp only [axisDist, Pi.smul_apply, smul_eq_mul, mul_pow, ← mul_add]
      rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
    simp only [Q, knotPotential, hd, Pi.smul_apply, smul_eq_mul, ← mul_add, mul_pow]
    rw [Real.log_mul hc.ne' (add_pos hz (axisDist_pos hz)).ne',
      mul_div_mul_left _ _ (by positivity),
      add_smul, hv]
    abel
  · intro z hz3 hr
    have hs : 0 < z 1 ^ 2 + z 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hr)
    have hev : ∀ᶠ w in 𝓝[{w : Coord | 0 < w 3}] z, 0 < w 3 ∧ w 1 ^ 2 + w 2 ^ 2 ≠ 0 :=
      eventually_mem_nhdsWithin.and (((isOpen_ne_fun (f := fun w : Coord => w 1 ^ 2 + w 2 ^ 2)
        (g := fun _ => 0) (by fun_prop) continuous_const).eventually_mem hr).filter_mono
          nhdsWithin_le_nhds)
    have hσ : Tendsto knotAngle (𝓝[{w : Coord | 0 < w 3}] z) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hev.mono fun w hw => knotAngle_pos hw.1 hw.2⟩
      have hc : ContinuousAt knotAngle z := by
        have hd : 0 < z 3 + axisDist z := by
          rw [hz3, zero_add]; exact Real.sqrt_pos.2 (by positivity)
        unfold knotAngle axisDist at *
        fun_prop (disch := first | assumption | positivity)
      have h0 : knotAngle z = 0 := by
        rw [knotAngle, axisDist, hz3, zero_add, zero_pow two_ne_zero, add_zero,
          Real.log_sqrt hs.le, sub_self]
      simpa [h0] using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hmain := ((tendsto_log_sinh_div.comp hσ).smul_const (t 0)).neg.add (hlim.comp hσ)
    simp only [zero_smul, neg_zero, add_zero] at hmain
    refine hmain.congr' ?_
    filter_upwards [hev] with w hw
    have hs' : 0 < w 1 ^ 2 + w 2 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hw.2)
    have hσw := knotAngle_pos hw.1 hw.2
    simp only [Function.comp_apply, Q]
    rw [knotPotential_eq v p hw.1 hw.2, profilePotential, hv, sinh_knotAngle hw.1 hw.2,
      Real.log_div (div_pos hw.1 (Real.sqrt_pos.2 hs')).ne' hσw.ne',
      Real.log_div hw.1.ne' (Real.sqrt_pos.2 hs').ne',
      Real.log_sqrt hs'.le]
    module
  · refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun hr => ?_⟩
    rw [hsplit, ← rootField_eq_conj D.eigen D.sum hH.1 hH.2.1 D.weight
      (mem_knotTorus.1 (hval z hz)).1 (mem_knotTorus.1 (hval z hz)).2 hr]

end KapustinWitten

end
