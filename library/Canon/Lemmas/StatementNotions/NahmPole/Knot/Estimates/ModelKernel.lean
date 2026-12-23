/-
A model in its weight basis: the homogeneous solutions of the linearised equations vanish.
-/
import Canon.Lemmas.Analysis.NahmPole.BlockSpace
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Potential
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Profile
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Weights
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.ZeroOrder
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.System
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Kernel.Vanishing

/-!
# The model in the weight basis

In the weight basis the fields of a model potential are diagonal: `p = -λ(Q)` are the logarithms,
`Φ₁ - i Φ₂` acts as the raising operator and its conjugate transpose as the lowering operator.
With `α₀ = a₁ + i a₂`, `α₁ = f₁ - i f₂`, `α₂ = a₃ - i f₀` and `γ = f₃ + i a₀` the eight equations
of the linearisation are the four complex equations of `KnotKernel.ModelData.IsKernel`.

## Main definitions

* `KapustinWitten.KnotEstimate.WeightBasis.coord`, `WeightBasis.adMatrix`: coordinates.
* `KapustinWitten.KnotEstimate.IsModelPotential.modelData`: the data of the model.

## Main results

* `KapustinWitten.KnotEstimate.IsModelPotential.eq_zero_of_homogeneous`: no kernel.
-/

open Matrix Set Filter NahmPole KapustinWitten.KnotKernel
open scoped Matrix.Norms.Frobenius Topology ContDiff

set_option maxSynthPendingDepth 3

universe u

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {n : Type u} [Fintype n] [DecidableEq n] {G : Submonoid (Matrix n n ℂ)}
  {t : Fin 3 → Matrix n n ℂ} {H : Matrix n n ℂ}

namespace WeightBasis

variable (W : WeightBasis G t H)

/-- The coordinates in the weight basis. -/
def coord : Matrix n n ℂ →ₗ[ℂ] Fin W.card → ℂ :=
  LinearMap.pi fun i => (Matrix.traceLinearMap n ℂ ℂ).comp (LinearMap.mulLeft ℂ (W.vec i)ᴴ)

/-- Their values. -/
theorem coord_apply (Y : Matrix n n ℂ) (i : Fin W.card) :
    W.coord Y i = ((W.vec i)ᴴ * Y).trace := rfl

/-- The commutator with a matrix, in the weight basis. -/
def adMatrix (X : Matrix n n ℂ) : Matrix (Fin W.card) (Fin W.card) ℂ :=
  Matrix.of fun i j => W.coord (X * W.vec j - W.vec j * X) i

/-- The coordinates of a combination. -/
theorem coord_sum (v : Fin W.card → ℂ) : W.coord (∑ j, v j • W.vec j) = v := by
  funext i
  simp [coord_apply, Finset.mul_sum, trace_sum, W.orth]

/-- The matrix acts as the commutator on the complex span. -/
theorem adMatrix_mulVec (X : Matrix n n ℂ) {Y : Matrix n n ℂ}
    (hY : Y ∈ Submodule.span ℂ (Gauge.lieAlgebra G)) :
    W.adMatrix X *ᵥ W.coord Y = W.coord (X * Y - Y * X) := by
  conv_rhs => rw [← W.complete Y hY]
  funext i
  simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
    ← Finset.sum_sub_distrib, ← smul_sub, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
    smul_eq_mul, mulVec, dotProduct, adMatrix, of_apply]
  exact Finset.sum_congr rfl fun j _ => mul_comm (G := ℂ) _ _

/-- The adjoint of the matrix is that of the conjugate transpose. -/
theorem adMatrix_conjTranspose (X : Matrix n n ℂ) : (W.adMatrix X)ᴴ = W.adMatrix Xᴴ := by
  ext i j
  simp only [adMatrix, conjTranspose_apply, of_apply, coord_apply, ← trace_conjTranspose]
  simp only [conjTranspose_mul, conjTranspose_conjTranspose, mul_sub, trace_sub,
    conjTranspose_sub]
  congr 1
  · rw [mul_assoc]
  · rw [mul_assoc, trace_mul_comm, mul_assoc]

/-- A torus element multiplies the coordinates by the eigenvalues. -/
theorem coord_commutator (hG : Gauge.IsCompactSimpleUnitaryGroup G) {X : Matrix n n ℂ}
    (hX : X ∈ knotTorus G t) (Y : Matrix n n ℂ) (i : Fin W.card) :
    W.coord (X * Y - Y * X) i = (W.eval i X : ℂ) * Complex.I * W.coord Y i :=
  trace_commutator_eigen (conjTranspose_eq_neg_of_mem_span hG (mem_knotTorus.1 hX).1)
    (W.eigen i X hX) Y

/-- A joint eigenvector only maps a weight to the sum of the two. -/
theorem eval_eq_add (hG : Gauge.IsCompactSimpleUnitaryGroup G) {X Y : Matrix n n ℂ}
    (hX : X ∈ knotTorus G t) {c : ℝ} (hY : X * Y - Y * X = ((c : ℂ) * Complex.I) • Y)
    {i j : Fin W.card} (h : W.coord (Y * W.vec j - W.vec j * Y) i ≠ 0) :
    W.eval i X = c + W.eval j X := by
  have e := W.coord_commutator hG hX (Y * W.vec j - W.vec j * Y) i
  have e' : X * (Y * W.vec j - W.vec j * Y) - (Y * W.vec j - W.vec j * Y) * X =
      ((X * Y - Y * X) * W.vec j - W.vec j * (X * Y - Y * X)) +
        (Y * (X * W.vec j - W.vec j * X) - (X * W.vec j - W.vec j * X) * Y) := by noncomm_ring
  rw [e', hY, W.eigen j X hX] at e
  simp only [smul_mul_assoc, mul_smul_comm, ← smul_sub, ← add_smul, map_smul, Pi.smul_apply,
    smul_eq_mul, ← add_mul] at e
  exact_mod_cast (mul_right_cancel₀ Complex.I_ne_zero (mul_right_cancel₀ h e)).symm

end WeightBasis

variable {ι : Type u} [Fintype ι] {e : ι → Matrix n n ℂ}
  {Λ : ι → Matrix n n ℂ →ₗ[ℝ] ℝ} {m : ι → ℕ} {h : ι → Matrix n n ℂ}
  {Q : Coord → Matrix n n ℂ} {q : ℝ → Matrix n n ℂ}

namespace IsModelPotential

variable (P : IsModelPotential G t H e Λ m h Q q)

/-- The logarithm of a weight. -/
def weightLog (W : WeightBasis G t H) (Q : Coord → Matrix n n ℂ) (i : Fin W.card) (z : Coord) :
    ℝ :=
  -W.eval i (Q z)

include P

/-- Both components across the knot lie in the Lie algebra. -/
theorem parts_mem_span (hG : Gauge.IsCompactSimpleUnitaryGroup G) (z : Coord) :
    skewPart n (rootField e Λ m Q z) ∈ Submodule.span ℝ (Gauge.lieAlgebra G) ∧
      crossPart n (rootField e Λ m Q z) ∈ Submodule.span ℝ (Gauge.lieAlgebra G) :=
  parts_mem hG (sum_mem fun a _ => Submodule.smul_mem _ _ (P.roots.mem a))

/-- The derivatives of a weight's logarithm. -/
theorem pd_weightLog (W : WeightBasis G t H) {z : Coord} (hz : 0 < z 3) (i : Fin W.card)
    (μ : Fin 4) : pd (weightLog W Q i) μ z = -W.eval i (fderiv ℝ Q z (Pi.single μ 1)) := by
  have hd : HasFDerivAt (weightLog W Q i)
      (-((LinearMap.toContinuousLinearMap (W.eval i)).comp (fderiv ℝ Q z))) z :=
    ((LinearMap.toContinuousLinearMap (W.eval i)).hasFDerivAt.comp z
      (P.differentiableAt hz).hasFDerivAt).neg
  rw [pd, hd.fderiv]
  rfl

/-- The Laplacian of a weight's logarithm. -/
theorem laplace_weightLog (W : WeightBasis G t H) {z : Coord} (hz : 0 < z 3) (i : Fin W.card) :
    ∑ a : Fin 3, pd (pd (weightLog W Q i) a.succ) a.succ z =
      W.eval i (skewPart n (rootField e Λ m Q z) * crossPart n (rootField e Λ m Q z) -
        crossPart n (rootField e Λ m Q z) * skewPart n (rootField e Λ m Q z)) := by
  have hdd : ∀ μ : Fin 4, pd (pd (weightLog W Q i) μ) μ z =
      -W.eval i (fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single μ 1)) z (Pi.single μ 1)) := by
    intro μ
    have he : pd (weightLog W Q i) μ =ᶠ[𝓝 z] fun w =>
        -W.eval i (fderiv ℝ Q w (Pi.single μ 1)) :=
      eventually_of_mem (isOpen_upper.mem_nhds hz) fun w hw => P.pd_weightLog W hw i μ
    have hQ' : DifferentiableAt ℝ (fun w => fderiv ℝ Q w (Pi.single μ 1)) z :=
      (((P.contDiff.fderiv_of_isOpen isOpen_upper (m := ∞) le_rfl).clm_apply
        contDiffOn_const).contDiffAt (isOpen_upper.mem_nhds hz)).differentiableAt (by simp)
    have hd : HasFDerivAt (fun w => -W.eval i (fderiv ℝ Q w (Pi.single μ 1)))
        (-((LinearMap.toContinuousLinearMap (W.eval i)).comp
          (fderiv ℝ (fun w => fderiv ℝ Q w (Pi.single μ 1)) z))) z :=
      ((LinearMap.toContinuousLinearMap (W.eval i)).hasFDerivAt.comp z hQ'.hasFDerivAt).neg
    rw [pd, he.fderiv_eq, hd.fderiv]
    rfl
  simp only [Fin.sum_univ_three, hdd, ← neg_add, ← map_add]
  rw [← map_neg]
  congr 1
  exact (congrArg Neg.neg (P.laplace z hz)).trans (neg_neg _)

/-- The component across the knot acts as the raising operator. -/
theorem raiseMatrix_eq (hG : Gauge.IsCompactSimpleUnitaryGroup G) (hH : IsKnotLabel G t H)
    (W : WeightBasis G t H)
    {z : Coord} (hz : 0 < z 3) :
    raiseMatrix W.charge (weightLog W Q) (W.adMatrix (t 1 - Complex.I • t 2)) z =
      W.adMatrix (rootField e Λ m Q z) := by
  ext i j
  simp only [raiseMatrix, WeightBasis.adMatrix, of_apply, ← P.roots.sum, rootField, Finset.mul_sum,
    Finset.sum_mul, smul_mul_assoc, mul_smul_comm, ← Finset.sum_sub_distrib, ← smul_sub, map_sum,
    map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases h0 : W.coord (e a * W.vec j - W.vec j * e a) i = 0
  · simp [h0]
  have hrule : ∀ X ∈ knotTorus G t, W.eval i X = Λ a X + W.eval j X := fun X hX =>
    W.eval_eq_add hG hX (P.roots.eigen a X (mem_knotTorus.1 hX).1 (mem_knotTorus.1 hX).2) h0
  have hm : (W.charge i - W.charge j).toNat = m a := by
    have h1 := hrule H (mem_knotTorus.2 ?_)
    · rw [P.roots.weight, W.eval_charge, W.eval_charge] at h1
      have : W.charge i - W.charge j = (m a : ℤ) := by
        have h2 : ((W.charge i - W.charge j : ℤ) : ℝ) = ((m a : ℤ) : ℝ) := by
          push_cast; linarith
        exact_mod_cast h2
      rw [this, Int.toNat_natCast]
    · exact ⟨hH.1, hH.2.1⟩
  rw [hm, show weightLog W Q i z - weightLog W Q j z = -Λ a (Q z) by
    simp only [weightLog, hrule _ (P.mem z hz)]; ring]
  ring

/-- The commutators of the two components across the knot. -/
theorem commutator_parts (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (z : Coord) :
    skewPart n (rootField e Λ m Q z) * crossPart n (rootField e Λ m Q z) -
        crossPart n (rootField e Λ m Q z) * skewPart n (rootField e Λ m Q z) ∈ knotTorus G t ∧
    rootField e Λ m Q z * (rootField e Λ m Q z)ᴴ - (rootField e Λ m Q z)ᴴ * rootField e Λ m Q z =
      (-2 * Complex.I) •
        (skewPart n (rootField e Λ m Q z) * crossPart n (rootField e Λ m Q z) -
          crossPart n (rootField e Λ m Q z) * skewPart n (rootField e Λ m Q z)) := by
  obtain ⟨ha, hb⟩ := P.parts_mem_span hG z
  refine ⟨?_, ?_⟩
  · rw [rootField, commutator_parts_rootSum hG ht P.roots]
    exact sum_mem fun a _ => Submodule.smul_mem _ _ (P.roots.vector_mem a)
  · conv_lhs => rw [← skewPart_sub_crossPart (rootField e Λ m Q z)]
    simp only [conjTranspose_sub, conjTranspose_smul, conjTranspose_eq_neg_of_mem_span hG ha,
      conjTranspose_eq_neg_of_mem_span hG hb, Complex.star_def, Complex.conj_I, smul_neg, neg_smul,
      mul_sub, sub_mul, mul_neg, neg_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    module

/-- **The data of the model in its weight basis.** -/
def modelData (hG : Gauge.IsCompactSimpleUnitaryGroup G) (ht : Gauge.IsPrincipalTriple G t)
    (hH : IsKnotLabel G t H) (W : WeightBasis G t H) : ModelData (Fin W.card) where
  k := W.deg
  m := W.charge
  p := weightLog W Q
  E := W.adMatrix (t 1 - Complex.I • t 2)
  sign := W.sign
  contDiff i := (((LinearMap.toContinuousLinearMap (W.eval i)).contDiff.comp_contDiffOn
    P.contDiff).neg).of_le (by exact WithTop.coe_le_coe.2 le_top)
  inv i z hz r := congrArg (fun X => -W.eval i X) (P.invariant z hz _ (by simp) (by simp))
  hom i c hc z hz := by
    simp only [weightLog, P.scale z hz c hc, map_add, map_smul, W.eval_deg, W.eval_charge,
      smul_eq_mul]
    ring
  edge := by
    obtain ⟨C, -, hC⟩ := exists_profile_rates hG ht P.roots P.ode P.tendsto
    choose K hK hKb using fun i => (LinearMap.toContinuousLinearMap (W.eval i)).bound
    refine ⟨1 / 2, by norm_num, ∑ i, (K i * |C| +
      |(W.deg i : ℝ)| * Real.log 2), fun i z hz hr hlt => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (fun j _ => add_nonneg
      (mul_nonneg (hK j).le (abs_nonneg C))
      (mul_nonneg (abs_nonneg _) (Real.log_nonneg one_le_two))) (Finset.mem_univ i))
    have hr' : z 1 ^ 2 + z 2 ^ 2 = 1 := hr
    have hne : z 1 ^ 2 + z 2 ^ 2 ≠ 0 := by rw [hr']; exact one_ne_zero
    have hσ := knotAngle_pos hz hne
    have hsinh : Real.sinh (knotAngle z) = z 3 := by
      rw [sinh_knotAngle hz hne, hr', Real.sqrt_one, div_one]
    set σ := knotAngle z
    have hle : σ ≤ z 3 := hsinh ▸ Real.self_le_sinh_iff.2 hσ.le
    have hσ2 : σ ≤ 1 / 2 := hle.trans hlt.le
    have hup : z 3 ≤ 2 * σ := by
      rw [← hsinh]
      have h1 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le
        (show |σ| ≤ 1 by rw [abs_of_pos hσ]; linarith))).2
      have h2 := Real.add_one_le_exp (-σ)
      rw [Real.sinh_eq]
      nlinarith
    have hl : |Real.log (z 3) - Real.log σ| ≤ Real.log 2 := by
      rw [abs_of_nonneg (sub_nonneg.2 (Real.log_le_log hσ hle)), sub_le_iff_le_add,
        ← Real.log_mul two_ne_zero hσ.ne']
      exact Real.log_le_log hz hup
    have hQ : Q z = q σ := by
      rw [P.profile z hz hne, profilePotential, hr', Real.log_one, zero_div, zero_smul, zero_add]
    have hw : ‖q σ - Real.log σ • t 0‖ ≤ |C| := ((hC σ hσ hσ2).1).trans
      ((mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg σ)).trans
        (mul_le_of_le_one_right (abs_nonneg C) (Real.sqrt_le_one.2 (by linarith))))
    have e : weightLog W Q i z + W.deg i * Real.log (z 3) =
        -W.eval i (q σ - Real.log σ • t 0) + W.deg i * (Real.log (z 3) - Real.log σ) := by
      simp only [weightLog, hQ, map_sub, map_smul, W.eval_deg, smul_eq_mul]
      ring
    rw [e]
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_neg, ← Real.norm_eq_abs]
      exact (hKb i _).trans (mul_le_mul_of_nonneg_left hw (hK i).le)
    · rw [abs_mul]
      exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  support i j hij := by
    simp only [WeightBasis.adMatrix, of_apply, ← P.roots.sum, Finset.sum_mul, Finset.mul_sum,
      ← Finset.sum_sub_distrib, map_sum, Finset.sum_apply] at hij
    obtain ⟨a, -, ha⟩ := Finset.exists_ne_zero_of_sum_ne_zero hij
    have hrule : ∀ X ∈ knotTorus G t, W.eval i X = Λ a X + W.eval j X := fun X hX =>
      W.eval_eq_add hG hX (P.roots.eigen a X (mem_knotTorus.1 hX).1 (mem_knotTorus.1 hX).2) ha
    have h0 := hrule (t 0) (mem_knotTorus.2 ⟨Submodule.subset_span (ht.1 0), rfl⟩)
    have h1 := hrule H (mem_knotTorus.2 ⟨hH.1, hH.2.1⟩)
    rw [W.eval_deg, W.eval_deg, P.roots.degree] at h0
    rw [W.eval_charge, W.eval_charge, P.roots.weight] at h1
    have h2 : (W.charge j : ℝ) ≤ W.charge i := by rw [h1]; simp
    exact ⟨by exact_mod_cast h0.trans (add_comm _ _), by exact_mod_cast h2⟩
  moment z hz v i := by
    obtain ⟨hT, hcomm⟩ := P.commutator_parts hG ht z
    rw [P.raiseMatrix_eq hG hH W hz, W.adMatrix_conjTranspose]
    conv_rhs => rw [← W.coord_sum v]
    set R := rootField e Λ m Q z
    set Y := ∑ j, v j • W.vec j
    have hR : R ∈ Submodule.span ℂ (Gauge.lieAlgebra G) :=
      sum_mem fun a _ => Submodule.smul_mem _ _ (P.roots.mem a)
    have hY : Y ∈ Submodule.span ℂ (Gauge.lieAlgebra G) :=
      sum_mem fun j _ => Submodule.smul_mem _ _ (W.mem j)
    rw [W.adMatrix_mulVec _ hY, W.adMatrix_mulVec _ hY,
      W.adMatrix_mulVec _ (commutator_mem_complexSpan' hG (conjTranspose_mem_complexSpan hG hR) hY),
      W.adMatrix_mulVec _ (commutator_mem_complexSpan' hG hR hY), ← Pi.sub_apply, ← map_sub,
      show R * (Rᴴ * Y - Y * Rᴴ) - (Rᴴ * Y - Y * Rᴴ) * R -
          (Rᴴ * (R * Y - Y * R) - (R * Y - Y * R) * Rᴴ) =
          (R * Rᴴ - Rᴴ * R) * Y - Y * (R * Rᴴ - Rᴴ * R) by noncomm_ring, hcomm, smul_mul_assoc,
      mul_smul_comm, ← smul_sub, map_smul, Pi.smul_apply, smul_eq_mul, W.coord_commutator hG hT,
      P.laplace_weightLog W hz i, W.coord_sum v]
    linear_combination
      (2 * (W.eval i (skewPart n R * crossPart n R - crossPart n R * skewPart n R) : ℂ) * v i) *
        Complex.I_mul_I

/-- **No kernel.**  A smooth solution of the system of the model on a space of values `V` inside
the Lie algebra, homogeneous of degree in `[-3/2, -1/2]` and of order `√y` at the edge, is zero. -/
theorem eq_zero_of_homogeneous (hG : Gauge.IsCompactSimpleUnitaryGroup G)
    (ht : Gauge.IsPrincipalTriple G t) (hH : IsKnotLabel G t H) {V : Type*}
    [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    {inc : V →ₗ[ℝ] Matrix n n ℂ} (hinj : Function.Injective inc)
    (hinc : ∀ X, inc X ∈ Submodule.span ℝ (Gauge.lieAlgebra G))
    {cA : Coord → Fin 4 → V →ₗ[ℝ] V} {cΦ : Coord → Fin 3 → V →ₗ[ℝ] V}
    (hcA : ∀ z : Coord, 0 < z 3 → ∀ μ X,
      inc (cA z μ X) = knotConnection Q z μ * inc X - inc X * knotConnection Q z μ)
    (hcΦ : ∀ z : Coord, 0 < z 3 → ∀ a X, inc (cΦ z a X) =
      knotHiggs e Λ m Q z a.castSucc * inc X - inc X * knotHiggs e Λ m Q z a.castSucc)
    {d : ℝ} (hd : d ∈ Icc (-3 / 2 : ℝ) (-1 / 2)) {u : (Fin 3 → ℝ) → Blocks V}
    (hu : ContDiffOn ℝ ∞ u upperThree)
    (hhom : ∀ c : ℝ, 0 < c → ∀ x ∈ upperThree, u (c • x) = c ^ d • u x)
    (heq : ∀ z : Coord, 0 < z 3 → fderiv ℝ u (Fin.tail z) (Pi.single 2 1) +
      symbolMap (Pi.single 1 1) (fderiv ℝ u (Fin.tail z) (Pi.single 0 1)) +
      symbolMap (Pi.single 2 1) (fderiv ℝ u (Fin.tail z) (Pi.single 1 1)) +
      zeroTerm (cA z) (cΦ z) (u (Fin.tail z)) = 0)
    (hedge : ∃ δ > 0, ∃ C, ∀ x ∈ upperThree, x 0 ^ 2 + x 1 ^ 2 = 1 → x 2 < δ →
      ‖u x‖ ≤ C * Real.sqrt (x 2)) :
    ∀ x ∈ upperThree, u x = 0 := by
  obtain ⟨W⟩ := exists_weightBasis hG ht hH
  set Mo := P.modelData hG ht hH W
  let ψ : V →ₗ[ℝ] Fin W.card → ℂ := (W.coord.restrictScalars ℝ).comp inc
  let L₁ : Fin 4 → Blocks V →ₗ[ℝ] Fin W.card → ℂ := fun k =>
    ψ ∘ₗ LinearMap.proj k ∘ₗ LinearMap.fst ℝ _ _ ∘ₗ (blockEquiv V).toLinearMap
  let L₂ : Fin 4 → Blocks V →ₗ[ℝ] Fin W.card → ℂ := fun k =>
    ψ ∘ₗ LinearMap.proj k ∘ₗ LinearMap.snd ℝ _ _ ∘ₗ (blockEquiv V).toLinearMap
  -- the complex components
  let La : Fin 3 → Blocks V →L[ℝ] Fin W.card → ℂ := fun a => LinearMap.toContinuousLinearMap
    (![L₁ 1 + Complex.I • L₁ 2, L₂ 1 - Complex.I • L₂ 2, L₂ 3 - Complex.I • L₂ 0] a)
  let Lg : Blocks V →L[ℝ] Fin W.card → ℂ :=
    LinearMap.toContinuousLinearMap (L₁ 3 + Complex.I • L₁ 0)
  let T : Coord →L[ℝ] Fin 3 → ℝ :=
    ContinuousLinearMap.pi fun j => ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℝ) j.succ
  have hTv : ∀ z : Coord, T z = Fin.tail z := fun z => rfl
  have hud : ∀ z ∈ upper, DifferentiableAt ℝ u (T z) := fun z hz =>
    (hu.contDiffAt (isOpen_upperThree.mem_nhds (tail_mem_upperThree hz))).differentiableAt (by simp)
  have hpd : ∀ (L : Blocks V →L[ℝ] Fin W.card → ℂ) (i : Fin W.card) (μ : Fin 4), ∀ z ∈ upper,
      pd (fun w => L (u (T w)) i) μ z = L (fderiv ℝ u (T z) (T (Pi.single μ 1))) i := by
    intro L i μ z hz
    have hd : HasFDerivAt (fun w => L (u (T w)) i) (((ContinuousLinearMap.proj (R := ℝ)
        (φ := fun _ => ℂ) i).comp L).comp ((fderiv ℝ u (T z)).comp T)) z :=
      ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp L).hasFDerivAt.comp z
        ((hud z hz).hasFDerivAt.comp z T.hasFDerivAt)
    rw [pd, hd.fderiv]
    rfl
  have hTe : ∀ j : Fin 3, T (Pi.single j.succ 1) = Pi.single j 1 := fun j => funext fun i => by
    simp [T, Pi.single_apply, Fin.succ_inj]
  have hH' : ∀ L : Blocks V →L[ℝ] Fin W.card → ℂ, IsHomogeneous d fun z => L (u (T z)) := by
    intro L
    obtain ⟨δ, hδ, C, hC⟩ := hedge
    refine ⟨fun i => ?_, fun z hz r => ?_, fun c hc z hz => ?_, δ, hδ, ‖L‖ * C,
      fun z hz hr hlt i => ?_⟩
    · exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ => ℂ) i).comp L).contDiff.of_le
        le_top).comp_contDiffOn ((hu.of_le (WithTop.coe_le_coe.2 le_top)).comp
          T.contDiff.contDiffOn fun z hz => tail_mem_upperThree hz)
    · exact congrArg (fun x => L (u x)) (funext fun j => by
        simp [T, Fin.succ_ne_zero])
    · show L (u (T (c • z))) = c ^ d • L (u (T z))
      rw [map_smul T, hhom c hc (T z) (tail_mem_upperThree hz), map_smul]
    · refine (norm_le_pi_norm _ i).trans ((L.le_opNorm _).trans ?_)
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC (T z) (tail_mem_upperThree hz) hr hlt) (norm_nonneg _)
  have hker : Mo.IsKernel (fun a z => La a (u (T z))) (fun z => Lg (u (T z))) := by
    intro z hz i
    set B := blockEquiv V (u (T z)) with hB
    set D : Fin 3 → (Fin 4 → V) × (Fin 4 → V) := fun j =>
      blockEquiv V (fderiv ℝ u (T z) (Pi.single j 1)) with hD
    set DP : Fin 4 → (Fin 4 → V) × (Fin 4 → V) :=
      ![0, D 0 + mapPair (cA z 1) B, D 1 + mapPair (cA z 2) B, D 2] with hDP
    have hblocks : ∀ P : (Fin 4 → V) × (Fin 4 → V),
        blocks ![P.1 0, P.1 1, P.1 2, P.2 3] ![P.2 0, P.2 1, P.2 2, P.1 3] = P := fun P => by
      refine Prod.ext ?_ ?_ <;> funext k <;> fin_cases k <;> rfl
    have h03 : cA z 0 = 0 ∧ cA z 3 = 0 := by
      constructor <;> refine LinearMap.ext fun X => hinj ?_ <;>
        simp [hcA z hz, knotConnection]
    have hsys : modelSystem (cΦ z) 1 B DP = 0 := by
      have h := congrArg (blockEquiv V) (heq z hz)
      rw [zeroTerm_apply_two h03.1 h03.2] at h
      simp only [map_add, map_zero, blockEquiv_symbolMap, blockEquiv_poleMap,
        blockEquiv_blockDiag] at h
      have e1 : Fin.init (Pi.single 1 1 : Fin 4 → ℝ) = Pi.single 1 1 := by
        funext k; fin_cases k <;> simp [Fin.init]
      have e2 : Fin.init (Pi.single 2 1 : Fin 4 → ℝ) = Pi.single 2 1 := by
        funext k; fin_cases k <;> simp [Fin.init]
      simp only [Pi.single_eq_of_ne (show (3 : Fin 4) ≠ 1 by decide),
        Pi.single_eq_of_ne (show (3 : Fin 4) ≠ 2 by decide), zero_smul, zero_add, e1, e2] at h
      have hl : ∀ (ξ : Fin 3 → ℝ) P, modelSymbol ξ P = symbolLinear (V := V) ξ P := fun _ _ => rfl
      refine Eq.trans ?_ h
      simp only [modelSystem, one_smul, Fin.sum_univ_three, hDP, hD, hl,
        Fin.castSucc_zero, show Fin.castSucc (1 : Fin 3) = (1 : Fin 4) from rfl,
        show Fin.castSucc (2 : Fin 3) = (2 : Fin 4) from rfl, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, map_add, map_zero, hB, hTv]
      abel
    have hmain := modelSystem_eq_linearisation (c := cΦ z) (r := 1)
      (a := ![B.1 0, B.1 1, B.1 2, B.2 3]) (p := ![B.2 0, B.2 1, B.2 2, B.1 3])
      (da := fun μ => ![(DP μ).1 0, (DP μ).1 1, (DP μ).1 2, (DP μ).2 3])
      (dp := fun μ => ![(DP μ).2 0, (DP μ).2 1, (DP μ).2 2, (DP μ).1 3])
      (fun _ _ => rfl) (fun _ _ => rfl)
    simp only [hblocks] at hmain
    rw [show (fun μ => DP μ) = DP from rfl, hsys, eq_comm, Prod.ext_iff] at hmain
    have k : ∀ j, ψ _ i = 0 := fun j => (congrFun ((congrArg ψ (congrFun hmain.1 j)).trans
      (map_zero ψ)) i)
    have k' : ∀ j, ψ _ i = 0 := fun j => (congrFun ((congrArg ψ (congrFun hmain.2 j)).trans
      (map_zero ψ)) i)
    obtain ⟨k0, k1, k2, k3⟩ := (⟨k 0, k 1, k 2, k 3⟩ : _ ∧ _ ∧ _ ∧ _)
    obtain ⟨l0, l1, l2, l3⟩ := (⟨k' 0, k' 1, k' 2, k' 3⟩ : _ ∧ _ ∧ _ ∧ _)
    -- the commutators in the basis
    have htor := fun v => P.fderiv_mem hz v
    have hA1 : ∀ X, ψ (cA z 1 X) i = -((pd (Mo.p i) 2 z : ℝ) : ℂ) * Complex.I * ψ X i := fun X => by
      simp only [ψ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, 
        hcA z hz, knotConnection, Matrix.cons_val_one, Matrix.cons_val_zero,
        W.coord_commutator hG (htor _), Mo, modelData, P.pd_weightLog W hz]
      push_cast; ring
    have hA2 : ∀ X, ψ (cA z 2 X) i = ((pd (Mo.p i) 1 z : ℝ) : ℂ) * Complex.I * ψ X i := fun X => by
      simp only [ψ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, 
        hcA z hz, knotConnection, Matrix.cons_val, W.coord_commutator hG (neg_mem (htor _)),
        Mo, modelData, P.pd_weightLog W hz, map_neg]
    have hC0 : ∀ X, ψ (cΦ z 0 X) i = -((pd (Mo.p i) 3 z : ℝ) : ℂ) * Complex.I * ψ X i := fun X => by
      simp only [ψ, LinearMap.comp_apply, LinearMap.restrictScalars_apply, 
        hcΦ z hz, knotHiggs, Fin.castSucc_zero, Matrix.cons_val_zero,
        W.coord_commutator hG (htor _), Mo, modelData, P.pd_weightLog W hz]
      push_cast; ring
    obtain ⟨hΦ1, hΦ2⟩ := P.parts_mem_span hG z
    have hraise : ∀ X : V, (Mo.raise z *ᵥ ψ X) i =
        ψ (cΦ z 1 X) i - Complex.I * ψ (cΦ z 2 X) i := fun X => by
      show (raiseMatrix W.charge (weightLog W Q) (W.adMatrix (t 1 - Complex.I • t 2)) z *ᵥ
        W.coord (inc X)) i = _
      rw [P.raiseMatrix_eq hG hH W hz,
        W.adMatrix_mulVec _ (Submodule.span_le_restrictScalars ℝ ℂ _ (hinc X))]
      conv_lhs => rw [← skewPart_sub_crossPart (rootField e Λ m Q z)]
      simp [ψ, hcΦ z hz, knotHiggs, sub_mul, mul_sub, map_sub, map_smul]
      ring
    have hlower : ∀ X : V, (Mo.lower z *ᵥ ψ X) i =
        -ψ (cΦ z 1 X) i - Complex.I * ψ (cΦ z 2 X) i := fun X => by
      show ((raiseMatrix W.charge (weightLog W Q) (W.adMatrix (t 1 - Complex.I • t 2)) z)ᴴ *ᵥ
        W.coord (inc X)) i = _
      rw [P.raiseMatrix_eq hG hH W hz, W.adMatrix_conjTranspose,
        W.adMatrix_mulVec _ (Submodule.span_le_restrictScalars ℝ ℂ _ (hinc X))]
      conv_lhs => rw [← skewPart_sub_crossPart (rootField e Λ m Q z)]
      simp [ψ, hcΦ z hz, knotHiggs, conjTranspose_eq_neg_of_mem_span hG hΦ1,
        conjTranspose_eq_neg_of_mem_span hG hΦ2, sub_mul, mul_sub, map_sub, map_smul]
      ring
    simp only [ModelData.op₁, ModelData.op₁', ModelData.op₃, ModelData.op₃', ModelData.dbar,
      ModelData.del, hpd _ _ _ z hz, show T (Pi.single 1 1) = Pi.single 0 1 from hTe 0,
      show T (Pi.single 2 1) = Pi.single 1 1 from hTe 1,
      show T (Pi.single 3 1) = Pi.single 2 1 from hTe 2]
    simp [DP, D, mapPair, Fin.sum_univ_four, hA1, hA2, hC0] at k0 k1 k2 k3 l0 l1 l2 l3
    simp [La, Lg, L₁, L₂, Matrix.mulVec_add, Matrix.mulVec_sub, Matrix.mulVec_smul, hraise,
      hlower]
    simp only [← hB]
    refine ⟨?_, ?_, ?_, ?_⟩
    · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) k3 + Complex.I * k0
    · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) -l1 + Complex.I * l2
    · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) k1 + Complex.I * k2
    · linear_combination (norm := (ring_nf; simp only [Complex.I_sq]; ring)) -l3 + Complex.I * l0
  intro x hx
  have hz0 : (Fin.cons 0 x : Coord) ∈ upper := hx
  obtain ⟨h1, h2⟩ := Mo.eq_zero hd (fun a => hH' (La a)) (hH' Lg) hker _ hz0
  rw [show T (Fin.cons 0 x) = x from rfl] at h2
  have hzero : ∀ X Y : V, ψ X + Complex.I • ψ Y = 0 → X = 0 ∧ Y = 0 := fun X Y hXY => by
    have hs : ∀ Z : V, inc Z ∈ Submodule.span ℂ (Gauge.lieAlgebra G) :=
      fun Z => Submodule.span_le_restrictScalars ℝ ℂ _ (hinc Z)
    have h0 : inc X - Complex.I • -inc Y = 0 := by
      rw [← W.complete _ (sub_mem (hs X) (Submodule.smul_mem _ _ (neg_mem (hs Y))))]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← WeightBasis.coord_apply, map_sub, map_smul, map_neg]
      simpa [ψ] using congrArg (fun v => v j • W.vec j) hXY
    obtain ⟨e1, e2⟩ := parts_sub (conjTranspose_eq_neg_of_mem_span hG (hinc X))
      (conjTranspose_eq_neg_of_mem_span hG (neg_mem (hinc Y)))
    rw [h0, map_zero] at e1 e2
    exact ⟨(map_eq_zero_iff inc hinj).1 e1.symm,
      (map_eq_zero_iff inc hinj).1 (neg_eq_zero.1 e2.symm)⟩
  have ha : ∀ a, La a (u x) = 0 := fun a => h1 a
  obtain ⟨p1, p2⟩ := hzero _ _ (ha 0)
  obtain ⟨q1, q2⟩ := hzero ((blockEquiv V (u x)).2 1) (-(blockEquiv V (u x)).2 2) (by
    simpa [La, L₂, sub_eq_add_neg] using ha 1)
  obtain ⟨r1, r2⟩ := hzero ((blockEquiv V (u x)).2 3) (-(blockEquiv V (u x)).2 0) (by
    simpa [La, L₂, sub_eq_add_neg] using ha 2)
  obtain ⟨s1, s2⟩ := hzero _ _ h2
  refine (blockEquiv V).injective ((map_zero (blockEquiv V)).symm ▸ ?_)
  refine Prod.ext (funext fun k => ?_) (funext fun k => ?_) <;> fin_cases k
  exacts [s2, p1, p2, s1, neg_eq_zero.1 r2, q1, neg_eq_zero.1 q2, r1]

end IsModelPotential

end KapustinWitten.KnotEstimate

end
