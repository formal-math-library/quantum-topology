import Canon.Other.Proofs.Lemmas.Manifold.PureGauge

/-!
# The Chern–Simons form under gauge transformations

Transforming a connection `a` by `g` to `gᴴ a g + gᴴ dg` adds to the Chern–Simons form the form of
`gᴴ dg` and subtracts the exact form `d tr (dg gᴴ ∧ a)`.
-/

noncomputable section

open Filter
open scoped Topology ContDiff

namespace Canon

variable {n : ℕ}

/-- The gauge transform of a matrix-valued one-form on three-space. -/
def gaugeTransformed (g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (t v : Fin 3 → ℝ) :
    Matrix (Fin n) (Fin n) ℂ :=
  (g t).conjTranspose * a t v * g t + pureGauge g t v

/-- The component `j, k` of the two-form `tr (dg gᴴ ∧ a)`, not yet alternated. -/
def gaugeBoundaryTerm (g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (j k : Fin 3) (t : Fin 3 → ℝ) : ℝ :=
  (Matrix.trace (matrixDeriv g t (coordinateVector j) * (g t).conjTranspose *
    a t (coordinateVector k))).re

/-- The exterior derivative of `tr (dg gᴴ ∧ a)`. -/
def gaugeExactTerm (g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ)
    (a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ) (t : Fin 3 → ℝ) : ℝ :=
  ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    fderiv ℝ (gaugeBoundaryTerm g a (π 1) (π 2)) t (coordinateVector (π 0))

theorem hasFDerivAt_trace_re {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {A : V → Matrix (Fin n) (Fin n) ℂ} {y : V} (hA : ∀ i j, DifferentiableAt ℝ (fun z ↦ A z i j) y)
    (u : V) : fderiv ℝ (fun z ↦ (Matrix.trace (A z)).re) y u = (Matrix.trace (matrixDeriv A y u)).re := by
  have h := Complex.reCLM.hasFDerivAt.comp y
    (HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hA i i).hasFDerivAt)
  rw [show (fun z ↦ (Matrix.trace (A z)).re) = Complex.reCLM ∘ fun z ↦ ∑ i, A z i i from rfl,
    h.fderiv]
  simp [Matrix.trace, matrixDeriv]

/-- The change of the Chern–Simons density under a gauge transformation. -/
theorem chernSimonsDensity_gaugeTransformed {g : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ}
    {a : (Fin 3 → ℝ) → (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ} {t : Fin 3 → ℝ}
    (hg : ∀ i j, ContDiffAt ℝ 2 (fun z ↦ g z i j) t)
    (hu : ∀ᶠ z in 𝓝 t, (g z).conjTranspose * g z = 1)
    (ha : ∀ v i j, DifferentiableAt ℝ (fun z ↦ a z v i j) t) :
    chernSimonsDensity (gaugeTransformed g a) t =
      chernSimonsDensity a t + chernSimonsDensity (pureGauge g) t - gaugeExactTerm g a t := by
  set G := g t
  set e := fun i : Fin 3 ↦ coordinateVector i
  set θ := fun i ↦ pureGauge g t (e i)
  set D : Fin 3 → Fin 3 → Matrix (Fin n) (Fin n) ℂ := fun j k ↦ Matrix.of fun p q ↦
    fderiv ℝ (fderiv ℝ fun z ↦ g z p q) t (e j) (e k)
  set da := fun j k ↦ directionalDerivative a t (e j) (e k)
  set av := fun k ↦ a t (e k)
  have hg1 : ∀ i j, DifferentiableAt ℝ (fun z ↦ g z i j) t :=
    fun i j ↦ (hg i j).differentiableAt (by decide)
  have hg2 : ∀ i j, DifferentiableAt ℝ (fderiv ℝ fun z ↦ g z i j) t :=
    fun i j ↦ ((hg i j).fderiv_right (m := 1) (by decide)).differentiableAt (by decide)
  have hgs : ∀ i j, DifferentiableAt ℝ (fun z ↦ (g z).conjTranspose i j) t := fun i j ↦ by
    simpa using (hg1 j i).star
  have hdg : ∀ v i j, DifferentiableAt ℝ (fun z ↦ matrixDeriv g z v i j) t := fun v i j ↦ by
    simpa [matrixDeriv] using (hg2 i j).clm_apply (differentiableAt_const v)
  have hmul : ∀ {A B : (Fin 3 → ℝ) → Matrix (Fin n) (Fin n) ℂ},
      (∀ i j, DifferentiableAt ℝ (fun z ↦ A z i j) t) →
        (∀ i j, DifferentiableAt ℝ (fun z ↦ B z i j) t) →
      ∀ i j, DifferentiableAt ℝ (fun z ↦ (A z * B z) i j) t := fun {A B} hA hB i j ↦ by
    simp only [Matrix.mul_apply]
    exact DifferentiableAt.fun_sum fun k _ ↦ (hA i k).fun_mul (hB k j)
  have hu1 : G.conjTranspose * G = 1 := hu.self_of_nhds
  have hu2 : G * G.conjTranspose = 1 := mul_eq_one_comm.1 hu1
  have hDg : ∀ j, matrixDeriv g t (e j) = G * θ j := fun j ↦ by
    show _ = g t * ((g t).conjTranspose * matrixDeriv g t (e j))
    rw [← mul_assoc, show g t * (g t).conjTranspose = 1 from hu2, one_mul]
  have hDgs : ∀ j, (matrixDeriv g t (e j)).conjTranspose = -(θ j * G.conjTranspose) := fun j ↦ by
    rw [hDg, Matrix.conjTranspose_mul, pureGauge_conjTranspose hg1 hu, neg_mul]
  set b := fun k ↦ G.conjTranspose * av k * G
  have hb : ∀ j k, matrixDeriv (fun z ↦ (g z).conjTranspose * a z (e k) * g z) t (e j) =
      -(θ j * b k) + b k * θ j + G.conjTranspose * da j k * G := fun j k ↦ by
    rw [matrixDeriv_mul (hmul hgs (ha _)) hg1, matrixDeriv_mul hgs (ha _),
      matrixDeriv_conjTranspose, hDgs, hDg]
    show (-(θ j * G.conjTranspose) * av k + G.conjTranspose * da j k) * G +
      G.conjTranspose * av k * (G * θ j) = _
    simp only [b, add_mul, neg_mul, ← mul_assoc]
    abel
  have hdd : ∀ j k, directionalDerivative (gaugeTransformed g a) t (e j) (e k) =
      -(θ j * b k) + b k * θ j + G.conjTranspose * da j k * G +
        (-(θ j * θ k) + G.conjTranspose * D j k) := fun j k ↦ by
    rw [← hb, ← directionalDerivative_pureGauge hg hu]
    ext p q
    show fderiv ℝ (fun z ↦ ((g z).conjTranspose * a z (e k) * g z) p q + pureGauge g z (e k) p q) t
      (e j) = _
    simp only [pureGauge]
    rw [fderiv_fun_add (hmul (hmul hgs (ha _)) hg1 p q) (hmul hgs (hdg (e k)) p q)]
    rfl
  have hω : ∀ j k l, fderiv ℝ (gaugeBoundaryTerm g a k l) t (e j) =
      (Matrix.trace (D j k * G.conjTranspose * av l)).re -
        (Matrix.trace (θ k * θ j * b l)).re +
        (Matrix.trace (θ k * (G.conjTranspose * da j l * G))).re := fun j k l ↦ by
    have hd : matrixDeriv (fun z ↦ matrixDeriv g z (e k)) t (e j) = D j k := by
      ext p q
      simp [matrixDeriv, D, fderiv_clm_apply (hg2 p q) (differentiableAt_const (e k))]
    rw [show gaugeBoundaryTerm g a k l = fun z ↦ (Matrix.trace (matrixDeriv g z (e k) *
        (g z).conjTranspose * a z (e l))).re from rfl,
      hasFDerivAt_trace_re (hmul (hmul (hdg _) hgs) (ha _)), matrixDeriv_mul (hmul (hdg _) hgs)
        (ha _),
      matrixDeriv_mul (hdg _) hgs, matrixDeriv_conjTranspose, hd, hDgs, hDg]
    show (Matrix.trace ((D j k * G.conjTranspose + G * θ k * -(θ j * G.conjTranspose)) * av l +
      G * θ k * G.conjTranspose * da j l)).re = _
    have c : ∀ X Y : Matrix (Fin n) (Fin n) ℂ,
        Matrix.trace (G * X * Y) = Matrix.trace (X * (Y * G)) := fun X Y ↦ by
      rw [mul_assoc G X Y, Matrix.trace_mul_comm, mul_assoc]
    rw [show (D j k * G.conjTranspose + G * θ k * -(θ j * G.conjTranspose)) * av l =
        D j k * G.conjTranspose * av l - G * (θ k * θ j) * (G.conjTranspose * av l) by
          simp only [add_mul, mul_neg, neg_mul, mul_assoc]; abel,
      show G * θ k * G.conjTranspose * da j l = G * θ k * (G.conjTranspose * da j l) from
        mul_assoc _ _ _, Matrix.trace_add, Matrix.trace_sub, c, c]
    simp only [b, Complex.add_re, Complex.sub_re]
  set alt : (Fin 3 → Fin 3 → Fin 3 → ℝ) → ℝ := fun R ↦
    ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) * R (π 0) (π 1) (π 2) with halt
  set tr3 : (Fin 3 → Matrix (Fin n) (Fin n) ℂ) → (Fin 3 → Matrix (Fin n) (Fin n) ℂ) →
      (Fin 3 → Matrix (Fin n) (Fin n) ℂ) → Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun X Y Z i j k ↦ (Matrix.trace (X i * Y j * Z k)).re with htr
  have cyc : ∀ X Y Z i j k, tr3 X Y Z i j k = tr3 Y Z X j k i := fun X Y Z i j k ↦ by
    simp only [tr3]
    rw [Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  set P : Fin 3 → Fin 3 → Fin 3 → ℝ :=
    fun i j k ↦ (Matrix.trace (θ i * (G.conjTranspose * da j k * G))).re
  set A : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k ↦ (Matrix.trace (av i * da j k)).re
  have hbA : ∀ i j k, (Matrix.trace (b i * (G.conjTranspose * da j k * G))).re = A i j k :=
      fun i j k ↦ by
    simp only [b, A]
    rw [show G.conjTranspose * av i * G * (G.conjTranspose * da j k * G) =
        G.conjTranspose * (av i * (G * G.conjTranspose) * da j k) * G by simp only [mul_assoc],
      hu2, mul_one, Matrix.trace_mul_cycle, hu2, one_mul]
  have haaa : ∀ i j k, tr3 av av av i j k = tr3 b b b i j k := fun i j k ↦ by
    simp only [tr3, b]
    have h : Matrix.trace (G.conjTranspose * (av i * av j * av k) * G) =
        Matrix.trace (av i * av j * av k) := by
      rw [Matrix.trace_mul_cycle, hu2, one_mul]
    rw [show G.conjTranspose * av i * G * (G.conjTranspose * av j * G) *
        (G.conjTranspose * av k * G) = G.conjTranspose *
          (av i * (G * G.conjTranspose) * av j * (G * G.conjTranspose) * av k) * G by
        simp only [mul_assoc], hu2, mul_one, mul_one, h]
  have hA : chernSimonsDensity a t = alt fun i j k ↦ A i j k + 2 / 3 * tr3 b b b i j k := by
    rw [chernSimonsDensity]
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    beta_reduce
    rw [← haaa]
    simp [A, tr3, av, da, e, Matrix.trace_add, Matrix.trace_smul, Complex.mul_re]
  have hθ : chernSimonsDensity (pureGauge g) t = -(1 / 3) * alt (tr3 θ θ θ) :=
    chernSimonsDensity_pureGauge hg hu
  have hE : gaugeExactTerm g a t = alt fun i j k ↦
      (Matrix.trace (D i j * G.conjTranspose * av k)).re - tr3 θ θ b j i k + P j i k :=
    Finset.sum_congr rfl fun π _ ↦ by rw [hω]
  set Ds : Fin 3 → Fin 3 → Fin 3 → ℝ := fun i j k ↦
    (Matrix.trace (b i * (G.conjTranspose * D j k))).re +
      (Matrix.trace (θ i * (G.conjTranspose * D j k))).re
  have hL : chernSimonsDensity (gaugeTransformed g a) t = alt (fun i j k ↦
      A i j k + P i j k + Ds i j k - tr3 b θ b i j k + tr3 b b θ i k j - tr3 θ θ b i j k +
        tr3 θ b θ i k j - tr3 b θ θ i j k - tr3 θ θ θ i j k +
        2 / 3 * (tr3 b b b i j k + tr3 θ b b i j k + tr3 b θ b i j k + tr3 b b θ i j k +
          tr3 b θ θ i j k + tr3 θ b θ i j k + tr3 θ θ b i j k + tr3 θ θ θ i j k)) := by
    refine Finset.sum_congr rfl fun π _ ↦ ?_
    congr 1
    rw [hdd, show ∀ k, gaugeTransformed g a t (coordinateVector k) = b k + θ k from fun k ↦ rfl,
      show ∀ k, gaugeTransformed g a t (coordinateVector k) = b k + θ k from fun k ↦ rfl,
      show ∀ k, gaugeTransformed g a t (coordinateVector k) = b k + θ k from fun k ↦ rfl]
    beta_reduce
    rw [← hbA]
    simp only [P, Ds, tr3, mul_add, add_mul, mul_neg, ← mul_assoc, Matrix.trace_add,
      Matrix.trace_neg, Matrix.trace_smul, smul_add, smul_eq_mul, Complex.add_re, Complex.neg_re,
      Complex.mul_re]
    norm_num
    ring
  have hD : ∀ j k, D j k = D k j := fun j k ↦
    Matrix.ext fun p q ↦ ((hg p q).isSymmSndFDerivAt (by simp)).eq _ _
  have e1 : ∀ i j k, tr3 b θ b i j k = tr3 θ b b j k i := fun i j k ↦ cyc _ _ _ i j k
  have e2 : ∀ i j k, tr3 b b θ i j k = tr3 θ b b k i j := fun i j k ↦ (cyc _ _ _ k i j).symm
  have e3 : ∀ i j k, tr3 b θ θ i j k = tr3 θ θ b j k i := fun i j k ↦ cyc _ _ _ i j k
  have e4 : ∀ i j k, tr3 θ b θ i j k = tr3 θ θ b k i j := fun i j k ↦ (cyc _ _ _ k i j).symm
  rw [hL, hA, hθ, hE]
  simp only [alt, ChernSimonsForm.alternation_apply, Ds, e1, e2, e3, e4, hD 1 0, hD 2 0, hD 2 1]
  ring

end Canon

end
