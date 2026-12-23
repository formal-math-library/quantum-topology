import Canon.Other.Proofs.Lemmas.Manifold.ChernSimons.Stokes
import Canon.Other.Proofs.Lemmas.Manifold.LocalGauge

/-!
# Abelian connections and exact three-forms

A real one-form `u` times a fixed traceless diagonal matrix of square trace `-2` has Chern–Simons
form `-2 u ∧ du`, and the gauge change by a function `φ` adds the exact form `-2 dφ ∧ du`. As the
invariant does not change, that exact form integrates to zero in any partition and coordinates.

## Main definitions

* `Canon.weightedAbelianForm`, `Canon.pairDensity`

## Main results

* `Canon.sum_integral_pairDensity_eq_zero`, `Canon.pairDensity_add_pairDensity`
-/

noncomputable section

open Filter Set Matrix MeasureTheory Module
open scoped Manifold Topology ContDiff

namespace Canon

variable {n : ℕ}

/-- The weights `1, -1, 0, …`. -/
def abelianSign (k : Fin n) : ℤ := if (k : ℕ) = 0 then 1 else if (k : ℕ) = 1 then -1 else 0

theorem sum_abelianSign (hn : 2 ≤ n) : ∑ k : Fin n, abelianSign k = 0 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Fin.sum_univ_succ, abelianSign]

theorem sum_abelianSign_sq (hn : 2 ≤ n) : ∑ k : Fin n, (abelianSign k : ℝ) ^ 2 = 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Fin.sum_univ_succ, abelianSign]
  norm_num

/-- The matrix `diag (i, -i, 0, …)` times a real number. -/
def abelianMatrix (n : ℕ) : ℝ →ₗ[ℝ] Matrix (Fin n) (Fin n) ℂ where
  toFun r := diagonal fun k => ((r * abelianSign k : ℝ) : ℂ) * Complex.I
  map_add' r r' := by
    rw [diagonal_add]
    exact congrArg diagonal (funext fun k => by push_cast; ring)
  map_smul' c r := by
    rw [← diagonal_smul]
    exact congrArg diagonal (funext fun k => by
      rw [Pi.smul_apply, Complex.real_smul, RingHom.id_apply, smul_eq_mul]
      push_cast; ring)

theorem abelianMatrix_apply (r : ℝ) : abelianMatrix n r =
    diagonal fun k => ((r * abelianSign k : ℝ) : ℂ) * Complex.I :=
  rfl

theorem trace_abelianMatrix (hn : 2 ≤ n) (r : ℝ) : (abelianMatrix n r).trace = 0 := by
  rw [abelianMatrix_apply, trace_diagonal, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.mul_sum,
    ← Int.cast_sum, sum_abelianSign hn]
  simp

theorem conjTranspose_abelianMatrix (r : ℝ) : (abelianMatrix n r)ᴴ = -abelianMatrix n r := by
  rw [abelianMatrix_apply, diagonal_conjTranspose, diagonal_neg]
  exact congrArg diagonal (funext fun k => by
    rw [Pi.star_apply, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    ring)

/-- The density of the form `u` times the matrix. -/
def abelianDensity (u : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (t : Fin 3 → ℝ) : ℝ :=
  -2 * ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    (u t (coordinateVector (π 0)) *
      fderiv ℝ (fun z => u z (coordinateVector (π 2))) t (coordinateVector (π 1)))

/-- The coefficient of `-2 dF ∧ du`. -/
def pairDensity (F : (Fin 3 → ℝ) → ℝ) (u : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ) (t : Fin 3 → ℝ) : ℝ :=
  -2 * ∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) *
    (fderiv ℝ F t (coordinateVector (π 0)) *
      fderiv ℝ (fun z => u z (coordinateVector (π 2))) t (coordinateVector (π 1)))

theorem chernSimonsDensity_abelianMatrix (hn : 2 ≤ n)
    {u : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {t : Fin 3 → ℝ}
    (hu : ∀ v, DifferentiableAt ℝ (fun z => u z v) t) :
    chernSimonsDensity (fun z v => abelianMatrix n (u z v)) t = abelianDensity u t := by
  have hd : ∀ v w, directionalDerivative (fun z v => abelianMatrix n (u z v)) t v w =
      abelianMatrix n (fderiv ℝ (fun z => u z w) t v) := fun v w => by
    ext i j
    rw [directionalDerivative, Matrix.of_apply]
    have e : ∀ r : ℝ, abelianMatrix n r i j = r • abelianMatrix n 1 i j := fun r => by
      rw [← Matrix.smul_apply, ← map_smul, smul_eq_mul, mul_one]
    rw [show (fun z => abelianMatrix n (u z w) i j) = fun z => u z w • abelianMatrix n 1 i j from
      funext fun z => e _, fderiv_smul_const (hu w), e (fderiv ℝ (fun z => u z w) t v)]
    simp
  have h2 : ∀ r r' : ℝ, (abelianMatrix n r * abelianMatrix n r').trace.re = -2 * (r * r') := by
    intro r r'
    rw [abelianMatrix_apply, abelianMatrix_apply, diagonal_mul_diagonal, trace_diagonal,
      Complex.re_sum]
    simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im]
    calc _ = ∑ k : Fin n, -(r * r') * (abelianSign k : ℝ) ^ 2 :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = _ := by rw [← Finset.mul_sum, sum_abelianSign_sq hn]; ring
  have h3 : ∀ a b c : ℝ, ((2 / 3 : ℂ) •
      (abelianMatrix n a * abelianMatrix n b * abelianMatrix n c)).trace.re = 0 := fun a b c => by
    rw [abelianMatrix_apply, abelianMatrix_apply, abelianMatrix_apply, diagonal_mul_diagonal,
      diagonal_mul_diagonal, trace_smul, trace_diagonal, smul_eq_mul]
    have e : ∀ k : Fin n, ((a * abelianSign k : ℝ) : ℂ) * Complex.I *
        (((b * abelianSign k : ℝ) : ℂ) * Complex.I) * (((c * abelianSign k : ℝ) : ℂ) * Complex.I) =
        ((-(a * b * c * abelianSign k ^ 3) : ℝ) : ℂ) * Complex.I := fun k => by
      push_cast
      linear_combination ((a : ℂ) * b * c * (abelianSign k : ℂ) ^ 3 * Complex.I) * Complex.I_sq
    simp only [e, ← Finset.sum_mul, ← Complex.ofReal_sum]
    generalize ∑ k : Fin n, -(a * b * c * (abelianSign k : ℝ) ^ 3) = r
    simp
  simp only [chernSimonsDensity, hd, trace_add, Complex.add_re, h2, h3, add_zero, abelianDensity,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun π _ => by ring

/-- Adding `dF` adds `-2 dF ∧ du`. -/
theorem abelianDensity_add_differential {u : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {F : (Fin 3 → ℝ) → ℝ}
    {t : Fin 3 → ℝ} (hF : ContDiffAt ℝ 2 F t)
    (hu : ∀ v, DifferentiableAt ℝ (fun z => u z v) t) :
    abelianDensity (fun z v => u z v + fderiv ℝ F z v) t =
      abelianDensity u t + pairDensity F u t := by
  have hF' : DifferentiableAt ℝ (fderiv ℝ F) t :=
    (hF.fderiv_right (m := 1) (by decide)).differentiableAt one_ne_zero
  have e : ∀ v w, fderiv ℝ (fun z => u z w + fderiv ℝ F z w) t v =
      fderiv ℝ (fun z => u z w) t v + fderiv ℝ (fderiv ℝ F) t v w := fun v w => by
    rw [fderiv_fun_add (hu w) (hF'.clm_apply (differentiableAt_const w)),
      fderiv_clm_apply hF' (differentiableAt_const w)]
    simp
  have hsym : ∀ v w, fderiv ℝ (fderiv ℝ F) t v w = fderiv ℝ (fderiv ℝ F) t w v := fun v w =>
    (hF.isSymmSndFDerivAt (by simp)).eq v w
  have h0 := ChernSimonsForm.alternation_symm (fun i j k =>
    (u t (coordinateVector i) + fderiv ℝ F t (coordinateVector i)) *
      fderiv ℝ (fderiv ℝ F) t (coordinateVector j) (coordinateVector k))
    fun i j k => by rw [hsym]
  simp only [abelianDensity, pairDensity, e]
  rw [← mul_add, ← Finset.sum_add_distrib]
  refine congrArg (-2 * ·) ?_
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib]
  exact Eq.trans (Finset.sum_congr rfl fun π _ => by ring) h0

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The weighted sum of the imaginary parts of the diagonal. -/
def weightIm (β : Fin n → ℝ) : Matrix (Fin n) (Fin n) ℂ →ₗ[ℝ] ℝ where
  toFun X := ∑ k, β k * (X k k).im
  map_add' X Y := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c X := by simp [Finset.mul_sum, mul_left_comm]

theorem weightIm_diagonal (β d : Fin n → ℝ) :
    weightIm β (diagonal fun k => (d k : ℂ) * Complex.I) = ∑ k, β k * d k := by
  simp [weightIm]

/-- The function `ψ` times a weight of the diagonal of a form, in the abelian matrix. -/
def weightedAbelianForm (β : Fin n → ℝ) (ψ : M → ℝ) (A : MatrixOneForm I M n) : MatrixOneForm I M n :=
  fun x => abelianMatrix n ∘ₗ (ψ x • (weightIm β ∘ₗ A x))

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem weightedAbelianForm_apply (β : Fin n → ℝ) (ψ : M → ℝ) (A : MatrixOneForm I M n) (x : M)
    (v : TangentSpace I x) :
    weightedAbelianForm β ψ A x v = abelianMatrix n (ψ x * weightIm β (A x v)) :=
  rfl

/-- The gauge `diag (exp (i φ), exp (-i φ), 1, …)`. -/
def abelianGauge (n : ℕ) (φ : M → ℝ) (x : M) : Matrix (Fin n) (Fin n) ℂ :=
  diagonal fun k => Complex.exp ((φ x : ℂ) * Complex.I) ^ abelianSign k

omit [FiniteDimensional ℝ E] in
theorem isGaugeTransformation_abelianGauge (hn : 2 ≤ n) {φ : M → ℝ}
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) : IsGaugeTransformation I (abelianGauge n φ) := by
  have e : ∀ x, abelianGauge n φ x =
      diagonal fun k => Complex.exp (((abelianSign k * φ x : ℝ) : ℂ) * Complex.I) := fun x =>
    congrArg diagonal (funext fun k => by
      rw [← Complex.exp_int_mul]
      push_cast
      ring_nf)
  refine ⟨fun x => e x ▸ mem_specialUnitaryGroup_iff.2
    ⟨diagonal_exp_mem_unitaryGroup fun k => (abelianSign k : ℝ) * φ x, ?_⟩, fun i j => ?_⟩
  · rw [det_diagonal, ← Complex.exp_sum, ← Finset.sum_mul, ← Complex.ofReal_sum, ← Finset.sum_mul,
      ← Int.cast_sum, sum_abelianSign hn]
    simp
  · simp only [e]
    rcases eq_or_ne i j with rfl | hij
    · simp only [diagonal_apply_eq]
      exact (show ContDiff ℝ ∞ fun s : ℝ =>
          Complex.exp (((abelianSign i * s : ℝ) : ℂ) * Complex.I) from
        ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_id)).mul
          contDiff_const).cexp).contMDiff.comp hφ
    · simp only [diagonal_apply_ne _ hij]
      exact contMDiff_const

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem argDifferential_exp {φ : M → ℝ} {x : M} (hφ : MDifferentiableAt I 𝓘(ℝ, ℝ) φ x)
    (v : TangentSpace I x) :
    argDifferential I (fun y => Complex.exp ((φ y : ℂ) * Complex.I)) x v =
      mfderiv I 𝓘(ℝ, ℝ) φ x v := by
  have hd : HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I))
      (Complex.exp ((φ x : ℂ) * Complex.I) * Complex.I) (φ x) :=
    (((hasDerivAt_id (φ x)).ofReal_comp).mul_const Complex.I).cexp.congr_deriv (by simp)
  have hm := (hd.hasFDerivAt.hasMFDerivAt.comp x hφ.hasMFDerivAt).mfderiv
  rw [argDifferential_apply, show (fun y => Complex.exp ((φ y : ℂ) * Complex.I)) =
    (fun t : ℝ => Complex.exp ((t : ℂ) * Complex.I)) ∘ φ from rfl, hm]
  show (((show ℝ from mfderiv I 𝓘(ℝ, ℝ) φ x v) : ℂ) *
    (Complex.exp ((φ x : ℂ) * Complex.I) * Complex.I) / Complex.exp ((φ x : ℂ) * Complex.I)).im = _
  rw [mul_div_assoc, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _), Complex.mul_I_im]
  exact Complex.ofReal_re _

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
theorem gaugeTransform_abelianGauge (β : Fin n → ℝ) (ψ : M → ℝ) (A : MatrixOneForm I M n)
    {φ : M → ℝ} (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (x : M) (v : TangentSpace I x) :
    gaugeTransform (abelianGauge n φ) (weightedAbelianForm β ψ A) x v =
      abelianMatrix n (ψ x * weightIm β (A x v) + (show ℝ from mfderiv I 𝓘(ℝ, ℝ) φ x v)) := by
  have hf : ContMDiff I 𝓘(ℝ, ℂ) ∞ fun y => Complex.exp ((φ y : ℂ) * Complex.I) :=
    ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contMDiff.comp hφ
  refine (gaugeTransform_diagonal_zpow (A := weightedAbelianForm β ψ A) abelianSign isOpen_univ
    hf.contMDiffOn (fun y _ => Complex.norm_exp_ofReal_mul_I _) (mem_univ x)
    (weightedAbelianForm_apply β ψ A x v)).trans ?_
  rw [argDifferential_exp (hφ.mdifferentiableAt (by simp))]
  have key : ∀ a m : ℝ,
      (diagonal fun k : Fin n => ((a * abelianSign k + abelianSign k * m : ℝ) : ℂ) * Complex.I) =
        abelianMatrix n (a + m) := fun a m =>
    congrArg diagonal (funext fun k => by push_cast; ring)
  exact key _ (show ℝ from mfderiv I 𝓘(ℝ, ℝ) φ x v)

variable [BoundarylessManifold I M]

theorem IsSUConnection.weightedAbelianForm (hn : 2 ≤ n) {A : MatrixOneForm I M n} (hA : IsSUConnection A)
    (β : Fin n → ℝ) {ψ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) :
    IsSUConnection (Canon.weightedAbelianForm β ψ A) := by
  refine ⟨fun x v => conjTranspose_abelianMatrix _, fun x v => trace_abelianMatrix hn _,
    fun x v i j => ?_⟩
  have hw : ContDiffOn ℝ ∞ (fun y => weightIm β (A.pullback (extChartAt I x).symm y v))
      (extChartAt I x).target :=
    ContDiffOn.sum (s := Finset.univ)
      (f := fun k y => β k * (A.pullback (extChartAt I x).symm y v k k).im) fun k _ =>
      contDiffOn_const.mul (Complex.imCLM.contDiff.comp_contDiffOn (hA.contDiffOn x v k k))
  have he : ∀ r : ℝ, abelianMatrix n r i j = r • abelianMatrix n 1 i j := fun r => by
    rw [← Matrix.smul_apply, ← map_smul, smul_eq_mul, mul_one]
  refine (((hψ.comp_contMDiffOn (contMDiffOn_extChartAt_symm x)).contDiffOn.mul hw).smul
    (contDiffOn_const (c := abelianMatrix n 1 i j))).congr fun y _ => ?_
  exact he _

variable {o : ManifoldOrientation I M} {U : Set (Fin 3 → ℝ)} {p : (Fin 3 → ℝ) → M}

/-- The gauge change adds the pair density. -/
theorem density_gaugeTransform_weightedAbelianForm (hn : 2 ≤ n) {A : MatrixOneForm I M n}
    (hA : IsSUConnection A) (β : Fin n → ℝ) {ψ φ : M → ℝ} (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ)
    (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) (hp : IsPositiveParametrisation o U p) {t : Fin 3 → ℝ}
    (ht : t ∈ U) :
    chernSimonsDensity ((gaugeTransform (abelianGauge n φ) (weightedAbelianForm β ψ A)).pullback p) t =
      chernSimonsDensity ((weightedAbelianForm β ψ A).pullback p) t +
        pairDensity (φ ∘ p) (fun z v => ψ (p z) * weightIm β (A.pullback p z v)) t := by
  set u : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ := fun z v => ψ (p z) * weightIm β (A.pullback p z v)
  have hn' := hp.isOpen.mem_nhds ht
  have hF : ContDiffAt ℝ ∞ (φ ∘ p) t := (hφ.contMDiffAt.comp t (hp.contMDiffAt ht)).contDiffAt
  have hu : ∀ v, DifferentiableAt ℝ (fun z => u z v) t := fun v => by
    have hw : ContDiffAt ℝ ∞ (fun z => weightIm β (A.pullback p z v)) t :=
      ContDiffAt.sum (s := Finset.univ) (f := fun k z => β k * (A.pullback p z v k k).im)
        fun k _ => contDiffAt_const.mul (Complex.imCLM.contDiff.contDiffAt.comp t
          ((contDiffOn_pullback hA hp v k k).contDiffAt hn'))
    have hq : ContDiffAt ℝ ∞ (fun z => ψ (p z)) t :=
      (hψ.contMDiffAt.comp t (hp.contMDiffAt ht)).contDiffAt
    exact (hq.mul hw).differentiableAt (by simp)
  have e : (gaugeTransform (abelianGauge n φ) (weightedAbelianForm β ψ A)).pullback p =ᶠ[𝓝 t]
      fun z v => abelianMatrix n (u z v + fderiv ℝ (φ ∘ p) z v) := by
    filter_upwards [hn'] with z hz
    funext v
    rw [MatrixOneForm.pullback, gaugeTransform_abelianGauge β ψ A hφ]
    have hc := mfderiv_comp z (hφ.mdifferentiableAt (by simp))
      ((hp.contMDiffAt hz).mdifferentiableAt (by simp))
    rw [mfderiv_eq_fderiv] at hc
    exact congrArg (fun r : ℝ => abelianMatrix n (u z v + r))
      (congrArg (fun L : (Fin 3 → ℝ) →L[ℝ] ℝ => L v) hc).symm
  rw [chernSimonsDensity_congr e, chernSimonsDensity_abelianMatrix hn fun v =>
      (hu v).fun_add (((hF.fderiv_right (m := ∞) (by simp)).clm_apply
        contDiffAt_const).differentiableAt (by simp)),
    abelianDensity_add_differential (hF.of_le (WithTop.coe_le_coe.mpr le_top)) hu,
    show (weightedAbelianForm β ψ A).pullback p = fun z v => abelianMatrix n (u z v) from rfl,
    chernSimonsDensity_abelianMatrix hn hu]

/-- The pair density is integrable against a cutoff. -/
theorem integrableOn_pairDensity [T2Space M] [I.Boundaryless] (hn : 2 ≤ n)
    {A : MatrixOneForm I M n} (hA : IsSUConnection A) (β : Fin n → ℝ) {ψ φ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ)
    (hp : IsPositiveParametrisation o U p) {r : M → ℝ} (hr : Continuous r)
    (hc : HasCompactSupport r) (hs : tsupport r ⊆ p '' U) :
    IntegrableOn (fun t => r (p t) *
      pairDensity (φ ∘ p) (fun z v => ψ (p z) * weightIm β (A.pullback p z v)) t) U := by
  have hY := hA.weightedAbelianForm hn β hψ
  refine ((integrableOn_density ((isGaugeTransformation_abelianGauge hn hφ
    ).isSUConnection_gaugeTransform hY) hp hr hc hs).sub
      (integrableOn_density hY hp hr hc hs)).congr_fun (fun t ht => ?_) hp.isOpen.measurableSet
  simp only [Pi.sub_apply, density_gaugeTransform_weightedAbelianForm hn hA β hψ hφ hp ht]
  ring

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- The pair density integrates to zero. -/
theorem sum_integral_pairDensity_eq_zero (hn : 2 ≤ n) (hd : finrank ℝ E = 3)
    {A : MatrixOneForm I M n} (hA : IsSUConnection A) (β : Fin n → ℝ) {ψ φ : M → ℝ}
    (hψ : ContMDiff I 𝓘(ℝ, ℝ) ∞ ψ) (hφ : ContMDiff I 𝓘(ℝ, ℝ) ∞ φ) {m : ℕ}
    {V : Fin m → Set (Fin 3 → ℝ)} {g : Fin m → (Fin 3 → ℝ) → M} {ρ : Fin m → C(M, ℝ)}
    (hV : ∀ i, IsPositiveParametrisation o (V i) (g i))
    (hρ : ∀ i, HasCompactSupport (ρ i) ∧ tsupport (ρ i) ⊆ g i '' V i)
    (h1 : ∀ x, ∑ i, ρ i x = 1) :
    ∑ i, ∫ t in V i, ρ i (g i t) *
      pairDensity (φ ∘ g i) (fun z v => ψ (g i z) * weightIm β (A.pullback (g i) z v)) t = 0 := by
  have hh := isGaugeTransformation_abelianGauge (I := I) hn hφ
  set Z := gaugeTransform (abelianGauge n φ) (0 : MatrixOneForm I M n)
  have hZ0 : weightedAbelianForm β (fun _ => 0) A = (0 : MatrixOneForm I M n) := funext fun x =>
    LinearMap.ext fun v => by simp [weightedAbelianForm_apply]
  obtain ⟨S₀, hS₀, -⟩ := existsUnique_isChernSimonsInvariant o hd hn
    (hh.isSUConnection_gaugeTransform isSUConnection_zero)
  have h0 : S₀ = 0 := by
    rw [hS₀.eq_sum hV hρ h1]
    refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _
      (setIntegral_eq_zero_of_forall_eq_zero fun t ht => ?_)
    rw [← hZ0, density_gaugeTransform_weightedAbelianForm hn hA β contMDiff_const hφ (hV i) ht, hZ0]
    simp [chernSimonsDensity, directionalDerivative, MatrixOneForm.pullback, pairDensity,
      Matrix.trace]
  have hY := hA.weightedAbelianForm hn β hψ
  obtain ⟨S, hS, -⟩ := existsUnique_isChernSimonsInvariant o hd hn hY
  have hT := hS.gaugeTransform hh (h0 ▸ hS₀)
  have key := (hT.eq_sum hV hρ h1).symm.trans ((add_zero S).trans (hS.eq_sum hV hρ h1))
  rw [← sub_eq_zero, ← Finset.sum_sub_distrib] at key
  refine (mul_eq_zero.1 ((Finset.mul_sum _ _ _).trans ?_)).resolve_left
    (by positivity : (1 / (8 * Real.pi ^ 2) : ℝ) ≠ 0)
  rw [← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [chernSimonsIntegral, chernSimonsIntegral, ← mul_sub, ← integral_sub
    (integrableOn_density (hh.isSUConnection_gaugeTransform hY) (hV i) (ρ i).continuous (hρ i).1
      (hρ i).2)
    (integrableOn_density hY (hV i) (ρ i).continuous (hρ i).1 (hρ i).2)]
  refine congrArg _ (setIntegral_congr_fun (hV i).isOpen.measurableSet fun t ht => ?_)
  simp only [density_gaugeTransform_weightedAbelianForm hn hA β hψ hφ (hV i) ht]
  ring

/-- For a point `C + i S` of the circle and a cutoff `χ` the two pair densities of
`(S χ, C χ b / 2)` and `(C χ, -S χ b / 2)` add up to that of `-θ ∧ d (χ² b)`. -/
theorem pairDensity_add_pairDensity {C S χ : (Fin 3 → ℝ) → ℝ} {θ : (Fin 3 → ℝ) → ℝ}
    {b : (Fin 3 → ℝ) → (Fin 3 → ℝ) → ℝ} {t : Fin 3 → ℝ} (hC : DifferentiableAt ℝ C t)
    (hS : DifferentiableAt ℝ S t) (hχ : DifferentiableAt ℝ χ t)
    (hb : ∀ v, DifferentiableAt ℝ (fun z => b z v) t) (h1 : C t ^ 2 + S t ^ 2 = 1)
    (hdC : ∀ v, fderiv ℝ C t v = -(S t * θ v)) (hdS : ∀ v, fderiv ℝ S t v = C t * θ v) :
    pairDensity (fun z => S z * χ z) (fun z v => C z * χ z / 2 * b z v) t +
      pairDensity (fun z => C z * χ z) (fun z v => -(S z * χ z / 2) * b z v) t =
    -∑ π : Equiv.Perm (Fin 3), ((Equiv.Perm.sign π : ℤ) : ℝ) * (θ (coordinateVector (π 0)) *
      fderiv ℝ (fun z => χ z ^ 2 * b z (coordinateVector (π 2))) t (coordinateVector (π 1))) := by
  have eF : ∀ (f : (Fin 3 → ℝ) → ℝ), DifferentiableAt ℝ f t → ∀ v,
      fderiv ℝ (fun z => f z * χ z) t v = f t * fderiv ℝ χ t v + χ t * fderiv ℝ f t v :=
    fun f hf v => by rw [fderiv_fun_mul hf hχ]; rfl
  have eu : ∀ (f : (Fin 3 → ℝ) → ℝ), DifferentiableAt ℝ f t → ∀ v w,
      fderiv ℝ (fun z => f z * χ z / 2 * b z w) t v =
        (f t * fderiv ℝ χ t v + χ t * fderiv ℝ f t v) / 2 * b t w +
          f t * χ t / 2 * fderiv ℝ (fun z => b z w) t v := fun f hf v w => by
    have h : DifferentiableAt ℝ (fun z => f z * χ z / 2) t := by
      simpa only [div_eq_mul_inv] using (hf.fun_mul hχ).mul_const (2 : ℝ)⁻¹
    rw [fderiv_fun_mul h (hb w)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, div_eq_mul_inv]
    rw [fderiv_mul_const (hf.fun_mul hχ)]
    simp only [_root_.smul_apply, smul_eq_mul, eF f hf v]
    ring
  have en : ∀ v w, fderiv ℝ (fun z => -(S z * χ z / 2) * b z w) t v =
      -fderiv ℝ (fun z => S z * χ z / 2 * b z w) t v := fun v w => by
    simp only [neg_mul, fderiv_fun_neg]
    rfl
  have e2 : ∀ v w, fderiv ℝ (fun z => χ z ^ 2 * b z w) t v =
      2 * χ t * fderiv ℝ χ t v * b t w + χ t ^ 2 * fderiv ℝ (fun z => b z w) t v := fun v w => by
    have e : (fun z => χ z ^ 2 * b z w) = fun z => χ z * χ z * b z w :=
      funext fun z => by rw [pow_two]
    rw [e, fderiv_fun_mul (hχ.fun_mul hχ) (hb w)]
    simp only [_root_.add_apply, _root_.smul_apply, smul_eq_mul, eF χ hχ v]
    ring
  simp only [pairDensity, en, eF S hS, eF C hC, eu S hS, eu C hC, e2, hdC, hdS]
  rw [ChernSimonsForm.alternation_apply fun i j k =>
      (S t * fderiv ℝ χ t (coordinateVector i) + χ t * (C t * θ (coordinateVector i))) *
        ((C t * fderiv ℝ χ t (coordinateVector j) + χ t * -(S t * θ (coordinateVector j))) / 2 *
            b t (coordinateVector k) +
          C t * χ t / 2 * fderiv ℝ (fun z => b z (coordinateVector k)) t (coordinateVector j)),
    ChernSimonsForm.alternation_apply fun i j k =>
      (C t * fderiv ℝ χ t (coordinateVector i) + χ t * -(S t * θ (coordinateVector i))) *
        -((S t * fderiv ℝ χ t (coordinateVector j) + χ t * (C t * θ (coordinateVector j))) / 2 *
            b t (coordinateVector k) +
          S t * χ t / 2 * fderiv ℝ (fun z => b z (coordinateVector k)) t (coordinateVector j)),
    ChernSimonsForm.alternation_apply fun i j k => θ (coordinateVector i) *
      (2 * χ t * fderiv ℝ χ t (coordinateVector j) * b t (coordinateVector k) +
        χ t ^ 2 * fderiv ℝ (fun z => b z (coordinateVector k)) t (coordinateVector j))]
  linear_combination (-(2 * χ t * (
      θ (coordinateVector 0) * fderiv ℝ χ t (coordinateVector 1) * b t (coordinateVector 2)
      - θ (coordinateVector 0) * fderiv ℝ χ t (coordinateVector 2) * b t (coordinateVector 1)
      - θ (coordinateVector 1) * fderiv ℝ χ t (coordinateVector 0) * b t (coordinateVector 2)
      + θ (coordinateVector 1) * fderiv ℝ χ t (coordinateVector 2) * b t (coordinateVector 0)
      + θ (coordinateVector 2) * fderiv ℝ χ t (coordinateVector 0) * b t (coordinateVector 1)
      - θ (coordinateVector 2) * fderiv ℝ χ t (coordinateVector 1) * b t (coordinateVector 0)))
    - χ t ^ 2 * (
      θ (coordinateVector 0) *
          (fderiv ℝ (fun z => b z (coordinateVector 2)) t (coordinateVector 1) -
            fderiv ℝ (fun z => b z (coordinateVector 1)) t (coordinateVector 2))
      + θ (coordinateVector 1) *
          (fderiv ℝ (fun z => b z (coordinateVector 0)) t (coordinateVector 2) -
            fderiv ℝ (fun z => b z (coordinateVector 2)) t (coordinateVector 0))
      + θ (coordinateVector 2) *
          (fderiv ℝ (fun z => b z (coordinateVector 1)) t (coordinateVector 0) -
            fderiv ℝ (fun z => b z (coordinateVector 0)) t (coordinateVector 1)))) * h1

end Canon

end
