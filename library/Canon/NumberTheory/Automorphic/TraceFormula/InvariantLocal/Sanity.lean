import Canon.NumberTheory.Automorphic.TraceFormula.InvariantLocal
import Mathlib.LinearAlgebra.PID
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Fourier.AddCircle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section

open MeasureTheory TraceFormula Filter Topology AddCircle
open scoped ContDiff InnerProductSpace

namespace InvariantLocalSanity

instance : MeasurableSingletonClass ℤˣ :=
  ⟨fun x => MeasurableSpace.measurableSet_comap.2
    ⟨{(x : ℤ)}, measurableSet_singleton _, by ext y; simp [Units.ext_iff]⟩⟩

instance : MeasurableSingletonClass ℝˣ :=
  ⟨fun x => MeasurableSpace.measurableSet_comap.2
    ⟨{(x : ℝ)}, measurableSet_singleton _, by ext y; simp [Units.ext_iff]⟩⟩

instance : Unique (Σ _ : Unit, Unit) := ⟨⟨⟨(), ()⟩⟩, fun ⟨(), ()⟩ => rfl⟩

/-- `ℤˣ` acting on the Hilbert space `ℂ` by its sign. -/
def sgn : ℤˣ →* (ℂ →L[ℂ] ℂ) where
  toFun u := ((u : ℤ) : ℂ) • ContinuousLinearMap.id ℂ ℂ
  map_one' := by ext; simp
  map_mul' a b := by ext; simp

/-- The Hilbert basis `{1}` of `ℂ`. -/
def basis1 : HilbertBasis Unit ℂ ℂ := (OrthonormalBasis.singleton Unit ℂ).toHilbertBasis

instance : Fact ((0 : ℝ) < 1) := ⟨one_pos⟩

/-- `SO(2) = ℝ/ℤ`, written multiplicatively. -/
abbrev SO2 : Type := Multiplicative (AddCircle (1 : ℝ))

instance : MeasurableSpace SO2 := inferInstanceAs (MeasurableSpace (AddCircle (1 : ℝ)))

/-- `L²(S¹)` for the Haar probability measure. -/
abbrev L2 : Type := Lp ℂ 2 (haarAddCircle (T := 1))

/-- The Haar probability measure on `SO(2)`. -/
def haarSO2 : Measure SO2 := (haarAddCircle (T := 1) : Measure (AddCircle (1 : ℝ)))

theorem mp_add (t : AddCircle (1 : ℝ)) :
    MeasurePreserving (· + t) (haarAddCircle (T := 1)) (haarAddCircle (T := 1)) :=
  measurePreserving_add_right _ t

/-- `SO(2)` acting on `L²(S¹)` by rotation, `(π(t) F)(x) = F(x + t)`. -/
def rot : SO2 →* (L2 →L[ℂ] L2) where
  toFun t :=
    (Lp.compMeasurePreservingₗᵢ ℂ _ (mp_add (Multiplicative.toAdd t))).toContinuousLinearMap
  map_one' := by
    ext1 F
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_compMeasurePreserving F (mp_add 0)] with x hx
    simpa using hx
  map_mul' s t := by
    ext1 F
    refine Lp.ext ?_
    change Lp.compMeasurePreserving _ (mp_add (Multiplicative.toAdd (s * t))) F =ᵐ[_]
      Lp.compMeasurePreserving _ (mp_add (Multiplicative.toAdd s))
        (Lp.compMeasurePreserving _ (mp_add (Multiplicative.toAdd t)) F)
    have h1 := Lp.coeFn_compMeasurePreserving F (mp_add (Multiplicative.toAdd (s * t)))
    have h2 := Lp.coeFn_compMeasurePreserving
      (Lp.compMeasurePreserving _ (mp_add (Multiplicative.toAdd t)) F)
      (mp_add (Multiplicative.toAdd s))
    have h3 := (mp_add (Multiplicative.toAdd s)).quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving F (mp_add (Multiplicative.toAdd t)))
    filter_upwards [h1, h2, h3] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3]
    simp [add_assoc, add_comm (Multiplicative.toAdd s)]

/-- `π(t) e_n = e_n(t) e_n`. -/
theorem rot_fourierLp (t : SO2) (n : ℤ) :
    rot t (fourierLp 2 n) = fourier n (Multiplicative.toAdd t) • fourierLp 2 n := by
  refine Lp.ext ?_
  show Lp.compMeasurePreserving _ (mp_add (Multiplicative.toAdd t)) (fourierLp 2 n) =ᵐ[_] _
  have h1 := Lp.coeFn_compMeasurePreserving (fourierLp (T := 1) 2 n)
    (mp_add (Multiplicative.toAdd t))
  have h2 := (mp_add (Multiplicative.toAdd t)).quasiMeasurePreserving.ae_eq_comp
    (coeFn_fourierLp (T := 1) 2 n)
  filter_upwards [h1, h2,
    Lp.coeFn_smul (fourier n (Multiplicative.toAdd t)) (fourierLp (T := 1) 2 n),
    coeFn_fourierLp (T := 1) 2 n] with x hx1 hx2 hx3 hx4
  rw [hx1, hx3, Pi.smul_apply, hx4]
  simp only [Function.comp_apply] at hx2 ⊢
  rw [hx2, fourier_apply, fourier_apply, fourier_apply, smul_add, toCircle_add]
  simp [mul_comm]

/-- `∫ e_n = δ_{n,0}` for the Haar probability measure. -/
theorem integral_fourier (n : ℤ) :
    ∫ t, fourier n t ∂(haarAddCircle (T := 1)) = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.1 (orthonormal_fourier (T := 1))) 0 n
  rw [ContinuousMap.inner_toLp] at h
  simp only [fourier_zero, map_one, mul_one] at h
  rw [h]; simp [eq_comm]

theorem exists_bump (c : ℝ) : ∃ b : ℝ → ℂ, ContDiff ℝ ∞ b ∧ HasCompactSupport b ∧ b c = 1 := by
  let β : ContDiffBump c := ⟨1, 2, one_pos, one_lt_two⟩
  refine ⟨fun x => (β x : ℂ), Complex.ofRealCLM.contDiff.comp β.contDiff,
    β.hasCompactSupport.comp_left Complex.ofReal_zero, ?_⟩
  show ((β c : ℝ) : ℂ) = 1
  rw [β.one_of_mem_closedBall (Metric.mem_closedBall_self β.rIn_pos.le), Complex.ofReal_one]

/-- The Dirac measure at `0` on `ℝ`. -/
def μ0 : Measure ℝ := Measure.dirac 0

/-- No simple roots: `P(M) = {G}`, `Δ_G = ∅`. -/
def Δ0 : ∀ _ : Unit, Empty → ℝ := fun _ e => e.elim

theorem theta_empty (p : Unit) (ν : ℝ →ₗ[ℝ] ℂ) : μ0.thetaPolynomial (Δ0 p) ν = 1 := by
  have h0 : (0 : ℝ) ∈ parallelepiped (Δ0 p) :=
    (mem_parallelepiped_iff _ _).2 ⟨0, ⟨le_rfl, fun e => e.elim⟩, by simp⟩
  simp [MeasureTheory.Measure.thetaPolynomial, μ0, Measure.dirac_apply_of_mem h0]

/-- The projection `ℂ² → ℂ`, a model of `f ↦ f_G`. -/
def fst2 : ℂ × ℂ →ₗ[ℂ] ℂ := LinearMap.fst ℂ ℂ ℂ

theorem fst2_surj : Function.Surjective fst2 := fun z => ⟨(z, 0), rfl⟩

theorem ker_le_three : LinearMap.ker fst2 ≤ LinearMap.ker ((3 : ℂ) • fst2) := fun f hf =>
  LinearMap.mem_ker.2 (by rw [LinearMap.smul_apply, LinearMap.mem_ker.1 hf, smul_zero])

/-- `ℤ → ℝ`, the lattice case `𝔞_{G,S} = ℤ ⊂ 𝔞_G = ℝ`. -/
def castHom : Multiplicative ℤ →* Multiplicative ℝ :=
  AddMonoidHom.toMultiplicative (Int.castAddHom ℝ)

/-- `x ↦ log|x|` on `ℝˣ`, the archimedean `H_G` for `GL(1)`. -/
def logAbs : ℝˣ →* Multiplicative ℝ where
  toFun x := Multiplicative.ofAdd (Real.log |(x : ℝ)|)
  map_one' := by simp
  map_mul' x y := by
    simp only [Units.val_mul, abs_mul]
    rw [Real.log_mul (abs_pos.2 x.ne_zero).ne' (abs_pos.2 y.ne_zero).ne']; rfl

/-- `Q = ia*_{G,S}` for `𝔞_G = 𝔞_{G,S} = ℝ`, with the discrete measurable structure. -/
abbrev Q : Type := Module.Dual ℝ ℝ ⧸ dualLattice (⊤ : AddSubgroup ℝ)

instance : MeasurableSpace Q := ⊤

instance : MeasurableSingletonClass Q := ⟨fun _ => MeasurableSpace.measurableSet_top⟩

/-- `λ₀ = iπ/2 ∈ ia*_{G,S}`. -/
def l0 : Q := QuotientAddGroup.mk ((Real.pi / 2) • LinearMap.id)

/-- Functions `φ(Z)` on `𝔞_{G,S} = ℝ` of bounded support. -/
def boundedZ : Submodule ℂ (Unit → (⊤ : AddSubgroup ℝ) → ℂ) where
  carrier := {φ | ∃ R : ℝ, ∀ Z : (⊤ : AddSubgroup ℝ), R < |(Z : ℝ)| → φ () Z = 0}
  zero_mem' := ⟨0, fun _ _ => rfl⟩
  add_mem' := by
    rintro φ ψ ⟨R, hR⟩ ⟨R', hR'⟩
    exact ⟨max R R', fun Z hZ => by simp [hR Z (lt_of_le_of_lt (le_max_left _ _) hZ),
      hR' Z (lt_of_le_of_lt (le_max_right _ _) hZ)]⟩
  smul_mem' := by
    rintro c φ ⟨R, hR⟩
    exact ⟨R, fun Z hZ => by simp [hR Z hZ]⟩

theorem one_not_mem_boundedZ : (fun _ _ => 1 : Unit → (⊤ : AddSubgroup ℝ) → ℂ) ∉ boundedZ := by
  rintro ⟨R, hR⟩
  refine one_ne_zero (hR ⟨|R| + 1, AddSubgroup.mem_top _⟩ ?_)
  show R < |(|R| + 1)|
  rw [abs_of_pos (by linarith [abs_nonneg R])]
  linarith [le_abs_self R]

/-- On an eigenvector `b i` of every `π(g)`, `π(f) b_i = (∫ f χ) b_i`. -/
theorem integratedOperator_eigen {G V ι : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : G →* (V →L[ℂ] V)) (μ : Measure G) (b : HilbertBasis ι ℂ V) (i : ι) (χ : G → ℂ)
    (hχ : ∀ g, ρ g (b i) = χ g • b i) (f : G → ℂ) :
    Representation.integratedOperator ρ μ f (b i) = (∫ g, f g * χ g ∂μ) • b i := by
  simp only [Representation.integratedOperator, hχ, smul_smul]
  exact integral_smul_const _ _

theorem inner_integratedOperator_eigen {G V ι : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
    (ρ : G →* (V →L[ℂ] V)) (μ : Measure G) (b : HilbertBasis ι ℂ V) (i : ι) (χ : G → ℂ)
    (hχ : ∀ g, ρ g (b i) = χ g • b i) (f : G → ℂ) :
    ⟪b i, Representation.integratedOperator ρ μ f (b i)⟫_ℂ = ∫ g, f g * χ g ∂μ := by
  rw [integratedOperator_eigen ρ μ b i χ hχ, inner_smul_right, inner_self_eq_norm_sq_to_K,
    b.orthonormal.1 i]
  simp

/-- For `sgn` and a Dirac measure, `tr π(f) = f(a) sgn(a)`. -/
theorem distributionCharacter_sgn_dirac (a : ℤˣ) (f : ℤˣ → ℂ) :
    Representation.distributionCharacter sgn (Measure.dirac a) basis1 f = f a * ((a : ℤ) : ℂ) := by
  rw [Representation.distributionCharacter, tsum_fintype, Finset.univ_unique,
    Finset.sum_singleton, inner_integratedOperator_eigen sgn _ basis1 _ (fun u => ((u : ℤ) : ℂ))
      (fun g => by simp [sgn]), integral_dirac]

/-- The rotation representation on `L²(S¹)`: `π(f) e_n = f̂(-n) e_n`. -/
theorem inner_integratedOperator_rot (f : SO2 → ℂ) (n : ℤ) :
    ⟪fourierBasis (T := 1) n, Representation.integratedOperator rot haarSO2 f
      (fourierBasis (T := 1) n)⟫_ℂ = ∫ g, f g * fourier n (Multiplicative.toAdd g) ∂haarSO2 :=
  inner_integratedOperator_eigen rot haarSO2 fourierBasis n _
    (fun g => by rw [coe_fourierBasis]; exact rot_fourierLp g n) f

theorem mem_harishChandraImage {GS : Type*} [Group GS] (HG : GS →* Multiplicative ℝ) (Z : ℝ) :
    Z ∈ harishChandraImage HG ↔ ∃ g, (HG g).toAdd = Z :=
  ⟨fun ⟨g, h⟩ => ⟨g.toMul, h⟩, fun ⟨g, h⟩ => ⟨Additive.ofMul g, h⟩⟩

theorem mem_dualLattice (A : AddSubgroup ℝ) (ν : Module.Dual ℝ ℝ) :
    ν ∈ dualLattice A ↔ ∀ Z ∈ A, ∃ n : ℤ, ν Z = 2 * Real.pi * n := Iff.rfl

theorem mem_kTypeFiltration {P A κ : Type*} (𝓘 : Submodule ℂ (P → A → ℂ)) (kTypes : P → Set κ)
    (Γ : Finset κ) (φ : P → A → ℂ) : φ ∈ kTypeFiltration 𝓘 kTypes Γ ↔
      φ ∈ 𝓘 ∧ ∀ π, Disjoint (kTypes π) ↑Γ → ∀ Z, φ π Z = 0 := Iff.rfl

theorem mem_almostCompactFiltration {P κ : Type*} (A : AddSubgroup ℝ)
    (𝓘 : Submodule ℂ (P → A → ℂ)) (kTypes : P → Set κ) (Γ : Finset κ) (φ : P → A → ℂ) :
    φ ∈ almostCompactFiltration A 𝓘 kTypes Γ ↔ ∀ b : ℝ → ℂ, ContDiff ℝ ∞ b →
      HasCompactSupport b → (fun π Z => φ π Z * b Z) ∈ kTypeFiltration 𝓘 kTypes Γ := Iff.rfl

/-- Test (infinite-dimensional `V`): `SO(2)` on `L²(S¹)`, Haar measure, `f = 1`: `π(1)` is the
projection onto the constants, so `tr π(1) = 1`. -/
theorem distributionCharacter_circle :
    Representation.distributionCharacter rot haarSO2 fourierBasis (fun _ => 1) = 1 := by
  rw [Representation.distributionCharacter]
  simp_rw [inner_integratedOperator_rot, one_mul]
  exact (tsum_congr fun n => integral_fourier n).trans (tsum_ite_eq 0 (fun _ => (1 : ℂ)))

/-- `f = e_{-1}` on `L²(S¹)`: only `e_1` contributes, `tr π(e_{-1}) = 1` though `∫ e_{-1} = 0`. -/
theorem distributionCharacter_circle_fourier :
    Representation.distributionCharacter rot haarSO2 fourierBasis
      (fun g => fourier (-1) (Multiplicative.toAdd g)) = 1 := by
  rw [Representation.distributionCharacter]
  simp_rw [inner_integratedOperator_rot, ← fourier_add]
  have h (n : ℤ) : ∫ g, fourier (-1 + n) (Multiplicative.toAdd g) ∂haarSO2 =
      if n = 1 then 1 else 0 := by
    rw [show (∫ g, fourier (-1 + n) (Multiplicative.toAdd g) ∂haarSO2) =
      ∫ t, fourier (-1 + n) t ∂(haarAddCircle (T := 1)) from rfl, integral_fourier]
    congr 1; exact propext (by omega)
  exact (tsum_congr h).trans (tsum_ite_eq 1 (fun _ => (1 : ℂ)))

/-- `π(e_{-1}) e_1 = e_1` on `L²(S¹)`. -/
theorem integratedOperator_test :
    Representation.integratedOperator rot haarSO2
      (fun g => fourier (-1) (Multiplicative.toAdd g)) (fourierBasis (T := 1) 1) =
      fourierBasis (T := 1) 1 := by
  rw [integratedOperator_eigen rot haarSO2 fourierBasis 1 _
    (fun g => by rw [coe_fourierBasis]; exact rot_fourierLp g 1)]
  simp_rw [← fourier_add]
  rw [show (∫ g, fourier (-1 + 1) (Multiplicative.toAdd g) ∂haarSO2) =
    ∫ t, fourier (-1 + 1) t ∂(haarAddCircle (T := 1)) from rfl, integral_fourier]
  simp

/-- For the sign of `ℤˣ` and `dμ = δ_{-1}`, `tr π(1) = tr π(-1) = -1`. -/
theorem distributionCharacter_test :
    Representation.distributionCharacter sgn (Measure.dirac (-1)) basis1 (fun _ => 1) = -1 := by
  rw [distributionCharacter_sgn_dirac]; simp

/-- `f_G(π, 0) = tr π(f)` when `G(F_S)^1 = G(F_S)` (`H_G = 1`). -/
theorem restrictedCharacter_zero :
    Representation.restrictedCharacter sgn (fun _ => Measure.dirac (-1)) basis1
      (1 : ℤˣ →* Multiplicative ℝ) (fun _ => 1) 0 = -1 := by
  rw [Representation.restrictedCharacter, distributionCharacter_sgn_dirac]; simp

/-- `f_G(π, Z) = 0` for `Z ∉ H_G(G(F_S))`: `G(F_S)_Z` is empty. -/
theorem restrictedCharacter_off_image :
    Representation.restrictedCharacter sgn (fun _ => Measure.dirac (-1)) basis1
      (1 : ℤˣ →* Multiplicative ℝ) (fun _ => 1) 1 = 0 := by
  rw [Representation.restrictedCharacter, distributionCharacter_sgn_dirac]; simp

/-- `e^Z ∈ ℝˣ`. -/
def expUnit (Z : ℝ) : ℝˣ := Units.mk0 (Real.exp Z) (Real.exp_pos Z).ne'

/-- Test (archimedean `S`, proper nonempty fibre): `GL(1, ℝ)`, `H_G = log|·|`, trivial `π`,
`f = 1`, `G(F_S)_Z = {±e^Z}` with the translate `δ_{e^Z} + δ_{-e^Z}` of the Haar measure of
`G(F_S)^1 = {±1}`: `f_G(π, Z) = 2`. -/
theorem restrictedCharacter_logAbs (Z : ℝ) :
    Representation.restrictedCharacter (1 : ℝˣ →* (ℂ →L[ℂ] ℂ))
      (fun Z => Measure.dirac (expUnit Z) + Measure.dirac (-expUnit Z)) basis1 logAbs
      (fun _ => 1) Z = 2 := by
  have hmem : ∀ u ∈ ({expUnit Z, -expUnit Z} : Set ℝˣ), u ∈ {x | (logAbs x).toAdd = Z} := by
    rintro u (rfl | rfl) <;> simp [logAbs, expUnit]
  rw [Representation.restrictedCharacter, Representation.distributionCharacter, tsum_fintype,
    Finset.univ_unique, Finset.sum_singleton,
    inner_integratedOperator_eigen _ _ basis1 _ (fun _ => 1) (fun g => by simp),
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac, Set.indicator_of_mem (hmem _ (by simp)),
    Set.indicator_of_mem (hmem _ (by simp))]
  norm_num

/-- Test (nonarchimedean `S`): `𝔞_{G,S} = ℤ` is a lattice; `1/2 ∉ 𝔞_{G,S}`. -/
theorem half_not_mem_harishChandraImage : (1 / 2 : ℝ) ∉ harishChandraImage castHom := by
  rintro ⟨n, hn⟩
  change ((Multiplicative.toAdd n : ℤ) : ℝ) = 1 / 2 at hn
  have h2 : (2 * Multiplicative.toAdd n : ℤ) = 1 := by
    have : (2 * ((Multiplicative.toAdd n : ℤ) : ℝ)) = 1 := by rw [hn]; norm_num
    exact_mod_cast this
  omega

/-- Agreement: `𝔞_{G,S}` is Mathlib's range of `H_G` read additively (`ℤ → ℝ`). -/
theorem harishChandraImage_eq_range :
    harishChandraImage castHom = (MonoidHom.toAdditiveLeft castHom).range :=
  rfl

/-- Test (archimedean `S`): `𝔞_{G,S} = 𝔞_G`. -/
theorem harishChandraImage_logAbs : harishChandraImage logAbs = ⊤ := by
  rw [eq_top_iff]
  intro Z _
  exact (mem_harishChandraImage _ _).2
    ⟨Units.mk0 (Real.exp Z) (Real.exp_pos Z).ne', by simp [logAbs]⟩

/-- `2π·x ∈ Hom(ℤ, 2πℤ)`. -/
theorem twoPi_mem_dualLattice :
    ((2 * Real.pi) • LinearMap.id : Module.Dual ℝ ℝ) ∈ dualLattice (AddSubgroup.zmultiples 1) := by
  rw [mem_dualLattice]
  intro Z hZ
  obtain ⟨k, rfl⟩ := AddSubgroup.mem_zmultiples_iff.1 hZ
  exact ⟨k, by simp⟩

/-- Non-instance: `π·x ∉ Hom(ℤ, 2πℤ)`. -/
theorem pi_not_mem_dualLattice :
    (Real.pi • LinearMap.id : Module.Dual ℝ ℝ) ∉ dualLattice (AddSubgroup.zmultiples 1) := by
  rw [mem_dualLattice]
  intro h
  obtain ⟨n, hn⟩ := h 1 (AddSubgroup.mem_zmultiples 1)
  have e : Real.pi * 1 = Real.pi * (2 * n) := by
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hn; rw [hn]; ring
  have h2 : (1 : ℤ) = 2 * n := by exact_mod_cast mul_left_cancel₀ Real.pi_ne_zero e
  omega

/-- `e^{λ₀(1)} = e^{iπ/2} = i`. -/
theorem torusCharacter_test :
    torusCharacter (⊤ : AddSubgroup ℝ) ⟨1, AddSubgroup.mem_top 1⟩ l0 = Complex.I := by
  show Complex.exp (((Real.pi / 2 * 1 : ℝ) : ℂ) * Complex.I) = Complex.I
  rw [mul_one, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I]

/-- `e^{λ(Z)} = 1` at `λ = 0`, i.e. on `𝔞^∨_{G,S}`. -/
theorem torusCharacter_zero {𝔞 : Type*} [AddCommGroup 𝔞] [Module ℝ 𝔞] (A : AddSubgroup 𝔞)
    (Z : A) : torusCharacter A Z 0 = 1 := by
  show Complex.exp ((((0 : Module.Dual ℝ 𝔞) Z : ℝ) : ℂ) * Complex.I) = 1
  simp

/-- Agreement: `torusCharacter` is `Quotient.lift` of `ν ↦ e^{iν(Z)}`. -/
theorem torusCharacter_eq_lift (Z : (⊤ : AddSubgroup ℝ)) :
    torusCharacter ⊤ Z = Quotient.lift (s := QuotientAddGroup.leftRel (dualLattice ⊤))
      (fun ν : Module.Dual ℝ ℝ => Complex.exp (ν Z * Complex.I))
      (fun _ _ h => congrArg (torusCharacter ⊤ Z) (Quotient.sound h)) :=
  rfl

/-- `φ ≡ 1`, `dλ = δ_{λ₀}`: `φ(π, 1) = e^{-λ₀(1)} = -i`. -/
theorem periodicRealisation_test :
    periodicRealisation (⊤ : AddSubgroup ℝ) (Measure.dirac l0) (fun _ _ => ())
      (fun _ : Unit => (1 : ℂ)) () ⟨1, AddSubgroup.mem_top 1⟩ = -Complex.I := by
  rw [periodicRealisation, integral_dirac]
  show (1 : ℂ) * Complex.exp
    ((((-((Real.pi / 2) • LinearMap.id) : Module.Dual ℝ ℝ)) 1 : ℝ) * Complex.I) = -Complex.I
  have e : ((((-((Real.pi / 2) • LinearMap.id) : Module.Dual ℝ ℝ)) 1 : ℝ) : ℂ) =
      -Real.pi / 2 := by simp [neg_div]
  rw [one_mul, e, Complex.exp_neg_pi_div_two_mul_I]

/-- At `Z = 0`, `φ(π, 0) = ∫ φ(π_λ) dλ` (here `1`). -/
theorem periodicRealisation_zero :
    periodicRealisation (⊤ : AddSubgroup ℝ) (Measure.dirac l0) (fun _ _ => ())
      (fun _ : Unit => (1 : ℂ)) () 0 = 1 := by
  rw [periodicRealisation, integral_dirac]
  show (1 : ℂ) * Complex.exp
    ((((-((Real.pi / 2) • LinearMap.id) : Module.Dual ℝ ℝ)) 0 : ℝ) * Complex.I) = 1
  simp

/-- One Levi, one `π`, `λ ∈ {0, 1}`, `π_λ^G = λ + 5`: `Π_t(G) = {5, 6}`. -/
theorem inducedDomain_test :
    inducedDomain (Pd := fun _ : Unit => Unit) (X := fun _ => Fin 2)
      (fun _ _ x => (x : ℕ) + 5) = {5, 6} := by
  ext y
  simp only [inducedDomain, Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · rintro ⟨-, -, x, rfl⟩; fin_cases x <;> simp
  · rintro (rfl | rfl)
    exacts [⟨(), (), 0, rfl⟩, ⟨(), (), 1, rfl⟩]

/-- Degenerate: no Levi subgroups, `Π_t(G) = ∅`. -/
theorem inducedDomain_empty :
    inducedDomain (Lv := Empty) (D := ℕ) (Pd := fun _ => Unit) (X := fun _ => Unit)
      (fun M => M.elim) = ∅ := by
  ext y; simp [inducedDomain]

/-- `|W_0^M| = 1`, `|W_0^G| = 2`, `dλ` of mass one: `Π_t(G)` has mass `1/2`. -/
theorem inducedMeasure_test :
    inducedMeasure (Pd := fun _ : Unit => Unit) (X := fun _ => Unit) (fun _ => 1) 2
      (fun _ => Measure.dirac ()) (fun _ _ _ => ()) Set.univ = 2⁻¹ := by
  rw [inducedMeasure, Measure.sum_apply _ MeasurableSet.univ, tsum_fintype, Finset.univ_unique,
    Finset.sum_singleton]
  simp

/-- Agreement: `dπ_λ^G` is Mathlib's `Measure.sum` of the weighted images of `dλ`. -/
theorem inducedMeasure_eq_sum {Lv D : Type*} {Pd X : Lv → Type*} [MeasurableSpace D]
    [∀ M, MeasurableSpace (X M)] (wM : Lv → ℕ+) (wG : ℕ+) (dν : ∀ M, Measure (X M))
    (ind : ∀ M, Pd M → X M → D) : inducedMeasure wM wG dν ind = Measure.sum fun p : Σ M, Pd M =>
      (((wM p.1 : ℕ) : ENNReal) / ((wG : ℕ) : ENNReal)) • (dν p.1).map (ind p.1 p.2) :=
  rfl

/-- `dπ_λ^G` is concentrated on `Π_t(G)`. -/
theorem inducedMeasure_compl_inducedDomain {Lv D : Type*} {Pd X : Lv → Type*}
    [MeasurableSpace D] [∀ M, MeasurableSpace (X M)] (wM : Lv → ℕ+) (wG : ℕ+)
    (dν : ∀ M, Measure (X M)) (ind : ∀ M, Pd M → X M → D) (hind : ∀ M π, Measurable (ind M π))
    (hD : MeasurableSet (inducedDomain ind)) :
    inducedMeasure wM wG dν ind (inducedDomain ind)ᶜ = 0 := by
  rw [inducedMeasure, Measure.sum_apply _ hD.compl]
  refine ENNReal.tsum_eq_zero.2 fun p => ?_
  rw [Measure.smul_apply, Measure.map_apply (hind _ _) hD.compl]
  have : ind p.1 p.2 ⁻¹' (inducedDomain ind)ᶜ = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 fun ν hν => hν ⟨p.1, p.2, ν, rfl⟩
  rw [this, measure_empty, smul_zero]

/-- `Π_t = {t}` gives `Π(M) = [0, ∞)`. -/
theorem spectralUnion_singletons :
    spectralUnion (fun t : NNReal => ({t} : Set NNReal)) = Set.univ := by
  ext t; simp [spectralUnion]

/-- `Π(M)^T ⊆ Π(M)`. -/
theorem truncatedSpectralUnion_subset {D : Type*} (Pt : NNReal → Set D) (T : ℝ) :
    truncatedSpectralUnion Pt T ⊆ spectralUnion Pt :=
  Set.iUnion₂_subset fun t _ => Set.subset_iUnion Pt t

/-- `t = T` is included in `Π(M)^T`. -/
theorem one_mem_truncatedSpectralUnion :
    (1 : NNReal) ∈ truncatedSpectralUnion (fun t => ({t} : Set NNReal)) 1 := by
  simp only [truncatedSpectralUnion, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨1, by norm_num, rfl⟩

/-- Non-instance: `t = 2 > T = 1` is not in `Π(M)^T`. -/
theorem two_not_mem_truncatedSpectralUnion :
    (2 : NNReal) ∉ truncatedSpectralUnion (fun t => ({t} : Set NNReal)) 1 := by
  simp only [truncatedSpectralUnion, Set.mem_iUnion, Set.mem_singleton_iff]
  rintro ⟨t, ht, rfl⟩
  norm_num at ht

/-- `M = G`, `a_disc = 3`, `r_G ≡ 2`: `a^G = 6`. -/
theorem inducedCoefficient_test :
    inducedCoefficient μ0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) Δ0 3 (fun _ _ => 2) = 6 := by
  simp [inducedCoefficient, gmFamilyValue, theta_empty]
  rw [tendsto_const_nhds.limUnder_eq]
  norm_num

/-- Degenerate: `a^M_disc(π) = 0` gives `a^G = 0`. -/
theorem inducedCoefficient_zero_disc :
    inducedCoefficient μ0 (LinearMap.id : ℝ →ₗ[ℝ] ℝ) Δ0 0 (fun _ _ => 2) = 0 := by
  simp [inducedCoefficient]

/-- `I = 3 f_G` is supported on characters. -/
theorem isSupportedOnCharacters_three : IsSupportedOnCharacters fst2 ((3 : ℂ) • fst2) :=
  fun f hf => by rw [LinearMap.smul_apply, hf, smul_zero]

/-- `I = 0` is supported on characters. -/
theorem isSupportedOnCharacters_zero : IsSupportedOnCharacters fst2 0 := fun _ _ => rfl

/-- Non-instance: `I(a, b) = b` does not factor through `f_G(a, b) = a`. -/
theorem not_isSupportedOnCharacters_snd :
    ¬IsSupportedOnCharacters fst2 (LinearMap.snd ℂ ℂ ℂ) :=
  fun h => one_ne_zero (h (0, 1) rfl)

/-- `Ĩ(f_G) = I(f)`: `Ĩ(1) = I(1, 0) = 3`. -/
theorem invariantFourierTransform_test :
    invariantFourierTransform fst2 fst2_surj ((3 : ℂ) • fst2) ker_le_three 1 = 3 := by
  have h : (fst2.quotKerEquivOfSurjective fst2_surj).symm 1 = Submodule.Quotient.mk (1, 0) := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]; rfl
  show Submodule.liftQ (LinearMap.ker fst2) ((3 : ℂ) • fst2) ker_le_three
    ((fst2.quotKerEquivOfSurjective fst2_surj).symm 1) = 3
  rw [h, Submodule.liftQ_apply]
  simp [fst2]

/-- Agreement: `Ĩ(f_G) = Submodule.liftQ (ker f_G) I (f mod ker f_G)`. -/
theorem invariantFourierTransform_eq_liftQ (x : ℂ × ℂ) :
    invariantFourierTransform fst2 fst2_surj ((3 : ℂ) • fst2) ker_le_three (fst2 x) =
      Submodule.liftQ (LinearMap.ker fst2) ((3 : ℂ) • fst2) ker_le_three
        (Submodule.Quotient.mk x) := by
  have h : (fst2.quotKerEquivOfSurjective fst2_surj).symm (fst2 x) = Submodule.Quotient.mk x := by
    rw [LinearEquiv.symm_apply_eq, LinearMap.quotKerEquivOfSurjective_apply_mk]
  show Submodule.liftQ (LinearMap.ker fst2) ((3 : ℂ) • fst2) ker_le_three
    ((fst2.quotKerEquivOfSurjective fst2_surj).symm (fst2 x)) = _
  rw [h]

/-- Degenerate: `Γ = ∅` gives `I(G(F_S))_∅ = 0`. -/
theorem kTypeFiltration_empty {P A κ : Type*} (𝓘 : Submodule ℂ (P → A → ℂ))
    (kTypes : P → Set κ) : kTypeFiltration 𝓘 kTypes ∅ = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  funext π Z
  exact ((mem_kTypeFiltration 𝓘 kTypes ∅ φ).1 hφ).2 π (by simp) Z

/-- `π_i` has the single `K`-type `i`; `Γ = {0}` keeps `φ` supported at `π_0`, not `1`. -/
theorem kTypeFiltration_test :
    (fun π _ => if π = 0 then 1 else 0 : Fin 2 → Unit → ℂ) ∈
        kTypeFiltration ⊤ (fun π : Fin 2 => ({π} : Set (Fin 2))) {0} ∧
      (fun _ _ => 1 : Fin 2 → Unit → ℂ) ∉
        kTypeFiltration ⊤ (fun π : Fin 2 => ({π} : Set (Fin 2))) {0} := by
  simp only [mem_kTypeFiltration, Submodule.mem_top, true_and]
  refine ⟨fun π hπ _ => ?_, fun h => one_ne_zero (h 1 ?_ ())⟩
  · have : π ≠ 0 := by
      rintro rfl
      rw [Finset.coe_singleton, Set.disjoint_singleton] at hπ
      exact hπ rfl
    simp [this]
  · rw [Finset.coe_singleton, Set.disjoint_singleton]; decide

/-- The constant `1` is almost compactly supported but not compactly supported. -/
theorem one_mem_almostCompactFiltration :
    (fun _ _ => 1 : Unit → (⊤ : AddSubgroup ℝ) → ℂ) ∈
        almostCompactFiltration ⊤ boundedZ (fun _ => (Set.univ : Set Unit)) {()} ∧
      (fun _ _ => 1 : Unit → (⊤ : AddSubgroup ℝ) → ℂ) ∉ boundedZ := by
  refine ⟨(mem_almostCompactFiltration _ _ _ _ _).2 fun b _ hc =>
    (mem_kTypeFiltration _ _ _ _).2 ⟨?_, fun π hπ => by simp at hπ⟩, one_not_mem_boundedZ⟩
  obtain ⟨R, hR⟩ := (Metric.isBounded_iff_subset_closedBall 0).1 hc.isCompact.isBounded
  refine ⟨R, fun Z hZ => ?_⟩
  have : (Z : ℝ) ∉ tsupport b := fun h => by
    have := hR h
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs] at this
    linarith
  simp [image_eq_zero_of_notMem_tsupport this]

/-- If no `π` meets `Γ`, then `I_ac(G(F_S))_Γ = 0`: `φ b = 0` for every bump `b` forces `φ = 0`. -/
theorem almostCompactFiltration_eq_bot_of_disjoint {P κ : Type*}
    (𝓘 : Submodule ℂ (P → (⊤ : AddSubgroup ℝ) → ℂ)) (kTypes : P → Set κ) (Γ : Finset κ)
    (h : ∀ π, Disjoint (kTypes π) ↑Γ) : almostCompactFiltration ⊤ 𝓘 kTypes Γ = ⊥ := by
  rw [eq_bot_iff]
  intro φ hφ
  rw [Submodule.mem_bot]
  funext π Z
  obtain ⟨b, hb, hc, h1⟩ := exists_bump (Z : ℝ)
  have := ((mem_kTypeFiltration _ _ _ _).1
    ((mem_almostCompactFiltration _ _ _ _ _).1 hφ b hb hc)).2 π (h π) Z
  simpa [h1] using this

/-- `1 ∈ I_ac(G(F_S))`. -/
theorem one_mem_almostCompactSpace :
    (fun _ _ => 1 : Unit → (⊤ : AddSubgroup ℝ) → ℂ) ∈
      almostCompactSpace ⊤ boundedZ (fun _ => (Set.univ : Set Unit)) :=
  Submodule.mem_iSup_of_mem {()} one_mem_almostCompactFiltration.1

/-- Degenerate: representations with no `K_S`-types give `I_ac(G(F_S)) = 0`. -/
theorem almostCompactSpace_no_kTypes {P κ : Type*}
    (𝓘 : Submodule ℂ (P → (⊤ : AddSubgroup ℝ) → ℂ)) :
    almostCompactSpace ⊤ 𝓘 (fun _ => (∅ : Set κ)) = ⊥ :=
  iSup_eq_bot.2 fun Γ => almostCompactFiltration_eq_bot_of_disjoint _ _ Γ
    fun _ => Set.empty_disjoint _

/-- Agreement: `f_L` is `LinearMap.funLeft` along induction. -/
theorem characterDescent_eq_funLeft (φ : Fin 3 → ℂ) :
    characterDescent (Fin.succ : Fin 2 → Fin 3) φ = LinearMap.funLeft ℂ ℂ Fin.succ φ :=
  rfl

/-- `ind = Fin.succ`, `f_G(i) = i`: `f_L(1) = f_G(2) = 2`. -/
theorem characterDescent_test :
    characterDescent (Fin.succ : Fin 2 → Fin 3) (fun i => ((i : ℕ) : ℂ)) 1 = 2 := by
  simp [characterDescent, LinearMap.funLeft_apply]

/-- Degenerate: `L = G` (`ind = id`) gives `f_L = f_G`. -/
theorem characterDescent_id {P : Type*} : characterDescent (id : P → P) = LinearMap.id :=
  LinearMap.ext fun _ => rfl

end InvariantLocalSanity

