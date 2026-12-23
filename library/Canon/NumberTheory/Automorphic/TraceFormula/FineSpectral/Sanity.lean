import Canon.NumberTheory.Automorphic.TraceFormula.FineSpectral
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.Action.Sum

noncomputable section

open MeasureTheory TraceFormula AutomorphicForm AutomorphicRepresentation Real Filter Topology

namespace FineSpectralSanity

/-- The linear form `x ↦ x c`, `ℝ → ℂ`. -/
def lin (c : ℂ) : ℝ →ₗ[ℝ] ℂ := LinearMap.smulRight LinearMap.id c

/-- The unit `e^{ν(1)} ∈ ℂˣ`. -/
def expUnit (ν : ℝ →L[ℝ] ℝ) : ℂˣ := Units.mk0 (Complex.exp (ν 1)) (Complex.exp_ne_zero _)

/-- `ℤ/3`, written multiplicatively. -/
abbrev Z3 : Type := Multiplicative (ZMod 3)

/-- The rotations `k ↦ r k`, `ℤ/3 → D₃`. -/
def rot : Z3 →* DihedralGroup 3 where
  toFun k := DihedralGroup.r (Multiplicative.toAdd k)
  map_one' := DihedralGroup.one_def.symm
  map_mul' _ _ := (DihedralGroup.r_mul_r _ _).symm

/-- `ν = 3` on the first `S₂`-orbit, `5` on the second. -/
def νP : Fin 2 ⊕ Fin 2 → ℂ := Sum.elim (fun _ => 3) (fun _ => 5)

/-- The real character `x ↦ x` and the imaginary character `x ↦ ix` of `𝔥 = ℝ`. -/
def νT : Fin 2 → ℝ →L[ℝ] ℂ := ![Complex.ofRealCLM, Complex.I • Complex.ofRealCLM]

/-- `𝔞_{M₁} = ⊥` for the first class, `⊤` for the second. -/
def aPer : Fin 2 → Submodule ℝ ℝ := ![⊥, ⊤]

/-- The lines `ℂ e_i ⊆ ℂ²`. -/
def HT (i : Fin 2) (_ : Unit) : Submodule ℂ (Fin 2 → ℂ) := ℂ ∙ Pi.single i 1

open Classical in
/-- `I_{P,t} = 3` at `t = 0`, `0` otherwise. -/
def Iclass (t : NNReal) : Module.End ℂ ℂ := if t = 0 then (3 : ℂ) • 1 else 0

/-- The one-parabolic model of `ω^T` (`Q = G`, `θ_G = c⁻¹`, `M(s,λ) = 1`). -/
def omegaModel (c : ENNReal) (T : ℝ) (ν ν' φ φ' : ℂ) : ℂ :=
  truncatedInnerProductApprox (κ := fun _ : Unit => Empty) (W := fun _ => Unit)
    (W' := fun _ => Unit) (H := fun _ => ℂ) (fun _ => c • Measure.dirac (0 : ℝ))
    (fun _ => Empty.elim) T (fun _ _ c => lin c) (fun _ _ c => lin c)
    (fun _ _ _ => LinearMap.id) (fun _ _ _ => LinearMap.id) ν ν' φ φ'

/-- The model of `I_{t,disc}`: one Levi, one `s` on `𝔞_M^G = ℝ`, `|W_0^G| = 2`,
`M_P(s,0) = ms`. -/
def discreteModel (s : Module.End ℝ ℝ) (ms : ℂ) : ℂ :=
  discretePart (Lv := Unit) (W := fun _ => Unit) (A := fun _ => ℝ) (H := fun _ => ℂ) (fun _ => 1)
    2 (fun _ _ => s) (fun _ _ => ms • 1) (fun _ => (3 : ℂ) • 1)

/-- The model of the fine expansion: `L = M`, `s` on `𝔞_M^L = ℝ`, `M_L = m`, `M_P(s,0) = ms`,
`I_{P,t} = Iclass t`. -/
def fineModel (s : Module.End ℝ ℝ) (m ms : ℂ) : ℂ :=
  fineSpectralExpansion (Lv := Unit) (Ls := fun _ => Unit) (W := fun _ _ => Unit)
    (A := fun _ _ => ℝ) (X := fun _ _ => Unit) (H := fun _ _ => ℂ) (fun _ => 1) 2
    (fun _ _ _ => s) (fun _ _ => Measure.dirac ()) (fun _ _ _ _ => m • 1) (fun _ _ _ _ => ms • 1)
    (fun t _ _ _ => Iclass t)

/-- `(⊥ : Submodule ℝ ℝ)` has an orthogonal projection. -/
instance : (⊥ : Submodule ℝ ℝ).HasOrthogonalProjection :=
  ⟨fun v => ⟨0, Submodule.zero_mem _, by simp⟩⟩

theorem theta_smul_dirac (c : ENNReal) (ν : ℝ →ₗ[ℝ] ℂ) :
    (c • Measure.dirac (0 : ℝ)).thetaPolynomial (Empty.elim : Empty → ℝ) ν = (c.toReal : ℂ)⁻¹ := by
  rw [Measure.thetaPolynomial, Measure.smul_apply, Measure.dirac_apply_of_mem
    ((mem_parallelepiped_iff _ _).2 ⟨0, ⟨fun i => i.elim, fun i => i.elim⟩, by simp⟩)]
  simp

theorem theta_dirac_punit (ν : PUnit →ₗ[ℝ] ℂ) :
    (Measure.dirac PUnit.unit).thetaPolynomial (Empty.elim : Empty → PUnit) ν = 1 := by
  rw [Measure.thetaPolynomial, Measure.dirac_apply_of_mem
    ((mem_parallelepiped_iff _ _).2 ⟨0, ⟨fun i => i.elim, fun i => i.elim⟩, Subsingleton.elim _ _⟩)]
  simp

theorem lin_add_conj (T : ℝ) (ν ν' : ℂ) :
    (lin ν + (Complex.conjLIE.toLinearEquiv : ℂ →ₗ[ℝ] ℂ) ∘ₗ lin ν') T =
      (T : ℂ) * (ν + (starRingEnd ℂ) ν') := by
  simp [lin, LinearMap.smulRight_apply, Complex.conjLIE_apply, Complex.real_smul]
  ring

theorem tendsto_exp_sub (y₁ y₂ : ℝ) : Tendsto (fun x : ℝ => (x : ℂ)⁻¹ *
    (Complex.exp (Complex.I * (x * y₁)) - Complex.exp (Complex.I * (x * y₂)))) (𝓝[≠] 0)
    (𝓝 (Complex.I * (y₁ - y₂))) := by
  have hd : HasDerivAt (fun x : ℝ => Complex.exp (Complex.I * (x * y₁)) -
      Complex.exp (Complex.I * (x * y₂))) (Complex.I * (y₁ - y₂)) 0 := by
    have h1 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (y₁ : ℂ)).const_mul Complex.I).cexp
    have h2 := (((hasDerivAt_id (0 : ℝ)).ofReal_comp.mul_const (y₂ : ℂ)).const_mul Complex.I).cexp
    exact (h1.sub h2).congr_deriv (by simp; ring)
  refine (hasDerivAt_iff_tendsto_slope.1 hd).congr fun x => ?_
  simp [slope, Complex.real_smul]

theorem volume_parallelepiped_unit (c : ℝ) :
    volume (parallelepiped fun _ : Unit => c) = ENNReal.ofReal |c| := by
  rw [parallelepiped_eq_sum_segment]
  simp [segment_eq_uIcc, Real.volume_interval, one_nsmul]

theorem truncatedCharacter_test :
    truncatedCharacter (X := Unit) (V := Fin 2 → ℂ) 2 (fun _ => 1) (fun _ => 1) () = 1 := by
  norm_num [truncatedCharacter, LinearMap.trace_one]

theorem truncatedCharacter_scalar :
    truncatedCharacter (X := Unit) (V := Fin 2 → ℂ) 3 (fun _ => 1) (fun _ => (3 : ℂ) • 1) () =
      2 := by
  norm_num [truncatedCharacter, LinearMap.trace_one]

/-- `M^T ≠ 1`: `n = 2`, `M^T = 2`, `I = 3` on `ℂ`: `2⁻¹ · tr(6) = 3` (without `M^T`: `3/2`). -/
theorem truncatedCharacter_truncation :
    truncatedCharacter (X := Unit) (V := ℂ) 2 (fun _ => (2 : ℂ) • 1) (fun _ => (3 : ℂ) • 1) () =
      3 := by
  rw [truncatedCharacter, smul_mul_smul_comm, one_mul, map_smul, LinearMap.trace_one]
  norm_num

/-- Degenerate: on `V = 0`, `Ψ^T_π = 0`. -/
theorem truncatedCharacter_punit {X : Type*} (n : ℕ+) (MT I : X → Module.End ℂ PUnit) (x : X) :
    truncatedCharacter n MT I x = 0 := by
  rw [truncatedCharacter, Subsingleton.elim (MT x * I x) 0, map_zero, mul_zero]

theorem truncatedCharacterTransform_test :
    truncatedCharacterTransform (Measure.dirac (1 : ℝ)) (LinearMap.mul ℝ ℝ) (fun _ => 1) (π / 2) =
      Complex.I := by
  rw [truncatedCharacterTransform, integral_dirac, LinearMap.mul_apply',
    show Complex.I * ((1 * (π / 2) : ℝ) : ℂ) = π / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I, one_mul]

theorem truncatedCharacterTransform_neg :
    truncatedCharacterTransform (Measure.dirac (1 : ℝ)) (LinearMap.mul ℝ ℝ) (fun _ => 1)
      (-(π / 2)) = -Complex.I := by
  rw [truncatedCharacterTransform, integral_dirac, LinearMap.mul_apply',
    show Complex.I * ((1 * -(π / 2) : ℝ) : ℂ) = -(π / 2 * Complex.I) by push_cast; ring,
    Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I, one_mul]

/-- Non-constant `Ψ`: `μ = δ_2`, `Ψ ν = ν`, `h = π/4`: `2 e^{iπ/2} = 2i` (without `Ψ`: `i`). -/
theorem truncatedCharacterTransform_id :
    truncatedCharacterTransform (Measure.dirac (2 : ℝ)) (LinearMap.mul ℝ ℝ) (fun ν => (ν : ℂ))
      (π / 4) = 2 * Complex.I := by
  rw [truncatedCharacterTransform, integral_dirac, LinearMap.mul_apply',
    show Complex.I * ((2 * (π / 4) : ℝ) : ℂ) = π / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]
  push_cast; ring

/-- Degenerate: for `μ = 0`, `ψ^T_π = 0`. -/
theorem truncatedCharacterTransform_zero_measure {A H : Type*} [AddCommGroup A] [Module ℝ A]
    [MeasurableSpace A] [AddCommGroup H] [Module ℝ H] (pair : A →ₗ[ℝ] H →ₗ[ℝ] ℝ) (Ψ : A → ℂ)
    (h : H) : truncatedCharacterTransform 0 pair Ψ h = 0 := by
  simp [truncatedCharacterTransform]

theorem omegaModel_eq (c : ENNReal) (T : ℝ) (ν ν' φ φ' : ℂ) :
    omegaModel c T ν ν' φ φ' =
      (c.toReal : ℂ) * Complex.exp (T * (ν + (starRingEnd ℂ) ν')) * ((starRingEnd ℂ) φ' * φ) := by
  simp only [omegaModel, truncatedInnerProductApprox, theta_smul_dirac, inv_inv, lin_add_conj,
    LinearMap.id_apply, RCLike.inner_apply', Finset.univ_unique, Finset.sum_singleton]

theorem omega_conj : omegaModel 1 (π / 2) Complex.I Complex.I 1 1 = 1 := by
  rw [omegaModel_eq]; simp

theorem omega_inner_order : omegaModel 1 0 0 0 Complex.I 1 = Complex.I := by
  rw [omegaModel_eq]; simp

theorem omega_theta_inv : omegaModel 2 0 0 0 1 1 = 2 := by
  rw [omegaModel_eq]; simp

theorem weylTranslate_test :
    weylTranslate (V := ℂ) (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)
      (fun g => ((g 0 : ℕ) : ℂ)) (Equiv.swap (1 : Fin 3) 2) = 2 := by
  have h : ((Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2)⁻¹ * Equiv.swap 1 2) 0 = 2 := by decide
  rw [weylTranslate, LinearMap.funLeft_apply, h]
  simp

theorem weylTranslate_eq_funLeft {G V : Type*} [Group G] [AddCommMonoid V] [Module ℂ V] (w : G)
    (φ : G → V) (x : G) : weylTranslate w φ x = LinearMap.funLeft ℂ V (fun y => w⁻¹ * y) φ x :=
  rfl

/-- Degenerate: `w = 1` acts as the identity. -/
theorem weylTranslate_one {G V : Type*} [Group G] [AddCommMonoid V] [Module ℂ V] :
    weylTranslate (G := G) (V := V) 1 = LinearMap.id := by
  ext φ x
  simp [weylTranslate, LinearMap.funLeft_apply]

/-- `w ↦ t_w` is a left action (false for `φ ↦ φ(w ·)` on a non-abelian `G`). -/
theorem weylTranslate_mul {G V : Type*} [Group G] [AddCommMonoid V] [Module ℂ V] (w w' : G) :
    weylTranslate (V := V) (w * w') = weylTranslate w ∘ₗ weylTranslate w' := by
  ext φ x
  simp [weylTranslate, LinearMap.funLeft_apply, mul_assoc]

theorem truncatedIntertwiningFamily_test :
    truncatedIntertwiningFamily (fun _ : Unit => (1 : ℝ)) (fun _ => expUnit) 0 ()
      ((π / 2) • ContinuousLinearMap.id ℝ ℝ) = Complex.I * Complex.exp ((π / 2 : ℝ) : ℂ) := by
  simp only [truncatedIntertwiningFamily, normalizedIntertwiningFamily, expUnit, zero_add,
    Units.val_inv_eq_inv_val, Units.val_mk0, smul_apply,
    ContinuousLinearMap.id_apply, zero_apply, smul_eq_mul, mul_one,
    Complex.ofReal_zero, Complex.exp_zero, inv_one, one_mul]
  rw [show Complex.I * ((π / 2 : ℝ) : ℂ) = π / 2 * Complex.I by push_cast; ring,
    Complex.exp_pi_div_two_mul_I]

theorem truncatedIntertwiningFamily_zero {E A S : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [Ring A] [Algebra ℂ A] (M : S → (E →L[ℝ] ℝ) → Aˣ) (ν : E →L[ℝ] ℝ) (q : S) (Λ : E →L[ℝ] ℝ) :
    truncatedIntertwiningFamily (fun _ => (0 : E)) M ν q Λ =
      normalizedIntertwiningFamily M ν q Λ := by
  simp [truncatedIntertwiningFamily]

theorem leviIntertwiningValue_group (y : ℝ) (ν : ℝ →L[ℝ] ℝ) :
    leviIntertwiningValue (κ := fun _ : Unit => Empty) (Measure.dirac PUnit.unit) 0
      (fun _ => Empty.elim) (fun _ => y) (fun _ => expUnit) ν = (1 : ℂ) := by
  have hc : Continuous fun ν' : ℝ →L[ℝ] ℝ => ν' 1 :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous
  have hc' : Continuous fun ν' : ℝ →L[ℝ] ℝ => ν' y := (ContinuousLinearMap.apply ℝ ℝ y).continuous
  simp only [leviIntertwiningValue, gmFamilyValue, theta_dirac_punit, ne_eq, one_ne_zero,
    not_false_eq_true, forall_const, Set.ofPred_true, nhdsWithin_univ, inv_one, one_smul,
    Finset.univ_unique, Finset.sum_singleton]
  rw [Continuous.limUnder_eq]
  · simp [truncatedIntertwiningFamily, normalizedIntertwiningFamily]
  · simp only [truncatedIntertwiningFamily, normalizedIntertwiningFamily, expUnit,
      Units.val_inv_eq_inv_val, Units.val_mk0, add_apply, smul_eq_mul]
    fun_prop

theorem leviIntertwiningValue_test :
    leviIntertwiningValue (κ := fun _ : Unit => Empty) (Measure.dirac PUnit.unit) 0
      (fun _ => Empty.elim) (fun _ => 1) (fun _ => expUnit) (ContinuousLinearMap.id ℝ ℝ) =
      (1 : ℂ) :=
  leviIntertwiningValue_group 1 _

/-- Rank one: `𝔞_L^G = ℝ`, `𝒫(L) = {Q, Q̄}`, `Δ^∨ = {1}, {−1}`, `M = 1`, `Y_Q = y₁`, `Y_Q̄ = y₂`:
`Σ_Q e^{iλ(Y_Q)} θ_Q(iλ)⁻¹ = (e^{iλy₁} − e^{iλy₂})/(iλ) → y₁ − y₂`, the length of `[y₂, y₁]`
(without `θ⁻¹`: `2`; with `θ` in place of `θ⁻¹`: `0`). -/
theorem leviIntertwiningValue_rankOne (y₁ y₂ : ℝ) :
    leviIntertwiningValue (S := Bool) (κ := fun _ => Unit) (volume : Measure ℝ) LinearMap.id
      (fun b _ => if b then (1 : ℝ) else -1) (fun b => if b then y₁ else y₂)
      (fun _ _ => (1 : ℂˣ)) 0 = (y₁ - y₂ : ℂ) := by
  set g : ℝ → ℂ := fun x => Complex.I⁻¹ * ((x : ℂ)⁻¹ *
    (Complex.exp (Complex.I * (x * y₁)) - Complex.exp (Complex.I * (x * y₂)))) with hg
  set S : Set (ℝ →L[ℝ] ℝ) := {ν' | ν' 1 ≠ 0} with hS
  have hv : ∀ p : Bool, volume (parallelepiped fun _ : Unit => if p then (1 : ℝ) else -1) = 1 := by
    intro p; rw [volume_parallelepiped_unit]; cases p <;> simp
  have hlin : ∀ (ν' : ℝ →L[ℝ] ℝ) (y : ℝ), ν' y = ν' 1 * y := fun ν' y => by
    rw [mul_comm, ← smul_eq_mul, ← map_smul, smul_eq_mul, mul_one]
  unfold leviIntertwiningValue gmFamilyValue
  simp only [Measure.thetaPolynomial, truncatedIntertwiningFamily, normalizedIntertwiningFamily,
    hv, ENNReal.toReal_one, Complex.ofReal_one, inv_one, one_mul, Units.val_one, mul_one,
    Finset.univ_unique, Finset.prod_singleton]
  have hset : {ν' : ℝ →L[ℝ] ℝ | ∀ p : Bool, (Complex.I • Complex.ofRealCLM.toLinearMap ∘ₗ
      ν'.toLinearMap ∘ₗ LinearMap.id) (if p = true then 1 else -1) ≠ 0} = S := by
    ext ν'; simp [hS, Bool.forall_bool]
  have hfun : (fun ν' : ℝ →L[ℝ] ℝ => ∑ p : Bool, ((Complex.I • Complex.ofRealCLM.toLinearMap ∘ₗ
      ν'.toLinearMap ∘ₗ LinearMap.id) (if p = true then 1 else -1))⁻¹ •
      Complex.exp (Complex.I * ↑(ν' (if p = true then y₁ else y₂))) • (1 : ℂ)) =
      fun ν' => g (ν' 1) := by
    funext ν'
    simp [hg, map_neg, hlin ν' y₁, hlin ν' y₂]
    ring
  rw [hset, hfun]
  have hc : Continuous fun ν' : ℝ →L[ℝ] ℝ => ν' 1 :=
    (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous
  have hev : Tendsto (fun ν' : ℝ →L[ℝ] ℝ => ν' 1) (𝓝[S] 0) (𝓝[≠] 0) := by
    have := hc.continuousWithinAt.tendsto_nhdsWithin (x := 0) (s := S) (t := {(0 : ℝ)}ᶜ)
      fun ν' h => h
    simpa using this
  have hpath : Tendsto (fun t : ℝ => t • ContinuousLinearMap.id ℝ ℝ) (𝓝[≠] 0) (𝓝[S] 0) := by
    have hc' : Continuous fun t : ℝ => t • ContinuousLinearMap.id ℝ ℝ := by fun_prop
    have := hc'.continuousWithinAt.tendsto_nhdsWithin (x := 0) (s := {(0 : ℝ)}ᶜ) (t := S)
      fun t ht => by simpa [hS] using ht
    simpa using this
  have : NeBot (𝓝[S] (0 : ℝ →L[ℝ] ℝ)) := hpath.neBot
  refine Tendsto.limUnder_eq ?_
  have hlim : Tendsto g (𝓝[≠] 0) (𝓝 (y₁ - y₂ : ℂ)) := by
    convert (tendsto_exp_sub y₁ y₂).const_mul Complex.I⁻¹ using 2
    field_simp
  exact hlim.comp hev

/-- The rank-one value at `Y_Q = 1`, `Y_Q̄ = −1`: `M_L = 2`, the length of `[−1, 1]`. -/
theorem leviIntertwiningValue_rankOne_symm :
    leviIntertwiningValue (S := Bool) (κ := fun _ => Unit) (volume : Measure ℝ) LinearMap.id
      (fun b _ => if b then (1 : ℝ) else -1) (fun b => if b then (1 : ℝ) else -1)
      (fun _ _ => (1 : ℂˣ)) 0 = (2 : ℂ) := by
  rw [leviIntertwiningValue_rankOne 1 (-1)]
  norm_num

theorem isMSEquivalent_one_two :
    IsMSEquivalent rot (fun _ => 1) (fun _ => ⊤) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd 2) :=
  ⟨1, rfl, DihedralGroup.sr 0, Subgroup.mem_top _, by
    simp [rot, DihedralGroup.inv_sr, DihedralGroup.sr_mul_r, DihedralGroup.sr_mul_sr]; decide⟩

theorem isMSEquivalent_iff_one (a b : Z3) (h : IsMSEquivalent rot (fun _ => 1) (fun _ => ⊤) a b) :
    rot a = 1 ↔ rot b = 1 := by
  obtain ⟨δ, -, c, -, hc⟩ := h
  rw [show δ⁻¹ * b * δ = b by rw [mul_comm δ⁻¹ b, inv_mul_cancel_right], inv_one, one_mul,
    one_mul] at hc
  constructor
  · intro ha; rw [← hc, ha]; group
  · intro hb; rw [show rot a = c * rot b * c⁻¹ by rw [← hc]; group, hb]; group

theorem not_isMSEquivalent_zero_one :
    ¬ IsMSEquivalent rot (fun _ => 1) (fun _ => ⊤) (Multiplicative.ofAdd 0)
      (Multiplicative.ofAdd 1) :=
  fun h => by
    have h1 : DihedralGroup.r (1 : ZMod 3) = DihedralGroup.r 0 :=
      ((isMSEquivalent_iff_one _ _ h).1 DihedralGroup.one_def.symm).trans DihedralGroup.one_def
    exact absurd (DihedralGroup.r.inj h1) (by decide)

theorem msEquivalenceClasses_one_eq_two :
    (Quot.mk _ (Multiplicative.ofAdd 1) : msEquivalenceClasses rot (fun _ => 1) (fun _ => ⊤)) =
      Quot.mk _ (Multiplicative.ofAdd 2) :=
  Quot.sound isMSEquivalent_one_two

theorem msEquivalenceClasses_zero_ne_one :
    (Quot.mk _ (Multiplicative.ofAdd 0) : msEquivalenceClasses rot (fun _ => 1) (fun _ => ⊤)) ≠
      Quot.mk _ (Multiplicative.ofAdd 1) := fun h => by
  have key : (rot (Multiplicative.ofAdd 0) = 1) = (rot (Multiplicative.ofAdd 1) = 1) :=
    congrArg (Quot.lift (fun a : Z3 => rot a = 1) fun a b hab =>
      propext (isMSEquivalent_iff_one a b hab)) h
  have h1 : DihedralGroup.r (1 : ZMod 3) = DihedralGroup.r 0 :=
    (cast key DihedralGroup.one_def.symm).trans DihedralGroup.one_def
  exact absurd (DihedralGroup.r.inj h1) (by decide)

/-- Clause (i) decides: `M(F) = S₃`, `M(F_S) = 1`, every element semisimple (`ss = id`), so
(M,S)-equivalence is `M(F)`-conjugacy: `(0 1) ∼ (1 2)` (`δ = (0 2)`). -/
theorem isMSEquivalent_perm_swap :
    IsMSEquivalent (1 : Equiv.Perm (Fin 3) →* PUnit) id (fun _ => ⊤) (Equiv.swap 0 1)
      (Equiv.swap 1 2) :=
  ⟨Equiv.swap 0 2, by decide, 1, Subgroup.mem_top _, Subsingleton.elim _ _⟩

/-- Clause (i) decides: the transposition `(0 1)` is not (M,S)-equivalent to the 3-cycle
`(0 1)(1 2)` (without clause (i), every two elements are related here). -/
theorem not_isMSEquivalent_perm_cycle :
    ¬ IsMSEquivalent (1 : Equiv.Perm (Fin 3) →* PUnit) id (fun _ => ⊤) (Equiv.swap 0 1)
      (Equiv.swap 0 1 * Equiv.swap 1 2) := by
  rintro ⟨δ, hδ, -⟩
  revert δ
  decide

theorem νP_inv (w : Equiv.Perm (Fin 2)) (p : Fin 2 ⊕ Fin 2) : νP (w • p) = νP p := by
  cases p <;> rfl

theorem spectralClassInfinitesimalCharacter_test :
    spectralClassInfinitesimalCharacter νP νP_inv (Quotient.mk'' (Sum.inr 0)) = 5 := by
  simp [spectralClassInfinitesimalCharacter, νP]

theorem spectralClassInfinitesimalCharacter_inl :
    spectralClassInfinitesimalCharacter νP νP_inv (Quotient.mk'' (Sum.inl 1)) = 3 := by
  simp [spectralClassInfinitesimalCharacter, νP]

theorem spectralClassInfinitesimalCharacter_eq_lift :
    spectralClassInfinitesimalCharacter νP νP_inv =
      Quotient.lift νP (by rintro a b ⟨w, rfl⟩; exact νP_inv w b) :=
  rfl

theorem imPart_real : ‖(infinitesimalCharacterParts ⊥ (νT 0)).2‖ = 0 := by
  have : Complex.imCLM.comp Complex.ofRealCLM = 0 := by ext; simp
  simp [infinitesimalCharacterParts, νT, this]

theorem imPart_imaginary : ‖(infinitesimalCharacterParts ⊥ (νT 1)).2‖ ≠ 0 := by
  have hf : Complex.imCLM.comp (Complex.I • Complex.ofRealCLM) ≠ 0 := fun h => by
    simpa using congrArg (fun f : ℝ →L[ℝ] ℝ => f 1) h
  rw [norm_ne_zero_iff, infinitesimalCharacterParts, νT]
  simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Submodule.starProjection_eq_self_iff.2 (by simp)]
  simpa using hf

theorem iSup_tPart_zero :
    (⨆ (c : Fin 2 × Unit) (_ : ‖(infinitesimalCharacterParts ⊥ (νT c.1)).2‖ = 0), HT c.1 c.2) =
      ℂ ∙ Pi.single 0 1 := by
  apply le_antisymm
  · refine iSup₂_le fun c hc => ?_
    obtain ⟨i, u⟩ := c
    fin_cases i
    · exact le_rfl
    · exact absurd hc imPart_imaginary
  · exact le_iSup₂_of_le ((0 : Fin 2), ()) imPart_real le_rfl

theorem tPartSubspace_zero_eq_closure :
    tPartSubspace (fun _ => ⊥) νT HT 0 =
      Submodule.topologicalClosure (ℂ ∙ (Pi.single 0 1 : Fin 2 → ℂ)) := by
  simp only [tPartSubspace]
  rw [iSup_tPart_zero]

theorem tPartSubspace_zero : tPartSubspace (fun _ => ⊥) νT HT 0 = ℂ ∙ Pi.single 0 1 := by
  rw [tPartSubspace_zero_eq_closure]
  exact (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq

theorem tPartSubspace_neg {V Ξ R h : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V]
    [NormedAddCommGroup h] [InnerProductSpace ℝ h] [CompleteSpace h] (a : Ξ → Submodule ℝ h)
    [∀ χ, (a χ).HasOrthogonalProjection] (ν : Ξ → h →L[ℝ] ℂ) (Hcp : Ξ → R → Submodule ℂ V) :
    tPartSubspace a ν Hcp (-1) = ⊥ := by
  have : (⨆ (c : Ξ × R) (_ : ‖(infinitesimalCharacterParts (a c.1) (ν c.1)).2‖ = -1),
      Hcp c.1 c.2) = ⊥ :=
    le_bot_iff.1 (iSup₂_le fun c hc => absurd hc (by
      have := norm_nonneg (infinitesimalCharacterParts (a c.1) (ν c.1)).2; linarith))
  rw [tPartSubspace, this]
  exact (Submodule.closed_of_finiteDimensional ⊥).submodule_topologicalClosure_eq

/-- With `𝔞_{M₁} = ⊤`, the whole imaginary part is projected away. -/
theorem imPart_top (ν : ℝ →L[ℝ] ℂ) : ‖(infinitesimalCharacterParts ⊤ ν).2‖ = 0 := by
  simp [infinitesimalCharacterParts]

theorem iSup_tPart_perClass :
    (⨆ (c : Fin 2 × Unit) (_ : ‖(infinitesimalCharacterParts (aPer c.1) (νT 1)).2‖ = 0),
      HT c.1 c.2) = ℂ ∙ Pi.single 1 1 := by
  apply le_antisymm
  · refine iSup₂_le fun c hc => ?_
    obtain ⟨i, u⟩ := c
    fin_cases i
    · exact absurd hc imPart_imaginary
    · exact le_rfl
  · exact le_iSup₂_of_le ((1 : Fin 2), ()) (imPart_top _) le_rfl

/-- Per-class projection: two classes with the same imaginary character `x ↦ ix`, with
`𝔞_{M₁} = ⊥` and `⊤`. Only the second, whose imaginary part lies in its `𝔞_{M₁}`, is in
`H_{P,0}`; a single `a` gives `⊥` (`a = ⊥`) or both lines (`a = ⊤`). -/
theorem tPartSubspace_perClass : tPartSubspace aPer (fun _ => νT 1) HT 0 = ℂ ∙ Pi.single 1 1 := by
  simp only [tPartSubspace]
  rw [iSup_tPart_perClass]
  exact (Submodule.closed_of_finiteDimensional _).submodule_topologicalClosure_eq

theorem discretePart_test : discreteModel (-1) 1 = 3 / 4 := by
  simp [discreteModel, discretePart, LinearMap.trace_one]
  norm_num

theorem discretePart_nonregular : discreteModel 1 1 = 0 := by
  simp [discreteModel, discretePart]

/-- `M_P(s,0) = 2`: `1/2 · 1/2 · tr(2 · 3) = 3/2` (without `M_P(s,0)`: `3/4`). -/
theorem discretePart_intertwining : discreteModel (-1) 2 = 3 / 2 := by
  simp [discreteModel, discretePart, LinearMap.trace_one]
  norm_num

theorem fineSpectralExpansion_test : fineModel (-1) 1 1 = 3 / 4 := by
  rw [fineModel, fineSpectralExpansion, tsum_eq_single 0]
  · simp [Iclass, LinearMap.trace_one]
    norm_num
  · intro t ht
    simp [Iclass, ht]

theorem fineSpectralExpansion_leviFactor : fineModel (-1) 2 1 = 3 / 2 := by
  rw [fineModel, fineSpectralExpansion, tsum_eq_single 0]
  · simp [Iclass, LinearMap.trace_one]
    norm_num
  · intro t ht
    simp [Iclass, ht]

/-- `M_P(s,0) = 2`, `M_L = 1`: `3/2` (without `M_P(s,0)`: `3/4`). -/
theorem fineSpectralExpansion_intertwining : fineModel (-1) 1 2 = 3 / 2 := by
  rw [fineModel, fineSpectralExpansion, tsum_eq_single 0]
  · simp [Iclass, LinearMap.trace_one]
    norm_num
  · intro t ht
    simp [Iclass, ht]

/-- Degenerate: the non-regular `s = 1` (`det(s − 1) = 0`) contributes nothing. -/
theorem fineSpectralExpansion_nonregular : fineModel 1 1 1 = 0 := by
  simp [fineModel, fineSpectralExpansion]

theorem realExponent_classes :
    Setoid.kerLift (![0, 0, 1] : Fin 3 → ℝ) (Quotient.mk (Setoid.ker _) 2) = 1 ∧
      Quotient.mk (Setoid.ker (![0, 0, 1] : Fin 3 → ℝ)) 0 = Quotient.mk _ 1 ∧
      Quotient.mk (Setoid.ker (![0, 0, 1] : Fin 3 → ℝ)) 0 ≠ Quotient.mk _ 2 := by
  refine ⟨by simp, Quotient.sound (Setoid.ker_def.2 (by simp)), fun h => ?_⟩
  have := Setoid.ker_def.1 (Quotient.exact h)
  simp at this

end FineSpectralSanity

