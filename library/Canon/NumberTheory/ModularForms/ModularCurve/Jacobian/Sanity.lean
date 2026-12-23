import Canon.NumberTheory.ModularForms.ModularCurve.Jacobian
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula

open UpperHalfPlane ExtendedUpperHalfPlane CuspForm ModularCurve
open scoped MatrixGroups Real

noncomputable section

namespace ModularCurve.JacobianSanity

/-- The constant function `1`, a weight-2 cusp form for the trivial group (which has no cusps). -/
def constOne : CuspForm (⊥ : Subgroup SL(2, ℤ)) 2 where
  toFun := fun _ => 1
  slash_action_eq' γ hγ := by
    obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp hγ
    rw [Subgroup.mem_bot.mp hg, map_one, SlashAction.slash_one]
  holo' := mdifferentiable_const
  zero_at_cusps' hc := by
    exfalso
    obtain ⟨g, hg, hpar, -⟩ := hc
    obtain ⟨g', hg', rfl⟩ := Subgroup.mem_map.mp hg
    rw [Subgroup.mem_bot.mp hg', map_one] at hpar
    exact hpar.1 ⟨1, by simp⟩

/-- `1 ≠ 0` in `S₂(⊥)`. -/
private theorem constOne_ne_zero : constOne ≠ 0 := fun h =>
  one_ne_zero (DFunLike.congr_fun h UpperHalfPlane.I)

/-- The trivial orbit: the chosen representative of the class of `x` in `X_⊥` is `x`. -/
private theorem out_mk_bot (x : ExtendedUpperHalfPlane) :
    Quotient.out (CompactCurve.mk ⊥ x) = x := by
  obtain ⟨g, hg⟩ := Quotient.mk_out (s := MulAction.orbitRel (⊥ : Subgroup SL(2, ℤ))
    ExtendedUpperHalfPlane) x
  have h1 : g = 1 := Subtype.ext (Subgroup.mem_bot.mp g.2)
  rw [h1] at hg
  simp only [one_smul] at hg
  exact hg.symm

/-- For the trivial group the integral of `ω_1` along `[τ₁, τ₂]` is `2πi(τ₂ - τ₁)`: the
normalisation `ω_f = 2πi f dτ` and the orientation of the path.
Catalogue: nt-def-period-lattice. -/
theorem segmentPeriod_constOne (τ₁ τ₂ : ℍ) :
    segmentPeriod ⊥ τ₁ τ₂ constOne = 2 * π * Complex.I * ((τ₂ : ℂ) - τ₁) := by
  have h : differentialForm (⇑constOne) =
      fun _ => (2 * π * Complex.I) • ContinuousLinearMap.id ℂ ℂ := by
    funext z
    show (2 * π * Complex.I * (1 : ℂ)) • ContinuousLinearMap.id ℂ ℂ = _
    rw [mul_one]
  rw [segmentPeriod_apply, h, curveIntegral_segment_const]
  simp

/-- Reversing the segment negates the period: `∫_{τ₂}^{τ₁} ω_f = -∫_{τ₁}^{τ₂} ω_f`.
Catalogue: nt-def-period-lattice. -/
theorem segmentPeriod_symm (Γ : Subgroup SL(2, ℤ)) (τ₁ τ₂ : ℍ) :
    segmentPeriod Γ τ₂ τ₁ = -segmentPeriod Γ τ₁ τ₂ := by
  refine LinearMap.ext fun f => ?_
  rw [LinearMap.neg_apply, segmentPeriod_apply, segmentPeriod_apply, ← Path.segment_symm,
    curveIntegral_symm]

/-- The period lattice of the trivial group is `0`: only `γ = 1` has a period, and
`∫_{τ₀}^{τ₀} ω_f = 0`.
Catalogue: nt-def-period-lattice. -/
theorem periodLattice_bot : homologyPeriodLattice (⊥ : Subgroup SL(2, ℤ)) = ⊥ := by
  rw [homologyPeriodLattice, Submodule.span_eq_bot]
  rintro _ ⟨⟨τ₀, γ⟩, rfl⟩
  have h1 : γ = 1 := Subtype.ext (Subgroup.mem_bot.mp γ.2)
  refine LinearMap.ext fun f => ?_
  simp [periodMap, h1, Path.segment_same]

/-- `Λ` is the `ℤ`-span of the periods `periodMap Γ τ₀ γ` over all `τ₀ ∈ ℍ` and `γ ∈ Γ`, for every
`Γ` (not the span over `SL(2, ℤ)`, and not `0`).
Catalogue: nt-def-period-lattice. -/
theorem homologyPeriodLattice_eq_span (Γ : Subgroup SL(2, ℤ)) :
    homologyPeriodLattice Γ =
      Submodule.span ℤ (Set.range fun p : ℍ × Γ => periodMap Γ p.1 p.2) :=
  rfl

/-- Every period `∫_{τ₀}^{γτ₀} ω_f`, `γ ∈ Γ`, lies in the period lattice `Λ`.
Catalogue: nt-def-period-lattice. -/
theorem periodMap_mem_homologyPeriodLattice (Γ : Subgroup SL(2, ℤ)) (τ₀ : ℍ) (γ : Γ) :
    periodMap Γ τ₀ γ ∈ homologyPeriodLattice Γ :=
  Submodule.subset_span ⟨(τ₀, γ), rfl⟩

/-- `V → V/Λ` is injective for the trivial group. -/
private theorem mk_injective_bot (a b : Module.Dual ℂ (CuspForm (⊥ : Subgroup SL(2, ℤ)) 2))
    (h : (QuotientAddGroup.mk a : JacobianTorus ⊥) = QuotientAddGroup.mk b) : a = b := by
  rw [QuotientAddGroup.eq, Submodule.mem_toAddSubgroup, periodLattice_bot,
    Submodule.mem_bot] at h
  exact neg_add_eq_zero.mp h

/-- In `J_⊥(ℂ) = V/Λ` the class of the period `∫_{τ₁}^{τ₂} ω`, `τ₁ ≠ τ₂`, is not `0`: `V/Λ` is the
quotient by the period lattice (here `0`), not by all of `V`.
Catalogue: nt-con-jacobian-variety-of-a-modular-curve. -/
theorem mk_segmentPeriod_ne_zero_bot (τ₁ τ₂ : ℍ) (hne : τ₁ ≠ τ₂) :
    (QuotientAddGroup.mk (segmentPeriod ⊥ τ₁ τ₂) : JacobianTorus ⊥) ≠ 0 := fun h => by
  have h0 := congrArg (fun φ : Module.Dual ℂ (CuspForm (⊥ : Subgroup SL(2, ℤ)) 2) => φ constOne)
    (mk_injective_bot _ 0 h)
  rw [segmentPeriod_constOne, LinearMap.zero_apply] at h0
  refine mul_ne_zero (by simp [Real.pi_ne_zero, Complex.I_ne_zero])
    (sub_ne_zero.mpr fun h' => hne (UpperHalfPlane.ext h'.symm)) h0

/-- On `X_⊥`, `Φ_AJ(τ)(1) = ∫_{τ₀}^{τ} ω_1 = 2πi(τ - τ₀)`: the path runs from the base point to
`P`, with the normalisation `2πi`.
Catalogue: nt-def-abel-jacobi-map. -/
theorem abelJacobi_bot_constOne (τ₀ τ : ℍ)
    (φ : Module.Dual ℂ (CuspForm (⊥ : Subgroup SL(2, ℤ)) 2))
    (h : abelJacobi ⊥ τ₀ (CompactCurve.mk ⊥ (ofUpperHalfPlane τ)) = QuotientAddGroup.mk φ) :
    φ constOne = 2 * π * Complex.I * ((τ : ℂ) - τ₀) := by
  have h' := mk_injective_bot _ _ h
  rw [out_mk_bot] at h'
  rw [← h']
  exact segmentPeriod_constOne τ₀ τ

/-- On `Div(X_⊥)`, `Φ_AJ(Σ n_P P)` is the class of `Σ n_P ∫_{τ₀}^{P} ω`: the extension to divisors
is the `ℤ`-linear extension (`Finsupp.liftAddHom`) of the integral, with the multiplicities' signs.
Catalogue: nt-def-abel-jacobi-map. -/
theorem abelJacobiDivisor_bot_eq_liftAddHom (τ₀ : ℍ) (D : CompactCurve ⊥ →₀ ℤ) :
    abelJacobiDivisor ⊥ τ₀ D = QuotientAddGroup.mk (Finsupp.liftAddHom
      (fun P => zmultiplesHom _ (abelJacobiLift ⊥ τ₀ (Quotient.out P))) D) := by
  refine DFunLike.congr_fun (Finsupp.addHom_ext (f := abelJacobiDivisor ⊥ τ₀)
    (g := (QuotientAddGroup.mk' _).comp (Finsupp.liftAddHom
      fun P => zmultiplesHom _ (abelJacobiLift ⊥ τ₀ (Quotient.out P)))) fun P n => ?_) D
  rw [AddMonoidHom.comp_apply, abelJacobiDivisor, Finsupp.liftAddHom_apply_single,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, zmultiplesHom_apply, abelJacobi,
    QuotientAddGroup.mk'_apply, QuotientAddGroup.mk_zsmul]

/-- `P - Q` has degree `0` and `P` has degree `1`: `[P] - [Q] ∈ Div⁰(X_Γ)`, `[P] ∉ Div⁰(X_Γ)`.
Catalogue: nt-def-abel-jacobi-map. -/
theorem single_sub_single_mem_degreeZeroDivisors (Γ : Subgroup SL(2, ℤ))
    (P Q : CompactCurve Γ) :
    Finsupp.single P 1 - Finsupp.single Q 1 ∈ degreeZeroDivisors Γ ∧
      Finsupp.single P 1 ∉ degreeZeroDivisors Γ := by
  constructor
  · rw [degreeZeroDivisors, AddMonoidHom.mem_ker, map_sub, Finsupp.liftAddHom_apply_single,
      Finsupp.liftAddHom_apply_single, sub_self]
  · rw [degreeZeroDivisors, AddMonoidHom.mem_ker, Finsupp.liftAddHom_apply_single]
    exact one_ne_zero

/-- On `X_⊥`, `Φ_AJ([τ] - [τ'])(1) = 2πi(τ - τ')`, independently of the base point `τ₀`: the
extension to divisors is by linearity, with the multiplicities and their signs.
Catalogue: nt-def-abel-jacobi-map. -/
theorem abelJacobiDivisor_bot_constOne (τ₀ τ τ' : ℍ)
    (φ : Module.Dual ℂ (CuspForm (⊥ : Subgroup SL(2, ℤ)) 2))
    (h : abelJacobiDivisor ⊥ τ₀ (Finsupp.single (CompactCurve.mk ⊥ (ofUpperHalfPlane τ)) 1 -
      Finsupp.single (CompactCurve.mk ⊥ (ofUpperHalfPlane τ')) 1) = QuotientAddGroup.mk φ) :
    φ constOne = 2 * π * Complex.I * ((τ : ℂ) - τ') := by
  rw [map_sub, abelJacobiDivisor, Finsupp.liftAddHom_apply_single,
    Finsupp.liftAddHom_apply_single, zmultiplesHom_apply, zmultiplesHom_apply, one_zsmul,
    one_zsmul, abelJacobi, abelJacobi, ← QuotientAddGroup.mk_sub] at h
  have h' := mk_injective_bot _ _ h
  rw [out_mk_bot, out_mk_bot] at h'
  rw [← h', LinearMap.sub_apply]
  change segmentPeriod ⊥ τ₀ τ constOne - segmentPeriod ⊥ τ₀ τ' constOne = _
  rw [segmentPeriod_constOne, segmentPeriod_constOne]
  ring

/-- The integral of `ω_1` from `τ₀` to the rational cusp `r` along `[τ₀, r]` is `2πi(r - τ₀)`: the
path runs from the base point to the cusp.
Catalogue: nt-def-abel-jacobi-map. -/
theorem cuspIntegral_one_rat (τ₀ : ℍ) (r : ℚ) :
    cuspIntegral (fun _ => (1 : ℂ)) τ₀ (r : OnePoint ℚ) =
      2 * π * Complex.I * ((r : ℂ) - τ₀) := by
  have h : differentialForm (fun _ : ℍ => (1 : ℂ)) =
      fun _ => (2 * π * Complex.I) • ContinuousLinearMap.id ℂ ℂ := by
    funext z
    show (2 * π * Complex.I * (1 : ℂ)) • ContinuousLinearMap.id ℂ ℂ = _
    rw [mul_one]
  show ∫ᶜ z in Path.segment (τ₀ : ℂ) (r : ℂ), differentialForm (fun _ : ℍ => (1 : ℂ)) z = _
  rw [h, curveIntegral_segment_const]
  simp

/-- The integral of `ω_q = 2πi q dτ`, `q = e^{2πiτ}`, from `τ₀` to the cusp `∞` along the vertical
ray is `-q(τ₀)`: the ray runs upwards from the base point.
Catalogue: nt-def-abel-jacobi-map. -/
theorem cuspIntegral_exp_infty (τ₀ : ℍ) :
    cuspIntegral (fun τ => Complex.exp (2 * π * Complex.I * τ)) τ₀ OnePoint.infty =
      -Complex.exp (2 * π * Complex.I * τ₀) := by
  show ∫ t in Set.Ioi (0 : ℝ), differentialForm (fun τ => Complex.exp (2 * π * Complex.I * τ))
    (τ₀ + t * Complex.I) Complex.I = _
  have hpt : ∀ t ∈ Set.Ioi (0 : ℝ),
      differentialForm (fun τ : ℍ => Complex.exp (2 * π * Complex.I * τ)) (τ₀ + t * Complex.I)
        Complex.I = (2 * π * Complex.I * Complex.I *
        Complex.exp (2 * π * Complex.I * τ₀)) * Complex.exp ((-2 * π : ℂ) * t) := by
    intro t ht
    have him : 0 < ((τ₀ : ℂ) + t * Complex.I).im := by
      simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.I_im,
        Complex.ofReal_im, Complex.I_re, mul_zero, add_zero, mul_one]
      exact add_pos τ₀.im_pos ht
    simp only [differentialForm, ofComplex_apply_of_im_pos him, _root_.smul_apply,
      ContinuousLinearMap.id_apply, smul_eq_mul, UpperHalfPlane.coe_mk]
    rw [mul_add, Complex.exp_add]
    have : 2 * π * Complex.I * (t * Complex.I) = (-2 * π : ℂ) * t := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [this]
    ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hpt, MeasureTheory.integral_const_mul,
    integral_exp_mul_complex_Ioi (by simp [Real.pi_pos]) 0]
  field_simp
  simp

/-- A Jacobian identifies `A(ℂ)` with `V/Λ`: the isomorphism `Tgt₀(A) ≅ V` descends to an
isomorphism of groups `A(ℂ) ≅ V/Λ`.
Catalogue: nt-con-jacobian-variety-of-a-modular-curve. -/
theorem Jacobian.exists_pointsEquiv (Γ : Subgroup SL(2, ℤ)) (J : Jacobian Γ) :
    ∃ ψ : J.variety.points ≃+ JacobianTorus Γ,
      ∀ v, ψ (QuotientAddGroup.mk v) = QuotientAddGroup.mk (J.tangentEquiv v) := by
  have he : J.variety.obj.L.toAddSubgroup.map
      (J.tangentEquiv.toAddEquiv : J.variety.obj.V →+ Module.Dual ℂ (CuspForm Γ 2)) =
      (homologyPeriodLattice Γ).toAddSubgroup := by
    ext w
    simp only [AddSubgroup.mem_map, Submodule.mem_toAddSubgroup]
    refine ⟨fun ⟨v, hv, hw⟩ => hw ▸ (J.mem_periodLattice_iff v).mpr hv, fun hw => ?_⟩
    refine ⟨J.tangentEquiv.symm w, (J.mem_periodLattice_iff _).mp ?_, ?_⟩
    · simpa using hw
    · simp
  exact ⟨QuotientAddGroup.congr _ _ J.tangentEquiv.toAddEquiv he, fun v => rfl⟩

/-- The trivial group has no Jacobian: its period lattice is `0` while `V = S₂(⊥)^∨ ≠ 0`, so
`V/Λ` is not a compact torus.
Catalogue: nt-con-jacobian-variety-of-a-modular-curve. -/
theorem Jacobian.isEmpty_bot : IsEmpty (Jacobian (⊥ : Subgroup SL(2, ℤ))) := by
  refine ⟨fun J => ?_⟩
  have hL : ∀ v ∈ J.variety.obj.L, v = 0 := fun v hv => by
    have h := (J.mem_periodLattice_iff v).mpr hv
    rwa [periodLattice_bot, Submodule.mem_bot, LinearEquiv.map_eq_zero_iff] at h
  have hspan : Submodule.span ℝ (J.variety.obj.L : Set J.variety.obj.V) ≤ ⊥ :=
    Submodule.span_le.mpr fun v hv => (Submodule.mem_bot ℝ).mpr (hL v hv)
  rw [J.variety.obj.isFull.2] at hspan
  obtain ⟨φ, hφ⟩ : ∃ φ : Module.Dual ℂ (CuspForm (⊥ : Subgroup SL(2, ℤ)) 2), φ constOne ≠ 0 := by
    by_contra! h
    exact constOne_ne_zero ((Module.forall_dual_apply_eq_zero_iff ℂ constOne).mp h)
  apply hφ
  rw [← J.tangentEquiv.apply_symm_apply φ,
    (Submodule.mem_bot ℝ).mp (hspan (Submodule.mem_top (x := J.tangentEquiv.symm φ))),
    map_zero, LinearMap.zero_apply]

/-- `Γ₀(1) = SL(2, ℤ)`. -/
theorem gamma0_one_eq_top : CongruenceSubgroup.Gamma0 1 = ⊤ :=
  eq_top_iff.mpr fun _ _ => (CongruenceSubgroup.Gamma0_mem (N := 1)).mpr (Subsingleton.elim _ _)

/-- `S₂(Γ₀(1)) = 0` (Mathlib's level-one dimension formula): `X₀(1)` has genus `0`. -/
instance subsingleton_cuspForm_gamma0_one :
    Subsingleton (CuspForm (CongruenceSubgroup.Gamma0 1) 2) := by
  rw [gamma0_one_eq_top, ← MonoidHom.range_eq_map]
  exact rank_zero_iff.mp (CuspForm.rank_eq_zero_of_weight_lt_twelve (by norm_num))

/-- `V = S₂(Γ₀(1))^∨ = 0`. -/
instance subsingleton_dual_gamma0_one :
    Subsingleton (Module.Dual ℂ (CuspForm (CongruenceSubgroup.Gamma0 1) 2)) :=
  ⟨fun _ _ => LinearMap.ext fun f => by rw [Subsingleton.elim f 0, map_zero, map_zero]⟩

/-- The zero abelian variety `ℂ⁰/0`, polarized by `E = 0`. -/
abbrev zeroAbelianVariety : ComplexAbelianVariety.{0} :=
  ⟨{ V := Fin 0 → ℂ
     L := ⊥
     isFull := ⟨⟨0, Fin.elim0, linearIndependent_empty_type, by simp⟩,
       Subsingleton.elim _ _⟩ },
    ⟨0, fun _ => rfl, fun _ _ _ _ => ⟨0, by simp⟩, fun _ _ => rfl,
      fun u hu => absurd (Subsingleton.elim u 0) hu⟩⟩

/-- The degenerate Jacobian `J₀(1) = 0` of the genus-`0` curve `X₀(1)`: `S₂(Γ₀(1)) = 0`, so `V`,
`Λ` and the variety are all `0`.
Catalogue: nt-con-jacobian-variety-of-a-modular-curve. -/
def jacobianGamma0One : Jacobian (CongruenceSubgroup.Gamma0 1) where
  variety := zeroAbelianVariety
  tangentEquiv := LinearEquiv.ofSubsingleton _ _
  mem_periodLattice_iff v := by
    rw [Subsingleton.elim v 0, map_zero]
    exact ⟨fun _ => zero_mem _, fun _ => zero_mem (homologyPeriodLattice _)⟩

end ModularCurve.JacobianSanity
