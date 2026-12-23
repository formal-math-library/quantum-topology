import Canon.NumberTheory.Automorphic.JacquetLanglands.Quaternion
import Canon.NumberTheory.Automorphic.AutomorphicForm.GLTwo
import Mathlib.Analysis.Fourier.Inversion
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform

open MeasureTheory Filter QuaternionAlgebra Matrix.GeneralLinearGroup
open scoped NNReal ENNReal RestrictedProduct TensorProduct

noncomputable section

namespace AutomorphicForm.Quaternion

attribute [local instance] localUnitTopology

variable {F M : Type*} [Field F] [Ring M] [Algebra F M] {V : Type*} [DecidableEq V]
  {K : V → Type*} [∀ v, Field (K v)] [∀ v, Algebra F (K v)] [∀ v, TopologicalSpace (K v)]
  {O : ∀ v, Subring (K v)} (s : SplittingFamily F M K O) (Kst : ∀ v, Subgroup (GL (Fin 2) (K v)))
  (abv : ∀ v, AbsoluteValue (K v) ℝ) [∀ v, MeasurableSpace (K v ⊗[F] M)ˣ]

omit [∀ v, TopologicalSpace (K v)] in
/-- Against the Dirac measure `δ_h`, `ρ(f)φ(g) = φ(g ι_v(h)) f(h)`: right translation.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem localAction_dirac [∀ v, MeasurableSingletonClass (K v ⊗[F] M)ˣ] (v : V)
    (h : (K v ⊗[F] M)ˣ) (f : (K v ⊗[F] M)ˣ → ℂ) (φ : s.adeleGroup Kst abv → ℂ)
    (g : s.adeleGroup Kst abv) : localAction s Kst abv v (Measure.dirac h) f φ g =
      φ (g * RestrictedProduct.mulSingle (s.maximalCompact Kst abv) v h) * f h := by
  rw [localAction, integral_dirac]

omit [∀ v, TopologicalSpace (K v)] in
/-- The point mass at `1` with density `1` acts as the identity.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem localAction_dirac_one [∀ v, MeasurableSingletonClass (K v ⊗[F] M)ˣ] (v : V)
    (φ : s.adeleGroup Kst abv → ℂ) : localAction s Kst abv v (Measure.dirac 1) 1 φ = φ := by
  funext g
  rw [localAction_dirac, RestrictedProduct.mulSingle_one, mul_one, Pi.one_apply, mul_one]

variable {H : V → Type*} [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)]
  [∀ v, IsScalarTower ℂ (H v) (H v)] [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in cofinite, IsIdempotentElem (ε v))]

/-- The unit tensor `⊗ ε_v` fixes every continuous `φ` fixed by all the `ρ(ε_v)`.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem HeckeAction.act_tprod_ε (ρ : HeckeAction s Kst abv H ε) (φ : s.adeleGroup Kst abv → ℂ)
    (hφ : Continuous φ) (hε : ∀ v, localAction s Kst abv v (ρ.μ v) (ρ.density v (ε v)) φ = φ) :
    ρ.act (RestrictedTensorProduct.tprod ℂ ε ⟨ε, Eventually.of_forall fun _ => rfl⟩) φ = φ := by
  rw [ρ.act_tprod _ ∅ (fun _ _ => rfl) φ hφ (fun v _ => hε v), Finset.toList_empty]
  rfl

/-- `ε_v` is the normalised measure of `K'_v`: its density at `1` is `vol(K'_v)⁻¹`.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem HeckeAction.density_ε_one (ρ : HeckeAction s Kst abv H ε) (v : V) :
    ρ.density v (ε v) 1 = (((ρ.μ v (s.maximalCompact Kst abv v)).toReal : ℂ))⁻¹ := by
  rw [ρ.density_ε]
  exact Set.indicator_of_mem (one_mem (s.maximalCompact Kst abv v)) _

/-- `vol(K'_v) ≠ 0` as a complex number (`0 < μ_v(K'_v) < ∞`).
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem HeckeAction.measure_toReal_ne_zero (ρ : HeckeAction s Kst abv H ε) (v : V) :
    (((ρ.μ v (s.maximalCompact Kst abv v)).toReal : ℂ)) ≠ 0 :=
  Complex.ofReal_ne_zero.2 (ENNReal.toReal_ne_zero.2 ⟨ρ.measure_ne_zero v, ρ.measure_ne_top v⟩)

/-- `ρ(ε_v)` is the average over `K'_v`: `ρ(ε_v)φ(g) = vol(K'_v)⁻¹ ∫_{K'_v} φ(g ι_v(k)) dk`.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem HeckeAction.localAction_ε (ρ : HeckeAction s Kst abv H ε) (v : V)
    (φ : s.adeleGroup Kst abv → ℂ) (g : s.adeleGroup Kst abv) :
    localAction s Kst abv v (ρ.μ v) (ρ.density v (ε v)) φ g =
      (((ρ.μ v (s.maximalCompact Kst abv v)).toReal : ℂ))⁻¹ *
        ∫ k in (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ),
          φ (g * RestrictedProduct.mulSingle (s.maximalCompact Kst abv) v k) ∂ρ.μ v := by
  rw [localAction, ρ.density_ε, ← integral_const_mul,
    ← integral_indicator (ρ.measurableSet_maximalCompact v)]
  congr 1
  funext h
  by_cases hh : h ∈ (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ)
  · simp only [Set.indicator_of_mem hh, mul_comm]
  · simp only [Set.indicator_of_notMem hh, mul_zero]

/-- `vol(K'_v)⁻¹ ∫_{K'_v} c dk = c`.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem HeckeAction.inv_mul_setIntegral_const (ρ : HeckeAction s Kst abv H ε) (v : V) (c : ℂ) :
    (((ρ.μ v (s.maximalCompact Kst abv v)).toReal : ℂ))⁻¹ *
      ∫ _ in (s.maximalCompact Kst abv v : Set (K v ⊗[F] M)ˣ), c ∂ρ.μ v = c := by
  rw [setIntegral_const, measureReal_def, Complex.real_smul]
  exact inv_mul_cancel_left₀ (HeckeAction.measure_toReal_ne_zero s Kst abv ρ v) c

/-- `ρ(ε_v)` fixes the constants (`ε_v` is a probability measure).
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem HeckeAction.localAction_ε_const (ρ : HeckeAction s Kst abv H ε) (v : V) (c : ℂ) :
    localAction s Kst abv v (ρ.μ v) (ρ.density v (ε v)) (fun _ => c) = fun _ => c := by
  funext g
  rw [HeckeAction.localAction_ε s Kst abv ρ]
  exact HeckeAction.inv_mul_setIntegral_const s Kst abv ρ v c

/-- `ρ(⊗ ε_v)` fixes the constant `1`; in particular `ρ ≠ 0`.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem HeckeAction.act_tprod_ε_one (ρ : HeckeAction s Kst abv H ε) :
    ρ.act (RestrictedTensorProduct.tprod ℂ ε ⟨ε, Eventually.of_forall fun _ => rfl⟩)
      (fun _ => 1) = fun _ => 1 :=
  HeckeAction.act_tprod_ε s Kst abv ρ _ continuous_const fun v =>
    HeckeAction.localAction_ε_const s Kst abv ρ v 1

/-- `H'` maps constants to constants.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem HeckeAction.act_const_mem_span (ρ : HeckeAction s Kst abv H ε) (c : ℂ)
    (y : GlobalHeckeAlgebra H ε) :
    ρ.act y (fun _ => c) ∈ Submodule.span ℂ {(fun _ => 1 : s.adeleGroup Kst abv → ℂ)} := by
  have hloc : ∀ v f (b : ℂ), localAction s Kst abv v (ρ.μ v) f (fun _ => b) =
      fun _ => b * ∫ h, f h ∂ρ.μ v := fun v f b => funext fun _ => integral_const_mul b _
  have hfold : ∀ (l : List V) (x : ∀ v, H v) (b : ℂ), ∃ b', (l.map fun v =>
      localAction s Kst abv v (ρ.μ v) (ρ.density v (x v))).foldr (· ∘ ·) id (fun _ => b) =
        fun _ => b' := by
    intro l x
    induction l with
    | nil => exact fun b => ⟨b, rfl⟩
    | cons v l ih =>
      intro b
      obtain ⟨b', hb'⟩ := ih b
      exact ⟨b' * ∫ h, ρ.density v (x v) h ∂ρ.μ v, by
        simp only [List.map_cons, List.foldr_cons, Function.comp_apply, hb', hloc]⟩
  let T : (RestrictedTensorProduct.Tuple ε →₀ ℂ) →ₗ[ℂ] (s.adeleGroup Kst abv → ℂ) :=
    (LinearMap.applyₗ (fun _ => c)).comp (ρ.act.comp (RestrictedTensorProduct.relations ℂ ε).mkQ)
  suffices hT : ∀ w, T w ∈ Submodule.span ℂ {(fun _ => 1 : s.adeleGroup Kst abv → ℂ)} by
    obtain ⟨w, rfl⟩ := (RestrictedTensorProduct.relations ℂ ε).mkQ_surjective y
    exact hT w
  intro w
  induction w using Finsupp.induction_linear with
  | zero => rw [map_zero]; exact zero_mem _
  | add w w' hw hw' => rw [map_add]; exact add_mem hw hw'
  | single x b =>
    rw [← Finsupp.smul_single_one, map_smul]
    refine Submodule.smul_mem _ b ?_
    have hS := Filter.eventually_cofinite.1 x.2
    obtain ⟨b', hb'⟩ := hfold hS.toFinset.toList x.1 c
    have h := ρ.act_tprod x hS.toFinset (fun v hv => by
      simpa only [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] using hv) _ continuous_const
      (fun v _ => HeckeAction.localAction_ε_const s Kst abv ρ v c)
    change ρ.act (RestrictedTensorProduct.tprod ℂ ε x) _ ∈ _
    rw [h, hb']
    exact Submodule.mem_span_singleton.2 ⟨b', funext fun _ => mul_one b'⟩

variable (P : ∀ v, H v → Prop) (ρ : HeckeAction s Kst abv H ε)

/-- With no places (`G'_A` the trivial group) every function is an automorphic form.
Catalogue: nt-def-automorphic-form-4. -/
theorem isAutomorphicForm_of_isEmpty [IsEmpty V] (φ : s.adeleGroup Kst abv → ℂ) :
    IsAutomorphicForm s Kst abv P ρ φ := by
  have hs : Subsingleton (s.adeleGroup Kst abv) :=
    ⟨fun a b => Subtype.ext (funext fun v => isEmptyElim v)⟩
  have : Finite (s.adeleGroup Kst abv) := Finite.of_subsingleton
  exact ⟨continuous_of_const fun a b => by rw [Subsingleton.elim a b],
    fun _ γ _ g => by rw [Subsingleton.elim (γ * g) g],
    Eventually.of_forall fun _ _ _ g => by rw [Subsingleton.elim (g * _) g],
    fun _ _ => inferInstance⟩

/-- Every constant is an automorphic form, for every Hecke action `ρ`: the one-dimensional form `1`
(the Hecke spans `{ρ(ξf)c}` lie in the constants).
Catalogue: nt-def-automorphic-form-4. -/
theorem isAutomorphicForm_const (c : ℂ) : IsAutomorphicForm s Kst abv P ρ (fun _ => c) :=
  haveI : FiniteDimensional ℂ
      (Submodule.span ℂ {(fun _ => 1 : s.adeleGroup Kst abv → ℂ)}) :=
    FiniteDimensional.span_of_finite ℂ (Set.finite_singleton _)
  ⟨continuous_const, fun _ _ _ _ => rfl, Eventually.of_forall fun _ _ _ _ => rfl,
    fun ξ _ => Submodule.finiteDimensional_of_le (Submodule.span_le.2 (by
      rintro _ ⟨f, rfl⟩
      exact HeckeAction.act_const_mem_span s Kst abv ρ c (ξ * f)) :
        _ ≤ Submodule.span ℂ {(fun _ => 1 : s.adeleGroup Kst abv → ℂ)})⟩

/-- An automorphic form is fixed by `ρ(ε_v)` for almost all `v`, so `ρ(ξf)φ` is pinned.
Catalogue: nt-def-automorphic-form-4. -/
theorem IsAutomorphicForm.eventually_localAction_ε {φ : s.adeleGroup Kst abv → ℂ}
    (hφ : IsAutomorphicForm s Kst abv P ρ φ) :
    ∀ᶠ v in cofinite, localAction s Kst abv v (ρ.μ v) (ρ.density v (ε v)) φ = φ :=
  hφ.eventually_mul_mulSingle.mono fun v hv => funext fun g => by
    rw [HeckeAction.localAction_ε s Kst abv ρ,
      setIntegral_congr_fun (ρ.measurableSet_maximalCompact v) (fun k hk => hv k hk g)]
    exact HeckeAction.inv_mul_setIntegral_const s Kst abv ρ v (φ g)

/-- A function moved on the left by a rational element `γ` (`γ_v = 1 ⊗ x`) is not automorphic.
Catalogue: nt-def-automorphic-form-4. -/
theorem not_isAutomorphicForm_of_rational (φ : s.adeleGroup Kst abv → ℂ) (x : Mˣ)
    (γ : s.adeleGroup Kst abv) (hγ : ∀ v, γ v =
      Units.map (Algebra.TensorProduct.includeRight : M →ₐ[F] K v ⊗[F] M).toMonoidHom x)
    (g : s.adeleGroup Kst abv) (hg : φ (γ * g) ≠ φ g) : ¬ IsAutomorphicForm s Kst abv P ρ φ :=
  fun h => hg (h.map_rational_mul x γ hγ g)

/-- A discontinuous function is not automorphic.
Catalogue: nt-def-automorphic-form-4. -/
theorem not_isAutomorphicForm_of_not_continuous (φ : s.adeleGroup Kst abv → ℂ)
    (hφ : ¬ Continuous φ) : ¬ IsAutomorphicForm s Kst abv P ρ φ :=
  fun h => hφ h.continuous

/-- With no places, `A'` is the space of all functions on `G'_A`.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem automorphicForms_eq_top_of_isEmpty [IsEmpty V] : automorphicForms s Kst abv P ρ = ⊤ :=
  eq_top_iff.2 fun φ _ => isAutomorphicForm_of_isEmpty s Kst abv P ρ φ

/-- A member of `A'` has finite-dimensional `{ρ(ξf)φ}` for every elementary idempotent `ξ`.
Catalogue: nt-con-space-of-automorphic-forms-2. -/
theorem finiteDimensional_of_mem_automorphicForms {φ : s.adeleGroup Kst abv → ℂ}
    (hφ : φ ∈ automorphicForms s Kst abv P ρ) (ξ : GlobalHeckeAlgebra H ε)
    (hξ : GlobalHeckeAlgebra.IsElementaryIdempotent P ξ) :
    FiniteDimensional ℂ (Submodule.span ℂ (Set.range fun f => ρ.act (ξ * f) φ)) :=
  (show IsAutomorphicForm s Kst abv P ρ φ from hφ).finiteDimensional_hecke ξ hξ

/-- `A'(η)` consists of automorphic forms.
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
theorem centralCharEigenspace_le (η : Subgroup.center (s.adeleGroup Kst abv) →* ℂˣ) :
    centralCharEigenspace s Kst abv P ρ η ≤ automorphicForms s Kst abv P ρ :=
  inf_le_left

/-- A member of `A'(η)` satisfies `φ(ag) = η(a)φ(g)` for central `a`.
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
theorem map_center_mul (η : Subgroup.center (s.adeleGroup Kst abv) →* ℂˣ)
    {φ : s.adeleGroup Kst abv → ℂ} (hφ : φ ∈ centralCharEigenspace s Kst abv P ρ η)
    (a : Subgroup.center (s.adeleGroup Kst abv)) (g : s.adeleGroup Kst abv) :
    φ (↑a * g) = η a * φ g :=
  hφ.2 a g

/-- With no places (`Z'_A = 1`), `A'(η)` is the space of all functions.
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
theorem centralCharEigenspace_eq_top_of_isEmpty [IsEmpty V]
    (η : Subgroup.center (s.adeleGroup Kst abv) →* ℂˣ) :
    centralCharEigenspace s Kst abv P ρ η = ⊤ :=
  eq_top_iff.2 fun φ _ => ⟨isAutomorphicForm_of_isEmpty s Kst abv P ρ φ, fun a g => by
    have ha : a = 1 := Subtype.ext (Subtype.ext (funext fun v => isEmptyElim v))
    subst ha
    simp only [OneMemClass.coe_one, one_mul, map_one, Units.val_one]⟩

omit [DecidableEq V] [∀ v, TopologicalSpace (K v)] [∀ v, MeasurableSpace (K v ⊗[F] M)ˣ] in
/-- A function with `φ(γg) = φ(g) = u⁻¹φ(γg)`, `u ≠ 1`, vanishes.
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
theorem eq_zero_of_map_mul_eq {φ : s.adeleGroup Kst abv → ℂ} {u : ℂˣ} (hu : u ≠ 1)
    {γ : s.adeleGroup Kst abv} (h₁ : ∀ g, φ (γ * g) = φ g) (h₂ : ∀ g, φ (γ * g) = u * φ g) :
    φ = 0 := funext fun g => by
  have hu' : (u : ℂ) - 1 ≠ 0 := sub_ne_zero.2 fun h => hu (Units.val_eq_one.1 h)
  have h : ((u : ℂ) - 1) * φ g = 0 := by rw [sub_mul, ← h₂, h₁, one_mul, sub_self]
  exact (mul_eq_zero.1 h).resolve_left hu'

/-- `A'(η) = 0` unless `η` is trivial on the rational central points `a` (`a_v = 1 ⊗ x`).
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
theorem centralCharEigenspace_eq_bot_of_rational
    (η : Subgroup.center (s.adeleGroup Kst abv) →* ℂˣ) (x : Mˣ)
    (a : Subgroup.center (s.adeleGroup Kst abv)) (ha : ∀ v, (a : s.adeleGroup Kst abv) v =
      Units.map (Algebra.TensorProduct.includeRight : M →ₐ[F] K v ⊗[F] M).toMonoidHom x)
    (hη : η a ≠ 1) : centralCharEigenspace s Kst abv P ρ η = ⊥ :=
  (Submodule.eq_bot_iff _).2 fun _ hφ =>
    eq_zero_of_map_mul_eq s Kst abv hη (hφ.1.map_rational_mul x a ha) (hφ.2 a)

/-- `A'(η)` for `η` on the idèles is `0` unless `η` is trivial on the rational scalars `F^×`.
Catalogue: nt-con-central-quasi-character-eigenspace-a-of-automorphic-forms-on. -/
theorem centralCharEigenspaceIdele_eq_bot_of_rational
    (hO : ∀ᶠ v in cofinite, ∀ a ∈ (Submonoid.ofClass (O v)).units,
      Units.map (algebraMap (K v) (K v ⊗[F] M)).toMonoidHom a ∈ s.maximalCompact Kst abv v)
    (η : Πʳ v, [(K v)ˣ, (Submonoid.ofClass (O v)).units] →* ℂˣ) (x : Fˣ)
    (a : Πʳ v, [(K v)ˣ, (Submonoid.ofClass (O v)).units])
    (ha : ∀ v, a v = Units.map (algebraMap F (K v)).toMonoidHom x) (hη : η a ≠ 1) :
    centralCharEigenspaceIdele s Kst abv P ρ hO η = ⊥ := by
  have hγ : ∀ v, (scalarIdele s Kst abv hO a : s.adeleGroup Kst abv) v =
      Units.map (Algebra.TensorProduct.includeRight : M →ₐ[F] K v ⊗[F] M).toMonoidHom
        (Units.map (algebraMap F M).toMonoidHom x) := fun v => Units.ext <| by
    change algebraMap (K v) (K v ⊗[F] M) (a v : K v) = _
    rw [ha v]
    change algebraMap (K v) (K v ⊗[F] M) (algebraMap F (K v) x) =
      Algebra.TensorProduct.includeRight (algebraMap F M x)
    rw [← IsScalarTower.algebraMap_apply, AlgHom.commutes]
  exact (Submodule.eq_bot_iff _).2 fun _ hφ =>
    eq_zero_of_map_mul_eq s Kst abv hη (hφ.1.map_rational_mul _ _ hγ) (hφ.2 a)

omit [∀ v, TopologicalSpace (K v)] in
/-- The Hecke eigenvalue of an eigenfunction `ρ(f)φ = cφ`, `φ ≠ 0`, is `c`.
Catalogue: nt-def-hecke-eigenvalue. -/
theorem heckeEigenvalue_of_eigen (v : V) (μ : Measure (K v ⊗[F] M)ˣ) (f : (K v ⊗[F] M)ˣ → ℂ)
    {φ : s.adeleGroup Kst abv → ℂ} (c : ℂ) (hc : ∀ g, localAction s Kst abv v μ f φ g = c * φ g)
    (hφ : ∃ g, φ g ≠ 0) : heckeEigenvalue s Kst abv v μ f φ = c := by
  simp only [heckeEigenvalue, dif_pos hφ, hc]
  rw [mul_left_comm, inv_mul_cancel₀ hφ.choose_spec, mul_one]

omit [∀ v, TopologicalSpace (K v)] in
/-- The Hecke eigenvalue of `φ = 0` is `0`.
Catalogue: nt-def-hecke-eigenvalue. -/
theorem heckeEigenvalue_zero (v : V) (μ : Measure (K v ⊗[F] M)ˣ) (f : (K v ⊗[F] M)ˣ → ℂ) :
    heckeEigenvalue s Kst abv v μ f 0 = 0 := by
  rw [heckeEigenvalue, dif_neg fun h => h.elim fun _ hg => hg rfl]

end AutomorphicForm.Quaternion

namespace AutomorphicForm.GLTwo

variable (F : Type*) {A : Type*} [Field F] [CommRing A] [Algebra F A] [MeasurableSpace A]
  (dx : Measure (A ⧸ (algebraMap F A).range.toAddSubgroup))

/-- A cuspidal `φ` has vanishing constant term.
Catalogue: nt-def-constant-term-of-an-automorphic-form. -/
theorem constantTerm_eq_zero_of_mem_cuspidal {φ : GL (Fin 2) A → ℂ} (hφ : φ ∈ cuspidal F dx) :
    constantTerm F dx φ = 0 := by
  funext g
  simp only [constantTerm, (hφ g).2, mul_zero, Pi.zero_apply]

/-- Test, converse: for `0 < dx(F\A) < ∞`, a `φ` with integrable unipotent integrals and
`φ₀ = 0` is cuspidal.
Catalogue: nt-def-constant-term-of-an-automorphic-form. -/
theorem mem_cuspidal_of_constantTerm_eq_zero [IsFiniteMeasure dx] [NeZero dx]
    {φ : GL (Fin 2) A → ℂ}
    (hint : ∀ g, Integrable (fun x : A ⧸ (algebraMap F A).range.toAddSubgroup =>
      φ (upperRightHom (Quotient.out x) * g)) dx) (h0 : constantTerm F dx φ = 0) :
    φ ∈ cuspidal F dx := by
  have hne : ((dx Set.univ).toReal : ℂ)⁻¹ ≠ 0 := inv_ne_zero (Complex.ofReal_ne_zero.2
    (ENNReal.toReal_ne_zero.2 ⟨Measure.measure_univ_ne_zero.2 (NeZero.ne dx), measure_ne_top dx _⟩))
  show ∀ g, _
  intro g
  refine ⟨hint g, ?_⟩
  have h := congrFun h0 g
  simp only [constantTerm, Pi.zero_apply] at h
  exact (mul_eq_zero.1 h).resolve_left hne

/-- Normalisation: for `0 < dx(F\A) < ∞`, a left `N_A`-invariant `φ` is its own constant term.
Catalogue: nt-def-constant-term-of-an-automorphic-form. -/
theorem constantTerm_eq_self_of_invariant [IsFiniteMeasure dx] [NeZero dx] {φ : GL (Fin 2) A → ℂ}
    (hφ : ∀ (a : A) g, φ (upperRightHom a * g) = φ g) : constantTerm F dx φ = φ := by
  have hne : ((dx Set.univ).toReal : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
    (ENNReal.toReal_ne_zero.2 ⟨Measure.measure_univ_ne_zero.2 (NeZero.ne dx), measure_ne_top dx _⟩)
  funext g
  simp only [constantTerm, hφ, integral_const, Complex.real_smul, Measure.real]
  exact inv_mul_cancel_left₀ hne _

end AutomorphicForm.GLTwo

namespace MeasureTheory.Measure

/-- Agreement with Canon's `Measure.IsSelfDual` (`Automorphic.Adelic.Basic`): for `A = L` and
`τ = id`, `IsSelfDualFor` is `IsSelfDual` for `ψ` on a Haar measure.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem isSelfDualFor_id_iff {L : Type*} [Field L] [TopologicalSpace L] [MeasurableSpace L]
    (ψ : AddChar L Circle) (μ : Measure L) :
    μ.IsSelfDualFor ψ LinearMap.id ↔ μ.IsAddHaarMeasure ∧ μ.IsSelfDual fun x => ψ x :=
  Iff.rfl

/-- Fourier inversion at `0` for Lebesgue measure on `ℝ` and `x ↦ e^{2πixy}`.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem integral_fourierChar_real {f : ℝ → ℂ} (hc : Continuous f) (hi : Integrable f)
    (hG : Integrable fun x : ℝ => ∫ y : ℝ,
      (Real.fourierChar ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (x * y)) : ℂ) * f y) :
    ∫ x : ℝ, ∫ y : ℝ, (Real.fourierChar ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (x * y)) : ℂ) * f y =
      f 0 := by
  have hG' : (fun x : ℝ => ∫ y : ℝ,
      (Real.fourierChar ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (x * y)) : ℂ) * f y) =
      FourierTransformInv.fourierInv f := by
    ext x
    rw [Real.fourierInv_eq]
    congr 1
  rw [hG'] at hG ⊢
  have hF : Integrable (FourierTransform.fourier f) := by
    have : FourierTransform.fourier f = fun x => FourierTransformInv.fourierInv f (-x) := by
      ext x
      rw [Real.fourierInv_eq_fourier_neg, neg_neg]
    rw [this]
    exact hG.comp_neg
  have h0 := hi.fourier_fourierInv_eq hF hc.continuousAt (v := 0)
  rw [← h0, Real.fourier_real_eq]
  simp only [mul_zero, neg_zero, AddChar.map_zero_eq_one, one_smul]

/-- Lebesgue measure on `ℝ` is self-dual for `ψ = e^{2πix}` and `τ = id`.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem isSelfDualFor_volume_real :
    (volume : Measure ℝ).IsSelfDualFor Real.fourierChar (LinearMap.id : ℝ →ₗ[ℝ] ℝ) :=
  ⟨inferInstance, fun _ hc hi hG => integral_fourierChar_real hc hi hG⟩

/-- `2 dx` on `ℝ` is not self-dual: the Gaussian `e^{-πx²}` gives `4 = 1`.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem not_isSelfDualFor_two_smul_volume_real :
    ¬ ((2 : ℝ≥0) • volume : Measure ℝ).IsSelfDualFor Real.fourierChar
      (LinearMap.id : ℝ →ₗ[ℝ] ℝ) := fun h => by
  set f : ℝ → ℂ := fun x => Complex.exp (-Real.pi * 1 * x ^ 2) with hf
  have hb : (0 : ℝ) < (1 : ℂ).re := by norm_num
  have hfi : Integrable f := by
    simpa only [hf, mul_one, neg_mul] using integrable_cexp_neg_mul_sq (b := (Real.pi : ℂ))
      (by simp only [Complex.ofReal_re, Real.pi_pos])
  have hfc : Continuous f := by fun_prop
  have hFf : FourierTransform.fourier f = f := by
    rw [hf, fourier_gaussian_pi hb]
    funext t
    simp only [one_div, Complex.one_cpow, ne_eq, one_ne_zero, not_false_eq_true, div_self,
      div_one, neg_mul, one_mul, mul_one]
  have hG : (fun x : ℝ => ∫ y : ℝ,
      (Real.fourierChar ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (x * y)) : ℂ) * f y) = f := by
    funext x
    have h1 : FourierTransform.fourier f (-x) = f (-x) := by rw [hFf]
    rw [Real.fourier_real_eq] at h1
    have h2 : f (-x) = f x := by
      simp only [hf, mul_one, neg_mul, Complex.ofReal_neg, even_two, Even.neg_pow]
    rw [← h2, ← h1]
    congr 1
    funext y
    rw [Circle.smul_def, smul_eq_mul, LinearMap.id_apply, mul_neg, neg_neg, mul_comm x y]
  have hfi2 : Integrable f ((2 : ℝ≥0) • volume) := hfi.smul_measure_nnreal
  have hG2 : (fun x : ℝ => ∫ y : ℝ,
      (Real.fourierChar ((LinearMap.id : ℝ →ₗ[ℝ] ℝ) (x * y)) : ℂ) * f y
        ∂((2 : ℝ≥0) • volume)) = fun x => (2 : ℝ≥0) • f x := by
    funext x
    rw [integral_smul_nnreal_measure]
    exact congrArg _ (congrFun hG x)
  have h0 : f 0 = 1 := by
    simp only [hf, mul_one, neg_mul, Complex.ofReal_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, neg_zero, Complex.exp_zero]
  have hint : ∫ y : ℝ, f y = 1 := by
    have := congrFun hG 0
    simp only [zero_mul, map_zero, AddChar.map_zero_eq_one, Circle.coe_one, one_mul] at this
    rw [this, h0]
  have h2 := h.2 f hfc hfi2 (by
    rw [hG2]
    simp only [NNReal.smul_def]
    exact hfi2.smul ((2 : ℝ≥0) : ℝ))
  rw [hG2, integral_smul_nnreal_measure] at h2
  simp only [NNReal.smul_def] at h2
  rw [integral_smul, hint, h0] at h2
  norm_num [Complex.real_smul] at h2

/-- The Dirac mass at `0` on `ℝ` is not self-dual (it is not a Haar measure), although it satisfies
Fourier inversion at `0` for every `ψ`.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem not_isSelfDualFor_dirac_real (ψ : AddChar ℝ Circle) (τ : ℝ →ₗ[ℝ] ℝ) :
    ¬ (dirac (0 : ℝ)).IsSelfDualFor ψ τ := fun h => by
  have := h.1
  exact IsOpen.measure_ne_zero (dirac (0 : ℝ)) isOpen_Ioo (Set.nonempty_Ioo.2 one_lt_two)
    (by simp only [measurableSet_Ioo, dirac_apply', Set.mem_Ioo, Nat.ofNat_pos, and_true, not_lt,
      zero_le_one, Set.indicator_of_notMem])

variable {L : Type*} [Field L]

/-- `c δ₀` on the zero ring is a Haar measure for `c ≠ 0`.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem isAddHaarMeasure_smul_dirac_punit {c : ℝ≥0} (hc : c ≠ 0) :
    (c • dirac (0 : PUnit.{1})).IsAddHaarMeasure := by
  have : (dirac (0 : PUnit.{1})).IsAddHaarMeasure :=
    { lt_top_of_isCompact := fun _ _ => measure_lt_top _ _
      map_add_left_eq_self := fun a => by
        rw [show (a + ·) = id from funext fun x => Subsingleton.elim _ _, Measure.map_id]
      open_pos := fun U _ hU => by
        obtain ⟨x, hx⟩ := hU
        rw [Subsingleton.elim x 0] at hx
        simp only [PUnit.zero_eq, MeasurableSpace.measurableSet_top, dirac_apply', hx,
          Set.indicator_of_mem, Pi.one_apply, ne_eq, one_ne_zero, not_false_eq_true] }
  exact IsAddHaarMeasure.nnreal_smul _ hc

/-- On the zero ring, `c δ₀` is self-dual (for any `ψ`, `τ`) exactly when `c = 1`.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem isSelfDualFor_smul_dirac_iff (ψ : AddChar L Circle) (τ : PUnit.{1} →ₗ[L] L) (c : ℝ≥0) :
    (c • dirac (0 : PUnit.{1})).IsSelfDualFor ψ τ ↔ c = 1 := by
  have hτ : ∀ z, τ z = 0 := fun z => by rw [Subsingleton.elim z 0, map_zero]
  constructor
  · intro h
    have h1 := h.2 (fun _ => 1) continuous_const Integrable.of_finite Integrable.of_finite
    simp only [hτ, AddChar.map_zero_eq_one, Circle.coe_one, integral_smul_nnreal_measure,
      integral_dirac, NNReal.smul_def, Complex.real_smul, mul_one] at h1
    have h2 : (c : ℝ) * c = 1 := by exact_mod_cast h1
    exact NNReal.eq (by rw [NNReal.coe_one]; nlinarith [NNReal.coe_nonneg c])
  · rintro rfl
    refine ⟨isAddHaarMeasure_smul_dirac_punit one_ne_zero, fun f _ _ _ => ?_⟩
    simp only [one_smul, hτ, AddChar.map_zero_eq_one, Circle.coe_one, one_mul, integral_dirac]

/-- The Dirac measure on the zero ring is self-dual.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem isSelfDualFor_dirac_punit (ψ : AddChar L Circle) (τ : PUnit.{1} →ₗ[L] L) :
    (dirac (0 : PUnit.{1})).IsSelfDualFor ψ τ := by
  have := (isSelfDualFor_smul_dirac_iff ψ τ 1).2 rfl
  rwa [one_smul] at this

/-- `2 δ₀` on the zero ring is not self-dual.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem not_isSelfDualFor_two_smul_dirac (ψ : AddChar L Circle) (τ : PUnit.{1} →ₗ[L] L) :
    ¬ ((2 : ℝ≥0) • dirac (0 : PUnit.{1})).IsSelfDualFor ψ τ := fun h => by
  have := (isSelfDualFor_smul_dirac_iff ψ τ 2).1 h
  norm_num at this

/-- The zero measure is not self-dual.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem not_isSelfDualFor_zero {A : Type*} [Ring A] [Algebra L A] [TopologicalSpace A]
    [MeasurableSpace A] (ψ : AddChar L Circle) (τ : A →ₗ[L] L) :
    ¬ (0 : Measure A).IsSelfDualFor ψ τ := fun h => by
  have := h.2 (fun _ => 1) continuous_const integrable_zero_measure integrable_zero_measure
  simp only [integral_zero_measure, zero_ne_one] at this

/-- No positive multiple of the zero measure is self-dual, so `n(0) = 0`.
Catalogue: nt-con-the-normalising-constant-n-bf-making-e-self-dual. -/
theorem selfDualConstant_zero {A : Type*} [Ring A] [Algebra L A] [TopologicalSpace A]
    [MeasurableSpace A] (ψ : AddChar L Circle) (τ : A →ₗ[L] L) :
    selfDualConstant ψ τ (0 : Measure A) = 0 := by
  rw [selfDualConstant, dif_neg]
  rintro ⟨c, _, hc⟩
  rw [smul_zero] at hc
  exact not_isSelfDualFor_zero ψ τ hc

/-- On the zero ring, `n(4 δ₀) = 1/4`: `n μ`, not `μ / n`, is self-dual.
Catalogue: nt-con-the-normalising-constant-n-bf-making-e-self-dual. -/
theorem selfDualConstant_four_smul_dirac (ψ : AddChar L Circle) (τ : PUnit.{1} →ₗ[L] L) :
    selfDualConstant ψ τ ((4 : ℝ≥0) • dirac (0 : PUnit.{1})) = 1 / 4 := by
  have hex : ∃ c : ℝ≥0, 0 < c ∧ (c • (4 : ℝ≥0) • dirac (0 : PUnit.{1})).IsSelfDualFor ψ τ :=
    ⟨1 / 4, by norm_num, by rw [smul_smul, isSelfDualFor_smul_dirac_iff]; norm_num⟩
  simp only [selfDualConstant, dif_pos hex]
  have h := hex.choose_spec.2
  rw [smul_smul, isSelfDualFor_smul_dirac_iff] at h
  exact eq_div_of_mul_eq (by norm_num) h

variable {A : Type*} [Ring A] [TopologicalSpace A] [MeasurableSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [ContinuousConstSMul Aˣ A]

/-- For `dx = δ_u`, `u` a unit, `d^×x(Aˣ) = |u|_A⁻¹`.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem unitsMeasure_dirac [MeasurableSingletonClass Aˣ]
    (hA : MeasurableEmbedding (Units.val : Aˣ → A)) (u : Aˣ) :
    unitsMeasure (dirac (u : A)) Set.univ = ((distribHaarChar A u : ℝ≥0∞))⁻¹ := by
  rw [unitsMeasure, ← Measure.map_dirac' hA.measurable u, hA.comap_map,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ, lintegral_dirac]

/-- `d^×x = 0` for `dx = 0`.
Catalogue: nt-con-self-dual-haar-measures-dx-dx-on-m-m-and-the-induced-tamagaw. -/
theorem unitsMeasure_zero : unitsMeasure (0 : Measure A) = 0 := by
  simp only [unitsMeasure, comap_zero, withDensity_zero_left]

end MeasureTheory.Measure
