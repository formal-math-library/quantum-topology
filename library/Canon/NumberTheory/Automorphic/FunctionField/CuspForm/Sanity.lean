import Canon.NumberTheory.Automorphic.FunctionField.CuspForm

open Matrix Filter Topology MeasureTheory FunctionField
open Rat.AdelicGL2 (casimirOperator maximalCompact cuspForms)
open TannakaDuality.FiniteGroup (rightRegular)
open scoped Pointwise

noncomputable section

namespace CuspFormSanity

/-- Translating the indicator of `σ` on the right by `σ` gives value `1` at the identity. -/
theorem rightTranslation_indicator (σ : Equiv.Perm (Fin 3)) :
    rightRegular (k := ℂ) σ (fun x => if x = σ then 1 else 0) 1 = 1 := by
  simp [rightRegular]

/-- Right, not left, translation: for the non-commuting transpositions `σ = (0 1)`,
`τ = (1 2)`, `(σ · f)(τ) = f(τσ)`. At `τ` the translate of the indicator of `τσ` is `1` and
that of the indicator of `στ` (the left translate's point) is `0`. -/
theorem rightTranslation_ne_leftTranslation :
    rightRegular (k := ℂ) (Equiv.swap (0 : Fin 3) 1)
        (fun x => if x = Equiv.swap 1 2 * Equiv.swap 0 1 then 1 else 0) (Equiv.swap 1 2) = 1 ∧
      rightRegular (k := ℂ) (Equiv.swap (0 : Fin 3) 1)
        (fun x => if x = Equiv.swap 0 1 * Equiv.swap 1 2 then 1 else 0) (Equiv.swap 1 2) = 0 := by
  refine ⟨by simp, ?_⟩
  rw [TannakaDuality.FiniteGroup.rightRegular_apply, if_neg (by decide)]

/-- Constant functions are smooth on `GL_2(ℚ)\GL_2(A)`. -/
theorem const_mem_smoothFunctions (c : ℂ) :
    (fun _ => c) ∈ (Rat.AdelicGL2.smoothFunctions : Submodule ℂ (GL (Fin 2) ℝ ×
      GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing ℤ ℚ) → ℂ)) :=
  Submodule.mem_inf.2 ⟨fun _ _ => by simp, fun _ => IsLocallyConstant.const c,
    fun _ => ⟨fun _ => c, contDiffOn_const, fun _ => rfl⟩⟩

/-- The archimedean matrix coefficient `g ↦ g_∞[0,0]` is not left `GL_2(ℚ)`-invariant
(translate by the scalar `2`), hence not a function on `GL_2(ℚ)\GL_2(A)`. -/
theorem coeff_not_mem_smoothFunctions :
    (fun g : GL (Fin 2) ℝ × GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing ℤ ℚ) =>
      ((g.1 0 0 : ℝ) : ℂ)) ∉ Rat.AdelicGL2.smoothFunctions := by
  intro h
  have h1 : ∀ (γ : GL (Fin 2) ℚ) g, ((((Rat.AdelicGL2.diag γ * g).1 0 0 : ℝ)) : ℂ) =
      (1 : GL (Fin 2) ℚ → ℂ) γ * ((g.1 0 0 : ℝ) : ℂ) := (Submodule.mem_inf.1 h).1
  have := h1 (GeneralLinearGroup.scalar (Fin 2) (Units.mk0 2 two_ne_zero)) 1
  norm_num [Rat.AdelicGL2.diag, GeneralLinearGroup.map, GeneralLinearGroup.scalar] at this

/-- Frenkel's Casimir `C` acts on the matrix coefficient `m ↦ m[0,0]` by `3/4` (on the standard
representation `Ω = H²/2 + EF + FE` is `3/2`, and `C = Ω/2`). -/
theorem casimirOperator_coeff (m : Fin 2 → Fin 2 → ℝ) (hm : (of m).det ≠ 0) :
    casimirOperator (fun m => ((m 0 0 : ℝ) : ℂ)) m = 3 / 4 * ((m 0 0 : ℝ) : ℂ) := by
  let L : (Fin 2 → Fin 2 → ℝ) →L[ℝ] ℂ := Complex.ofRealCLM.comp
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => Fin 2 → ℝ) 0))
  have hU : IsOpen {m : Fin 2 → Fin 2 → ℝ | (of m).det ≠ 0} := by
    simp only [det_fin_two, of_apply]; exact isOpen_ne_fun (by fun_prop) continuous_const
  have h1 : fderivWithin ℝ (⇑L) {m | (of m).det ≠ 0} m = L := by
    rw [fderivWithin_of_isOpen hU hm, L.fderiv]
  have h2 : iteratedFDerivWithin ℝ 2 (⇑L) {m | (of m).det ≠ 0} m = 0 := by
    rw [iteratedFDerivWithin_of_isOpen 2 hU hm]
    ext v
    rw [iteratedFDeriv_two_apply, show fderiv ℝ (⇑L) = fun _ => L from funext fun _ => L.fderiv]
    simp
  show casimirOperator (⇑L) m = _
  simp only [casimirOperator, h1, h2, _root_.zero_apply, zero_add]
  simp [L, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The reflection `diag(1, -1)` (in `O(2)`, not `SO(2)`) with trivial finite part lies in `K`. -/
theorem reflection_mem_maximalCompact :
    ((⟨!![1, 0; 0, -1], !![1, 0; 0, -1], by simp [one_fin_two], by simp [one_fin_two]⟩,
      1) : GL (Fin 2) ℝ × GL (Fin 2) (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)) ∈
      maximalCompact := by
  refine ⟨?_, fun i j v => ?_⟩
  · rw [mem_orthogonalGroup_iff]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mul_apply, Fin.sum_univ_two]
  simp only [inv_one, Units.val_one, and_self]
  by_cases h : i = j
  · subst h; rw [one_apply_eq]; exact one_mem _
  · rw [one_apply_ne h]; exact zero_mem _

/-- The constant function `1` is not a cusp form: its constant term is `1`. -/
theorem one_not_mem_cuspForms (χ) (ρ : ℂ) : (fun _ => (1 : ℂ)) ∉ cuspForms χ ρ := by
  intro h
  have h' := ((Submodule.mem_inf.1 h).2.2.2 1 1).2
  have : Tendsto (fun T : ℝ => ((T⁻¹ : ℝ) : ℂ) * ∫ _ in (0)..T, (1 : ℂ)) atTop
      (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with T hT
    simp [intervalIntegral.integral_const, hT.ne']
  exact one_ne_zero (tendsto_nhds_unique this h')

/-- If `χ` is nontrivial on a rational scalar `q`, then `C_{χ,ρ} = 0`: left
`GL_2(ℚ)`-invariance forces `χ(q) f = f`. -/
theorem cuspForms_eq_bot (χ) (ρ : ℂ) (q : ℚˣ)
    (hq : χ (Units.map (algebraMap ℚ ℝ).toMonoidHom q,
      Units.map (algebraMap ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)).toMonoidHom q) ≠ 1) :
    cuspForms χ ρ = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 fun f hf => funext fun g => ?_
  simp only [cuspForms, Rat.AdelicGL2.smoothFunctions, Submodule.mem_inf] at hf
  obtain ⟨⟨⟨⟨h1, -⟩, -⟩, h2⟩, -⟩ := hf
  set z := (Units.map (algebraMap ℚ ℝ).toMonoidHom q,
    Units.map (algebraMap ℚ (IsDedekindDomain.FiniteAdeleRing ℤ ℚ)).toMonoidHom q)
  have hmap : ∀ {S : Type} [CommRing S] (φ : ℚ →+* S), GeneralLinearGroup.map φ
      (GeneralLinearGroup.scalar (Fin 2) q) =
        GeneralLinearGroup.scalar (Fin 2) (Units.map φ.toMonoidHom q) := by
    intro S _ φ
    refine Units.ext (Matrix.ext fun i j => ?_)
    by_cases h : i = j <;> simp [GeneralLinearGroup.map, GeneralLinearGroup.scalar, h]
  have hd : Rat.AdelicGL2.diag (GeneralLinearGroup.scalar (Fin 2) q) =
      (GeneralLinearGroup.scalar (Fin 2) z.1, GeneralLinearGroup.scalar (Fin 2) z.2) :=
    Prod.ext (hmap _) (hmap _)
  have key : f g = (χ z : ℂ) * f g :=
    calc f g = f (Rat.AdelicGL2.diag (GeneralLinearGroup.scalar (Fin 2) q) * g) := by
          simpa using (h1 _ g).symm
      _ = (χ z : ℂ) * f g := by rw [hd]; exact h2 z g
  have : (1 - (χ z : ℂ)) * f g = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hq (Units.ext h.symm))

/-- The zero cusp form vanishes at every cusp but is not normalised (`a_1 = 0 ≠ 1`). -/
theorem zero_not_isNormalized (N : ℕ) (k : ℤ) :
    ¬(0 : CuspForm (CongruenceSubgroup.Gamma0 N) k).IsNormalized := by
  simp [CuspForm.IsNormalized, UpperHalfPlane.qExpansion_zero]

/-- Doubling a normalised cusp form gives `a_1 = 2`: normalisation is `a_1 = 1`, not `a_1 ≠ 0`. -/
theorem not_isNormalized_two_smul {N : ℕ} {k : ℤ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (hf : f.IsNormalized) : ¬((2 : ℂ) • f).IsNormalized := by
  have hΓ : (1 : ℝ) ∈
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp
  unfold CuspForm.IsNormalized at *
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ, PowerSeries.coeff_smul, hf]
  norm_num

/-- A cusp form with `a_1 ≠ 0` becomes normalised after dividing by `a_1`. -/
theorem isNormalized_inv_smul {N : ℕ} {k : ℤ} (f : CuspForm (CongruenceSubgroup.Gamma0 N) k)
    (hf : (UpperHalfPlane.qExpansion 1 f).coeff 1 ≠ 0) :
    (((UpperHalfPlane.qExpansion 1 f).coeff 1)⁻¹ • f).IsNormalized := by
  have hΓ : (1 : ℝ) ∈
      (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).strictPeriods := by
    simp
  unfold CuspForm.IsNormalized
  rw [FunLike.coe_smul, ModularForm.qExpansion_smul one_pos hΓ, PowerSeries.coeff_smul,
    smul_eq_mul, inv_mul_cancel₀ hf]

variable {k F : Type*} [Field k] [Field F] [Algebra k F] {E : Type*} [Field E]

/-- `GL_1` has no proper parabolic: every function is cuspidal. -/
theorem cuspidalFunctions_one [CharZero E] : cuspidalFunctions k F E 1 = ⊤ := by
  refine eq_top_iff.2 fun f _ => ?_
  intro ι _ r h0 hr
  exact absurd hr (by omega)

/-- Cuspidality is stable under right translation. -/
theorem cuspidalFunctions_rightTranslate [CharZero E] {n : ℕ}
    (f : GL (Fin n) (AdeleRing k F) → E) (hf : f ∈ cuspidalFunctions k F E n)
    (h : GL (Fin n) (AdeleRing k F)) :
    (fun g => f (g * h)) ∈ cuspidalFunctions k F E n := by
  intro ι hι r h0 hr g
  obtain ⟨m, ψ, u, hψ, e⟩ := hf ι hι r h0 hr (g * h)
  exact ⟨m, ψ, u, hψ, fun y hy => by simpa [mul_assoc] using e y hy⟩

/-- For `GL_1` and trivial `χ`, the constant function `1` lies in `C_χ`. -/
theorem one_mem_cuspidalAutomorphicFunctions_one :
    (fun _ => (1 : ℂ)) ∈ cuspidalAutomorphicFunctions k F 1 1 := by
  simp only [cuspidalAutomorphicFunctions, Submodule.mem_inf]
  refine ⟨⟨⟨⟨LinearMap.mem_range.2 ⟨LocallyConstant.const _ 1, rfl⟩,
    fun _ _ => by simp⟩, ?_⟩,
    fun _ _ => by simp⟩, by rw [cuspidalFunctions_one]; trivial⟩
  exact Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {fun _ => (1 : ℂ)})
    (Submodule.span_mono (by rintro _ ⟨_, -, rfl⟩; rfl))

/-- If `χ` is nontrivial on a rational scalar `c ∈ F^×`, then `C_χ = 0`. -/
theorem cuspidalAutomorphicFunctions_eq_bot (n : ℕ) (χ : (AdeleRing k F)ˣ →* ℂˣ)
    (ι : F →+* AdeleRing k F) (hι : ∀ c (x : Place k F), ι c x = c) (c : Fˣ)
    (hc : χ (Units.map ι.toMonoidHom c) ≠ 1) : cuspidalAutomorphicFunctions k F n χ = ⊥ := by
  set z := Units.map ι.toMonoidHom c
  have hrat : IsRationalMatrix k F
      ((GeneralLinearGroup.scalar (Fin n) z : GL (Fin n) (AdeleRing k F)) :
        Matrix (Fin n) (Fin n) (AdeleRing k F)) := by
    refine ⟨Matrix.scalar (Fin n) (c : F), fun i j x => ?_⟩
    rw [← hι]
    congr 1
    by_cases h : i = j <;> simp [z, GeneralLinearGroup.scalar, h]
  refine (Submodule.eq_bot_iff _).2 fun f hf => funext fun g => ?_
  simp only [cuspidalAutomorphicFunctions, Submodule.mem_inf] at hf
  obtain ⟨⟨⟨⟨-, h1⟩, -⟩, h2⟩, -⟩ := hf
  have key : f g = (χ z : ℂ) * f g :=
    calc f g = f (GeneralLinearGroup.scalar (Fin n) z * g) := by
          simpa using (h1 ⟨_, hrat⟩ g).symm
      _ = (χ z : ℂ) * f g := h2 z g
  have : (1 - (χ z : ℂ)) * f g = 0 := by rw [sub_mul, one_mul, ← key, sub_self]
  exact (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 fun h => hc (Units.ext h.symm))

/-- The zero function is not in `A_n` (eigenfunctions are nonzero). -/
theorem zero_not_mem_cuspidalUnramifiedFunctions [CharZero E] (n : ℕ) :
    (0 : GL (Fin n) (AdeleRing k F) → E) ∉ cuspidalUnramifiedFunctions k F E n :=
  fun h => h.1 rfl

/-- The `(0,0)` entry of a product in `GL_1(A)` is the product of entries, place by place. -/
theorem gl_one_mul_apply (h h' : GL (Fin 1) (AdeleRing k F)) (y : Place k F) :
    ((h * h' : GL (Fin 1) (AdeleRing k F)) : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y =
      (h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y *
        (h' : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y := by
  rw [Units.val_mul, Matrix.mul_apply, Fin.sum_univ_one, RestrictedProduct.mul_apply]

/-- In `GL_1(A)`, `h_y · (h⁻¹)_y = 1` at every place `y`. -/
theorem gl_one_mul_inv_apply (h : GL (Fin 1) (AdeleRing k F)) (y : Place k F) :
    (h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y *
      ((h⁻¹ : GL (Fin 1) (AdeleRing k F)) : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y =
        1 := by
  rw [← gl_one_mul_apply, mul_inv_cancel, Units.val_one, Matrix.one_apply_eq,
    RestrictedProduct.one_apply]

/-- The entry of `h ∈ GL_1(A)` at any place is nonzero. -/
theorem gl_one_apply_ne_zero (h : GL (Fin 1) (AdeleRing k F)) (y : Place k F) :
    (h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y ≠ 0 :=
  left_ne_zero_of_mul_eq_one (gl_one_mul_inv_apply h y)

/-- The entry of `h⁻¹ ∈ GL_1(A)` at `y` is the inverse of that of `h`. -/
theorem gl_one_inv_apply (h : GL (Fin 1) (AdeleRing k F)) (y : Place k F) :
    ((h⁻¹ : GL (Fin 1) (AdeleRing k F)) : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y =
      ((h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y)⁻¹ :=
  eq_inv_of_mul_eq_one_right (gl_one_mul_inv_apply h y)

/-- A nonzero `u ∈ K_y` and its inverse are both integral iff `|u| = 1`. -/
theorem val_eq_one_iff {y : Place k F} {u : y.Completion} (hu : u ≠ 0) :
    u ∈ y.integers ∧ u⁻¹ ∈ y.integers ↔ Valued.v u = 1 := by
  simp only [Place.integers, Valued.integer, Valuation.mem_integer_iff, map_inv₀]
  have h0 : Valued.v u ≠ 0 := (Valuation.ne_zero_iff _).2 hu
  constructor
  · rintro ⟨h1, h2⟩
    exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.2 h0)).1 h2)
  · intro h; simp [h]

/-- Any two uniformisers at `x` have the same absolute value. -/
theorem valuation_eq_of_isUniformizer {x : Place k F} {π π' : x.integers}
    (hπ : x.IsUniformizer π) (hπ' : x.IsUniformizer π') :
    Valued.v (π : x.Completion) = Valued.v (π' : x.Completion) := by
  have hs : Ideal.span {π} = Ideal.span {π'} := hπ.symm.trans hπ'
  obtain ⟨u, hu⟩ := Ideal.span_singleton_eq_span_singleton.1 hs
  rw [← hu, Subring.coe_mul, map_mul]
  have : Valued.v ((u : x.integers) : x.Completion) = 1 :=
    (Valuation.integer.integers Valued.v).one_of_isUnit u.isUnit
  rw [this, mul_one]

/-- For `GL_1` and `i = 1`: `h` lies in the support of `T^1_x` iff `|h_y| = 1` for `y ≠ x`
and `|h_x| = |π|` for a uniformiser `π` at `x`. -/
theorem mem_heckeSupport_one_iff (x : Place k F) (h : GL (Fin 1) (AdeleRing k F)) :
    h ∈ heckeSupport k F 1 x 1 ↔
      (∀ y, y ≠ x → Valued.v ((h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y) = 1) ∧
      ∃ π : x.integers, x.IsUniformizer π ∧
        Valued.v ((h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 x) =
          Valued.v (π : x.Completion) := by
  simp only [heckeSupport, Set.mem_ofPred_eq, Fin.forall_fin_one, det_fin_one, of_apply, pow_one,
    gl_one_inv_apply]
  refine and_congr (forall₂_congr fun y _ => val_eq_one_iff (gl_one_apply_ne_zero h y))
    (exists_congr fun π => and_congr_right fun _ => ?_)
  have h0 := (Valuation.ne_zero_iff Valued.v).2 (gl_one_apply_ne_zero h x)
  simp only [Place.integers, Valued.integer, Valuation.mem_integer_iff, map_mul, map_inv₀]
  constructor
  · exact fun ⟨_, e⟩ => e
  · intro e
    refine ⟨⟨e ▸ π.2, ?_⟩, e⟩
    rw [e, mul_inv_cancel₀ (e ▸ h0)]

/-- `h ∈ GL_1(O)` iff `|h_y| = 1` at every place `y`. -/
theorem integralAdelicGL_one_iff (h : GL (Fin 1) (AdeleRing k F)) :
    h ∈ integralAdelicGL k F 1 ↔
      ∀ y, Valued.v ((h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y) = 1 := by
  constructor
  · rintro ⟨κ, rfl⟩ y
    refine (val_eq_one_iff (gl_one_apply_ne_zero _ y)).1
      ⟨((κ : Matrix (Fin 1) (Fin 1) (integralAdeles k F)) 0 0).2 y, ?_⟩
    rw [← gl_one_inv_apply, ← map_inv]
    exact (((κ⁻¹ : GL (Fin 1) (integralAdeles k F)) :
      Matrix (Fin 1) (Fin 1) (integralAdeles k F)) 0 0).2 y
  · intro hv
    have hm : ∀ y, (h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y ∈ y.integers ∧
        ((h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y)⁻¹ ∈ y.integers :=
      fun y => (val_eq_one_iff (gl_one_apply_ne_zero h y)).2 (hv y)
    have hb : ∀ y, ((h⁻¹ : GL (Fin 1) (AdeleRing k F)) :
        Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y ∈ y.integers := fun y => by
      rw [gl_one_inv_apply]; exact (hm y).2
    let a : integralAdeles k F :=
      ⟨(h : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0, fun y => (hm y).1⟩
    let b : integralAdeles k F :=
      ⟨((h⁻¹ : GL (Fin 1) (AdeleRing k F)) : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0, hb⟩
    have hab : a * b = 1 := Subtype.ext <| by
      ext y
      simp only [a, b, Subring.coe_mul, RestrictedProduct.mul_apply, gl_one_mul_inv_apply,
        Subring.coe_one, RestrictedProduct.one_apply]
    refine ⟨⟨of ![![a]], of ![![b]], ?_, ?_⟩, ?_⟩
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hab]
    · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm b, hab]
    · ext i j; fin_cases i; fin_cases j; rfl

/-- For `GL_1`, the cosets summed over by `T^1_x` are the single coset `ϖ_x GL_1(O)`, where
`ϖ_x` is the idèle equal to a uniformiser `π` at `x` and to `1` elsewhere. -/
theorem heckeCosets_one (x : Place k F) (π : x.integers) (hπ : x.IsUniformizer π)
    (ϖ : GL (Fin 1) (AdeleRing k F))
    (hϖx : (ϖ : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 x = π)
    (hϖy : ∀ y, y ≠ x → (ϖ : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y = 1) :
    heckeCosets k F 1 x 1 = {(ϖ : GL (Fin 1) (AdeleRing k F) ⧸ integralAdelicGL k F 1)} := by
  have hϖ : ϖ ∈ heckeSupport k F 1 x 1 := (mem_heckeSupport_one_iff x ϖ).2
    ⟨fun y hy => by rw [hϖy y hy, map_one], π, hπ, by rw [hϖx]⟩
  have hπ0 : Valued.v (π : x.Completion) ≠ 0 := by
    rw [← hϖx]; exact (Valuation.ne_zero_iff _).2 (gl_one_apply_ne_zero ϖ x)
  ext c
  simp only [heckeCosets, Set.mem_ofPred_eq, Set.mem_singleton_iff]
  constructor
  · intro hc
    rw [← QuotientGroup.out_eq' c, QuotientGroup.eq, integralAdelicGL_one_iff]
    obtain ⟨h1, π', hπ', h2⟩ := (mem_heckeSupport_one_iff x _).1 hc
    intro y
    rw [gl_one_mul_apply, gl_one_inv_apply, map_mul, map_inv₀]
    rcases eq_or_ne y x with rfl | hy
    · rw [h2, hϖx, valuation_eq_of_isUniformizer hπ' hπ, inv_mul_cancel₀ hπ0]
    · rw [h1 y hy, hϖy y hy, map_one, inv_one, one_mul]
  · rintro rfl
    obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (integralAdelicGL k F 1) ϖ
    rw [hκ, mem_heckeSupport_one_iff]
    obtain ⟨h1, π', hπ', h2⟩ := (mem_heckeSupport_one_iff x _).1 hϖ
    have hv := (integralAdelicGL_one_iff _).1 κ.2
    refine ⟨fun y hy => ?_, π', hπ', ?_⟩ <;> rw [gl_one_mul_apply, map_mul, hv, mul_one]
    exacts [h1 y hy, h2]

/-- `T^1_x` on `GL_1` is right translation by the idèle `ϖ_x` (a uniformiser `π` at `x`, `1`
elsewhere): `T^1_x f (g) = f(g ϖ_x)` for right `GL_1(O)`-invariant `f`. -/
theorem heckeOperator_one_apply (x : Place k F) (π : x.integers) (hπ : x.IsUniformizer π)
    (ϖ : GL (Fin 1) (AdeleRing k F))
    (hϖx : (ϖ : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 x = π)
    (hϖy : ∀ y, y ≠ x → (ϖ : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y = 1)
    (f : GL (Fin 1) (AdeleRing k F) → E)
    (hf : ∀ κ ∈ integralAdelicGL k F 1, ∀ g, f (g * κ) = f g)
    (g : GL (Fin 1) (AdeleRing k F)) :
    heckeOperator k F E 1 x 1 f g = f (g * ϖ) := by
  rw [heckeOperator, heckeCosets_one x π hπ ϖ hϖx hϖy, finsum_mem_singleton]
  obtain ⟨κ, hκ⟩ := QuotientGroup.mk_out_eq_mul (integralAdelicGL k F 1) ϖ
  rw [hκ, ← mul_assoc, hf κ κ.2]

/-- For a nonzero `π ∈ O_x` the idèle `ϖ_x` (`π` at `x`, `1` elsewhere) exists in
`GL_1(A)`. -/
theorem exists_uniformizerIdele (x : Place k F) (π : x.integers)
    (hπ : (π : x.Completion) ≠ 0) :
    ∃ ϖ : GL (Fin 1) (AdeleRing k F),
      (ϖ : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 x = π ∧
      ∀ y, y ≠ x → (ϖ : Matrix (Fin 1) (Fin 1) (AdeleRing k F)) 0 0 y = 1 := by
  classical
  have hev : ∀ u : x.Completion, ∀ᶠ y in Filter.cofinite,
      (Pi.mulSingle x u : ∀ y : Place k F, y.Completion) y ∈ y.integers := fun u =>
    Filter.eventually_cofinite.2 <| (Set.finite_singleton x).subset fun y hy => by
      by_contra h
      exact hy (by rw [Pi.mulSingle_eq_of_ne h]; exact one_mem _)
  let a : AdeleRing k F := ⟨Pi.mulSingle x (π : x.Completion), hev _⟩
  let b : AdeleRing k F := ⟨Pi.mulSingle x (π : x.Completion)⁻¹, hev _⟩
  have hab : a * b = 1 := by
    ext y
    rw [RestrictedProduct.mul_apply, RestrictedProduct.one_apply]
    show Pi.mulSingle x (π : x.Completion) y * Pi.mulSingle x (π : x.Completion)⁻¹ y = 1
    rcases eq_or_ne y x with rfl | hy
    · rw [Pi.mulSingle_eq_same, Pi.mulSingle_eq_same, mul_inv_cancel₀ hπ]
    · rw [Pi.mulSingle_eq_of_ne hy, Pi.mulSingle_eq_of_ne hy, one_mul]
  refine ⟨⟨of ![![a]], of ![![b]], ?_, ?_⟩, Pi.mulSingle_eq_same x _,
    fun y hy => Pi.mulSingle_eq_of_ne hy _⟩
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, hab]
  · ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply, mul_comm b, hab]

/-- For `GL_1`, when every place has a nonzero uniformiser, the constant function `1` lies in
`A_1`, with `T^1_x 1 = 1`. -/
theorem one_mem_cuspidalUnramifiedFunctions_one [CharZero E]
    (hx : ∀ x : Place k F, ∃ π : x.integers,
      x.IsUniformizer π ∧ (π : x.Completion) ≠ 0) :
    (fun _ => (1 : E)) ∈ cuspidalUnramifiedFunctions k F E 1 := by
  have hL : (fun _ => (1 : E)) ∈ Submodule.leftEquivariant
      ((↑) : rationalAdelicGL k F 1 → GL (Fin 1) (AdeleRing k F)) 1 :=
    fun _ _ => by simp
  have hC : (fun _ => (1 : E)) ∈ cuspidalFunctions k F E 1 := by
    rw [cuspidalFunctions_one]; trivial
  refine ⟨fun h => one_ne_zero (congrFun h 1), hL, fun _ _ _ => rfl, hC, fun x i h1 h2 => ?_⟩
  obtain rfl : i = 1 := le_antisymm h2 h1
  obtain ⟨π, hπ, hπ0⟩ := hx x
  obtain ⟨ϖ, hϖx, hϖy⟩ := exists_uniformizerIdele x π hπ0
  rw [heckeCosets_one x π hπ ϖ hϖx hϖy]
  refine ⟨Set.finite_singleton _, Set.singleton_nonempty _, 1, funext fun g => ?_⟩
  rw [heckeOperator_one_apply x π hπ ϖ hϖx hϖy _ (fun _ _ _ => rfl), one_smul]

/-- At a place `x` with no uniformiser (possible for a general `F/k`), `T^i_x` has no cosets and
`A_n = ∅` for `n ≥ 1`: the eigen-condition does not hold on the junk value `T^i_x = 0`. -/
theorem cuspidalUnramifiedFunctions_eq_empty [CharZero E] {n : ℕ} (hn : 1 ≤ n) (x : Place k F)
    (hx : ∀ π : x.integers, ¬x.IsUniformizer π) :
    cuspidalUnramifiedFunctions k F E n = ∅ := by
  refine Set.eq_empty_of_forall_notMem fun f hf => ?_
  obtain ⟨-, ⟨c, hc⟩, -⟩ := hf.2.2.2.2 x 1 le_rfl hn
  obtain ⟨-, π, hπ, -⟩ := hc
  exact hx π hπ

/-- Smooth functions (right invariant under an open subgroup) are locally constant. -/
theorem isLocallyConstant_of_mem_smoothFunctions {n : ℕ} (f : GL (Fin n) (AdeleRing k F) → E)
    (hf : f ∈ FunctionField.smoothFunctions k F E n) : IsLocallyConstant f := by
  obtain ⟨H, hH, s⟩ := hf
  refine (IsLocallyConstant.iff_exists_open f).2 fun g =>
    ⟨g • (H : Set (GL (Fin n) (AdeleRing k F))), hH.smul g, ?_, fun x hx => ?_⟩
  · simpa using Set.smul_mem_smul_set (a := g) H.one_mem
  · obtain ⟨h, hh, rfl⟩ := Set.mem_smul_set.1 hx
    exact s h hh g

/-- For a nontrivial `Ψ` on `N(A)`, the constant `1` is not `(N(A), Ψ)`-equivariant. -/
theorem one_not_mem_whittakerFunctions {n : ℕ} (Ψ : GL (Fin n) (AdeleRing k F) → E)
    (u : GL (Fin n) (AdeleRing k F))
    (hu : (u : Matrix (Fin n) (Fin n) (AdeleRing k F)).BlockTriangular id ∧ ∀ i, u i i = 1)
    (hΨ : Ψ u ≠ 1) : (fun _ => (1 : E)) ∉ whittakerFunctions k F E n Ψ := by
  intro h
  have h2 := (Submodule.mem_inf.1 h).2 ⟨u, hu⟩ 1
  exact hΨ (by simpa using h2.symm)

/-- For `GL_1`, `P_1(F)` is trivial and cuspidality vacuous: the `P_1(F)`-cuspidal smooth
functions are all smooth functions. -/
theorem mirabolicCuspidalFunctions_one [CharZero E] :
    mirabolicCuspidalFunctions k F E 1 = FunctionField.smoothFunctions k F E 1 := by
  refine le_antisymm (fun f hf => (Submodule.mem_inf.1 (Submodule.mem_inf.1 hf).1).1) fun f hf => ?_
  refine Submodule.mem_inf.2 ⟨Submodule.mem_inf.2 ⟨hf, fun p g => ?_⟩, ?_⟩
  · have hp : p.1 = 1 := by
      refine Units.ext (Matrix.ext fun i j => ?_)
      fin_cases i; fin_cases j; simpa using p.2.2.2 0 rfl
    simp [hp]
  · rw [cuspidalFunctions_one]; trivial

end CuspFormSanity
