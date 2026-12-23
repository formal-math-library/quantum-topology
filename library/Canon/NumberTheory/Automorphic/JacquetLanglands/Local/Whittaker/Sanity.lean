import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Whittaker
import Canon.NumberTheory.Automorphic.JacquetLanglands.Local.Kirillov.Sanity
import Canon.NumberTheory.LocalField.Unramified.Sanity
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.FDeriv.Const
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Integral

noncomputable section

open MeasureTheory ValuativeRel Matrix

namespace IsNonarchimedeanLocalField.GLTwo.Sanity

section Field

variable (F : Type*) [Field F]

/-- `(a x; 0 1) ∈ B_F`. -/
theorem mirabolicMk_mem' (a : Fˣ) (x : F) : mirabolicMk F a x ∈ mirabolic F := by
  show Pi.single 1 1 ᵥ* ((mirabolicMk F a x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) =
    Pi.single 1 1
  ext i; fin_cases i <;> simp [mirabolicMk, vecMul, dotProduct, Fin.sum_univ_two]

/-- `(a x; 0 1)(b y; 0 1) = (ab, ay + x; 0 1)`. -/
theorem mirabolicMk_mul (a b : Fˣ) (x y : F) :
    mirabolicMk F a x * mirabolicMk F b y = mirabolicMk F (a * b) (a * y + x) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [mirabolicMk, Matrix.mul_apply, Fin.sum_univ_two]

/-- `det (a x; 0 1) = a`. -/
theorem det_mirabolicMk (a : Fˣ) (x : F) : GeneralLinearGroup.det (mirabolicMk F a x) = a :=
  Units.ext (by simp [mirabolicMk, Matrix.det_fin_two_of])

open Classical in
/-- `g ↦ ψ(g₁₂ / g₂₂)` (`0` where `g₂₂ = 0`) lies in `W(ψ)`: a concrete ψ-Whittaker function.
Catalogue: nt-def-space-of-whittaker-functions-relative-to. -/
theorem ratio_mem_whittakerFunctions (ψ : AddChar F ℂ) :
    (fun g : GL (Fin 2) F => if (g : Matrix (Fin 2) (Fin 2) F) 1 1 = 0 then 0 else
      ψ ((g : Matrix (Fin 2) (Fin 2) F) 0 1 / (g : Matrix (Fin 2) (Fin 2) F) 1 1)) ∈
      whittakerFunctions F ψ := by
  show ∀ (x : F) (g : GL (Fin 2) F), _
  intro x g
  have h11 : ((mirabolicMk F 1 x * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 1 1 =
      (g : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    simp [mirabolicMk, Matrix.mul_apply, Fin.sum_univ_two]
  have h01 : ((mirabolicMk F 1 x * g : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1 =
      (g : Matrix (Fin 2) (Fin 2) F) 0 1 + x * (g : Matrix (Fin 2) (Fin 2) F) 1 1 := by
    simp [mirabolicMk, Matrix.mul_apply, Fin.sum_univ_two]
  simp only [h11, h01]
  split_ifs with h
  · simp
  · rw [add_div, mul_div_assoc, div_self h, mul_one, AddChar.map_add_eq_mul, mul_comm]

/-- For `ψ ≠ 1` the constant function `1` is not in `W(ψ)`.
Catalogue: nt-def-space-of-whittaker-functions-relative-to. -/
theorem one_not_mem_whittakerFunctions (ψ : AddChar F ℂ) (hψ : ψ ≠ 1) :
    (fun _ => (1 : ℂ)) ∉ whittakerFunctions F ψ := by
  intro h
  refine hψ (DFunLike.ext _ _ fun x => ?_)
  have := (h : ∀ (x : F) (g : GL (Fin 2) F), _) x 1
  simp only [mul_one] at this
  rw [AddChar.one_apply, ← this]

/-- `(π(g)φ)(a) = φ(a det g)` on all of `F^× → ℂ`, a representation of `GL(2, F)` with
`W_φ = φ ∘ det`. -/
def detShiftRep : Representation ℂ (GL (Fin 2) F) (⊤ : Submodule ℂ (Fˣ → ℂ)) where
  toFun g := (LinearMap.funLeft ℂ ℂ (· * GeneralLinearGroup.det g)).restrict
    fun _ _ => Submodule.mem_top
  map_one' := LinearMap.ext fun φ => Subtype.ext (funext fun a => by
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply])
  map_mul' g h := LinearMap.ext fun φ => Subtype.ext (funext fun a => by
    simp [LinearMap.restrict_apply, LinearMap.funLeft_apply, mul_assoc])

/-- `W_φ(diag(a, 1)) = φ(a)` for the representation `(π(g)φ)(a) = φ(a det g)` on `F^× → ℂ`.
Catalogue: nt-def-whittaker-model. -/
theorem whittakerMap_detShiftRep_mirabolicMk (φ : Fˣ → ℂ) (a : Fˣ) :
    whittakerMap (detShiftRep F) ⟨φ, Submodule.mem_top⟩ (mirabolicMk F a 0) = φ a := by
  show φ (1 * GeneralLinearGroup.det (mirabolicMk F a 0)) = φ a
  rw [det_mirabolicMk, one_mul]

/-- Right translation by `h` sends `W_φ = φ ∘ det` to `g ↦ φ(det g det h)`, for the
representation `(π(g)φ)(a) = φ(a det g)` on `F^× → ℂ`.
Catalogue: nt-def-whittaker-model. -/
theorem whittakerMapRep_detShiftRep_apply (φ : Fˣ → ℂ) (h g : GL (Fin 2) F) :
    (whittakerMapRep (detShiftRep F) h
      ⟨whittakerMap (detShiftRep F) ⟨φ, Submodule.mem_top⟩, _, rfl⟩ : GL (Fin 2) F → ℂ) g =
      φ (GeneralLinearGroup.det g * GeneralLinearGroup.det h) := by
  show φ (1 * GeneralLinearGroup.det (g * h)) = _
  rw [one_mul, map_mul]

end Field

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {V : Type*} [AddCommGroup V] [Module ℂ V] {ψ : AddChar F ℂ}
  {ρ : Representation ℂ (GL (Fin 2) F) V}

omit [IsNonarchimedeanLocalField F] in
/-- On a Kirillov model, `π((a x; 0 1))φ(α) = ψ(αx) φ(αa)`. -/
theorem KirillovModel.rep_mirabolicMk (K : KirillovModel F ψ ρ) (a : Fˣ) (x : F)
    (φ : K.space) (α : Fˣ) :
    (K.rep (mirabolicMk F a x) φ : Fˣ → ℂ) α = ψ ((α : F) * x) * (φ : Fˣ → ℂ) (α * a) := by
  have h := congrFun (K.rep_mirabolic ⟨_, mirabolicMk_mem' F a x⟩ φ) α
  refine h.trans ?_
  show ψ ((α : F) * ((mirabolicMk F a x : GL (Fin 2) F) : Matrix (Fin 2) (Fin 2) F) 0 1) •
      (φ : Fˣ → ℂ) (α * GeneralLinearGroup.det (mirabolicMk F a x)) = _
  rw [det_mirabolicMk]
  simp [mirabolicMk]

omit [IsNonarchimedeanLocalField F] in
/-- Every `W_φ` lies in `W(ψ)` (the inclusion `W(π, ψ) ⊆ W(ψ)` of Theorem 2.14(ii)).
Catalogue: nt-def-whittaker-model. -/
theorem KirillovModel.whittaker_mem (K : KirillovModel F ψ ρ) (φ : K.space) :
    K.whittaker φ ∈ whittakerFunctions F ψ := by
  show ∀ (x : F) (g : GL (Fin 2) F), _
  intro x g
  show (K.rep (mirabolicMk F 1 x * g) φ : Fˣ → ℂ) 1 = ψ x * (K.rep g φ : Fˣ → ℂ) 1
  rw [map_mul, Module.End.mul_apply, KirillovModel.rep_mirabolicMk]
  simp

omit [IsNonarchimedeanLocalField F] in
/-- `W_φ(diag(a, 1)) = φ(a)`: the Kirillov function is recovered from the Whittaker function.
Catalogue: nt-def-whittaker-model. -/
theorem KirillovModel.whittaker_mirabolicMk (K : KirillovModel F ψ ρ) (φ : K.space) (a : Fˣ) :
    K.whittaker φ (mirabolicMk F a 0) = (φ : Fˣ → ℂ) a := by
  show (K.rep (mirabolicMk F a 0) φ : Fˣ → ℂ) 1 = _
  rw [KirillovModel.rep_mirabolicMk]
  simp

omit [IsNonarchimedeanLocalField F] in
/-- `φ ↦ W_φ` is injective (Theorem 2.14(i), the easy half).
Catalogue: nt-def-whittaker-model. -/
theorem KirillovModel.whittaker_injective (K : KirillovModel F ψ ρ) :
    Function.Injective K.whittaker := fun φ φ' h => Subtype.ext (funext fun a => by
  rw [← KirillovModel.whittaker_mirabolicMk F K φ a, ← KirillovModel.whittaker_mirabolicMk F K φ' a,
    h])

omit [IsNonarchimedeanLocalField F] in
/-- The Whittaker model intertwines: right translation by `h` sends `W_φ` to `W_{π(h)φ}`.
Catalogue: nt-def-whittaker-model. -/
theorem KirillovModel.whittakerModel_apply (K : KirillovModel F ψ ρ) (h : GL (Fin 2) F)
    (φ : K.space) :
    K.whittakerModel h ⟨K.whittaker φ, φ, rfl⟩ = ⟨K.whittaker (K.rep h φ), _, rfl⟩ := by
  refine Subtype.ext (funext fun g => ?_)
  show (K.rep (g * h) φ : Fˣ → ℂ) 1 = (K.rep g (K.rep h φ) : Fˣ → ℂ) 1
  rw [map_mul, Module.End.mul_apply]

/-- `q = |𝓀_F| ≥ 2`, so `n ↦ q^{-(n + N)}` is injective. -/
theorem injective_qpow (N : ℕ) :
    Function.Injective fun n : ℕ => (Nat.card 𝓀[F] : ℂ) ^ (-((n + N : ℕ) : ℂ)) := by
  have hq : 2 ≤ Nat.card 𝓀[F] := Finite.one_lt_card
  intro m n h
  simp only [Complex.cpow_neg, Complex.cpow_natCast, _root_.inv_inj] at h
  have h' : Nat.card 𝓀[F] ^ (m + N) = Nat.card 𝓀[F] ^ (n + N) := by exact_mod_cast h
  exact Nat.add_right_cancel (Nat.pow_right_injective hq h')

/-- A polynomial constant on `{q^{-n} : n ≥ N}` is constant. -/
theorem eq_C_of_eval_qpow (P : Polynomial ℂ) (c : ℂ) (N : ℕ)
    (h : ∀ n : ℕ, N ≤ n → P.eval ((Nat.card 𝓀[F] : ℂ) ^ (-(n : ℂ))) = c) :
    P = Polynomial.C c := by
  refine sub_eq_zero.mp (Polynomial.eq_zero_of_infinite_isRoot _
    (Set.infinite_of_injective_forall_mem (injective_qpow F N) fun n => ?_))
  simp only [Set.mem_ofPred_eq, Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_C]
  rw [h _ (Nat.le_add_left N n), sub_self]

/-- `L(s) = 1` is an Euler factor (`P = 1`).
Catalogue: nt-def-local-euler-factor. -/
theorem isEulerFactor_one : IsEulerFactor F fun _ => 1 :=
  ⟨1, Polynomial.coeff_one_zero, fun s => by simp⟩

/-- `(1 - q^{-s})⁻¹` (the local zeta factor of `F`) is an Euler factor (`P = 1 - X`).
Catalogue: nt-def-local-euler-factor. -/
theorem isEulerFactor_zeta :
    IsEulerFactor F fun s => (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ :=
  ⟨1 - Polynomial.X, by simp, fun s => by simp⟩

/-- The constant `2` is not an Euler factor (the constant term of `P` must be `1`).
Catalogue: nt-def-local-euler-factor. -/
theorem not_isEulerFactor_two : ¬ IsEulerFactor F fun _ => 2 := by
  rintro ⟨P, hP0, hP⟩
  have hP' := eq_C_of_eval_qpow F P 2⁻¹ 0 fun n _ => by
    rw [← inv_inv (P.eval _), ← hP]
  rw [hP', Polynomial.coeff_C_zero] at hP0
  norm_num at hP0

/-- `|u| = 1` for `u ∈ U_F`. -/
theorem normalizedAbsValue_unitsEmbedding (u : 𝒪[F]ˣ) :
    normalizedAbsValue F ((unitsEmbedding F u : Fˣ) : F) = 1 := by
  have h1 := (normalizedAbsValue_le_one_iff (((unitsEmbedding F u : Fˣ) : F))).mpr (u : 𝒪[F]).2
  have h2 := (normalizedAbsValue_le_one_iff (((unitsEmbedding F u⁻¹ : Fˣ) : F))).mpr
    ((u⁻¹ : 𝒪[F]ˣ) : 𝒪[F]).2
  have h3 : normalizedAbsValue F ((unitsEmbedding F u : Fˣ) : F) *
      normalizedAbsValue F ((unitsEmbedding F u⁻¹ : Fˣ) : F) = 1 := by
    rw [← map_mul, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one, Units.val_one, map_one]
  refine le_antisymm h1 (not_lt.mp fun h => ?_)
  have := mul_lt_one_of_nonneg_of_lt_one_left (by positivity) h h2
  rw [h3] at this
  exact lt_irrefl _ this

/-- `W₀ = 1_{diag(U_F, 1)}`, the indicator of `{diag(u, 1) : u ∈ U_F}` in `GL(2, F)`. -/
def unitDiagIndicator : GL (Fin 2) F → ℂ :=
  (Set.range fun u : 𝒪[F]ˣ => mirabolicMk F (unitsEmbedding F u) 0).indicator 1

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `W₀(diag(a, 1)) = 1_{U_F}(a)`. -/
theorem unitDiagIndicator_mirabolicMk (a : Fˣ) :
    unitDiagIndicator F (mirabolicMk F a 0) = (Set.range (unitsEmbedding F)).indicator 1 a := by
  have hiff : mirabolicMk F a 0 ∈
      Set.range (fun u : 𝒪[F]ˣ => mirabolicMk F (unitsEmbedding F u) 0) ↔
      a ∈ Set.range (unitsEmbedding F) := by
    constructor
    · rintro ⟨u, hu⟩
      refine ⟨u, ?_⟩
      have h := congrArg GeneralLinearGroup.det hu
      rwa [det_mirabolicMk, det_mirabolicMk] at h
    · rintro ⟨u, rfl⟩
      exact ⟨u, rfl⟩
  by_cases ha : a ∈ Set.range (unitsEmbedding F)
  · rw [unitDiagIndicator, Set.indicator_of_mem (hiff.mpr ha), Set.indicator_of_mem ha]
    rfl
  · rw [unitDiagIndicator, Set.indicator_of_notMem (mt hiff.mp ha), Set.indicator_of_notMem ha]

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- `W₀(diag(a, 1) w) = 0` (the bottom row of `diag(a, 1) w` is `(-1, 0)`). -/
theorem unitDiagIndicator_mirabolicMk_mul_weyl (a : Fˣ) :
    unitDiagIndicator F (mirabolicMk F a 0 * weylElement F) = 0 := by
  rw [unitDiagIndicator, Set.indicator_of_notMem]
  rintro ⟨u, hu⟩
  have := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) 1 0) hu
  simp [mirabolicMk, weylElement, Matrix.mul_apply, Fin.sum_univ_two] at this

/-- `cW₀` is supported on `{|det| = 1}`. -/
theorem normalizedAbsValue_det_of_smul_unitDiagIndicator_ne_zero (c : ℂ) {x : GL (Fin 2) F}
    (hx : (c • unitDiagIndicator F) x ≠ 0) :
    normalizedAbsValue F (GeneralLinearGroup.det x : F) = 1 := by
  rw [Pi.smul_apply, smul_eq_mul] at hx
  obtain ⟨u, rfl⟩ := Set.mem_of_indicator_ne_zero (right_ne_zero_of_mul hx)
  rw [det_mirabolicMk, normalizedAbsValue_unitsEmbedding]

variable [MeasurableSpace Fˣ] [BorelSpace Fˣ]

/-- `Ψ_χ(diag(b, 1) g, s, W) = |b⁻¹|^{s - 1/2} χ(b⁻¹) Ψ_χ(g, s, W)` (invariance of `d^×a`).
Catalogue: nt-not-local-zeta-integral. -/
theorem zetaIntegral_mirabolicMk_mul [MeasurableMul Fˣ] (χ : Fˣ →* ℂˣ)
    (W : GL (Fin 2) F → ℂ) (b : Fˣ) (g : GL (Fin 2) F) (s : ℂ) :
    zetaIntegral F χ W (mirabolicMk F b 0 * g) s =
      ((normalizedAbsValue F ((b⁻¹ : Fˣ) : F) : ℝ) : ℂ) ^ (s - 1 / 2) * (χ b⁻¹ : ℂ) *
        zetaIntegral F χ W g s := by
  by_cases h : ∃ m : Measure Fˣ, m.IsHaarMeasure ∧ m (Set.range (unitsEmbedding F)) = 1
  · have : (multiplicativeHaar F).IsHaarMeasure := by
      rw [multiplicativeHaar, dif_pos h]; exact h.choose_spec.1
    rw [zetaIntegral, zetaIntegral, ← integral_mul_left_eq_self _ b⁻¹, ← integral_const_mul]
    congr 1
    funext a
    rw [← mul_assoc, mirabolicMk_mul, mul_comm b⁻¹ a, inv_mul_cancel_right, mul_zero, add_zero,
      Units.val_mul, map_mul, NNReal.coe_mul, Complex.ofReal_mul,
      Complex.mul_cpow_ofReal_nonneg (NNReal.coe_nonneg _) (NNReal.coe_nonneg _), map_mul,
      Units.val_mul]
    ring
  · simp [zetaIntegral, multiplicativeHaar, dif_neg h]

/-- `Ψ_{χ⁻¹}(g, s, χ(det) W) = χ(det g) Ψ(g, s, W)`: twisting `W` by `χ` is undone by `χ⁻¹`.
Catalogue: nt-not-local-zeta-integral. -/
theorem zetaIntegral_inv_twist (χ : Fˣ →* ℂˣ) (W : GL (Fin 2) F → ℂ) (g : GL (Fin 2) F)
    (s : ℂ) :
    zetaIntegral F χ⁻¹ (fun h => (χ (GeneralLinearGroup.det h) : ℂ) * W h) g s =
      (χ (GeneralLinearGroup.det g) : ℂ) * zetaIntegral F 1 W g s := by
  rw [zetaIntegral, zetaIntegral, ← integral_const_mul]
  congr 1
  funext a
  have ha : (χ a : ℂ) ≠ 0 := Units.ne_zero _
  simp only [map_mul, det_mirabolicMk, Units.val_mul, MonoidHom.inv_apply, Units.val_inv_eq_inv_val,
    MonoidHom.one_apply, Units.val_one]
  field_simp

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
/-- On a nonzero space the central quasi-character is the chosen one. -/
theorem centralQuasiCharacter_eq [Nontrivial V] (ω : Fˣ →* ℂˣ)
    (hω : IsCentralQuasiCharacter F ρ ω) : centralQuasiCharacter F ρ = ω := by
  have hex : ∃ ω, IsCentralQuasiCharacter F ρ ω := ⟨ω, hω⟩
  rw [centralQuasiCharacter, dif_pos hex]
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine MonoidHom.ext fun a => Units.ext ?_
  have h := LinearMap.congr_fun ((hex.choose_spec.2 a).symm.trans (hω.2 a)) v
  simp only [LinearMap.smul_apply, Module.End.one_apply] at h
  have h' : ((hex.choose a : ℂ) - (ω a : ℂ)) • v = 0 := by rw [sub_smul, h, sub_self]
  exact sub_eq_zero.mp ((smul_eq_zero.mp h').resolve_right hv)

/-- `Ψ̃` uses `ω⁻¹`: `Ψ̃(g, s, ω(det) W) = ω(det g) Ψ(g, s, W)` for `ω` central for `π`.
Catalogue: nt-not-local-zeta-integral. -/
theorem zetaIntegralTilde_twist [Nontrivial V] (ω : Fˣ →* ℂˣ)
    (hω : IsCentralQuasiCharacter F ρ ω) (W : GL (Fin 2) F → ℂ) (g : GL (Fin 2) F) (s : ℂ) :
    zetaIntegralTilde F ρ (fun h => (ω (GeneralLinearGroup.det h) : ℂ) * W h) g s =
      (ω (GeneralLinearGroup.det g) : ℂ) * zetaIntegral F 1 W g s := by
  rw [zetaIntegralTilde, centralQuasiCharacter_eq F ω hω, zetaIntegral_inv_twist]

/-- `Φ` is entire and `Ψ = L Φ` on a right half-plane whenever some entire `Φ` does so.
Catalogue: nt-not-local-zeta-integral. -/
theorem normalizedZetaIntegral_spec (L : ℂ → ℂ) (χ : Fˣ →* ℂˣ) (W : GL (Fin 2) F → ℂ)
    (g : GL (Fin 2) F) (h : ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → zetaIntegral F χ W g s = L s * Φ s) :
    Differentiable ℂ (normalizedZetaIntegral F L χ W g) ∧ ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re →
      zetaIntegral F χ W g s = L s * normalizedZetaIntegral F L χ W g s := by
  rw [normalizedZetaIntegral, dif_pos h]
  exact h.choose_spec

/-- `Φ(g, ·, W)` is always entire.
Catalogue: nt-not-local-zeta-integral. -/
theorem differentiable_normalizedZetaIntegral (L : ℂ → ℂ) (χ : Fˣ →* ℂˣ)
    (W : GL (Fin 2) F → ℂ) (g : GL (Fin 2) F) :
    Differentiable ℂ (normalizedZetaIntegral F L χ W g) := by
  by_cases h : ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → zetaIntegral F χ W g s = L s * Φ s
  · exact (normalizedZetaIntegral_spec F L χ W g h).1
  · rw [normalizedZetaIntegral, dif_neg h]
    exact differentiable_const 0

/-- Degenerate: no `L` is an L-factor of the zero space (the normalisation `Φ(e, s, W) = a^s`
needs some `W ≠ 0`).
Catalogue: nt-def-local-l-factor. -/
theorem not_isLFactor_bot (L : ℂ → ℂ) : ¬ IsLFactor F ⊥ L := by
  rintro ⟨⟨P, hP0, hP⟩, -, W, hW, a, ha, hΦ⟩
  rw [Submodule.mem_bot] at hW
  subst hW
  have hz : ∀ s, zetaIntegral F 1 0 1 s = 0 := fun s => by simp [zetaIntegral]
  by_cases h : ∃ Φ : ℂ → ℂ, Differentiable ℂ Φ ∧
      ∃ s₀ : ℝ, ∀ s : ℂ, s₀ < s.re → zetaIntegral F 1 0 1 s = L s * Φ s
  · obtain ⟨-, s₀, hs⟩ := normalizedZetaIntegral_spec F L 1 0 1 h
    obtain ⟨N, hN⟩ := exists_nat_gt s₀
    have hP' := eq_C_of_eval_qpow F P 0 N fun n hn => by
      have hlt : s₀ < ((n : ℂ)).re := by
        simp only [Complex.natCast_re]; exact hN.trans_le (by exact_mod_cast hn)
      have h1 := hs n hlt
      rw [hz, hΦ, eq_comm, mul_eq_zero] at h1
      have ha' : (a : ℂ) ^ (n : ℂ) ≠ 0 :=
        Complex.cpow_ne_zero_iff.mpr (Or.inl (Complex.ofReal_ne_zero.mpr ha.ne'))
      rw [← inv_eq_zero, ← hP]
      exact h1.resolve_right ha'
    rw [hP', Polynomial.coeff_C_zero] at hP0
    exact zero_ne_one hP0
  · have h0 := hΦ 0
    rw [normalizedZetaIntegral, dif_neg h, Complex.cpow_zero] at h0
    exact zero_ne_one h0

/-- For `W` supported on `{|det| = 1}`, `|a| = |det g|⁻¹` on the support of
`a ↦ W(diag(a, 1) g)`, so `Ψ(g, s, W) = |det g|^{1/2 - s} ∫ W(diag(a, 1) g) d^×a`. -/
theorem zetaIntegral_of_normalizedAbsValue_det (W : GL (Fin 2) F → ℂ)
    (hW : ∀ x, W x ≠ 0 → normalizedAbsValue F (GeneralLinearGroup.det x : F) = 1)
    (g : GL (Fin 2) F) (s : ℂ) :
    zetaIntegral F 1 W g s =
      ((normalizedAbsValue F (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) : ℝ) : ℂ) ^ (s - 1 / 2) *
        ∫ a, W (mirabolicMk F a 0 * g) ∂multiplicativeHaar F := by
  rw [zetaIntegral, ← integral_const_mul]
  congr 1
  funext a
  simp only [MonoidHom.one_apply, Units.val_one, mul_one]
  by_cases h : W (mirabolicMk F a 0 * g) = 0
  · rw [h, zero_mul, mul_zero]
  · have h1 := hW _ h
    rw [map_mul, det_mirabolicMk, Units.val_mul, map_mul] at h1
    have ha : normalizedAbsValue F (a : F) =
        normalizedAbsValue F (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) := by
      rw [Units.val_inv_eq_inv_val, map_inv₀]
      exact eq_inv_of_mul_eq_one_left h1
    rw [ha, mul_comm]

/-- `Ψ(g, s, cW₀)` is entire in `s`. -/
theorem differentiable_zetaIntegral_smul_unitDiagIndicator (c : ℂ) (g : GL (Fin 2) F) :
    Differentiable ℂ (zetaIntegral F 1 (c • unitDiagIndicator F) g) := by
  have hr : ((normalizedAbsValue F (((GeneralLinearGroup.det g)⁻¹ : Fˣ) : F) : ℝ) : ℂ) ≠ 0 := by
    rw [Complex.ofReal_ne_zero, NNReal.coe_ne_zero, Valuation.ne_zero_iff]
    exact Units.ne_zero _
  have h := funext (zetaIntegral_of_normalizedAbsValue_det F (c • unitDiagIndicator F)
    (fun x => normalizedAbsValue_det_of_smul_unitDiagIndicator_ne_zero F c) g)
  rw [h]
  exact ((differentiable_id.sub_const _).const_cpow (Or.inl hr)).mul_const _

/-- `Ψ(e, s, cW₀) = c vol(U_F) = c`. -/
theorem zetaIntegral_smul_unitDiagIndicator_one [T1Space F] (c : ℂ) (s : ℂ) :
    zetaIntegral F 1 (c • unitDiagIndicator F) 1 s = c := by
  rw [zetaIntegral_of_normalizedAbsValue_det F (c • unitDiagIndicator F)
    (fun x => normalizedAbsValue_det_of_smul_unitDiagIndicator_ne_zero F c) 1 s]
  simp only [map_one, inv_one, Units.val_one, NNReal.coe_one, Complex.ofReal_one,
    Complex.one_cpow, one_mul, mul_one, Pi.smul_apply, smul_eq_mul,
    unitDiagIndicator_mirabolicMk]
  rw [integral_const_mul, integral_indicator (isOpen_range_unitsEmbedding F).measurableSet]
  simp only [Pi.one_apply]
  rw [setIntegral_const, Measure.real, (multiplicativeHaar_spec F).2]
  simp

/-- `Φ` is determined by `Ψ = L Φ` on a right half-plane where `L ≠ 0` (the identity
theorem). -/
theorem normalizedZetaIntegral_eq (L : ℂ → ℂ) (χ : Fˣ →* ℂˣ) (W : GL (Fin 2) F → ℂ)
    (g : GL (Fin 2) F) (Φ : ℂ → ℂ) (hΦ : Differentiable ℂ Φ) (s₀ : ℝ)
    (hL : ∀ s : ℂ, s₀ < s.re → L s ≠ 0)
    (h : ∀ s : ℂ, s₀ < s.re → zetaIntegral F χ W g s = L s * Φ s) :
    normalizedZetaIntegral F L χ W g = Φ := by
  obtain ⟨hd, s₁, hs⟩ := normalizedZetaIntegral_spec F L χ W g ⟨Φ, hΦ, s₀, h⟩
  have hU : IsOpen {s : ℂ | max s₀ s₁ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  have hev : normalizedZetaIntegral F L χ W g =ᶠ[nhds ((max s₀ s₁ + 1 : ℝ) : ℂ)] Φ := by
    filter_upwards [hU.mem_nhds (by simp only [Set.mem_ofPred_eq, Complex.ofReal_re, lt_add_one])]
      with s hs'
    have h0 : s₀ < s.re := (le_max_left _ _).trans_lt hs'
    have h1 : s₁ < s.re := (le_max_right _ _).trans_lt hs'
    exact mul_left_cancel₀ (hL s h0) ((hs s h1).symm.trans (h s h0))
  exact AnalyticOnNhd.eq_of_eventuallyEq (fun z _ => hd.analyticAt z)
    (fun z _ => hΦ.analyticAt z) hev

/-- Positive instance: `L = 1` is the L-factor of the line `ℂ W₀`, `W₀ = 1_{diag(U_F, 1)}`
(`Ψ(g, s, cW₀) = |det g|^{1/2 - s} ∫ cW₀(diag(a, 1) g) d^×a` is entire, and
`Φ(e, s, W₀) = vol(U_F) = 1 = 1^s`).
Catalogue: nt-def-local-l-factor. -/
theorem isLFactor_span_unitDiagIndicator [T1Space F] :
    IsLFactor F (ℂ ∙ unitDiagIndicator F) fun _ => 1 := by
  refine ⟨isEulerFactor_one F, fun W hW g => ?_, (1 : ℂ) • unitDiagIndicator F,
    Submodule.mem_span_singleton.mpr ⟨1, rfl⟩, 1, one_pos, fun s => ?_⟩
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hW
    exact ⟨_, differentiable_zetaIntegral_smul_unitDiagIndicator F c g, 0,
      fun s _ => (one_mul _).symm⟩
  · rw [normalizedZetaIntegral_eq F _ 1 _ 1 (fun _ => 1) (differentiable_const 1) 0
      (fun _ _ => one_ne_zero) (fun s _ => by
        rw [zetaIntegral_smul_unitDiagIndicator_one, one_mul])]
    simp

/-- Exclusion: the Euler factor `(1 - q^{-s})⁻¹` is not the L-factor of the line `ℂ W₀`
(for `W = cW₀`, `Φ(e, s, W) = c(1 - q^{-s})` vanishes at `s = 0`, whereas `a^0 = 1`).
Catalogue: nt-def-local-l-factor. -/
theorem not_isLFactor_span_unitDiagIndicator_zeta [T1Space F] :
    ¬ IsLFactor F (ℂ ∙ unitDiagIndicator F) fun s => (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s))⁻¹ := by
  rintro ⟨-, -, W, hW, a, -, hΦ⟩
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hW
  have hq : (1 : ℝ) < Nat.card 𝓀[F] := by exact_mod_cast (Finite.one_lt_card : 1 < Nat.card 𝓀[F])
  have hq0 : (Nat.card 𝓀[F] : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have hne : ∀ s : ℂ, 0 < s.re → 1 - (Nat.card 𝓀[F] : ℂ) ^ (-s) ≠ 0 := by
    intro s hs h
    have h1 : ‖((Nat.card 𝓀[F] : ℝ) : ℂ) ^ (-s)‖ = (Nat.card 𝓀[F] : ℝ) ^ (-s).re :=
      Complex.norm_cpow_eq_rpow_re_of_pos (zero_lt_one.trans hq) _
    rw [Complex.ofReal_natCast, ← sub_eq_zero.mp h, norm_one] at h1
    exact (Real.rpow_lt_one_of_one_lt_of_neg hq (by simpa using hs)).ne h1.symm
  have hd : Differentiable ℂ fun s : ℂ => c * (1 - (Nat.card 𝓀[F] : ℂ) ^ (-s)) :=
    (differentiable_const _).mul ((differentiable_const _).sub
      (differentiable_neg.const_cpow (Or.inl hq0)))
  have heq := normalizedZetaIntegral_eq F _ 1 (c • unitDiagIndicator F) 1 _ hd 0
    (fun s hs => inv_ne_zero (hne s hs)) fun s hs => by
      rw [zetaIntegral_smul_unitDiagIndicator_one, mul_left_comm, inv_mul_cancel₀ (hne s hs),
        mul_one]
  have h0 := hΦ 0
  rw [heq] at h0
  dsimp only at h0
  rw [neg_zero, Complex.cpow_zero, sub_self, mul_zero, Complex.cpow_zero] at h0
  exact zero_ne_one h0

/-- `L(s, π)` is an Euler factor (also when none satisfies Theorem 2.18(iii): then it is `1`).
Catalogue: nt-def-local-l-factor. -/
theorem KirillovModel.isEulerFactor_lFactor (K : KirillovModel F ψ ρ) :
    IsEulerFactor F K.lFactor := by
  rw [KirillovModel.lFactor]
  split_ifs with h
  · exact h.choose_spec.1
  · exact isEulerFactor_one F

/-- The zero function is never an ε-factor (exponential functions do not vanish).
Catalogue: nt-def-local-epsilon-factor-2. -/
theorem not_isEpsilonFactor_zero (Wsp : Submodule ℂ (GL (Fin 2) F → ℂ)) (L L' : ℂ → ℂ)
    (ω : Fˣ →* ℂˣ) : ¬ IsEpsilonFactor F Wsp L L' ω 0 := by
  rintro ⟨⟨a, b, ha, hε⟩, -⟩
  have h := hε 0
  simp only [Pi.zero_apply, mul_zero, Complex.exp_zero, mul_one] at h
  exact ha h.symm

/-- Exclusion through the functional equation: no `ε` is an ε-factor of the line `ℂ W₀` with
`L = L' = 1`, for any `ω` (`Φ(e, s, W₀) = 1` while `Φ̃(w, 1 - s, W₀) = 0`, so `ε = 0`).
Catalogue: nt-def-local-epsilon-factor-2. -/
theorem not_isEpsilonFactor_span_unitDiagIndicator [T1Space F] (ω : Fˣ →* ℂˣ) (ε : ℂ → ℂ) :
    ¬ IsEpsilonFactor F (ℂ ∙ unitDiagIndicator F) (fun _ => 1) (fun _ => 1) ω ε := by
  rintro ⟨⟨a, b, ha, hε⟩, hfe⟩
  have h := hfe (unitDiagIndicator F) (Submodule.mem_span_singleton_self _) 1 0
  have h1 : normalizedZetaIntegral F (fun _ => 1) 1 (unitDiagIndicator F) 1 = fun _ => 1 := by
    refine normalizedZetaIntegral_eq F _ 1 _ 1 (fun _ => 1) (differentiable_const 1) 0
      (fun _ _ => one_ne_zero) fun s _ => ?_
    have := zetaIntegral_smul_unitDiagIndicator_one F 1 s
    rw [one_smul] at this
    rw [this, one_mul]
  have h2 : normalizedZetaIntegral F (fun _ => 1) ω⁻¹ (unitDiagIndicator F)
      (weylElement F * 1) = fun _ => 0 := by
    refine normalizedZetaIntegral_eq F _ _ _ _ (fun _ => 0) (differentiable_const 0) 0
      (fun _ _ => one_ne_zero) fun s _ => ?_
    rw [mul_zero, zetaIntegral]
    simp only [mul_one, unitDiagIndicator_mirabolicMk_mul_weyl, zero_mul, integral_zero]
  rw [h1, h2, hε] at h
  simp only [mul_one] at h
  exact mul_ne_zero ha (Complex.exp_ne_zero _) h.symm

/-- `ε(s, π, ψ)` never vanishes.
Catalogue: nt-def-local-epsilon-factor-2. -/
theorem KirillovModel.epsilonFactor_ne_zero (K : KirillovModel F ψ ρ)
    (K' : KirillovModel F ψ ρ.contragredient) (s : ℂ) : K.epsilonFactor K' s ≠ 0 := by
  rw [KirillovModel.epsilonFactor]
  split_ifs with h
  · obtain ⟨a, b, ha, hε⟩ := h.choose_spec.1
    rw [hε]
    exact mul_ne_zero ha (Complex.exp_ne_zero _)
  · exact one_ne_zero

omit [IsNonarchimedeanLocalField F] in
/-- `⟨φ, χ⟩ = χ(-1) φ̂(χ)`: the pairing against a character is a Mellin transform at `-1`.
Catalogue: nt-not-bilinear-pairing-1-2-on-numerical-functions-on-f. -/
theorem reflectedPairing_character (φ : Fˣ → ℂ) (χ : Fˣ →* ℂˣ) :
    reflectedPairing F φ (fun a => χ a) = (χ (-1) : ℂ) * mellin F φ χ := by
  rw [reflectedPairing, mellin, ← integral_const_mul]
  congr 1
  funext a
  rw [← neg_one_mul a, map_mul, Units.val_mul]
  ring

omit [IsNonarchimedeanLocalField F] in
/-- `⟨φ₁(b ·), φ₂(b ·)⟩ = ⟨φ₁, φ₂⟩` (invariance of `d^×a`).
Catalogue: nt-not-bilinear-pairing-1-2-on-numerical-functions-on-f. -/
theorem reflectedPairing_comp_mul [MeasurableMul Fˣ] (φ₁ φ₂ : Fˣ → ℂ) (b : Fˣ) :
    reflectedPairing F (fun a => φ₁ (b * a)) (fun a => φ₂ (b * a)) = reflectedPairing F φ₁ φ₂ := by
  by_cases h : ∃ m : Measure Fˣ, m.IsHaarMeasure ∧ m (Set.range (unitsEmbedding F)) = 1
  · have : (multiplicativeHaar F).IsHaarMeasure := by
      rw [multiplicativeHaar, dif_pos h]; exact h.choose_spec.1
    simp only [reflectedPairing, mul_neg]
    exact integral_mul_left_eq_self (fun a => φ₁ a * φ₂ (-a)) b
  · simp [reflectedPairing, multiplicativeHaar, dif_neg h]

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [MeasurableSpace Fˣ] [BorelSpace Fˣ] in
/-- The chosen decomposition is one: `φ = φ₁ + π(w)φ₂` with `φᵢ ∈ V₀`, when one exists.
Catalogue: nt-con-invariant-pairing-realising-the-contragredient-as-a-twist. -/
theorem weylSplit_spec {U : Submodule ℂ (Fˣ → ℂ)} (π : Representation ℂ (GL (Fin 2) F) U)
    (φ : U) (h : ∃ p : U × U, (p.1 : Fˣ → ℂ) ∈ compactlySupportedLocallyConstant Fˣ ℂ ∧
      (p.2 : Fˣ → ℂ) ∈ compactlySupportedLocallyConstant Fˣ ℂ ∧
      φ = p.1 + π (weylElement F) p.2) :
    ((weylSplit F π φ).1 : Fˣ → ℂ) ∈ compactlySupportedLocallyConstant Fˣ ℂ ∧
      ((weylSplit F π φ).2 : Fˣ → ℂ) ∈ compactlySupportedLocallyConstant Fˣ ℂ ∧
      φ = (weylSplit F π φ).1 + π (weylElement F) (weylSplit F π φ).2 := by
  rw [weylSplit, dif_pos h]
  exact h.choose_spec

/-- `a ↦ f(a) g(-a)` is integrable for `f, g ∈ S(F^×)`. -/
theorem integrable_reflected {f g : Fˣ → ℂ} (hf : f ∈ compactlySupportedLocallyConstant Fˣ ℂ)
    (hg : g ∈ compactlySupportedLocallyConstant Fˣ ℂ) :
    Integrable (fun a => f a * g (-a)) (multiplicativeHaar F) := by
  have hfin : IsFiniteMeasureOnCompacts (multiplicativeHaar F) := by
    rw [multiplicativeHaar]
    split_ifs with h
    · have := h.choose_spec.1; infer_instance
    · infer_instance
  have hneg : (fun a : Fˣ => g (-a)) = fun a => g ((-1) * a) := funext fun a => by rw [neg_one_mul]
  have hc : Continuous fun a : Fˣ => g (-a) := by
    rw [hneg]; exact hg.1.continuous.comp (continuous_const.mul continuous_id)
  exact (hf.1.continuous.mul hc).integrable_of_hasCompactSupport hf.2.mul_right

/-- For the trivial representation on `V = V₀ = S(F^×)` (so `π(w) = 1`), `β = ⟨·, ·⟩`: the four
terms of `β` add up to the pairing of the sums.
Catalogue: nt-con-invariant-pairing-realising-the-contragredient-as-a-twist. -/
theorem weylPairing_trivial (φ φ' : compactlySupportedLocallyConstant Fˣ ℂ) :
    weylPairing F (Representation.trivial ℂ (GL (Fin 2) F) _)
      (Representation.trivial ℂ (GL (Fin 2) F) _) φ φ' = reflectedPairing F φ φ' := by
  have hs : ∀ χ : compactlySupportedLocallyConstant Fˣ ℂ, ∃ p : _ × _,
      ((p.1 : compactlySupportedLocallyConstant Fˣ ℂ) : Fˣ → ℂ) ∈
        compactlySupportedLocallyConstant Fˣ ℂ ∧
      ((p.2 : compactlySupportedLocallyConstant Fˣ ℂ) : Fˣ → ℂ) ∈
        compactlySupportedLocallyConstant Fˣ ℂ ∧
      χ = p.1 + Representation.trivial ℂ (GL (Fin 2) F) _ (weylElement F) p.2 :=
    fun χ => ⟨(χ, 0), χ.2, zero_mem _, by simp⟩
  obtain ⟨h1, h2, he⟩ := weylSplit_spec F _ φ (hs φ)
  obtain ⟨h1', h2', he'⟩ := weylSplit_spec F _ φ' (hs φ')
  have key : ∀ f₁ f₂ g₁ g₂ : Fˣ → ℂ, f₁ ∈ compactlySupportedLocallyConstant Fˣ ℂ →
      f₂ ∈ compactlySupportedLocallyConstant Fˣ ℂ → g₁ ∈ compactlySupportedLocallyConstant Fˣ ℂ →
      g₂ ∈ compactlySupportedLocallyConstant Fˣ ℂ →
      reflectedPairing F (f₁ + f₂) (g₁ + g₂) = reflectedPairing F f₁ g₁ +
        reflectedPairing F f₁ g₂ + reflectedPairing F f₂ g₁ + reflectedPairing F f₂ g₂ := by
    intro f₁ f₂ g₁ g₂ hf₁ hf₂ hg₁ hg₂
    simp only [reflectedPairing]
    rw [← integral_add (integrable_reflected F hf₁ hg₁) (integrable_reflected F hf₁ hg₂), add_assoc,
      ← integral_add (integrable_reflected F hf₂ hg₁) (integrable_reflected F hf₂ hg₂),
      ← integral_add (f := fun a => f₁ a * g₁ (-a) + f₁ a * g₂ (-a))
        (g := fun a => f₂ a * g₁ (-a) + f₂ a * g₂ (-a))
        ((integrable_reflected F hf₁ hg₁).add (integrable_reflected F hf₁ hg₂))
        ((integrable_reflected F hf₂ hg₁).add (integrable_reflected F hf₂ hg₂))]
    congr 1
    funext a
    simp only [Pi.add_apply]
    ring
  simp only [Representation.trivial_apply] at he he'
  simp only [weylPairing, Representation.trivial_apply]
  conv_rhs => rw [he, he']
  exact (key _ _ _ _ h1 h2 h1' h2').symm

end IsNonarchimedeanLocalField.GLTwo.Sanity
