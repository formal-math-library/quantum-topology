import Canon.NumberTheory.Automorphic.FiniteFunction
import Mathlib.Topology.LocallyConstant.Basic

open scoped ValuativeRel
open MeasureTheory (distribHaarChar)
open IsNonarchimedeanLocalField

noncomputable section

namespace FiniteFunction.Sanity

/-- The group `ℤ/2` with the indiscrete topology. -/
def IndiscreteTwo : Type := ZMod 2

instance : AddCommGroup IndiscreteTwo := inferInstanceAs (AddCommGroup (ZMod 2))
instance : DecidableEq IndiscreteTwo := inferInstanceAs (DecidableEq (ZMod 2))
instance : TopologicalSpace IndiscreteTwo := ⊤

/-- If every translate `f ∘ t`, `t ∈ T`, is a multiple of `f`, then `f` is `T`-finite. -/
theorem mem_translationFinite_of_eigen {X : Type*} {T : Set (X → X)} {f : X → ℂ}
    (h : ∀ t ∈ T, ∃ c : ℂ, f ∘ t = c • f) : f ∈ Function.translationFinite T := by
  change FiniteDimensional ℂ (Submodule.span ℂ _)
  have := FiniteDimensional.span_of_finite ℂ (Set.finite_singleton f)
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ {f})
    ((Submodule.span_le).2 ?_)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨c, hc⟩ := h t ht
  change f ∘ t ∈ Submodule.span ℂ {f}
  rw [hc]
  exact Submodule.smul_mem _ c (Submodule.mem_span_singleton_self f)

/-- Precomposing a `T`-finite function with a map commuting with every `t ∈ T` gives a
`T`-finite function. -/
theorem comp_mem_translationFinite {X : Type*} {T : Set (X → X)} {f : X → ℂ}
    (hf : f ∈ Function.translationFinite T) (φ : X → X) (hφ : ∀ t ∈ T, φ ∘ t = t ∘ φ) :
    f ∘ φ ∈ Function.translationFinite T := by
  change FiniteDimensional ℂ _ at hf ⊢
  refine Submodule.finiteDimensional_of_le
    (S₂ := (Submodule.span ℂ ((f ∘ ·) '' T)).map (LinearMap.funLeft ℂ ℂ φ))
    ((Submodule.span_le).2 ?_)
  rintro _ ⟨t, ht, rfl⟩
  refine ⟨f ∘ t, Submodule.subset_span ⟨t, ht, rfl⟩, ?_⟩
  change (f ∘ t) ∘ φ = (f ∘ φ) ∘ t
  rw [Function.comp_assoc, Function.comp_assoc, hφ t ht]

/-- If `φ ∘ t` is again in `T` for every `t ∈ T`, precomposition with `φ` preserves
`T`-finiteness. -/
theorem comp_mem_translationFinite_of_absorb {X : Type*} {T : Set (X → X)} {f : X → ℂ}
    (hf : f ∈ Function.translationFinite T) (φ : X → X) (hφ : ∀ t ∈ T, ∃ t' ∈ T, φ ∘ t = t') :
    f ∘ φ ∈ Function.translationFinite T := by
  change FiniteDimensional ℂ _ at hf ⊢
  refine Submodule.finiteDimensional_of_le (S₂ := Submodule.span ℂ ((f ∘ ·) '' T))
    ((Submodule.span_le).2 ?_)
  rintro _ ⟨t, ht, rfl⟩
  obtain ⟨t', ht', e⟩ := hφ t ht
  exact Submodule.subset_span ⟨t', ht', by rw [← e]; rfl⟩

/-- A quasi-character `χ : H → ℂˣ` of a commutative topological group is finite (its
translates span `ℂχ`). -/
theorem quasiCharacter_mem_finiteFunctions {H : Type*} [CommGroup H] [TopologicalSpace H]
    (χ : H →ₜ* ℂˣ) : (fun h => (χ h : ℂ)) ∈ finiteFunctions H := by
  refine ⟨Units.continuous_val.comp (map_continuous χ), mem_translationFinite_of_eigen ?_⟩
  rintro _ ⟨h, rfl⟩
  exact ⟨χ h, funext fun x => by simp [mul_comm]⟩

/-- The identity `x ↦ x` of `ℝ` is a finite function (its translates span `{1, x}`), although
it is not a multiple of a character. -/
theorem ofReal_mem_addFiniteFunctions : (fun x : ℝ => (x : ℂ)) ∈ addFiniteFunctions ℝ := by
  refine ⟨Complex.continuous_ofReal, ?_⟩
  change FiniteDimensional ℂ (Submodule.span ℂ _)
  have := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_singleton (fun x : ℝ => (x : ℂ))).insert (fun _ : ℝ => (1 : ℂ)))
  refine Submodule.finiteDimensional_of_le
    (S₂ := Submodule.span ℂ (insert (fun _ : ℝ => (1 : ℂ)) {fun x : ℝ => (x : ℂ)}))
    ((Submodule.span_le).2 ?_)
  rintro _ ⟨_, ⟨h, rfl⟩, rfl⟩
  have e : ((fun x : ℝ => (x : ℂ)) ∘ fun x => x + h) =
      (fun x : ℝ => (x : ℂ)) + (h : ℂ) • fun _ : ℝ => (1 : ℂ) := by
    funext x
    simp
  change ((fun x : ℝ => (x : ℂ)) ∘ fun x => x + h) ∈ Submodule.span ℂ _
  rw [e]
  exact Submodule.add_mem _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl))
    (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))

/-- Non-instance: the indicator of `0` on `ℤ` is not finite (its translates are linearly
independent). -/
theorem indicator_zero_not_mem_addFiniteFunctions :
    (fun n : ℤ => if n = 0 then (1 : ℂ) else 0) ∉ addFiniteFunctions ℤ := by
  rintro ⟨-, hfin⟩
  let f : ℤ → ℂ := fun n => if n = 0 then 1 else 0
  let V := Submodule.span ℂ ((f ∘ ·) '' Set.range fun (h : ℤ) (x : ℤ) => x + h)
  have : FiniteDimensional ℂ V := hfin
  have : IsNoetherian ℂ V := IsNoetherian.iff_fg.2 inferInstance
  let v : ℤ → V := fun h => ⟨f ∘ fun x => x + h, Submodule.subset_span ⟨_, ⟨h, rfl⟩, rfl⟩⟩
  have hv : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s g hg i hi
    have := congrArg (fun w : V => (w : ℤ → ℂ) (-i)) hg
    simpa [v, f, Submodule.coe_sum, Finset.sum_apply, neg_add_eq_zero, Finset.sum_ite_eq, hi]
      using this
  have := hv.finite_of_isNoetherian
  exact not_finite ℤ

/-- The indicator of `0` on the indiscrete `ℤ/2` is not continuous. -/
theorem indicator_not_continuous :
    ¬ Continuous (fun x : IndiscreteTwo => if x = 0 then (1 : ℂ) else 0) := by
  intro hc
  rcases (TopologicalSpace.isOpen_top_iff _).1
      (hc.isOpen_preimage {z : ℂ | z ≠ 0} isOpen_ne) with h | h
  · have h0 : (0 : IndiscreteTwo) ∈
        (fun x : IndiscreteTwo => if x = 0 then (1 : ℂ) else 0) ⁻¹' {z | z ≠ 0} := by simp
    rw [h] at h0
    exact h0
  · have hne : ((1 : ZMod 2) : IndiscreteTwo) ≠ 0 := by decide
    have h1 : ((1 : ZMod 2) : IndiscreteTwo) ∈
        (fun x : IndiscreteTwo => if x = 0 then (1 : ℂ) else 0) ⁻¹' {z | z ≠ 0} :=
      h ▸ Set.mem_univ _
    exact h1 (if_neg hne)

/-- Non-instance (additive): on the indiscrete `ℤ/2` the indicator of `0` has two translates but
is not a finite function, being discontinuous. -/
theorem indicator_not_mem_addFiniteFunctions_indiscrete :
    (fun x : IndiscreteTwo => if x = 0 then (1 : ℂ) else 0) ∉ addFiniteFunctions IndiscreteTwo :=
  fun h => indicator_not_continuous h.1

/-- Non-instance (multiplicative): on the indiscrete `ℤ/2` the indicator of `1` has two
translates but is not a finite function, being discontinuous. -/
theorem indicator_not_mem_finiteFunctions_indiscrete :
    (fun x : Multiplicative IndiscreteTwo => if Multiplicative.toAdd x = 0 then (1 : ℂ) else 0) ∉
      finiteFunctions (Multiplicative IndiscreteTwo) :=
  fun h => indicator_not_continuous h.1

/-- On `H = {pt} × ℤ × ℝ`, `ξ₁(pt, 3, 5/2) = 3` and `ξ₂(pt, 3, 5/2) = 5/2`. -/
theorem coordinateProjection_eval :
    coordinateProjection (H₀ := Unit) (m := 1) (n := 1) 0 ((), ![3], ![5 / 2]) = 3 ∧
      coordinateProjection (H₀ := Unit) (m := 1) (n := 1) 1 ((), ![3], ![5 / 2]) = 5 / 2 := by
  constructor
  · rw [coordinateProjection, show (0 : Fin (1 + 1)) = Fin.castAdd 1 0 from rfl, Fin.append_left]
    simp
  · rw [coordinateProjection, show (1 : Fin (1 + 1)) = Fin.natAdd 1 0 from rfl, Fin.append_right]
    simp

/-- With all exponents `0` the monomial `χ · ∏ ξ_i^{p_i}` is `χ`. -/
theorem monomialFunction_zero {H₀ : Type*} [AddCommGroup H₀] {m n : ℕ}
    (χ : AddChar (H₀ × (Fin m → ℤ) × (Fin n → ℝ)) ℂ) : monomialFunction χ 0 = ⇑χ := by
  funext h
  simp [monomialFunction]

/-- With `χ = 1` and the exponent `1` at `i` (and `0` elsewhere) the monomial is `ξ_i`. -/
theorem monomialFunction_one_single {H₀ : Type*} [AddCommGroup H₀] {m n : ℕ} (i : Fin (m + n))
    (h : H₀ × (Fin m → ℤ) × (Fin n → ℝ)) :
    monomialFunction (1 : AddChar (H₀ × (Fin m → ℤ) × (Fin n → ℝ)) ℂ) (Pi.single i 1) h =
      coordinateProjection i h := by
  rw [monomialFunction, AddChar.one_apply, one_mul, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

section Field

variable (F : Type*) [Field F]

/-- `diag(α)` as a matrix. -/
theorem val_diagonalUnits (α : Fin 2 → Fˣ) :
    (diagonalUnits F α : Matrix (Fin 2) (Fin 2) F) = Matrix.diagonal fun i => (α i : F) := by
  rfl

/-- `diagonalUnits (α₁, α₂)` is the matrix `[α₁, 0; 0, α₂]` (`α₁` in the upper left). -/
theorem diagonalUnits_pair (α₁ α₂ : Fˣ) :
    (diagonalUnits F ![α₁, α₂] : Matrix (Fin 2) (Fin 2) F) = !![(α₁ : F), 0; 0, (α₂ : F)] := by
  rw [val_diagonalUnits]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- `diag(1, 1) = 1`. -/
theorem diagonalUnits_one_one : diagonalUnits F ![1, 1] = 1 := by
  rw [show (![1, 1] : Fin 2 → Fˣ) = 1 from funext fun i => by fin_cases i <;> rfl]
  exact map_one _

/-- `det [1, x; 0, 1] = 1`. -/
theorem det_upperRightHom (x : F) :
    Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.upperRightHom x) = 1 := by
  ext
  simp [Matrix.det_fin_two_of]

/-- `diag(α) [1, x; 0, 1] = [1, α₁ x α₂⁻¹; 0, 1] diag(α)`. -/
theorem diagonalUnits_mul_upperRightHom (α : Fin 2 → Fˣ) (x : F) :
    diagonalUnits F α * Matrix.GeneralLinearGroup.upperRightHom x =
      Matrix.GeneralLinearGroup.upperRightHom ((α 0 : F) * x * (α 1 : F)⁻¹) *
        diagonalUnits F α := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [val_diagonalUnits, Matrix.mul_apply, Matrix.diagonal_apply, Units.ne_zero]

/-- `diag(a, 1) diag(b, 1) = diag(a b, 1)`. -/
theorem diagonalUnits_mul_diagonalUnits (a b : Fˣ) :
    diagonalUnits F ![a, 1] * diagonalUnits F ![b, 1] = diagonalUnits F ![a * b, 1] := by
  rw [← map_mul]
  congr 1
  funext i
  fin_cases i <;> simp

end Field

section LocalField

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- For every quasi-character `χ` of `F^×`, `g ↦ χ(det g)` lies in `B_F`: it is `K`-finite and
`A_F`-finite without being `K`- or `A_F`-invariant in general. -/
theorem quasiCharacter_det_mem_spaceB (χ : Fˣ →ₜ* ℂˣ) :
    (fun g : GL (Fin 2) F => (χ (Matrix.GeneralLinearGroup.det g) : ℂ)) ∈ spaceB F := by
  refine ⟨Units.continuous_val.comp
      ((map_continuous χ).comp Matrix.GeneralLinearGroup.continuous_det),
    mem_translationFinite_of_eigen ?_, fun x g => ?_, mem_translationFinite_of_eigen ?_⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨χ (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.map 𝒪[F].subtype k)),
      funext fun g => by simp [mul_comm]⟩
  · change (χ (Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.upperRightHom x * g)) : ℂ) =
      χ (Matrix.GeneralLinearGroup.det g)
    rw [map_mul, det_upperRightHom, one_mul]
  · rintro _ ⟨α, rfl⟩
    exact ⟨χ (Matrix.GeneralLinearGroup.det (diagonalUnits F α)), funext fun g => by simp⟩

/-- `B_F` is invariant under left translation by `A_F`. -/
theorem leftTranslate_mem_spaceB {f : GL (Fin 2) F → ℂ} (hf : f ∈ spaceB F)
    (α : Fin 2 → Fˣ) : (fun g => f (diagonalUnits F α * g)) ∈ spaceB F := by
  obtain ⟨hc, hK, hN, hA⟩ := hf
  refine ⟨hc.comp (continuous_const.mul continuous_id), ?_, fun x g => ?_, ?_⟩
  · refine comp_mem_translationFinite hK (diagonalUnits F α * ·) ?_
    rintro _ ⟨k, rfl⟩
    exact funext fun x => (mul_assoc _ _ _).symm
  · dsimp only
    rw [← mul_assoc, diagonalUnits_mul_upperRightHom, mul_assoc, hN]
  · refine comp_mem_translationFinite_of_absorb hA (diagonalUnits F α * ·) ?_
    rintro _ ⟨β, rfl⟩
    exact ⟨_, ⟨α * β, rfl⟩, funext fun x => by simp [map_mul, mul_assoc]⟩

omit [IsNonarchimedeanLocalField F] in
/-- Non-instance: the indicator of the identity is not in `B_F` (it is not left
`N_F`-invariant: `[1, 1; 0, 1] ≠ 1`). -/
theorem indicator_one_not_mem_spaceB [DecidableEq (GL (Fin 2) F)] :
    (fun g : GL (Fin 2) F => if g = 1 then (1 : ℂ) else 0) ∉ spaceB F := by
  rintro ⟨-, -, hN, -⟩
  have h := hN 1 1
  have hne : Matrix.GeneralLinearGroup.upperRightHom (1 : F) ≠ 1 := by
    intro h1
    rw [← AddChar.map_zero_eq_one (Matrix.GeneralLinearGroup.upperRightHom (R := F))] at h1
    exact one_ne_zero (Matrix.GeneralLinearGroup.injective_upperRightHom h1)
  simp only [mul_one, if_neg hne, ↓reduceIte] at h
  exact zero_ne_one h

omit [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
/-- If `diag(a, 1)` lies in `K = GL(2, 𝒪_F)` then `a ∈ 𝒪_F`. -/
theorem mem_integer_of_diagonalUnits_mem (a : Fˣ)
    (h : diagonalUnits F ![a, 1] ∈
      (Matrix.GeneralLinearGroup.map (n := Fin 2) 𝒪[F].subtype).range) :
    (a : F) ∈ 𝒪[F] := by
  obtain ⟨k, hk⟩ := h
  have e := congrArg (fun g : GL (Fin 2) F => (g : Matrix (Fin 2) (Fin 2) F) 0 0) hk
  simp only [Matrix.GeneralLinearGroup.map_apply, val_diagonalUnits, Matrix.diagonal_apply_eq,
    Matrix.cons_val_zero] at e
  exact e ▸ (k 0 0).2

/-- There is `ϖ ∈ F^×` (a uniformiser) with `diag(ϖ^m, 1) ∈ GL(2, 𝒪_F)` iff
`m = 0`. -/
theorem exists_diagonalUnits_zpow_mem_iff : ∃ ϖ : Fˣ, ∀ m : ℤ,
    diagonalUnits F ![ϖ ^ m, 1] ∈
      (Matrix.GeneralLinearGroup.map (n := Fin 2) 𝒪[F].subtype).range ↔ m = 0 := by
  obtain ⟨ϖ₀, hϖ₀⟩ := IsDiscreteValuationRing.exists_irreducible 𝒪[F]
  have h0 : (ϖ₀ : F) ≠ 0 := fun h => hϖ₀.ne_zero (Subtype.ext h)
  let ϖ : Fˣ := Units.mk0 _ h0
  have hinv : ((ϖ⁻¹ : Fˣ) : F) ∉ 𝒪[F] := fun h =>
    hϖ₀.not_isUnit (IsUnit.of_mul_eq_one ⟨_, h⟩ (Subtype.ext (by simp [ϖ, h0])))
  have hneg : ∀ j : ℤ, j < 0 → ((ϖ ^ j : Fˣ) : F) ∉ 𝒪[F] := by
    intro j hj h
    obtain ⟨n, rfl⟩ := Int.exists_eq_neg_ofNat (le_of_lt hj)
    obtain ⟨n, rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
    refine hinv ?_
    have e : (ϖ⁻¹ : Fˣ) = ϖ ^ (-((n + 1 : ℕ) : ℤ)) * ϖ ^ n := by
      rw [zpow_neg, zpow_natCast, pow_succ]
      group
    rw [e, Units.val_mul, Units.val_pow_eq_pow_val]
    exact mul_mem h (pow_mem ϖ₀.2 n)
  refine ⟨ϖ, fun m => ⟨fun hm => ?_, fun hm => ?_⟩⟩
  · have e : diagonalUnits F ![ϖ ^ (-m), 1] = (diagonalUnits F ![ϖ ^ m, 1])⁻¹ := by
      refine eq_inv_of_mul_eq_one_left ?_
      rw [diagonalUnits_mul_diagonalUnits, ← zpow_add, neg_add_cancel, zpow_zero,
        diagonalUnits_one_one]
    have h1 := mem_integer_of_diagonalUnits_mem F _ hm
    have h2 := mem_integer_of_diagonalUnits_mem F _ (e ▸ Subgroup.inv_mem _ hm)
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hneg m hlt h1
    · exact hneg (-m) (by omega) h2
  · rw [hm, zpow_zero, diagonalUnits_one_one]
    exact Subgroup.one_mem _

/-- Non-instance: the indicator of `K = GL(2, 𝒪_F)` is not in `B_F`. It is continuous and right
`K`-invariant; the proof refutes left `A_F`-finiteness only: for a uniformiser `ϖ` the left
translates `g ↦ 1_K(diag(ϖ^n, 1) g)`, `n ∈ ℤ`, are linearly independent (evaluate at
`diag(ϖ^{-i}, 1)`). -/
theorem indicator_K_not_mem_spaceB [DecidablePred (· ∈ (Matrix.GeneralLinearGroup.map
      (n := Fin 2) 𝒪[F].subtype).range)] :
    (fun g : GL (Fin 2) F =>
      if g ∈ (Matrix.GeneralLinearGroup.map (n := Fin 2) 𝒪[F].subtype).range then (1 : ℂ)
      else 0) ∉ spaceB F := by
  rintro ⟨-, -, -, hA⟩
  obtain ⟨ϖ, hϖ⟩ := exists_diagonalUnits_zpow_mem_iff F
  set f : GL (Fin 2) F → ℂ := fun g =>
    if g ∈ (Matrix.GeneralLinearGroup.map (n := Fin 2) 𝒪[F].subtype).range then 1 else 0
  let V := Submodule.span ℂ ((f ∘ ·) '' Set.range fun (α : Fin 2 → Fˣ) (x : GL (Fin 2) F) =>
    diagonalUnits F α * x)
  have : FiniteDimensional ℂ V := hA
  let v : ℤ → V := fun n => ⟨f ∘ (diagonalUnits F ![ϖ ^ n, 1] * ·),
    Submodule.subset_span ⟨_, ⟨_, rfl⟩, rfl⟩⟩
  have hv : LinearIndependent ℂ v := by
    rw [linearIndependent_iff']
    intro s c hc i hi
    have e := congrArg
      (fun w : V => (w : GL (Fin 2) F → ℂ) (diagonalUnits F ![ϖ ^ (-i), 1])) hc
    simp only [v, f, Submodule.coe_sum, Submodule.coe_smul, Finset.sum_apply, Pi.smul_apply,
      Function.comp_apply, diagonalUnits_mul_diagonalUnits, ← zpow_add, hϖ, ← sub_eq_add_neg,
      sub_eq_zero, smul_eq_mul, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', if_pos hi,
      ZeroMemClass.coe_zero, Pi.zero_apply] at e
    exact e
  exact Module.Finite.not_linearIndependent_of_infinite v hv

/-- Characterisation (the transformation-law half of `B(µ₁, µ₂, 0) = B(µ₁, µ₂)`):
`B(µ₁, µ₂, 0)` is the space of `f ∈ B_F` with
`f(diag(α₁, α₂) g) = |α₁/α₂|^{1/2} µ₁(α₁) µ₂(α₂) f(g)`, the principal-series law. -/
theorem mem_spaceBPair_zero_iff (μ₁ μ₂ : Fˣ →ₜ* ℂˣ) (f : GL (Fin 2) F → ℂ) :
    f ∈ spaceBPair F μ₁ μ₂ 0 ↔ f ∈ spaceB F ∧ ∀ (α₁ α₂ : Fˣ) (g : GL (Fin 2) F),
      f (diagonalUnits F ![α₁, α₂] * g) =
        (((distribHaarChar F (α₁ / α₂) : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (μ₁ α₁ : ℂ) *
          (μ₂ α₂ : ℂ) * f g := by
  constructor
  · rintro ⟨hf, c, hc⟩
    have h1 : ∀ g, f g = c (μ₁, μ₂) 0 0 g := fun g => by
      have := hc 1 1 g
      simpa [spaceBExpansion, diagonalUnits_one_one, Finset.Nat.antidiagonal_zero] using this
    refine ⟨hf, fun α₁ α₂ g => ?_⟩
    rw [hc, h1 g]
    simp only [spaceBExpansion, Finset.sum_singleton, zero_add, Finset.range_one,
      Finset.Nat.antidiagonal_zero, pow_zero, mul_one]
    ring
  · rintro ⟨hf, h⟩
    refine ⟨hf, fun _ _ _ => f, fun α₁ α₂ g => ?_⟩
    rw [h]
    simp only [spaceBExpansion, Finset.sum_singleton, zero_add, Finset.range_one,
      Finset.Nat.antidiagonal_zero, pow_zero, mul_one]
    ring

/-- Degenerate case: for the empty set of pairs, `B(∅, M) = 0`. -/
theorem spaceBFiltration_empty (M : ℕ) : spaceBFiltration F ∅ M = ⊥ := by
  refine eq_bot_iff.2 fun f ⟨_, c, hc⟩ => (Submodule.mem_bot ℂ).2 (funext fun g => ?_)
  have := hc 1 1 g
  simpa [spaceBExpansion, diagonalUnits_one_one] using this

/-- The filtration is increasing in `M`: `B(S, M) ⊆ B(S, M')` for `M ≤ M'`. -/
theorem spaceBFiltration_mono (S : Finset ((Fˣ →ₜ* ℂˣ) × (Fˣ →ₜ* ℂˣ))) {M M' : ℕ}
    (hM : M ≤ M') : spaceBFiltration F S M ≤ spaceBFiltration F S M' := by
  classical
  rintro f ⟨hf, c, hc⟩
  refine ⟨hf, fun p m n => if m + n ≤ M then c p m n else 0, fun α₁ α₂ g => ?_⟩
  rw [hc]
  simp only [spaceBExpansion]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  refine (Finset.sum_congr rfl fun k hk => ?_).trans
    (Finset.sum_subset (s₁ := Finset.range (M + 1))
      (Finset.range_subset_range.2 (by omega)) fun k _ hk => ?_)
  · refine Finset.sum_congr rfl fun mn hmn => ?_
    rw [Finset.mem_antidiagonal] at hmn
    rw [Finset.mem_range] at hk
    simp [hmn, show k ≤ M by omega]
  · refine Finset.sum_eq_zero fun mn hmn => ?_
    rw [Finset.mem_antidiagonal] at hmn
    rw [Finset.mem_range] at hk
    simp [hmn, show ¬ k ≤ M by omega]

end LocalField

end FiniteFunction.Sanity
