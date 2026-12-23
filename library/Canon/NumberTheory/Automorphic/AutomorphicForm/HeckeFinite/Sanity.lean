import Canon.NumberTheory.Automorphic.AutomorphicForm.HeckeFinite

open Matrix.GeneralLinearGroup AutomorphicForm.GLTwo
open scoped NNReal

noncomputable section

namespace AutomorphicForm.GLTwo.HeckeFiniteSanity

/-- The norm `|a| = ‖a‖₊` on `ℝˣ`. -/
def absR : ℝˣ →* ℝ≥0 := (nnnormHom : ℝ →*₀ ℝ≥0).toMonoidHom.comp (Units.coeHom ℝ)

private theorem absR_apply (a : ℝˣ) : (absR a : ℝ) = |(a : ℝ)| := by
  simp [absR, Real.norm_eq_abs]

/-- The trivial norm on `ℝˣ`. -/
abbrev absOne : ℝˣ →* ℝ≥0 := 1

/-- The trivial quasi-character of `ℚ^×\ℝ^×`. -/
def trivialChar : QuasiCharacter ℝ ℚ := ⟨1, fun _ => rfl⟩

private theorem trivialChar_apply (a : ℝˣ) : ((trivialChar.1 a : ℂˣ) : ℂ) = 1 := rfl

private theorem coe_torusElement {A : Type*} [CommRing A] [TopologicalSpace A] (a₁ a₂ : Aˣ) :
    ((torusElement a₁ a₂ : GL (Fin 2) A) : Matrix (Fin 2) (Fin 2) A) =
      Matrix.diagonal ![(a₁ : A), a₂] := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private theorem torusElement_one {A : Type*} [CommRing A] [TopologicalSpace A] :
    torusElement (1 : Aˣ) 1 = 1 :=
  Units.ext <| by
    rw [coe_torusElement]; ext i j; fin_cases i <;> fin_cases j <;> simp

private theorem coe_upperRightHom (x : ℝ) :
    ((upperRightHom x : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, x; 0, 1] := rfl

/-- `w = [0, 1; 1, 0]`. -/
def weyl : GL (Fin 2) ℝ :=
  ⟨!![0, 1; 1, 0], !![0, 1; 1, 0], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

private theorem coe_weyl : ((weyl : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![0, 1; 1, 0] :=
  rfl

/-- `[1, 0; 1, 1]`. -/
def lowerOne : GL (Fin 2) ℝ :=
  ⟨!![1, 0; 1, 1], !![1, 0; -1, 1], by simp [Matrix.one_fin_two],
    by simp [Matrix.one_fin_two]⟩

private theorem coe_lowerOne :
    ((lowerOne : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) = !![1, 0; 1, 1] := rfl

/-- `g ↦ g₂₁`. -/
def entry10 (g : GL (Fin 2) ℝ) : ℂ := (((g : Matrix (Fin 2) (Fin 2) ℝ) 1 0 : ℝ) : ℂ)

/-- `g ↦ g₁₁ g₂₂ / det g`, invariant on the left under every `diag(α, β)`, not under `N`. -/
def detRatio (g : GL (Fin 2) ℝ) : ℂ :=
  (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 * (g : Matrix (Fin 2) (Fin 2) ℝ) 1 1 /
    (g : Matrix (Fin 2) (Fin 2) ℝ).det : ℝ) : ℂ)

/-- `g ↦ g₂₁` is continuous and `N_A`-invariant but not invariant under `diag(1, 2)`, so it is not
in `B₀`. Catches (ii) imposed only on `diag(α, 1)`, or with the entries swapped.
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
theorem entry10_not_mem_unipotentTorusInvariant :
    entry10 ∉ unipotentTorusInvariant ℚ (⊥ : Subgroup (GL (Fin 2) ℝ)) := by
  rintro ⟨-, -, hA, -⟩
  have := hA 1 (Units.mk0 (2 : ℚ) two_ne_zero) weyl
  simp only [entry10, Units.val_mul, coe_torusElement, coe_weyl, Matrix.diagonal_mul,
    Units.coe_map, Units.val_mk0, Units.val_one, Matrix.cons_val_one, Matrix.of_apply,
    Matrix.cons_val', Matrix.empty_val', Matrix.cons_val_fin_one, Matrix.cons_val_zero] at this
  norm_num at this

/-- `g ↦ g₁₁ g₂₂ / det g` is invariant under every `diag(α, β)` but `n(1)` moves it at
`[1, 0; 1, 1]` (from `1` to `2`). Catches a dropped (i).
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
theorem detRatio_not_mem_unipotentTorusInvariant :
    detRatio ∉ unipotentTorusInvariant ℚ (⊥ : Subgroup (GL (Fin 2) ℝ)) := by
  rintro ⟨-, hN, -, -⟩
  have := hN 1 lowerOne
  simp only [detRatio, Units.val_mul, coe_upperRightHom, coe_lowerOne, Matrix.mul_fin_two,
    Matrix.det_fin_two_of, Matrix.of_apply, Matrix.cons_val', Matrix.empty_val',
    Matrix.cons_val_fin_one, Matrix.cons_val_zero, Matrix.cons_val_one] at this
  norm_num at this

/-- The constants satisfy (i)–(iii), for every `A`, `F`, `K`. Catches conditions that exclude
constants (a twisted (ii), a `K`-finiteness that fails for invariant vectors).
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
theorem one_mem_unipotentTorusInvariant {A : Type*} [CommRing A] [TopologicalSpace A]
    (F : Type*) [Field F] [Algebra F A] (K : Subgroup (GL (Fin 2) A)) :
    (fun _ => (1 : ℂ)) ∈ unipotentTorusInvariant F K :=
  ⟨continuous_const, fun _ _ => rfl, fun _ _ _ => rfl,
    FiniteDimensional.span_of_finite ℂ ((Set.finite_singleton fun _ => (1 : ℂ)).subset
      (by rintro _ ⟨t, -, rfl⟩; rfl))⟩

section General

variable {A : Type*} [CommRing A] [TopologicalSpace A] {V : Type*} {H : V → Type*}
  [∀ v, NonUnitalSemiring (H v)] [∀ v, Module ℂ (H v)] [∀ v, IsScalarTower ℂ (H v) (H v)]
  [∀ v, SMulCommClass ℂ (H v) (H v)] {ε : ∀ v, H v}
  [Fact (∀ᶠ v in Filter.cofinite, IsIdempotentElem (ε v))] {F : Type*} [Field F] [Algebra F A]
  {K : Subgroup (GL (Fin 2) A)} {Gv : V → Type*} [∀ v, Group (Gv v)]
  [∀ v, MeasurableSpace (Gv v)]

/-- Degenerate case: with at least one place and no local elementary idempotents there is no
elementary idempotent, so every function is Hecke-finite (iv is quantified over `ξ`). Catches
⸢for some `ξ`⸣ in place of ⸢for every `ξ`⸣.
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
theorem heckeFinite_eq_top_of_noIdempotent [Nonempty V] (ρ : HeckeAction A H ε K Gv) :
    heckeFinite ρ (fun _ _ => False) = ⊤ :=
  eq_top_iff.2 fun _ _ _ hξ => by
    obtain ⟨x, hx, -⟩ := hξ
    exact (hx (Classical.arbitrary V)).elim

/-- Positive instance: the constant `1` lies in `B` when there is no elementary idempotent.
Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
theorem one_mem_spaceB_of_noIdempotent [Nonempty V] (ρ : HeckeAction A H ε K Gv) :
    (fun _ => (1 : ℂ)) ∈ spaceB F ρ (fun _ _ => False) :=
  Submodule.mem_inf.2 ⟨one_mem_unipotentTorusInvariant F K,
    (heckeFinite_eq_top_of_noIdempotent ρ).symm ▸ Submodule.mem_top⟩

/-- Characterisation: every element of `B` is Hecke-finite (condition (iv)). Catches a dropped
(iv). Catalogue: nt-def-space-b-of-nf-and-af-invariant-k-finite-hecke-finite-functio. -/
theorem spaceB_le_heckeFinite (ρ : HeckeAction A H ε K Gv) (P : ∀ v, H v → Prop) :
    spaceB F ρ P ≤ heckeFinite ρ P :=
  inf_le_right

/-- Characterisation: a chosen family realises the expansion whenever one exists.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
theorem isotypicExpansion_isotypicComponents (absI : Aˣ →* ℝ≥0) (φ : GL (Fin 2) A → ℂ)
    (h : ∃ c, isotypicExpansion F absI c = torusRestriction φ) :
    isotypicExpansion F absI (isotypicComponents F absI φ) = torusRestriction φ := by
  unfold isotypicComponents
  rw [dif_pos h]
  exact h.choose_spec

private theorem isotypicExpansion_single (absI : Aˣ →* ℝ≥0)
    (i : QuasiCharacter A F × QuasiCharacter A F × ℕ × ℕ) (f : GL (Fin 2) A → ℂ)
    (p : Aˣ × Aˣ × GL (Fin 2) A) :
    isotypicExpansion F absI (Finsupp.single i f) p =
      isotypicWeight F absI i p.1 p.2.1 * f p.2.2 := by
  rw [isotypicExpansion, Finsupp.lsum_single]; rfl

end General

/-- `g ↦ g₁₁`. -/
def entry00 (g : GL (Fin 2) ℝ) : ℂ := (((g : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℝ) : ℂ)

/-- `torusRestriction φ (a₁, a₂, g) = φ(diag(a₁, a₂) g)` with `a₁` in the upper-left corner: at
`(2, 1, 1)` the function `g ↦ g₁₁` takes the value `2`. Catches `diag(a₂, a₁)`.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
theorem torusRestriction_entry00 :
    torusRestriction entry00 (Units.mk0 (2 : ℝ) two_ne_zero, 1, 1) = 2 := by
  norm_num [entry00, coe_torusElement]

/-- `|4/1|^{1/2} = 2`: the single term `(1, 1, 0, 0)` with coefficient `1` at `(4, 1, g)`. Catches
a dropped or inverted normalising factor `|a₁/a₂|^{1/2}`.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
theorem isotypicExpansion_single_four (g : GL (Fin 2) ℝ) :
    isotypicExpansion ℚ absR (Finsupp.single (trivialChar, trivialChar, 0, 0) fun _ => 1)
      (Units.mk0 (4 : ℝ) (by norm_num), 1, g) = 2 := by
  rw [isotypicExpansion_single]
  have h4 : ((absR (Units.mk0 (4 : ℝ) (by norm_num) / 1) : ℝ) ^ (1 / 2 : ℝ)) = 2 := by
    rw [div_one, absR_apply, Units.val_mk0, abs_of_pos (by norm_num : (0 : ℝ) < 4),
      ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  simp only [isotypicWeight, h4, trivialChar_apply, pow_zero, mul_one]
  norm_num

/-- The term `(1, 1, 1, 0)` at `(2, 1, g)` is `|2|^{1/2} log 2`: the power `m` goes with
`log|a₁|`. Catches `m`, `n` swapped, or `log|a₂|` in place of `log|a₁|`.
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
theorem isotypicExpansion_single_log (g : GL (Fin 2) ℝ) :
    isotypicExpansion ℚ absR (Finsupp.single (trivialChar, trivialChar, 1, 0) fun _ => 1)
      (Units.mk0 (2 : ℝ) two_ne_zero, 1, g) =
        (((2 : ℝ) ^ (1 / 2 : ℝ) : ℝ) : ℂ) * (Real.log 2 : ℂ) := by
  rw [isotypicExpansion_single]
  simp only [isotypicWeight, div_one, absR_apply, Units.val_mk0, Units.val_one, abs_one,
    abs_two, Real.log_one, trivialChar_apply, pow_one, pow_zero, mul_one]

private theorem isotypicExpansion_one :
    isotypicExpansion ℚ absOne (Finsupp.single (trivialChar, trivialChar, 0, 0) fun _ => 1) =
      torusRestriction fun _ : GL (Fin 2) ℝ => (1 : ℂ) :=
  funext fun p => by
    rw [isotypicExpansion_single]
    simp only [isotypicWeight, MonoidHom.one_apply, NNReal.coe_one, Real.one_rpow,
      Complex.ofReal_one, trivialChar_apply, pow_zero, mul_one, torusRestriction_apply]

/-- The constant `1` has a nonzero family of isotypic components (trivial norm and characters).
Catches components that are not read off the expansion (e.g. `0`).
Catalogue: nt-con-isotypic-components-m-n-of-an-af-aa-finite-function. -/
theorem isotypicComponents_one_ne_zero :
    isotypicComponents ℚ absOne (fun _ : GL (Fin 2) ℝ => (1 : ℂ)) ≠ 0 := by
  intro h0
  have hspec := isotypicExpansion_isotypicComponents absOne (fun _ : GL (Fin 2) ℝ => (1 : ℂ))
    ⟨_, isotypicExpansion_one⟩
  rw [h0, map_zero] at hspec
  have := congrFun hspec (1, 1, 1)
  simp only [Pi.zero_apply, torusRestriction_apply] at this
  exact zero_ne_one this

/-- Degenerate case: `B(∅, M) = 0` (the empty expansion is `0`, and `f(g) = f(diag(1, 1) g)`).
Catches a support condition that ignores `S`.
Catalogue: nt-con-the-space-b-s-m-of-functions-with-bounded-isotypic-expansion. -/
theorem spaceBFiltration_empty (M : ℕ) :
    spaceBFiltration ℚ (⊥ : Subgroup (GL (Fin 2) ℝ)) absOne ∅ M = ⊥ := by
  refine eq_bot_iff.2 fun f hf => ?_
  rw [spaceBFiltration, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map] at hf
  obtain ⟨-, c, hc, hfc⟩ := hf
  have hc0 : c = 0 := by
    rw [Finsupp.mem_supported] at hc
    exact Finsupp.support_eq_empty.1 (Finset.coe_eq_empty.1
      (Set.subset_empty_iff.1 (hc.trans fun i hi => by simp at hi)))
  rw [hc0, map_zero] at hfc
  refine (Submodule.mem_bot ℂ).2 (funext fun g => ?_)
  have := congrFun hfc (1, 1, g)
  simp only [Pi.zero_apply, torusRestriction_apply, torusElement_one, one_mul] at this
  exact this.symm

/-- Positive instance: the constant `1` lies in `B({(1, 1)}, 0)` (trivial norm). Catches a strict
bound `m + n < M`, or a carrier that is not closed under the zero-degree term.
Catalogue: nt-con-the-space-b-s-m-of-functions-with-bounded-isotypic-expansion. -/
theorem one_mem_spaceBFiltration :
    (fun _ => (1 : ℂ)) ∈ spaceBFiltration ℚ (⊥ : Subgroup (GL (Fin 2) ℝ)) absOne
      {(trivialChar, trivialChar)} 0 := by
  rw [spaceBFiltration, Submodule.mem_inf, Submodule.mem_comap, Submodule.mem_map]
  exact ⟨one_mem_unipotentTorusInvariant ℚ ⊥, _,
    Finsupp.single_mem_supported ℂ _ (by simp), isotypicExpansion_one⟩

end AutomorphicForm.GLTwo.HeckeFiniteSanity
