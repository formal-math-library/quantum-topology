import Canon.Lemmas.ComplementaryLemmas.Automorphic.CentralEigenvalue
import Canon.Lemmas.ComplementaryLemmas.Automorphic.CharacterForm
import Canon.Lemmas.ComplementaryLemmas.Automorphic.CircleFunctions
import Canon.Lemmas.ComplementaryLemmas.Automorphic.IdeleQuotient
import Canon.Lemmas.ComplementaryLemmas.Automorphic.NormGrowth
import Canon.Lemmas.ComplementaryLemmas.Automorphic.SemisimpleMatrixRep
import Canon.Lemmas.ComplementaryLemmas.Automorphic.UnitsGrowth
import Canon.NumberTheory.Automorphic.AutomorphicRepresentation
import Mathlib.Analysis.Calculus.Deriv.Abs
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.NumberTheory.ModularForms.ArithmeticSubgroups
import Mathlib.NumberTheory.ModularForms.Basic
import Mathlib.NumberTheory.Padics.HeightOneSpectrum
import Mathlib.NumberTheory.Padics.ProperSpace
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

noncomputable section Tests

open MeasureTheory TensorProduct AutomorphicRepresentation
open scoped Manifold ContDiff

attribute [local instance] LieRing.ofAssociativeRing

namespace AutomorphicRepresentation.Sanity

section Helpers

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf]

/-- For any datum, the derivation of `X` kills the constants. -/
theorem deriv_const (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (X : GroupLieAlgebra 𝓜 Ginf) (c : ℂ) :
    D.deriv X ⟨fun _ => c, contMDiff_const⟩ = 0 :=
  Subtype.ext (funext fun g => (D.hasDerivAt X ⟨fun _ => c, contMDiff_const⟩ g).unique
    (hasDerivAt_const (0 : ℝ) c))

/-- A function every derivation maps into `ℂ f` is `Z(𝔤)`-finite. -/
theorem isZFinite_of_forall_mem_span (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (f : smoothComplexFunctions 𝓜 Ginf) (hf : ∀ X, D.deriv X f ∈ ℂ ∙ f) : D.IsZFinite f :=
  Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ f) (Submodule.span_le.2 (by
    rintro _ ⟨z, rfl⟩
    exact ComplementaryLemmas.lift_apply_mem_span D f hf z))

theorem contMDiff_coe_units : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (fun x : ℝˣ => ((x : ℝ) : ℂ)) :=
  Complex.ofRealCLM.contMDiff.comp
    (Units.contMDiff_val : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (Units.val : ℝˣ → ℝ))

theorem not_isNondegenerate_of_eq_zero {A : Type*} (act : A → ℂ → ℂ) (h : ∀ a v, act a v = 0) :
    ¬ Module.IsNondegenerate act := fun hnd => by
  unfold Module.IsNondegenerate at hnd
  have hle : AddSubmonoid.closure (Set.range fun p : A × ℂ => act p.1 p.2) ≤ ⊥ :=
    AddSubmonoid.closure_le.2 (by rintro _ ⟨p, rfl⟩; exact AddSubmonoid.mem_bot.2 (h p.1 p.2))
  have h1 : (1 : ℂ) ∈ (⊥ : AddSubmonoid ℂ) := hle (by rw [hnd]; exact AddSubmonoid.mem_top _)
  exact one_ne_zero (AddSubmonoid.mem_bot.1 h1)

variable {ι V M : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup M] [Module ℂ M]

theorem finrank_le_one_of_isSubquotientOf_le_span {π : ι → Module.End ℂ V} {ρ : ι → M → M}
    {L : Submodule ℂ M} (m : M) (hL : L ≤ ℂ ∙ m) (h : IsSubquotientOf π ρ L) :
    Module.finrank ℂ V ≤ 1 := by
  obtain ⟨W₁, W₂, -, e, -, h2, -⟩ := h
  have hW : W₂ ≤ ℂ ∙ m := h2.trans hL
  have : Module.Finite ℂ W₂ := Submodule.finiteDimensional_of_le hW
  rw [e.finrank_eq]
  calc Module.finrank ℂ (W₂ ⧸ W₁.comap W₂.subtype) ≤ Module.finrank ℂ W₂ :=
        Submodule.finrank_quotient_le _
    _ ≤ Module.finrank ℂ (ℂ ∙ m) := Submodule.finrank_mono hW
    _ ≤ 1 := by simpa using finrank_span_le_card ({m} : Set M)

/-- If `ρ i` undoes `ρ j` on `L`, then `π i` undoes `π j` on a subquotient of `L`. -/
theorem apply_apply_of_isSubquotientOf {π : ι → Module.End ℂ V} {ρ : ι → M → M}
    {L : Submodule ℂ M} (h : IsSubquotientOf π ρ L) {i j : ι} (hij : ∀ m ∈ L, ρ i (ρ j m) = m)
    (v : V) : π i (π j v) = v := by
  obtain ⟨W₁, W₂, hW, e, -, hL, he⟩ := h
  have key : ∀ (i : ι) (w : W₂), π i (e.symm (Submodule.Quotient.mk w)) =
      e.symm (Submodule.Quotient.mk ⟨ρ i w, hW i w w.2⟩) := fun i w => by
    rw [← he i w, LinearEquiv.symm_apply_apply]
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ (e v)
  have hv : v = e.symm (Submodule.Quotient.mk w) := by rw [hw, LinearEquiv.symm_apply_apply]
  rw [hv, key j w, key i]
  exact congrArg (fun x => e.symm (Submodule.Quotient.mk x)) (Subtype.ext (hij w (hL w.2)))

end Helpers

section GL1

/-- The extension of `f : ℝˣ → ℂ` to `ℝ` by `0` at `0`. -/
def unitsExt (f : ℝˣ → ℂ) (x : ℝ) : ℂ := if h : x = 0 then 0 else f (Units.mk0 x h)

theorem unitsExt_add (f₁ f₂ : ℝˣ → ℂ) : unitsExt (f₁ + f₂) = unitsExt f₁ + unitsExt f₂ :=
  funext fun x => by by_cases h : x = 0 <;> simp [unitsExt, h]

theorem unitsExt_smul (c : ℂ) (f : ℝˣ → ℂ) : unitsExt (c • f) = fun x => c * unitsExt f x :=
  funext fun x => by by_cases h : x = 0 <;> simp [unitsExt, h]

theorem range_units_val : Set.range (Units.val : ℝˣ → ℝ) = {x | x ≠ 0} :=
  Set.ext fun x => ⟨by rintro ⟨u, rfl⟩; exact u.ne_zero, fun h => ⟨Units.mk0 x h, rfl⟩⟩

theorem contDiffOn_unitsExt (f : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) :
    ContDiffOn ℝ ∞ (unitsExt f.1) {x | x ≠ 0} := by
  have h1 := (f.2.contMDiffOn (s := Set.univ)).comp
    (contMDiffOn_isOpenEmbedding_symm (I := 𝓘(ℝ, ℝ)) (n := ∞) Units.isOpenEmbedding_val)
    (Set.mapsTo_univ _ _)
  rw [range_units_val] at h1
  refine (contMDiffOn_iff_contDiffOn.1 h1).congr fun x hx => ?_
  have hx' : x = ((Units.mk0 x hx : ℝˣ) : ℝ) := rfl
  simp only [Function.comp_apply]
  conv_rhs => rw [hx']
  rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_left_inv]
  exact dif_neg hx

theorem differentiableAt_unitsExt (f : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) (g : ℝˣ) :
    DifferentiableAt ℝ (unitsExt f.1) g :=
  ((contDiffOn_unitsExt f).contDiffAt (isOpen_ne.mem_nhds g.ne_zero)).differentiableAt (by simp)

/-- The Euler operator `(Ef)(x) = x f'(x)` on a function on `ℝˣ`. -/
def euler (f : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) (g : ℝˣ) : ℂ :=
  ((g : ℝ) : ℂ) * deriv (unitsExt f.1) g

theorem contMDiff_euler (f : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) ∞ (euler f) := by
  have hd : ContDiffOn ℝ ∞ (fun x : ℝ => (x : ℂ) * deriv (unitsExt f.1) x) {x | x ≠ 0} :=
    Complex.ofRealCLM.contDiff.contDiffOn.mul
      ((contDiffOn_unitsExt f).deriv_of_isOpen isOpen_ne (by simp))
  intro g
  exact ((hd.contDiffAt (isOpen_ne.mem_nhds g.ne_zero)).contMDiffAt).comp g
    (Units.contMDiff_val g)

/-- The Euler operator `x d/dx` on `C^∞(ℝˣ)`. -/
def eulerOp : Module.End ℂ (smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) where
  toFun f := ⟨euler f, contMDiff_euler f⟩
  map_add' f₁ f₂ := Subtype.ext <| funext fun g => by
    show ((g : ℝ) : ℂ) * deriv (unitsExt (f₁.1 + f₂.1)) g = _ * _ + _ * _
    rw [unitsExt_add, deriv_add (differentiableAt_unitsExt f₁ g)
      (differentiableAt_unitsExt f₂ g), mul_add]
  map_smul' c f := Subtype.ext <| funext fun g => by
    show ((g : ℝ) : ℂ) * deriv (unitsExt (c • f.1)) g = c • (_ * _)
    rw [unitsExt_smul, deriv_const_mul _ (differentiableAt_unitsExt f g), smul_eq_mul]
    ring

theorem eulerOp_apply (f : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) (g : ℝˣ) :
    (eulerOp f).1 g = ((g : ℝ) : ℂ) * deriv (unitsExt f.1) g := rfl

/-- The exponential `t ↦ e^t` of `GL_1(ℝ)`. -/
def expU (t : ℝ) : ℝˣ := Units.mk0 (Real.exp t) (Real.exp_pos t).ne'

theorem hasDerivAt_euler (X : ℝ) (f : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) (g : ℝˣ) :
    HasDerivAt (fun t : ℝ => f.1 (g * expU (t * X))) (X • (eulerOp f).1 g) 0 := by
  have hF : HasDerivAt (unitsExt f.1) (deriv (unitsExt f.1) g)
      ((g : ℝ) * Real.exp (0 * X)) := by
    simpa using (differentiableAt_unitsExt f g).hasDerivAt
  have hin : HasDerivAt (fun t : ℝ => (g : ℝ) * Real.exp (t * X))
      ((g : ℝ) * (Real.exp (0 * X) * (1 * X))) 0 :=
    (((hasDerivAt_id (0 : ℝ)).mul_const X).exp).const_mul _
  have hfun : (fun t : ℝ => f.1 (g * expU (t * X))) =
      unitsExt f.1 ∘ fun t : ℝ => (g : ℝ) * Real.exp (t * X) := by
    funext t
    show f.1 (g * expU (t * X)) = unitsExt f.1 ((g : ℝ) * Real.exp (t * X))
    have hne : (g : ℝ) * Real.exp (t * X) ≠ 0 := mul_ne_zero g.ne_zero (Real.exp_pos _).ne'
    rw [unitsExt, dif_neg hne]
    exact congrArg f.1 (Units.ext (by simp [expU]))
  rw [hfun]
  refine (hF.scomp (0 : ℝ) hin).congr_deriv ?_
  rw [eulerOp_apply]
  simp only [zero_mul, Real.exp_zero, one_mul, Complex.real_smul, Complex.ofReal_mul]
  ring

/-- `t ↦ e^{tX}` has velocity `X` at `0` (the chart of `ℝˣ` is the inclusion in `ℝ`). -/
theorem hasMFDerivAt_expU (X : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => expU (t * X)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight X) := by
  have hc : Continuous fun t : ℝ => expU (t * X) :=
    Units.continuous_iff.2 ⟨by simp only [expU]; fun_prop, by
      simp only [expU, Units.val_inv_eq_inv_val, Units.val_mk0, ← Real.exp_neg]; fun_prop⟩
  refine ⟨hc.continuousAt, ?_⟩
  have h : HasDerivAt (fun t : ℝ => Real.exp (t * X)) X 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).mul_const X).exp
  simp only [writtenInExtChartAt, extChartAt, OpenPartialHomeomorph.extend,
    modelWithCornersSelf_coe, Set.range_id]
  refine HasFDerivWithinAt.congr_fderiv (f' := ContinuousLinearMap.toSpanSingleton ℝ X) ?_ ?_
  · exact h.hasFDerivAt.hasFDerivWithinAt
  · ext
    change _ = ((1 : ℝ →L[ℝ] ℝ) 1) • X
    simp

/-- The coordinate `𝔤 = T_1 ℝˣ = ℝ → ℝ`. -/
def gl1Coord (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : ℝ := X

/-- `x ∈ ℝ` as an element of `𝔤 = T_1 ℝˣ`. -/
def gl1Of (x : ℝ) : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ := x

theorem gl1_eq_smul (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : X = gl1Coord X • gl1Of 1 :=
  (mul_one (gl1Coord X)).symm

/-- The Lie algebra of `ℝˣ` is abelian. -/
theorem lie_gl1 (X Y : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) : ⁅X, Y⁆ = 0 := by
  rw [gl1_eq_smul X, gl1_eq_smul Y, smul_lie, lie_smul, lie_self, smul_zero, smul_zero]

/-- The Lie algebra map `X ↦ X · (x d/dx)` on `C^∞(ℝˣ)`. -/
def eulerLieHom :
    GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ →ₗ⁅ℝ⁆ Module.End ℂ (smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) where
  toFun X := gl1Coord X • eulerOp
  map_add' X Y := add_smul (gl1Coord X) (gl1Coord Y) eulerOp
  map_smul' c X := mul_smul c (gl1Coord X) eulerOp
  map_lie' {X Y} := by
    change gl1Coord ⁅X, Y⁆ • eulerOp = (gl1Coord X • eulerOp) * (gl1Coord Y • eulerOp) -
      (gl1Coord Y • eulerOp) * (gl1Coord X • eulerOp)
    rw [lie_gl1, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (gl1Coord X)]
    change (0 : ℝ) • eulerOp = _
    rw [zero_smul]
    exact (sub_self ((gl1Coord Y * gl1Coord X) • (eulerOp * eulerOp))).symm

/-- The Lie algebra datum of `GL_1(ℝ) = ℝˣ` (Getz–Hahn Def. 6.9, `G = GL_1` over `ℚ`):
`𝔤 = GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ = ℝ`, `exp X = e^X` with velocity `X` at `0`, and `X` acting on
`C^∞(ℝˣ)` as `X · x d/dx`. -/
def gl1Datum : LieGroup.LieAlgebraDatum 𝓘(ℝ, ℝ) ℝˣ where
  exp X := expU (gl1Coord X)
  exp_add X s t := Units.ext (by
    change Real.exp ((s + t) * gl1Coord X) = Real.exp (s * gl1Coord X) * Real.exp (t * gl1Coord X)
    rw [add_mul, Real.exp_add])
  hasMFDerivAt_exp X := hasMFDerivAt_expU (gl1Coord X)
  deriv := eulerLieHom
  hasDerivAt X f g := hasDerivAt_euler (gl1Coord X) f g

/-- `O(1) = GL_1(ℤ) = {±1} ≤ ℝˣ`, the maximal compact subgroup. -/
def signSubgroup : Subgroup ℝˣ where
  carrier := {x | |(x : ℝ)| = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, abs_mul] at *
    rw [ha, hb, one_mul]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, abs_inv] at *
    rw [ha, inv_one]

theorem finite_signSubgroup : (signSubgroup : Set ℝˣ).Finite :=
  (Set.toFinite ({1, -1} : Set ℝˣ)).subset fun x hx => by
    rcases abs_eq (zero_le_one' ℝ) |>.1 (show |(x : ℝ)| = 1 from hx) with h | h
    · exact Or.inl (Units.ext h)
    · exact Or.inr (Units.ext h)

instance : Finite signSubgroup := finite_signSubgroup.to_subtype

/-- A compact subgroup of `ℝˣ` lies in `O(1) = {±1}`, since any `x` with `|x| ≠ 1` has
unbounded powers `x^n` or `x^{-n}`. -/
theorem le_signSubgroup_of_isCompact (K' : Subgroup ℝˣ) (hK' : IsCompact (K' : Set ℝˣ)) :
    K' ≤ signSubgroup := by
  obtain ⟨C, hC⟩ := (hK'.image Units.continuous_val).isBounded.exists_norm_le
  have key : ∀ x ∈ K', |(x : ℝ)| ≤ 1 := fun x hx => by
    by_contra h
    obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt C (not_le.1 h)
    have := hC _ ⟨x ^ n, K'.pow_mem hx n, rfl⟩
    rw [Real.norm_eq_abs, Units.val_pow_eq_pow_val, abs_pow] at this
    linarith
  intro x hx
  have h2 := key x⁻¹ (K'.inv_mem hx)
  rw [Units.val_inv_eq_inv_val, abs_inv, inv_le_one₀ (abs_pos.2 x.ne_zero)] at h2
  exact le_antisymm (key x hx) h2

/-- `O(1) = {±1}` is a maximal compact subgroup of `ℝˣ`: it is finite, and a compact subgroup
containing it lies in it. -/
theorem isMaximalCompact_signSubgroup : signSubgroup.IsMaximalCompact :=
  ⟨finite_signSubgroup.isCompact, fun L hL hle =>
    le_antisymm (le_signSubgroup_of_isCompact L hL) hle⟩

theorem isKFinite_of_finite {G : Type*} [Group G] (K : Subgroup G) [Finite K] (φ : G → ℂ) :
    AutomorphicForm.IsKFinite K φ :=
  FiniteDimensional.span_of_finite ℂ (Set.finite_range _)

/-- The coordinate `x ↦ x` on `ℝˣ`, a smooth function. -/
def coeSmooth : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ := ⟨fun x => ((x : ℝ) : ℂ), contMDiff_coe_units⟩

theorem eulerOp_coeSmooth : eulerOp coeSmooth = coeSmooth := Subtype.ext (funext fun g => by
  rw [eulerOp_apply]
  have h : unitsExt coeSmooth.1 =ᶠ[nhds (g : ℝ)] fun x : ℝ => (x : ℂ) :=
    Filter.eventually_of_mem (isOpen_ne.mem_nhds g.ne_zero) fun x hx => dif_neg hx
  have h1 : deriv (fun x : ℝ => (x : ℂ)) (g : ℝ) = 1 := by
    simpa using ((hasDerivAt_id (g : ℝ)).ofReal_comp).deriv
  rw [h.deriv_eq, h1, mul_one]
  rfl)

/-- `σ(x) = diag(x, x⁻¹)`, the representation `GL_1(ℝ) → GL_2(ℂ)` of the norm `gl1Norm`. -/
def gl1NormRep : ℝˣ →* GL (Fin 2) ℂ where
  toFun x := ⟨Matrix.diagonal ![((x : ℝ) : ℂ), (((x⁻¹ : ℝˣ) : ℝ) : ℂ)],
    Matrix.diagonal ![(((x⁻¹ : ℝˣ) : ℝ) : ℂ), ((x : ℝ) : ℂ)],
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> simp,
    by rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]; congr 1; ext i
       fin_cases i <;> simp⟩
  map_one' := Units.ext (by
    change Matrix.diagonal _ = 1
    rw [← Matrix.diagonal_one]; congr 1; ext i; fin_cases i <;> simp)
  map_mul' x y := Units.ext (by
    change Matrix.diagonal _ = Matrix.diagonal _ * Matrix.diagonal _
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext i; fin_cases i <;> simp [mul_comm])

/-- The norm `‖x‖ = √(x² + x⁻²)` on `GL_1(ℝ) = ℝˣ`, `tr(σ(x)ᴴ σ(x))^{1/2}` for
`σ(x) = diag(x, x⁻¹)` (Getz–Hahn Def. 6.7). -/
def gl1Norm (x : ℝˣ) : ℝ := √((x : ℝ) ^ 2 + (x : ℝ)⁻¹ ^ 2)

/-- The matrices `diag(x, x⁻¹)`, `x ∈ ℝˣ`, form a closed set, cut out by equations. -/
theorem isClosed_range_gl1NormRep :
    IsClosed (Set.range fun x => (gl1NormRep x : Matrix (Fin 2) (Fin 2) ℂ)) := by
  have h : (Set.range fun x => (gl1NormRep x : Matrix (Fin 2) (Fin 2) ℂ)) =
      {M | M 0 1 = 0 ∧ M 1 0 = 0 ∧ M 0 0 * M 1 1 = 1 ∧ (M 0 0).im = 0} := by
    ext M
    constructor
    · rintro ⟨x, rfl⟩
      simp [gl1NormRep]
    · rintro ⟨h01, h10, h1, him⟩
      have hre : M 0 0 = ((M 0 0).re : ℂ) := Complex.ext rfl (by simp [him])
      have h0 : (M 0 0).re ≠ 0 := fun h0 => by
        rw [hre, h0, Complex.ofReal_zero, zero_mul] at h1
        exact zero_ne_one h1
      refine ⟨Units.mk0 _ h0, ?_⟩
      ext i j
      fin_cases i <;> fin_cases j
      · exact hre.symm
      · exact h01.symm
      · exact h10.symm
      · rw [hre] at h1
        simpa [gl1NormRep] using (eq_inv_of_mul_eq_one_right h1).symm
  rw [h]
  have hc : ∀ i j, Continuous fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j := fun i j =>
    continuous_id.matrix_elem i j
  exact (isClosed_eq (hc 0 1) continuous_const).inter ((isClosed_eq (hc 1 0) continuous_const).inter
    ((isClosed_eq ((hc 0 0).mul (hc 1 1)) continuous_const).inter
      (isClosed_eq (Complex.continuous_im.comp (hc 0 0)) continuous_const)))

open scoped Matrix in
/-- `√(x² + x⁻²)` is a norm on `GL_1(ℝ)` for `K_∞ = O(1)`: `σ(x) = diag(x, x⁻¹)` is continuous,
injective, diagonal and unitary on `{±1}`, and its image is closed. -/
theorem isNorm_gl1Norm : AutomorphicForm.IsNorm signSubgroup gl1Norm := by
  refine ⟨2, gl1NormRep, ?_, ?_, isClosed_range_gl1NormRep, ?_, ?_, ?_⟩
  · refine Units.continuous_iff.2 ⟨?_, ?_⟩
    · refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      fin_cases i
      · exact Complex.continuous_ofReal.comp Units.continuous_val
      · exact Complex.continuous_ofReal.comp Units.continuous_coe_inv
    · refine Continuous.matrix_diagonal (continuous_pi fun i => ?_)
      fin_cases i
      · exact Complex.continuous_ofReal.comp Units.continuous_coe_inv
      · exact Complex.continuous_ofReal.comp Units.continuous_val
  · refine (Set.finite_singleton (1 : ℝˣ)).subset fun x hx => ?_
    have h := congrArg (fun M : GL (Fin 2) ℂ => (M : Matrix (Fin 2) (Fin 2) ℂ) 0 0) hx
    simp [gl1NormRep] at h
    exact Units.ext (by simpa using h)
  · refine ComplementaryLemmas.isSemisimpleRepresentation_of_diagonal _ fun x i =>
      ⟨![((x : ℝ) : ℂ), (((x⁻¹ : ℝˣ) : ℝ) : ℂ)] i, ?_⟩
    refine (Matrix.diagonal_mulVec_single _ i 1).trans ?_
    rw [mul_one, ← Pi.single_smul, smul_eq_mul, mul_one]
  · intro k hk
    have hk' : |(k : ℝ)| = 1 := hk
    rw [Matrix.mem_unitaryGroup_iff']
    change star (Matrix.diagonal _) * Matrix.diagonal _ = 1
    rw [Matrix.star_eq_conjTranspose, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal,
      ← Matrix.diagonal_one]
    congr 1; ext i
    have h2 : (k : ℝ) * k = 1 := by rw [← abs_mul_abs_self, hk', one_mul]
    fin_cases i <;> simp [← Complex.ofReal_mul, ← mul_inv, h2]
  · intro x
    unfold gl1Norm
    congr 1
    change _ = (Matrix.trace ((Matrix.diagonal _ : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
      Matrix.diagonal _)).re
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
    simp [Fin.sum_univ_two, pow_two]

/-- On an infinite group the degenerate height `0` is not a norm: `ht(1) = √n` forces `n = 0`,
and then the kernel of `σ` is the whole (infinite) group. -/
theorem not_isNorm_zero {G : Type*} [Group G] [TopologicalSpace G] [Infinite G] (K : Subgroup G) :
    ¬ AutomorphicForm.IsNorm K (fun _ : G => 0) := by
  rintro ⟨n, σ, -, hker, -, -, -, h⟩
  have h1 := h 1
  rw [map_one, Units.val_one, Matrix.conjTranspose_one, one_mul, Matrix.trace_one] at h1
  simp only [Fintype.card_fin, Complex.natCast_re] at h1
  obtain rfl : n = 0 := by exact_mod_cast (Real.sqrt_eq_zero (Nat.cast_nonneg n)).1 h1.symm
  have : σ.ker = ⊤ := eq_top_iff.2 fun g _ => Units.ext (Subsingleton.elim _ _)
  rw [this, Subgroup.coe_top] at hker
  exact Set.infinite_univ hker

instance : Infinite ℝˣ :=
  Infinite.of_injective (fun n : ℕ => Units.mk0 ((n : ℝ) + 1) (by positivity))
    fun a b h => by simpa using congrArg Units.val h

/-- The height `0` is not a norm on `GL_1(ℝ)` (for `O(1)`). -/
theorem not_isNorm_zero_gl1 : ¬ AutomorphicForm.IsNorm signSubgroup (fun _ : ℝˣ => 0) :=
  not_isNorm_zero _

/-- Every right translate of the coordinate `x ↦ x` on `ℝˣ` is bounded by `C gl1Norm(x)`,
since `|x| ≤ √(x² + x⁻²)`. -/
theorem isSlowlyIncreasing_gl1Norm_coe :
    AutomorphicForm.IsSlowlyIncreasing gl1Norm (fun x : ℝˣ => ((x : ℝ) : ℂ)) := fun y =>
  ⟨‖(y : ℝ)‖, 1, fun x => by
    simp only [Units.val_mul, Complex.ofReal_mul, norm_mul, Complex.norm_real, pow_one]
    have hx : ‖(x : ℝ)‖ ≤ gl1Norm x :=
      Real.abs_le_sqrt (le_add_of_nonneg_right (sq_nonneg _))
    nlinarith [norm_nonneg (x : ℝ), norm_nonneg (y : ℝ)]⟩

/-- The coordinate `x ↦ x` on `GL_1(ℝ) = ℝˣ` (unbounded) is slowly increasing for `K = O(1)`: the
norm `gl1Norm x = √(x² + x⁻²)` is a witness (Getz–Hahn Def. 6.8). -/
theorem isSlowlyIncreasingFor_coe :
    AutomorphicForm.IsSlowlyIncreasingFor signSubgroup (fun x : ℝˣ => ((x : ℝ) : ℂ)) :=
  ⟨gl1Norm, isNorm_gl1Norm, isSlowlyIncreasing_gl1Norm_coe⟩

/-- The degenerate height `0` is never a witness of slow increase on an infinite group
(`not_isNorm_zero`); at `ht = 0` the bound `C ht(x)^N` would only say that `φ` is bounded. -/
theorem isSlowlyIncreasingFor_iff_ne_zero {G : Type*} [Group G] [TopologicalSpace G] [Infinite G]
    (K : Subgroup G) (φ : G → ℂ) :
    AutomorphicForm.IsSlowlyIncreasingFor K φ ↔ ∃ ht, ht ≠ (fun _ => 0) ∧
      AutomorphicForm.IsNorm K ht ∧ AutomorphicForm.IsSlowlyIncreasing ht φ :=
  ⟨fun ⟨ht, h1, h2⟩ => ⟨ht, fun h => not_isNorm_zero K (h ▸ h1), h1, h2⟩,
    fun ⟨ht, _, h1, h2⟩ => ⟨ht, h1, h2⟩⟩

end GL1

/-- The coordinate `x ↦ x` on `ℝˣ` (unbounded, of polynomial growth, an eigenfunction of `x d/dx`)
is a classical automorphic form under `gl1Datum` for `Γ = 1` and the maximal compact `K = O(1)`;
the norm `gl1Norm x = √(x² + x⁻²)` of `σ(x) = diag(x, x⁻¹)` witnesses slow increase. -/
theorem isClassicalAutomorphicForm_coe :
    IsClassicalAutomorphicForm gl1Datum ⊥ signSubgroup (fun x : ℝˣ => ((x : ℝ) : ℂ)) where
  isMaximalCompact := isMaximalCompact_signSubgroup
  smooth := contMDiff_coe_units
  slowlyIncreasing := ⟨gl1Norm, isNorm_gl1Norm, isSlowlyIncreasing_gl1Norm_coe⟩
  invariant γ hγ x := by rw [Subgroup.mem_bot.1 hγ, one_mul]
  kFinite := isKFinite_of_finite _ _
  zFinite := isZFinite_of_forall_mem_span gl1Datum coeSmooth fun X => by
    change gl1Coord X • eulerOp coeSmooth ∈ _
    rw [eulerOp_coeSmooth]
    exact Submodule.smul_of_tower_mem _ _ (Submodule.mem_span_singleton_self _)

/-- A norm tends to infinity outside the compact subsets of the group. -/
theorem tendsto_atTop_of_isNorm {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [SigmaCompactSpace G] {K : Subgroup G} {ht : G → ℝ} (h : AutomorphicForm.IsNorm K ht) :
    Filter.Tendsto ht (Filter.cocompact G) Filter.atTop := by
  obtain ⟨n, σ, hσ, hker, hcl, -, -, hht⟩ := h
  rw [funext hht]
  exact ComplementaryLemmas.tendsto_sqrt_trace_cocompact σ hσ hker.isCompact hcl

/-- `ℝˣ` is a countable union of compact sets. -/
theorem sigmaCompactSpace_units : SigmaCompactSpace ℝˣ :=
  have : SigmaCompactSpace ℝᵐᵒᵖ := MulOpposite.opHomeomorph.isClosedEmbedding.sigmaCompactSpace
  Units.isClosedEmbedding_embedProduct.sigmaCompactSpace

/-- `|x|` is not a norm on `GL_1(ℝ)`: it tends to `0` at `0`. The representation `σ(x) = x` is
continuous, injective and unitary on `{±1}`, but its image `ℝˣ` is not closed in `ℝ`. -/
theorem not_isNorm_abs : ¬ AutomorphicForm.IsNorm signSubgroup fun x : ℝˣ => |(x : ℝ)| := fun h =>
  have := sigmaCompactSpace_units
  ComplementaryLemmas.not_tendsto_abs_units_cocompact (tendsto_atTop_of_isNorm h)

/-- `x ↦ e^x` on `ℝˣ`, a smooth function. -/
def expSmooth : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ :=
  ⟨fun x => ((Real.exp x : ℝ) : ℂ),
    (Complex.ofRealCLM.contDiff.comp Real.contDiff_exp).contMDiff.comp Units.contMDiff_val⟩

/-- `x ↦ e^x` on `ℝˣ` is no automorphic form: it grows faster than every power of every norm. -/
theorem not_isClassicalAutomorphicForm_exp (D : LieGroup.LieAlgebraDatum 𝓘(ℝ, ℝ) ℝˣ)
    (Γ K : Subgroup ℝˣ) : ¬ IsClassicalAutomorphicForm D Γ K expSmooth.1 := fun h =>
  ComplementaryLemmas.not_isSlowlyIncreasingFor_exp K h.slowlyIncreasing

/-- The coordinate on `ℝˣ` is not an automorphic form for `Γ = ℝˣ`: not left-invariant. -/
theorem not_isClassicalAutomorphicForm_coe_top (D : LieGroup.LieAlgebraDatum 𝓘(ℝ, ℝ) ℝˣ)
    (K : Subgroup ℝˣ) :
    ¬ IsClassicalAutomorphicForm D ⊤ K (fun x : ℝˣ => ((x : ℝ) : ℂ)) := fun h => by
  have := h.invariant (Units.mk0 2 two_ne_zero) (Subgroup.mem_top _) 1
  norm_num at this

section GL2

/-- `GL_2(ℝ)` as the units of `End(ℝ²)`, a Lie group (Mathlib's units of a complete normed
algebra). -/
abbrev GL2 : Type := ((Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ))ˣ

/-- The isomorphism `GL(ℝ²) → GL_2(ℝ)` to matrices. -/
def toMatrixGL : GL2 →* GL (Fin 2) ℝ :=
  Units.map ((LinearMap.toMatrixAlgEquiv' :
    ((Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) ≃ₐ[ℝ] _).toRingEquiv.toRingHom.comp
      ContinuousLinearMap.toLinearMapRingHom).toMonoidHom

/-- The norm `‖g‖ = (Σ g_{ij}² + Σ (g⁻¹)_{ij}²)^{1/2}` on `GL_2(ℝ)`, `tr(σ(g)ᴴ σ(g))^{1/2}`
for `σ` the standard representation plus its contragredient `g ↦ (g⁻¹)ᵀ` (Getz–Hahn Def. 6.7). -/
def gl2Norm (g : GL2) : ℝ :=
  √(∑ i, ∑ j, (((toMatrixGL g : Matrix (Fin 2) (Fin 2) ℝ) i j) ^ 2 +
    (((toMatrixGL g)⁻¹ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) j i ^ 2))

open ModularForm MatrixGroups in
/-- Getz–Hahn Lemma 6.19, stated against the pinned
datum of `GL_2(ℝ)` (any datum: it is unique): for a weight-`k` cusp form `f` for `Γ₀(N)`,
`φ_f(g) = (f ∣[k] g)(i)` is a classical automorphic form for `Γ₀(N)` and the maximal compact
`K = O(2)` (the orthogonal matrices, pulled back along `toMatrixGL`; `φ_f` is `O(2)`-finite with a
span of dimension at most `2`); the expected witness of slow increase is the norm `gl2Norm` of the
standard representation plus its contragredient.
Not proved here: slow increase needs the cusp-form bound `|f(τ)| Im(τ)^{k/2} ≤ C`,
`Z(𝔤)`-finiteness needs the Casimir of `𝔤𝔩_2` acting on `φ_f` through the holomorphy of `f`
(Getz–Hahn's proof of Lemma 6.19), neither of which is in Mathlib.
Catalogue: nt-def-automorphic-form-2. -/
def TestCuspFormIsClassicalAutomorphic : Prop :=
  ∀ (N : ℕ) (k : ℤ) (f : CuspForm (CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)) k)
    (D : LieGroup.LieAlgebraDatum 𝓘(ℝ, (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ)) GL2),
    IsClassicalAutomorphicForm D
      ((CongruenceSubgroup.Gamma0 N : Subgroup (GL (Fin 2) ℝ)).comap toMatrixGL)
      ((Matrix.orthogonalGroup (Fin 2) ℝ).units.comap toMatrixGL)
      (fun g : GL2 => ((f : UpperHalfPlane → ℂ) ∣[k] toMatrixGL g) UpperHalfPlane.I)

end GL2

section Adelic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin]

/-- The constant function `1` on `G(𝔸_F)` is an automorphic form (any datum, `Γ`, `A_G`, maximal
compact `K_∞`, compact open `K^∞`, provided `G(F_∞)` has a norm for `K_∞`). -/
theorem isAutomorphicForm_one (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
    (Γ : Subgroup (Ginf × Gfin)) (A Kinf : Subgroup Ginf) (Kfin : Subgroup Gfin)
    (hKm : Kinf.IsMaximalCompact) (hKc : IsCompact (Kfin : Set Gfin))
    (hKo : IsOpen (Kfin : Set Gfin)) (hht : ∃ ht, AutomorphicForm.IsNorm Kinf ht) :
    IsAutomorphicForm D Γ A Kinf Kfin (fun _ => 1) where
  isMaximalCompact_Kinf := hKm
  isCompact_Kfin := hKc
  isOpen_Kfin := hKo
  smoothInf _ := contMDiff_const
  smoothFin _ := IsLocallyConstant.const 1
  slowlyIncreasing _ := hht.imp fun _ h => ⟨h, 1, 0, fun _ => by simp⟩
  invariant _ _ _ := rfl
  kFinite := FiniteDimensional.span_of_finite ℂ
    ((Set.finite_singleton (fun _ : Ginf × Gfin => (1 : ℂ))).subset (by rintro _ ⟨k, rfl⟩; rfl))
  zFinite := by
    refine Submodule.finiteDimensional_of_le (S₂ := ℂ ∙ (fun _ : Ginf × Gfin => (1 : ℂ)))
      (Submodule.span_le.2 ?_)
    rintro _ ⟨z, rfl⟩
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 (ComplementaryLemmas.lift_apply_mem_span D
      ⟨fun _ => (1 : ℂ), contMDiff_const⟩ (fun X => by rw [deriv_const]; exact zero_mem _) z)
    refine Submodule.mem_span_singleton.2 ⟨a, funext fun g => ?_⟩
    show a * 1 = (UniversalEnvelopingAlgebra.lift ℝ D.deriv z ⟨fun _ => 1, contMDiff_const⟩).1 g.1
    rw [← ha]
    rfl
  centralInvariant _ _ _ := rfl

/-- With `A_G = ℝˣ`, the coordinate `(x, y) ↦ x` is not automorphic: not `A_G`-invariant. -/
theorem not_isAutomorphicForm_coe_top (D : LieGroup.LieAlgebraDatum 𝓘(ℝ, ℝ) ℝˣ)
    (Γ : Subgroup (ℝˣ × Gfin)) (Kinf : Subgroup ℝˣ) (Kfin : Subgroup Gfin) :
    ¬ IsAutomorphicForm D Γ ⊤ Kinf Kfin (fun g : ℝˣ × Gfin => ((g.1 : ℝ) : ℂ)) := fun h => by
  have := h.centralInvariant (Units.mk0 2 two_ne_zero) (Subgroup.mem_top _) 1
  norm_num at this

section FiniteIdeles

open ComplementaryLemmas (rationalIdeles integralUnits)
open IsDedekindDomain (FiniteAdeleRing)

/-- `Model: nt-def-automorphic-form#1` — the constant automorphic form `1` on
`GL_1(𝔸_ℚ) = ℝˣ × (𝔸ᶠ_ℚ)ˣ` (the automorphic form of the trivial idèle class character), under
`gl1Datum`, for `Γ = GL_1(ℚ)` embedded diagonally, `A_G = ℝ_{>0}`, the maximal compact
`K_∞ = O(1)` and the compact open `K^∞ = Ẑˣ`; the norm `gl1Norm x = √(x² + x⁻²)` of `GL_1(ℝ)` is
the witness of slow increase.
Getz–Hahn, Definition 6.12, p. 31. -/
theorem isAutomorphicForm_one_gl1 :
    IsAutomorphicForm gl1Datum rationalIdeles (Units.posSubgroup ℝ) signSubgroup (integralUnits ℤ ℚ)
      (fun _ => 1) :=
  isAutomorphicForm_one gl1Datum _ _ _ _ isMaximalCompact_signSubgroup
    (isCompact_iff_compactSpace.2 ComplementaryLemmas.compactSpace_integralUnits_rat)
    ComplementaryLemmas.isOpen_integralUnits_rat ⟨gl1Norm, isNorm_gl1Norm⟩

/-- Every function in the space of automorphic forms on the idèles is an automorphic form: sums of
automorphic forms are automorphic forms. -/
theorem mem_automorphicForms_gl1 {φ : ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ → ℂ} :
    φ ∈ ComplementaryLemmas.automorphicForms gl1Datum rationalIdeles (Units.posSubgroup ℝ) signSubgroup ↔
      ∃ Kfin, IsAutomorphicForm gl1Datum rationalIdeles (Units.posSubgroup ℝ) signSubgroup Kfin φ :=
  have := sigmaCompactSpace_units
  ComplementaryLemmas.mem_automorphicForms_iff (ComplementaryLemmas.isAutomorphicForm_zero
    isMaximalCompact_signSubgroup
    (isCompact_iff_compactSpace.2 ComplementaryLemmas.compactSpace_integralUnits_rat)
    ComplementaryLemmas.isOpen_integralUnits_rat isNorm_gl1Norm)

end FiniteIdeles

variable [MeasurableSpace Ginf] [MeasurableSpace Gfin] [BorelSpace Ginf] [BorelSpace Gfin]
  [SecondCountableTopologyEither Ginf Gfin] (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)
  (Γ : Subgroup (Ginf × Gfin)) (A Kinf : Subgroup Ginf)
  (Kfin : Subgroup Gfin)
  (μN : ∀ N : Subgroup (Ginf × Gfin), Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))

/-- With no proper parabolic subgroups (`G` anisotropic mod centre), every automorphic form is a
cusp form. -/
theorem isCuspForm_empty_iff (φ : Ginf × Gfin → ℂ) :
    IsCuspForm D Γ A Kinf Kfin ∅ μN (fun _ h => h.elim) φ ↔
      IsAutomorphicForm D Γ A Kinf Kfin φ := by
  simp [IsCuspForm]

/-- The constant `1` is not a cusp form once some `N(F) \ N(𝔸_F)` has total measure `1`. -/
theorem not_isCuspForm_one (𝒩 : Set (Subgroup (Ginf × Gfin)))
    (hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N))
    (N : Subgroup (Ginf × Gfin)) (hN : N ∈ 𝒩) [IsProbabilityMeasure (μN N)] :
    ¬ IsCuspForm D Γ A Kinf Kfin 𝒩 μN hμN (fun _ => 1) := by
  rintro ⟨-, h⟩
  have := (h N hN 1).2
  simp [AutomorphicForm.constantTerm] at this

end Adelic

section L2

variable {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G] [BorelSpace G]
  (Γ A : Subgroup G)
  (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A))))
  (μN : ∀ N : Subgroup G, Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
  (ν : Measure G) [ν.IsHaarMeasure]

/-- With no proper parabolic subgroups, `L²₀ = L²`. -/
theorem cuspidalL2_empty :
    AutomorphicForm.cuspidalL2 Γ A μ ∅ μN (fun _ h => h.elim) ν = automorphicL2 Γ A μ :=
  inf_eq_left.2 fun φ _ => by simp

/-- The constant `1` is not in `L²₀` once some `N(F) \ N(𝔸_F)` has total measure `1` and `ν ≠ 0`. -/
theorem one_notMem_cuspidalL2 (𝒩 : Set (Subgroup G))
    (hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N)) (N : Subgroup G)
    (hN : N ∈ 𝒩) [IsProbabilityMeasure (μN N)] (hν : ν ≠ 0) :
    (fun _ => (1 : ℂ)) ∉ AutomorphicForm.cuspidalL2 Γ A μ 𝒩 μN hμN ν := fun h => by
  have h3 : ∀ᵐ g ∂ν, Integrable (fun n => (fun _ : G => (1 : ℂ)) ((Quotient.out n : N) * g))
      (μN N) ∧ AutomorphicForm.constantTerm Γ N (μN N) (fun _ => 1) g = 0 :=
    (Submodule.mem_inf.1 h).2 N hN
  have h4 : ∀ᵐ _ ∂ν, False := h3.mono fun g hg => by
    simp [AutomorphicForm.constantTerm] at hg
  exact hν (ae_eq_bot.1 (Filter.eventually_false_iff_eq_bot.1 h4))

end L2

section QuotientMeasure

/-- The zero measure is not the measure of `L²` (at `μ = 0` the `L²` bound would be vacuous). -/
theorem not_isL2QuotientMeasure_zero {G : Type*} [Group G] [MeasurableSpace G] [TopologicalSpace G]
    [BorelSpace G] (H : Subgroup G) : ¬ IsL2QuotientMeasure H 0 := fun h => h.ne_zero rfl

/-- `ℝ`, written multiplicatively, with the Borel σ-algebra of `ℝ`. -/
abbrev multiplicativeRealMeasurableSpace : MeasurableSpace (Multiplicative ℝ) :=
  inferInstanceAs (MeasurableSpace ℝ)

attribute [local instance] multiplicativeRealMeasurableSpace

/-- The σ-algebra of `Multiplicative ℝ` above is the Borel σ-algebra of its topology. -/
theorem multiplicativeRealBorelSpace : BorelSpace (Multiplicative ℝ) :=
  inferInstanceAs (BorelSpace ℝ)

attribute [local instance] multiplicativeRealBorelSpace

/-- `ℤ ≤ ℝ`, written multiplicatively. -/
def intMult : Subgroup (Multiplicative ℝ) := Subgroup.zpowers (Multiplicative.ofAdd 1)

/-- The projection `ℝ → ℤ \ ℝ`. -/
def circleMk (x : ℝ) : Quotient (QuotientGroup.rightRel intMult) :=
  Quotient.mk'' (Multiplicative.ofAdd x)

theorem measurable_circleMk : Measurable circleMk :=
  measurable_quotient_mk''.comp (measurable_id (α := ℝ))

theorem circleMk_add_zmultiples (g : AddSubgroup.zmultiples (1 : ℝ)) (x : ℝ) :
    circleMk ((g : ℝ) + x) = circleMk x := by
  obtain ⟨g, k, rfl⟩ := g
  refine Quotient.sound' ((QuotientGroup.rightRel_apply).2 (Subgroup.mem_zpowers_iff.2 ⟨-k, ?_⟩))
  show Multiplicative.ofAdd (1 : ℝ) ^ (-k) =
    Multiplicative.ofAdd x * (Multiplicative.ofAdd ((k • (1 : ℝ)) + x))⁻¹
  rw [← ofAdd_zsmul, ← ofAdd_neg, ← ofAdd_add]
  congr 1
  simp

theorem measurable_quotientTranslate_intMult (g : Multiplicative ℝ) :
    Measurable (quotientTranslate intMult g) :=
  measurable_from_quotient.2 (show Measurable fun x : ℝ => circleMk (x + Multiplicative.toAdd g)
    from measurable_circleMk.comp (measurable_add_const _))

/-- Lebesgue measure on `ℤ \ ℝ`, the image of Lebesgue measure on `(0, 1]`. -/
def circleMeasure : Measure (Quotient (QuotientGroup.rightRel intMult)) :=
  Measure.map circleMk (volume.restrict (Set.Ioc 0 1))

/-- Lebesgue measure on `ℤ \ ℝ` (`G = ℝ`, `H = ℤ`, the circle of total mass `1`) is a measure of
`L²`: finite, nonzero and invariant under every right translation. -/
theorem isL2QuotientMeasure_circle : IsL2QuotientMeasure intMult circleMeasure where
  isFiniteMeasure := by
    have : IsFiniteMeasure (volume.restrict (Set.Ioc (0 : ℝ) 1)) :=
      isFiniteMeasure_restrict.2 (by simp)
    unfold circleMeasure
    infer_instance
  ne_zero h := by
    have h1 := congrArg (fun μ : Measure _ => μ Set.univ) h
    simp only [circleMeasure, Measure.map_apply measurable_circleMk MeasurableSet.univ,
      Set.preimage_univ, Measure.restrict_apply_univ, Real.volume_Ioc, Measure.coe_zero,
      Pi.zero_apply] at h1
    norm_num at h1
  measure_preimage g s hs := by
    set c : ℝ := Multiplicative.toAdd g
    have hS : MeasurableSet (circleMk ⁻¹' s) := measurable_circleMk hs
    have hpre : circleMk ⁻¹' (quotientTranslate intMult g ⁻¹' s) =
        (fun x => x + c) ⁻¹' (circleMk ⁻¹' s) := rfl
    rw [circleMeasure, Measure.map_apply measurable_circleMk
      (measurable_quotientTranslate_intMult g hs), Measure.map_apply measurable_circleMk hs,
      Measure.restrict_apply (measurable_circleMk (measurable_quotientTranslate_intMult g hs)),
      Measure.restrict_apply hS, hpre]
    have hI : (fun x => x + c) ⁻¹' Set.Ioc c (c + 1) = Set.Ioc 0 1 := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Ioc]
      constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
    have key : volume ((fun x => x + c) ⁻¹' (circleMk ⁻¹' s) ∩ Set.Ioc 0 1) =
        volume (circleMk ⁻¹' s ∩ Set.Ioc c (c + 1)) := by
      rw [← hI, ← Set.preimage_inter, measure_preimage_add_right]
    rw [key]
    have h := (isAddFundamentalDomain_Ioc one_pos c).measure_set_eq
      (isAddFundamentalDomain_Ioc one_pos 0) hS fun g => by
        ext x
        simp only [Set.mem_preimage]
        rw [show g +ᵥ x = (g : ℝ) + x from rfl, circleMk_add_zmultiples]
    rwa [zero_add] at h

/-- Under the Borel σ-algebra, no Dirac measure on `ℤ \ ℝ` is a measure of `L²`: translation by
`1/2` moves the point off itself, so the invariance clause fails on the measurable singleton.
(Under the trivial σ-algebra every Dirac measure passes, the invariance being vacuous there.) -/
theorem not_isL2QuotientMeasure_dirac (q : Quotient (QuotientGroup.rightRel intMult)) :
    ¬ IsL2QuotientMeasure intMult (Measure.dirac q) := fun h => by
  obtain ⟨y, rfl⟩ := Quotient.mk''_surjective q
  have : MeasurableSingletonClass (Multiplicative ℝ) := inferInstanceAs (MeasurableSingletonClass ℝ)
  have hs : MeasurableSet
      ({Quotient.mk'' y} : Set (Quotient (QuotientGroup.rightRel intMult))) := by
    refine measurableSet_quotient.2 ?_
    have hsub : (Quotient.mk'' : Multiplicative ℝ → Quotient (QuotientGroup.rightRel intMult)) ⁻¹'
        {Quotient.mk'' y} ⊆
        Set.range fun k : ℤ => (Multiplicative.ofAdd (1 : ℝ) ^ k)⁻¹ * y := by
      intro z hz
      have hz' : (Quotient.mk'' z : Quotient (QuotientGroup.rightRel intMult)) =
          Quotient.mk'' y := hz
      obtain ⟨k, hk⟩ :=
        Subgroup.mem_zpowers_iff.1 (QuotientGroup.rightRel_apply.1 (Quotient.exact' hz'))
      exact ⟨k, show (Multiplicative.ofAdd (1 : ℝ) ^ k)⁻¹ * y = z by
        rw [hk, mul_inv_rev, inv_inv, inv_mul_cancel_right]⟩
    exact ((Set.countable_range _).mono hsub).measurableSet
  have key := h.measure_preimage (Multiplicative.ofAdd (1 / 2 : ℝ)) _ hs
  have hnot : Quotient.mk'' y ∉
      quotientTranslate intMult (Multiplicative.ofAdd (1 / 2 : ℝ)) ⁻¹' {Quotient.mk'' y} := by
    intro hm
    have hm' : (Quotient.mk'' (y * Multiplicative.ofAdd (1 / 2 : ℝ)) :
        Quotient (QuotientGroup.rightRel intMult)) = Quotient.mk'' y := hm
    obtain ⟨k, hk⟩ :=
      Subgroup.mem_zpowers_iff.1 (QuotientGroup.rightRel_apply.1 (Quotient.exact' hm'))
    have hk' := congrArg Multiplicative.toAdd hk
    simp only [toAdd_zpow, toAdd_mul, toAdd_inv, toAdd_ofAdd, zsmul_eq_mul, mul_one] at hk'
    have h2 : (2 : ℝ) * k = -1 := by linarith
    have h3 : (2 * k : ℤ) = -1 := by exact_mod_cast h2
    omega
  rw [Measure.dirac_apply' _ hs, Measure.dirac_apply' _ (measurable_quotientTranslate_intMult _ hs),
    Set.indicator_of_mem (Set.mem_singleton _), Set.indicator_of_notMem hnot] at key
  simp at key

end QuotientMeasure

section Irreducible

variable {ι V : Type*} [AddCommGroup V] [Module ℂ V] {π : ι → Module.End ℂ V}

/-- The irreducibility clause of the definitions: `V` is a simple module over the algebra generated
by the operators `π i` exactly when `V` is not zero and has no stable subspaces but `0` and `V`. -/
theorem isSimpleModule_adjoin_iff : IsSimpleModule (Algebra.adjoin ℂ (Set.range π)) V ↔
    Nontrivial V ∧ ∀ W : Submodule ℂ V, (∀ i, ∀ w ∈ W, π i w ∈ W) → W = ⊥ ∨ W = ⊤ := by
  constructor
  · intro h
    refine ⟨IsSimpleModule.nontrivial (Algebra.adjoin ℂ (Set.range π)) V, fun W hW => ?_⟩
    have hW' : ∀ a ∈ Algebra.adjoin ℂ (Set.range π), ∀ w ∈ W, a w ∈ W := fun a ha => by
      induction ha using Algebra.adjoin_induction with
      | mem a ha => obtain ⟨i, rfl⟩ := ha; exact hW i
      | algebraMap r => exact fun w hw => W.smul_mem r hw
      | add a b _ _ ha hb => exact fun w hw => W.add_mem (ha w hw) (hb w hw)
      | mul a b _ _ ha hb => exact fun w hw => ha _ (hb w hw)
    let W' : Submodule (Algebra.adjoin ℂ (Set.range π)) V :=
      { W with smul_mem' := fun a w hw => hW' a a.2 w hw }
    refine (eq_bot_or_eq_top W').imp (fun h0 => ?_) fun h1 => ?_
    · exact (Submodule.eq_bot_iff _).2 fun w hw =>
        (Submodule.mem_bot (Algebra.adjoin ℂ (Set.range π))).1 (h0 ▸ hw)
    · exact eq_top_iff.2 fun w _ => show w ∈ W' from h1 ▸ Submodule.mem_top
  · rintro ⟨h0, h⟩
    have : IsSimpleOrder (Submodule (Algebra.adjoin ℂ (Set.range π)) V) :=
      { eq_bot_or_eq_top := fun W => by
          refine (h (W.restrictScalars ℂ) fun i w hw => ?_).imp (fun h1 => ?_) fun h1 => ?_
          · exact W.smul_mem ⟨π i, Algebra.subset_adjoin ⟨i, rfl⟩⟩ hw
          · exact (Submodule.restrictScalars_eq_bot_iff ℂ _ _).1 h1
          · exact (Submodule.restrictScalars_eq_top_iff ℂ _ _).1 h1 }
    exact ⟨⟩

/-- Operators that are all multiplication by scalars act irreducibly only on a line. -/
theorem finrank_eq_one_of_isSimpleModule_adjoin
    (h : IsSimpleModule (Algebra.adjoin ℂ (Set.range π)) V) (hπ : ∀ i, ∃ c : ℂ, π i = c • 1) :
    Module.finrank ℂ V = 1 := by
  obtain ⟨h0, h1⟩ := isSimpleModule_adjoin_iff.1 h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  refine finrank_eq_one v hv fun w => Submodule.mem_span_singleton.1 ?_
  have h2 : ℂ ∙ v = ⊤ := (h1 (ℂ ∙ v) fun i w hw => by
    obtain ⟨c, hc⟩ := hπ i
    rw [hc]
    exact Submodule.smul_mem _ c hw).resolve_left fun h => hv (Submodule.span_singleton_eq_bot.1 h)
  exact h2 ▸ Submodule.mem_top

end Irreducible

section Circle

attribute [local instance] ComplementaryLemmas.fact_finrank_real_complex
  ComplementaryLemmas.compactSpace_top_circle

variable [MeasurableSpace Circle] [BorelSpace (⊤ : Subgroup Circle)]
  (μK : Measure (⊤ : Subgroup Circle)) [μK.IsHaarMeasure]

/-- The smooth functions on the circle `G = K` under right translation, as a module over
the archimedean Hecke algebra. -/
def circleHeckeRep :
    ArchimedeanHeckeRepresentation (𝓡 1) Circle ⊤ (smoothComplexFunctions (𝓡 1) Circle) :=
  ⟨ComplementaryLemmas.regularAct _ _ _, ComplementaryLemmas.regularAct_mul⟩

/-- The smooth functions on the circle are not an admissible module: `z ↦ (2 - z)⁻¹` is not
`K`-finite. But `π(ξ)V` is finite-dimensional for every `ξ` in the Hecke algebra
(`ComplementaryLemmas.finiteDimensional_range_regularAct`). -/
theorem not_isAdmissible_circleHeckeRep : ¬ circleHeckeRep.IsAdmissible μK := fun h => by
  obtain ⟨ξ, -, h1⟩ := h.1 ComplementaryLemmas.circleFunction
  exact ComplementaryLemmas.regularAct_circleFunction_ne ξ h1

/-- The normalised Haar measure of the circle, as an element of its Hecke algebra. -/
def circleHaar : archimedeanHeckeAlgebra (𝓡 1) Circle ⊤ :=
  have hi : ∀ f : smoothComplexFunctions (𝓡 1) Circle,
      Integrable (fun k : (⊤ : Subgroup Circle) => f.1 k) μK := fun f =>
    (f.2.continuous.comp continuous_subtype_val).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  { val :=
      { toFun := fun f => (μK.real Set.univ : ℂ)⁻¹ * ∫ k, f.1 k ∂μK
        map_add' := fun f g => (congrArg _ (integral_add (hi f) (hi g))).trans (mul_add _ _ _)
        map_smul' := fun c f => (congrArg _ (integral_const_mul c _)).trans (mul_left_comm _ _ _) }
    property :=
      { apply_eq_zero := fun f ⟨U, hU, hf⟩ => by
          have h : ∀ k : (⊤ : Subgroup Circle), f.1 k = 0 := fun k =>
            hf k (subset_of_mem_nhdsSet hU k.2)
          simp only [LinearMap.coe_mk, AddHom.coe_mk, h, integral_zero, mul_zero]
        smooth := fun f => by
          have h : ∀ x : Circle, ∫ k : (⊤ : Subgroup Circle), f.1 (x * k) ∂μK = ∫ k, f.1 k ∂μK :=
            fun x => integral_mul_left_eq_self (fun k : (⊤ : Subgroup Circle) => f.1 k) ⟨x, trivial⟩
          exact (contMDiff_const (I := 𝓡 1)).congr fun x => congrArg (_ * ·) (h x)
        isKFinite := ComplementaryLemmas.isKFinite_of_const_density μK fun f =>
          (integral_const_mul _ _).symm } }

omit [BorelSpace (⊤ : Subgroup Circle)] in
theorem measureReal_circle_ne_zero : (μK.real Set.univ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2
  (ENNReal.toReal_ne_zero.2 ⟨isOpen_univ.measure_ne_zero μK Set.univ_nonempty, measure_ne_top _ _⟩)

theorem isContinuousIdempotent_circleHaar :
    ComplementaryLemmas.IsContinuousIdempotent μK (circleHaar μK) := by
  refine ⟨Subtype.ext (LinearMap.ext fun f => ?_), fun _ => (μK.real Set.univ : ℂ)⁻¹,
    continuous_const, fun f => (integral_const_mul _ _).symm⟩
  have h : ∀ x : (⊤ : Subgroup Circle), ∫ k : (⊤ : Subgroup Circle), f.1 (x * k) ∂μK =
      ∫ k, f.1 k ∂μK :=
    fun x => integral_mul_left_eq_self (fun k : (⊤ : Subgroup Circle) => f.1 k) x
  change (μK.real Set.univ : ℂ)⁻¹ * ∫ x : (⊤ : Subgroup Circle), (μK.real Set.univ : ℂ)⁻¹ *
    ∫ k : (⊤ : Subgroup Circle), f.1 (x * k) ∂μK ∂μK = (μK.real Set.univ : ℂ)⁻¹ * ∫ k, f.1 k ∂μK
  simp only [h, integral_const, Complex.real_smul]
  rw [mul_inv_cancel_left₀ (measureReal_circle_ne_zero μK)]

/-- The trivial module of the circle `G = K` over its Hecke algebra, on which `S` acts by `S(1)`, is
admissible: the normalised Haar measure fixes it. -/
theorem isAdmissible_trivial_circle :
    (ComplementaryLemmas.characterArchimedean (𝓜 := 𝓡 1) (⊤ : Subgroup Circle) 1
      contMDiff_const).IsAdmissible μK := by
  refine ⟨fun v => ⟨circleHaar μK, isContinuousIdempotent_circleHaar μK, ?_⟩,
    fun _ _ => inferInstance⟩
  have h : (circleHaar μK).1 ⟨fun _ => ((1 : Circle) : ℂ), contMDiff_const⟩ = 1 := by
    change (μK.real Set.univ : ℂ)⁻¹ * ∫ _, ((1 : Circle) : ℂ) ∂μK = 1
    rw [integral_const, Circle.coe_one, Complex.real_smul, mul_one,
      inv_mul_cancel₀ (measureReal_circle_ne_zero μK)]
  exact (congrArg (· • v) h).trans (one_smul ℂ v)
end Circle

section Representations

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] (Kinf : Subgroup Ginf)
  [CompactSpace Kinf]

/-- The zero `H_∞`-action on `V`. -/
def zeroInf (V : Type*) [AddCommGroup V] [Module ℂ V] :
    ArchimedeanHeckeRepresentation 𝓜 Ginf Kinf V :=
  ⟨0, fun _ _ => by simp⟩

variable [MeasurableSpace Ginf] [BorelSpace Kinf] (μK : Measure Kinf) [μK.IsHaarMeasure]

/-- The zero `H_∞`-action on `ℂ` is not admissible: no `π(ξ)` fixes a vector other than `0`. -/
theorem not_zeroInf_complex_isAdmissible : ¬ (zeroInf (𝓜 := 𝓜) Kinf ℂ).IsAdmissible μK := fun h =>
  let ⟨_, _, h1⟩ := h.1 1
  zero_ne_one h1

/-- `V_∞ ⊗ ℂ` with `H^∞` acting by `0` on `ℂ` is not admissible, whatever the archimedean factor is:
`π^∞` is degenerate. -/
theorem not_isAdmissible_zeroFin_complex {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
    [IsTopologicalGroup Gfin] [MeasureSpace Gfin] [BorelSpace Gfin]
    [(volume : Measure Gfin).IsHaarMeasure] {Vi : Type*} [AddCommGroup Vi] [Module ℂ Vi]
    (π : ArchimedeanHeckeRepresentation 𝓜 Ginf Kinf Vi) :
    ¬ (⟨π, ⟨0, fun _ _ _ => by simp⟩⟩ :
      GlobalHeckeRepresentation 𝓜 Ginf Gfin Kinf Vi ℂ).IsAdmissible μK := fun h =>
  not_isNondegenerate_of_eq_zero _ (fun _ _ => rfl) h.2.1

/-- The finite-dimensionality clause: on an infinite-dimensional `V`, a representation in which an
idempotent `ξ` with a continuous density against the Haar measure (such as the trivial-type
idempotent `f ↦ μK(K)⁻¹ ∫_K f`) acts as the identity is not admissible. -/
theorem not_isAdmissible_of_idempotent_eq_one {V : Type*} [AddCommGroup V]
    [Module ℂ V] (hV : ¬ FiniteDimensional ℂ V) (π : ArchimedeanHeckeRepresentation 𝓜 Ginf Kinf V)
    (ξ : archimedeanHeckeAlgebra 𝓜 Ginf Kinf) (hξ : ξ * ξ = ξ) (c : Kinf → ℂ) (hc : Continuous c)
    (hξc : ∀ f, ξ.1 f = ∫ k, c k * f.1 k ∂μK) (h1 : π.act ξ = 1) : ¬ π.IsAdmissible μK :=
  fun h => hV <| by
    have := h.2 ξ ⟨hξ, c, hc, hξc⟩
    rw [h1, Module.End.one_eq_id, LinearMap.range_id] at this
    exact Module.Finite.equiv Submodule.topEquiv

/-- In an admissible `H_∞`-module every vector is `K_∞`-finite: some `π(ξ)` fixes it, and its
translates `π(k ξ) v` by the elements `k` of `K_∞` span a finite-dimensional space. -/
theorem finiteDimensional_span_of_isAdmissible {V : Type*} [AddCommGroup V] [Module ℂ V]
    {π : ArchimedeanHeckeRepresentation 𝓜 Ginf Kinf V} (h : π.IsAdmissible μK) (v : V) :
    ∃ ξ, π.act ξ v = v ∧ FiniteDimensional ℂ (Submodule.span ℂ
      (Set.range fun k : Kinf => π.act (ComplementaryLemmas.heckeTranslate k ξ) v)) :=
  let ⟨ξ, _, h1⟩ := h.1 v
  ⟨ξ, h1, ComplementaryLemmas.finiteDimensional_span_translate_apply π.act ξ v⟩

variable [CompleteSpace E]

omit [CompactSpace Kinf] [MeasurableSpace Ginf] [BorelSpace Kinf] in
/-- When `Γ ⊔ A_G = ⊤` (the quotient `Γ A_G \ G(𝔸_F)` is a point), automorphic forms are
constant. -/
theorem automorphicForms_le_span_one {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
    (D : LieGroup.LieAlgebraDatum 𝓜 Ginf) (Γ : Subgroup (Ginf × Gfin)) (A : Subgroup Ginf)
    (hΓA : Γ ⊔ A.prod ⊥ = ⊤) : ComplementaryLemmas.automorphicForms D Γ A Kinf ≤ ℂ ∙ fun _ => 1 := by
  refine Submodule.span_le.2 ?_
  rintro φ ⟨Kfin, hφ⟩
  let S : Subgroup (Ginf × Gfin) :=
    { carrier := {h | ∀ g, φ (h * g) = φ g}
      one_mem' := fun g => by rw [one_mul]
      mul_mem' := fun {a b} ha hb g => by rw [mul_assoc, ha, hb]
      inv_mem' := fun {a} ha g => by rw [← ha (a⁻¹ * g), mul_inv_cancel_left] }
  have hle : Γ ⊔ A.prod ⊥ ≤ S := sup_le (fun γ hγ => hφ.invariant γ hγ) fun a ha g => by
    obtain ⟨h1, h2 : a.2 = 1⟩ := ha
    exact (congrArg (fun b => φ (b * g)) (Prod.ext rfl h2 : a = (a.1, 1))).trans
      (hφ.centralInvariant a.1 h1 g)
  rw [hΓA] at hle
  refine Submodule.mem_span_singleton.2 ⟨φ 1, funext fun g => ?_⟩
  simpa using (hle (Subgroup.mem_top g) 1).symm

section Hecke

variable {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin] [IsTopologicalGroup Gfin]
  [MeasureSpace Gfin] [BorelSpace Gfin] [(volume : Measure Gfin).IsHaarMeasure]
  {D : LieGroup.LieAlgebraDatum 𝓜 Ginf} {Γ : Subgroup (Ginf × Gfin)} {A : Subgroup Ginf}
  {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf] [Module ℂ Vf]
  {π : GlobalHeckeRepresentation 𝓜 Ginf Gfin Kinf Vi Vf}

/-- The zero module is not an automorphic representation. -/
theorem nontrivial_of_isAutomorphicRepresentation
    (h : IsAutomorphicRepresentation D μK Γ A π) : Nontrivial (Vi ⊗[ℂ] Vf) :=
  (isSimpleModule_adjoin_iff.1 h.2.2.1).1

/-- An automorphic representation has no stable subspace between `0` and the whole space. -/
theorem eq_bot_or_eq_top_of_isAutomorphicRepresentation
    (h : IsAutomorphicRepresentation D μK Γ A π) (W : Submodule ℂ (Vi ⊗[ℂ] Vf))
    (hW : ∀ f, ∀ w ∈ W, π.act f w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  (isSimpleModule_adjoin_iff.1 h.2.2.1).2 W hW

/-- When `Γ A_G \ G(𝔸_F)` is a point, automorphic representations have dimension at most `1`. -/
theorem finrank_le_one_of_isAutomorphicRepresentation (hΓA : Γ ⊔ A.prod ⊥ = ⊤)
    (h : IsAutomorphicRepresentation D μK Γ A π) : Module.finrank ℂ (Vi ⊗[ℂ] Vf) ≤ 1 :=
  finrank_le_one_of_isSubquotientOf_le_span _ (automorphicForms_le_span_one Kinf D Γ A hΓA)
    h.2.2.2

end Hecke

section GK

variable {Ad : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨 → Kinf} {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] {D : LieGroup.LieAlgebraDatum 𝓜 Ginf} {Γ : Subgroup (Ginf × Gfin)}
  {A : Subgroup Ginf} {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf]
  [Module ℂ Vf] {Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad 𝔨 expK Vi}
  {ρf : Representation ℂ Gfin Vf}

omit [MeasurableSpace Ginf] [BorelSpace Kinf] in
/-- The zero module is not an automorphic representation. -/
theorem nontrivial_of_isAutomorphicGKRepresentation
    (h : IsAutomorphicGKRepresentation D Mi ρf Γ A) : Nontrivial (Vi ⊗[ℂ] Vf) :=
  (isSimpleModule_adjoin_iff.1 h.2.2.2.2.2.2.1).1

omit [MeasurableSpace Ginf] [BorelSpace Kinf] in
/-- An automorphic representation has no stable subspace between `0` and the whole space. -/
theorem eq_bot_or_eq_top_of_isAutomorphicGKRepresentation
    (h : IsAutomorphicGKRepresentation D Mi ρf Γ A) (W : Submodule ℂ (Vi ⊗[ℂ] Vf))
    (hW : ∀ i, ∀ w ∈ W, gkTensorAction Mi ρf i w ∈ W) : W = ⊥ ∨ W = ⊤ :=
  (isSimpleModule_adjoin_iff.1 h.2.2.2.2.2.2.1).2 W hW

omit [MeasurableSpace Ginf] [BorelSpace Kinf] in
/-- When `Γ A_G \ G(𝔸_F)` is a point, automorphic representations have dimension at most `1`. -/
theorem finrank_le_one_of_isAutomorphicGKRepresentation (hΓA : Γ ⊔ A.prod ⊥ = ⊤)
    (h : IsAutomorphicGKRepresentation D Mi ρf Γ A) : Module.finrank ℂ (Vi ⊗[ℂ] Vf) ≤ 1 :=
  finrank_le_one_of_isSubquotientOf_le_span _ (automorphicForms_le_span_one Kinf D Γ A hΓA)
    h.2.2.2.2.2.2.2

variable [MeasurableSpace Gfin] [BorelSpace Ginf] [BorelSpace Gfin]
  [SecondCountableTopologyEither Ginf Gfin]
  {μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥)))}
  {hμ : IsL2QuotientMeasure (Γ ⊔ A.prod ⊥) μ} {𝒩 : Set (Subgroup (Ginf × Gfin))}
  {μN : ∀ N : Subgroup (Ginf × Gfin), Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N)))}
  {hμN : ∀ N ∈ 𝒩, AutomorphicForm.IsConstantTermMeasure Γ N (μN N)}
  {ν : Measure (Ginf × Gfin)} [ν.IsHaarMeasure]

omit [BorelSpace Kinf] in
/-- If `L²₀ = 0` (even when `L² ≠ 0`), there are no cuspidal automorphic representations. -/
theorem not_isCuspidalAutomorphicRepresentation_of_eq_bot
    (hL : AutomorphicForm.cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν = ⊥) :
    ¬ IsCuspidalAutomorphicRepresentation D Mi ρf Γ A μ hμ 𝒩 μN hμN ν := fun h => by
  have := nontrivial_of_isAutomorphicGKRepresentation Kinf h.1
  obtain ⟨W, -, e, hW, -⟩ := h.2
  rw [hL, bot_inf_eq, le_bot_iff] at hW
  subst hW
  exact not_subsingleton (Vi ⊗[ℂ] Vf) e.toEquiv.subsingleton

end GK

end Representations

section GL1Pinning

open IsDedekindDomain
open ComplementaryLemmas (derivInf gkAction_inl rationalIdeles)

/-- On `GL_1(ℝ)`, `exp(tX) = e^{tX}` lies in `O(1) = {±1}` for every `t` only when
`X = 0`; so `Lie(O(1)) = 0`. -/
theorem gl1_forall_exp_mem_signSubgroup_iff (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) :
    (∀ t : ℝ, gl1Datum.exp (t • X) ∈ signSubgroup) ↔ X = 0 := by
  constructor
  · intro h
    have h1 : |Real.exp (1 * gl1Coord X)| = 1 := h 1
    rw [one_mul, abs_of_pos (Real.exp_pos _), Real.exp_eq_one_iff] at h1
    exact h1
  · rintro rfl t
    show |Real.exp (t * (0 : ℝ))| = 1
    rw [mul_zero, Real.exp_zero, abs_one]

section Pinning

variable {Gfin : Type*} [Group Gfin] [TopologicalSpace Gfin]
  {Ad : Representation ℝ signSubgroup (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)}
  {Vi Vf : Type*} [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf] [Module ℂ Vf]
  (ρf : Representation ℂ Gfin Vf) (Γ : Subgroup (ℝˣ × Gfin)) (A : Subgroup ℝˣ)

/-- On `GL_1(ℝ)` with `K_∞ = O(1)`, an automorphic `(𝔤, K_∞) × G(𝔸_F^∞)`-module has `𝔨 = ⊥`: the
pinning `X ∈ 𝔨 ↔ ∀ t, exp(tX) ∈ K_∞` forces `𝔨 = Lie(O(1)) = 0`. -/
theorem eq_bot_of_isAutomorphicGKRepresentation_gl1
    {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)} {expK : 𝔨 → signSubgroup}
    (Mi : GKModule (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) signSubgroup Ad 𝔨 expK Vi)
    (h : IsAutomorphicGKRepresentation gl1Datum Mi ρf Γ A) : 𝔨 = ⊥ :=
  eq_bot_iff.2 fun X hX =>
    (LieSubalgebra.mem_bot X).2 ((gl1_forall_exp_mem_signSubgroup_iff X).1 ((h.2.2.1 X).1 hX))

/-- The choice `𝔨 = ⊤` is excluded on `GL_1(ℝ)` with `K_∞ = O(1)`, for every `expK`, in
particular `expK = 1` (under which every `(𝔤, K_∞)`-module has `𝔤` acting by `0`): the pinning
forces `𝔨 = ⊥ ≠ ⊤`. -/
theorem not_isAutomorphicGKRepresentation_gl1_top
    {expK : (⊤ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)) → signSubgroup}
    (Mi : GKModule (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) signSubgroup Ad ⊤ expK Vi) :
    ¬ IsAutomorphicGKRepresentation gl1Datum Mi ρf Γ A := fun h =>
  one_ne_zero (α := ℝ) ((gl1_forall_exp_mem_signSubgroup_iff (gl1Of 1)).1
    ((h.2.2.1 (gl1Of 1)).1 (LieSubalgebra.mem_top _)))

end Pinning

/-- On `GL_1(ℝ)` with `K_∞ = O(1)` and `𝔨 = 0`, the constant map `expK = 1` is the
exponential of `𝔨`. -/
theorem gl1_expK (X : (⊥ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ))) (t : ℝ) :
    (((1 : signSubgroup) : ℝˣ)) = gl1Datum.exp (t • (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)) := by
  rw [(LieSubalgebra.mem_bot _).1 X.2, smul_zero]
  exact Units.ext (show (1 : ℝ) = Real.exp (gl1Coord 0) from Real.exp_zero.symm)

/-- The adjoint action of `O(1)` on the Lie algebra of `GL_1(ℝ)` is trivial. -/
theorem gl1_Ad (k : signSubgroup) (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (t : ℝ) :
    gl1Datum.exp (t • Representation.trivial ℝ signSubgroup _ k X) =
      (k : ℝˣ) * gl1Datum.exp (t • X) * (k : ℝˣ)⁻¹ := by
  rw [mul_right_comm, mul_inv_cancel, one_mul]
  rfl

/-- The trivial representation of `GL_1(𝔸_ℚ)`, as a module over the global Hecke algebra, is an
automorphic representation. -/
theorem isAutomorphicRepresentation_trivial_gl1 [MeasurableSpace ℝˣ] [BorelSpace signSubgroup]
    (μK : Measure signSubgroup) [μK.IsHaarMeasure] [MeasureSpace (FiniteAdeleRing ℤ ℚ)ˣ]
    [BorelSpace (FiniteAdeleRing ℤ ℚ)ˣ] [(volume : Measure (FiniteAdeleRing ℤ ℚ)ˣ).IsHaarMeasure] :
    IsAutomorphicRepresentation gl1Datum μK rationalIdeles (Units.posSubgroup ℝ)
      (ComplementaryLemmas.characterHeckeRep signSubgroup 1 contMDiff_const 1 (.const 1)) :=
  ComplementaryLemmas.isAutomorphicRepresentation_character signSubgroup μK 1 contMDiff_const gl1Datum 1
    (IsLocallyConstant.const 1) (fun _ _ => one_mul 1) (fun _ _ => rfl)
    isMaximalCompact_signSubgroup ⟨gl1Norm, isNorm_gl1Norm⟩
    (isCompact_iff_compactSpace.2 ComplementaryLemmas.compactSpace_integralUnits_rat)
    ComplementaryLemmas.isOpen_integralUnits_rat fun _ _ => rfl

/-- The trivial `(𝔤, K_∞)`-module of `GL_1(ℝ)`. -/
def trivialGK := ComplementaryLemmas.characterGK gl1Datum 1 contMDiff_const signSubgroup
  (expK := fun _ : (⊥ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)) => 1) gl1_expK gl1_Ad

/-- The topology of `ℝˣ` has a countable basis. -/
theorem secondCountableTopology_units : SecondCountableTopology ℝˣ :=
  Units.isEmbedding_val₀.secondCountableTopology

attribute [local instance] secondCountableTopology_units

/-- The trivial representation of `GL_1(𝔸_ℚ)` is a cuspidal automorphic representation, since `GL_1`
has no proper parabolic subgroups. -/
theorem isCuspidalAutomorphicRepresentation_trivial_gl1 [MeasurableSpace ℝˣ] [BorelSpace ℝˣ]
    [MeasurableSpace (FiniteAdeleRing ℤ ℚ)ˣ] [BorelSpace (FiniteAdeleRing ℤ ℚ)ˣ]
    (μN : ∀ N : Subgroup (ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ),
      Measure (Quotient (QuotientGroup.rightRel (rationalIdeles.subgroupOf N))))
    (ν : Measure (ℝˣ × (FiniteAdeleRing ℤ ℚ)ˣ)) [ν.IsHaarMeasure] :
    IsCuspidalAutomorphicRepresentation gl1Datum trivialGK
      (ComplementaryLemmas.characterRep (1 : (FiniteAdeleRing ℤ ℚ)ˣ →* Circle)) rationalIdeles
      (Units.posSubgroup ℝ) _ ComplementaryLemmas.isL2QuotientMeasure_idele ∅ μN (fun _ h => h.elim) ν :=
  ComplementaryLemmas.isCuspidalAutomorphicRepresentation_character gl1Datum 1 contMDiff_const signSubgroup
    1 _ μN ν (IsLocallyConstant.const 1) gl1_expK
    (fun X => (LieSubalgebra.mem_bot X).trans (gl1_forall_exp_mem_signSubgroup_iff X).symm) gl1_Ad
    (fun _ _ => one_mul 1) (fun _ _ => rfl) isMaximalCompact_signSubgroup ⟨gl1Norm, isNorm_gl1Norm⟩
    ComplementaryLemmas.compactOpenBasis_finiteIdele_rat
    (isCompact_iff_compactSpace.2 ComplementaryLemmas.compactSpace_integralUnits_rat)
    ComplementaryLemmas.isOpen_integralUnits_rat

/-- The sign character `x ↦ x / |x|` of `GL_1(ℝ)`. -/
def signCharacter : ℝˣ →* Circle where
  toFun x := ⟨((x : ℝ) / |(x : ℝ)| : ℝ), mem_sphere_zero_iff_norm.2 (by
    rw [Complex.norm_real, norm_div, Real.norm_eq_abs, Real.norm_eq_abs, abs_abs,
      div_self (abs_ne_zero.2 x.ne_zero)])⟩
  map_one' := Circle.ext (by simp)
  map_mul' x y := Circle.ext <| (congrArg ((↑) : ℝ → ℂ) (by
    rw [Units.val_mul, abs_mul, mul_div_mul_comm])).trans (Complex.ofReal_mul _ _)

/-- The sign character is smooth. -/
theorem contMDiff_signCharacter :
    (fun x => (signCharacter x : ℂ)) ∈ smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ := fun x => by
  have h : ContDiffAt ℝ ∞ (fun y : ℝ => ((y / |y| : ℝ) : ℂ)) x :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp _
      (contDiffAt_id.div (contDiffAt_abs x.ne_zero) (abs_ne_zero.2 x.ne_zero))
  exact h.contMDiffAt.comp x (Units.contMDiff_val x)

/-- The `(𝔤, K_∞)`-module of the sign character. -/
def signGK := ComplementaryLemmas.characterGK gl1Datum signCharacter contMDiff_signCharacter signSubgroup
  (expK := fun _ : (⊥ : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)) => 1) gl1_expK gl1_Ad

/-- The sign character of `GL_1(ℝ)` together with the trivial character of the finite idèles is
not an automorphic representation of `GL_1` over `ℚ`, although it is one-dimensional and admissible:
it takes `-1 ∈ ℚˣ` to `-1`, and automorphic forms are invariant under `ℚˣ`. -/
theorem not_isAutomorphicGKRepresentation_sign (A : Subgroup ℝˣ) :
    ¬ IsAutomorphicGKRepresentation gl1Datum signGK
      (ComplementaryLemmas.characterRep (1 : (FiniteAdeleRing ℤ ℚ)ˣ →* Circle)) rationalIdeles A := by
  intro h
  have hΓ : ∀ φ ∈ ComplementaryLemmas.automorphicForms gl1Datum rationalIdeles A signSubgroup,
      ∀ γ ∈ rationalIdeles, ∀ g, φ (γ * g) = φ g := fun φ hφ γ hγ g => by
    induction hφ using Submodule.span_induction with
    | mem φ hφ => exact hφ.choose_spec.invariant γ hγ g
    | zero => rfl
    | add φ ψ _ _ hφ hψ => exact congrArg₂ (· + ·) hφ hψ
    | smul c φ _ hφ => exact congrArg (c • ·) hφ
  have h1 : ((-1 : ℝˣ), (-1 : (FiniteAdeleRing ℤ ℚ)ˣ)) ∈ rationalIdeles :=
    ⟨-1, Prod.ext (Units.ext (by simp)) (Units.ext (by simp [FiniteAdeleRing.unitEmbedding]))⟩
  have h2 : (-1 : ℝˣ) ∈ signSubgroup := by
    change |(((-1 : ℝˣ) : ℝ))| = 1
    simp
  have key := apply_apply_of_isSubquotientOf h.2.2.2.2.2.2.2 (i := .inr (.inl ⟨-1, h2⟩))
    (j := .inr (.inr (-1))) (fun φ hφ => funext fun x => ?_) ((1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ))
  · have h3 := congrArg (TensorProduct.lid ℂ ℂ) key
    change ((signCharacter (-1) : ℂ) • (1 : ℂ)) • (((1 : Circle) : ℂ) • (1 : ℂ)) = (1 : ℂ) • (1 : ℂ)
      at h3
    have h4 : (signCharacter (-1) : ℂ) = -1 := by
      change (((((-1 : ℝˣ) : ℝ)) / |((-1 : ℝˣ) : ℝ)| : ℝ) : ℂ) = -1
      simp
    rw [h4] at h3
    norm_num at h3
  · refine Eq.trans (congrArg φ ?_) (hΓ φ hφ _ h1 x)
    rw [mul_assoc, mul_comm x]
    exact congrArg (· * x) (Prod.ext (mul_one _) (one_mul _))

/-- If `Γ` contains `(exp X, 1)`, then `X` can act on an automorphic representation of `GL_1` as the
scalar `c` only if `e^c = 1`. For instance, `x ↦ |x|^s` is automorphic for the group of the powers
of `2` only if `2^s = 1`: a subquotient of the automorphic forms keeps their invariance. -/
theorem exp_eq_one_of_isAutomorphicGKRepresentation_gl1 {Gfin : Type*} [Group Gfin]
    [TopologicalSpace Gfin] {Ad : Representation ℝ signSubgroup (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)}
    {𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)} {expK : 𝔨 → signSubgroup} {Vi Vf : Type*}
    [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf] [Module ℂ Vf]
    (Mi : GKModule (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) signSubgroup Ad 𝔨 expK Vi)
    (ρf : Representation ℂ Gfin Vf) (Γ : Subgroup (ℝˣ × Gfin)) (A : Subgroup ℝˣ)
    (X : GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) (hX : (gl1Datum.exp X, 1) ∈ Γ) (c : ℂ)
    (hc : ∀ v, Mi.lie X v = c • v) (h : IsAutomorphicGKRepresentation gl1Datum Mi ρf Γ A) :
    Complex.exp c = 1 := by
  have := nontrivial_of_isAutomorphicGKRepresentation _ h
  by_contra hne
  refine not_subsingleton (Vi ⊗[ℂ] Vf) ?_
  have hcen : UniversalEnvelopingAlgebra.ι ℝ X ∈ Subalgebra.center ℝ
      (UniversalEnvelopingAlgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)) :=
    Subalgebra.mem_center_iff.2 fun z => by
      induction z using Quotient.inductionOn' with
      | h t =>
      change UniversalEnvelopingAlgebra.mkAlgHom ℝ _ t * UniversalEnvelopingAlgebra.ι ℝ X =
        UniversalEnvelopingAlgebra.ι ℝ X * UniversalEnvelopingAlgebra.mkAlgHom ℝ _ t
      induction t using TensorAlgebra.induction with
      | algebraMap r => rw [AlgHom.commutes, Algebra.commutes]
      | ι Y =>
        have h1 := (UniversalEnvelopingAlgebra.ι ℝ).map_lie Y X
        rw [lie_gl1, map_zero, LieRing.of_associative_ring_bracket, eq_comm, sub_eq_zero] at h1
        exact h1
      | mul a b ha hb => rw [map_mul, mul_assoc, hb, ← mul_assoc, ha, mul_assoc]
      | add a b ha hb => rw [map_add, add_mul, mul_add, ha, hb]
  have hfin := fun φ hφ => ComplementaryLemmas.finiteDimensional_span_derivInf_pow gl1Datum
    (Γ := Γ) (A := A) (K := signSubgroup) X hcen (φ := φ) hφ
  have hL : ComplementaryLemmas.automorphicForms gl1Datum Γ A signSubgroup ≤
    smoothInfFunctions 𝓘(ℝ, ℝ) ℝˣ Gfin := fun φ hφ => (hfin φ hφ).1
  refine ComplementaryLemmas.subsingleton_of_isSubquotientOf h.2.2.2.2.2.2.2 (i := .inl X) (c := c)
    (fun v => ?_) ((Submodule.subtype _).comp ((derivInf gl1Datum X).comp (Submodule.inclusion hL)))
    (fun φ => gkAction_inl gl1Datum X (Submodule.inclusion hL φ)) (fun φ hφ => ?_) fun φ hφ he => ?_
  · change TensorProduct.map (Mi.lie X) LinearMap.id v = c • v
    have h1 : (Mi.lie X : Vi →ₗ[ℂ] Vi) = c • LinearMap.id := LinearMap.ext hc
    rw [h1, TensorProduct.map_smul_left, TensorProduct.map_id]
    rfl
  · obtain ⟨h1, h2⟩ := hfin φ hφ
    have : (fun n => (gkAction 𝓘(ℝ, ℝ) ℝˣ signSubgroup gl1Datum (.inl X))^[n] φ) =
        fun n => ((derivInf gl1Datum X ^ n) ⟨φ, h1⟩ : ℝˣ × Gfin → ℂ) := funext fun n => by
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [Function.iterate_succ_apply', ih, gkAction_inl, pow_succ', Module.End.mul_apply]
    rwa [this]
  · have hinv : ∀ g, φ ((gl1Datum.exp X, 1) * g) = φ g := by
      clear he
      induction hφ using Submodule.span_induction with
      | mem φ hφ => exact hφ.choose_spec.invariant _ hX
      | zero => exact fun _ => rfl
      | add φ ψ _ _ hφ hψ => exact fun g => congrArg₂ (· + ·) (hφ g) (hψ g)
      | smul a φ _ hφ => exact fun g => congrArg (a • ·) (hφ g)
    have hd : ∀ (g : ℝˣ × Gfin) (s : ℝ),
        HasDerivAt (fun t : ℝ => φ (g.1 * gl1Datum.exp (t • X), g.2))
          (c * φ (g.1 * gl1Datum.exp (s • X), g.2)) s := fun g s => by
      have h1 := gl1Datum.hasDerivAt X ⟨_, hL hφ g.2⟩ (g.1 * gl1Datum.exp (s • X))
      have h2 := congrFun he (g.1 * gl1Datum.exp (s • X), g.2)
      rw [gkAction_inl gl1Datum X ⟨φ, hL hφ⟩] at h2
      rw [show (gl1Datum.deriv X ⟨_, hL hφ g.2⟩).1 (g.1 * gl1Datum.exp (s • X)) = _ from h2,
        ← sub_self s] at h1
      refine (h1.comp_sub_const s s).congr_of_eventuallyEq (.of_forall fun t => ?_)
      dsimp only
      rw [mul_assoc, ← gl1Datum.exp_add, add_sub_cancel]
    funext g
    have hE : ∀ s : ℝ, HasDerivAt (fun t : ℝ => Complex.exp (-c * t))
        (Complex.exp (-c * s) * (-c * 1)) s := fun s =>
      HasDerivAt.cexp ((Complex.ofRealCLM.hasDerivAt (x := s)).const_mul _)
    have h3 := is_const_of_deriv_eq_zero
      (f := fun t : ℝ => φ (g.1 * gl1Datum.exp (t • X), g.2) * Complex.exp (-c * t))
      (fun s => ((hd g s).mul (hE s)).differentiableAt)
      (fun s => ((hd g s).mul (hE s)).deriv.trans (by ring)) 1 0
    have h4 : gl1Datum.exp ((0 : ℝ) • X) = 1 := by
      have := gl1Datum.exp_add X 0 0
      rwa [add_zero, left_eq_mul] at this
    have h5 : φ (g.1 * gl1Datum.exp X, g.2) = φ g := by
      rw [← hinv g]
      exact congrArg φ (Prod.ext (mul_comm _ _) (one_mul _).symm)
    simp only [one_smul, h4, mul_one, h5, Complex.ofReal_one, Complex.ofReal_zero, mul_zero,
      Complex.exp_zero] at h3
    by_contra h0
    have h6 : Complex.exp (-c) = 1 := mul_left_cancel₀ h0 (h3.trans (mul_one (φ g)).symm)
    rw [Complex.exp_neg, inv_eq_one] at h6
    exact hne h6

end GL1Pinning

end AutomorphicRepresentation.Sanity

end Tests
