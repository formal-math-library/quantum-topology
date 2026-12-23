import Canon.NumberTheory.Automorphic.CuspidalCohomology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

open AutomorphicRepresentation AutomorphicForm IsDedekindDomain
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace NT.Witnesses.NumberTheory.Automorphic.CuspidalCohomology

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

/-- `X ↦ gl1Coord X • L` is a Lie algebra map for any operator `L` (`𝔤` is abelian). -/
def scalarLieHom {M : Type*} [AddCommGroup M] [Module ℂ M] (L : Module.End ℂ M) :
    GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ →ₗ⁅ℝ⁆ Module.End ℂ M where
  toFun X := gl1Coord X • L
  map_add' X Y := add_smul (gl1Coord X) (gl1Coord Y) L
  map_smul' c X := mul_smul c (gl1Coord X) L
  map_lie' {X Y} := by
    change gl1Coord ⁅X, Y⁆ • L = (gl1Coord X • L) * (gl1Coord Y • L) -
      (gl1Coord Y • L) * (gl1Coord X • L)
    rw [lie_gl1, smul_mul_smul_comm, smul_mul_smul_comm, mul_comm (gl1Coord X)]
    change (0 : ℝ) • L = _
    rw [zero_smul]
    exact (sub_self ((gl1Coord Y * gl1Coord X) • (L * L))).symm

/-- The Lie algebra datum of `GL_1(ℝ) = ℝˣ` (Getz–Hahn Def. 6.9, `G = GL_1` over `ℚ`):
`𝔤 = ℝ`, `exp X = e^X` with velocity `X` at `0`, and `X` acting on `C^∞(ℝˣ)` as `X · x d/dx`. -/
def gl1Datum : LieGroup.LieAlgebraDatum 𝓘(ℝ, ℝ) ℝˣ where
  exp X := expU (gl1Coord X)
  exp_add X s t := Units.ext (by
    change Real.exp ((s + t) * gl1Coord X) = Real.exp (s * gl1Coord X) * Real.exp (t * gl1Coord X)
    rw [add_mul, Real.exp_add])
  hasMFDerivAt_exp X := hasMFDerivAt_expU (gl1Coord X)
  deriv := scalarLieHom eulerOp
  hasDerivAt X f g := hasDerivAt_euler (gl1Coord X) f g

/-- `O(1) = {±1} ≤ ℝˣ`, the maximal compact subgroup of `GL_1(ℝ)`. -/
def signSubgroup : Subgroup ℝˣ where
  carrier := {x | |(x : ℝ)| = 1}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq, Units.val_mul, abs_mul] at *
    rw [ha, hb, one_mul]
  inv_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq, Units.val_inv_eq_inv_val, abs_inv] at *
    rw [ha, inv_one]

/-- `G(𝔸^∞) = GL_1(𝔸ᶠ_ℚ)`, the finite idèles. -/
abbrev FinIdeles : Type := (FiniteAdeleRing ℤ ℚ)ˣ

/-- `Γ = GL_1(ℚ) = ℚˣ`, embedded diagonally in `GL_1(ℝ) × GL_1(𝔸ᶠ_ℚ)`. -/
def gl1Rat : Subgroup (ℝˣ × FinIdeles) :=
  ((Units.map (algebraMap ℚ ℝ).toMonoidHom).prod
    (Units.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)).toMonoidHom)).range

/-- `A = C^∞(GL_1(ℚ)\GL_1(𝔸_ℚ)/GL_1(𝔸ᶠ_ℚ))`. -/
abbrev A1 : Submodule ℂ (ℝˣ × FinIdeles → ℂ) :=
  smoothAutomorphicFunctions 𝓘(ℝ, ℝ) gl1Rat ⊤

theorem mem_A1 {φ : ℝˣ × FinIdeles → ℂ} : φ ∈ A1 ↔
    (∀ y, (fun x => φ (x, y)) ∈ smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) ∧
    (∀ x, IsLocallyConstant fun y => φ (x, y)) ∧ (∀ γ ∈ gl1Rat, ∀ g, φ (γ * g) = φ g) ∧
    ∀ k ∈ (⊤ : Subgroup FinIdeles), ∀ g, φ (g * (1, k)) = φ g :=
  Iff.rfl

/-- The slice `x ↦ φ(x, y)`, a smooth function on `ℝˣ`. -/
def slice (φ : A1) (y : FinIdeles) : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ :=
  ⟨fun x => φ.1 (x, y), (mem_A1.1 φ.2).1 y⟩

theorem apply_eq_apply_one (φ : A1) (x : ℝˣ) (y : FinIdeles) : φ.1 (x, y) = φ.1 (x, 1) := by
  simpa using ((mem_A1.1 φ.2).2.2.2 y⁻¹ (Subgroup.mem_top _) (x, y)).symm

/-- The right derivative `(Eφ)(g) = d/dt φ(g e^t)|₀` of `φ ∈ A`. -/
def eulerFun (φ : A1) (g : ℝˣ × FinIdeles) : ℂ :=
  deriv (fun t : ℝ => φ.1 (g.1 * expU t, g.2)) 0

theorem hasDerivAt_slice (φ : A1) (X : ℝ) (g : ℝˣ × FinIdeles) :
    HasDerivAt (fun t : ℝ => φ.1 (g.1 * expU (t * X), g.2)) (X • eulerFun φ g) 0 := by
  have h1 : HasDerivAt (fun t : ℝ => φ.1 (g.1 * expU t, g.2)) ((eulerOp (slice φ g.2)).1 g.1) 0 :=
    by
    have h := hasDerivAt_euler 1 (slice φ g.2) g.1
    simp only [mul_one, one_smul] at h
    exact h
  rw [eulerFun, h1.deriv]
  exact hasDerivAt_euler X (slice φ g.2) g.1

theorem hasDerivAt_eulerFun (φ : A1) (g : ℝˣ × FinIdeles) :
    HasDerivAt (fun t : ℝ => φ.1 (g.1 * expU t, g.2)) (eulerFun φ g) 0 := by
  simpa using hasDerivAt_slice φ 1 g

theorem eulerFun_mem (φ : A1) : eulerFun φ ∈ A1 := by
  obtain ⟨-, -, hΓ, hK⟩ := mem_A1.1 φ.2
  refine mem_A1.2 ⟨fun y => ?_, fun x => ?_, fun γ hγ g => ?_, fun k hk g => ?_⟩
  · have h : (fun x => eulerFun φ (x, y)) = (eulerOp (slice φ y)).1 := funext fun x => by
      have h1 := hasDerivAt_euler 1 (slice φ y) x
      simp only [mul_one, one_smul] at h1
      exact h1.deriv
    show ContMDiff _ _ _ _
    rw [h]
    exact (eulerOp (slice φ y)).2
  · refine IsLocallyConstant.of_constant _ fun y y' => ?_
    simp only [eulerFun]
    congr 1
    funext t
    rw [apply_eq_apply_one φ _ y, apply_eq_apply_one φ _ y']
  · simp only [eulerFun]
    congr 1
    funext t
    refine Eq.trans (congrArg φ.1 ?_) (hΓ γ hγ (g.1 * expU t, g.2))
    exact Prod.ext (by simp [mul_assoc]) rfl
  · simp only [eulerFun]
    congr 1
    funext t
    simpa using hK k hk (g.1 * expU t, g.2)

/-- The right derivative `E = d/dt (· e^t)|₀` as an operator on `A`. -/
def eulerA : Module.End ℂ A1 where
  toFun φ := ⟨eulerFun φ, eulerFun_mem φ⟩
  map_add' φ ψ := Subtype.ext <| funext fun g =>
    (hasDerivAt_eulerFun (φ + ψ) g).unique
      ((hasDerivAt_eulerFun φ g).add (hasDerivAt_eulerFun ψ g))
  map_smul' c φ := Subtype.ext <| funext fun g =>
    (hasDerivAt_eulerFun (c • φ) g).unique ((hasDerivAt_eulerFun φ g).const_mul c)

theorem translate_mem (φ : A1) (k : ℝˣ) : (fun g => φ.1 (g * (k, 1))) ∈ A1 := by
  obtain ⟨hs, hl, hΓ, hK⟩ := mem_A1.1 φ.2
  refine mem_A1.2 ⟨fun y => ?_, fun x => ?_, fun γ hγ g => ?_, fun k' hk' g => ?_⟩
  · have h : (fun x => φ.1 ((x, y) * (k, 1))) = (fun x => φ.1 (x, y)) ∘ (· * k) :=
      funext fun x => by simp
    show ContMDiff _ _ _ _
    rw [h]
    exact (hs y).comp contMDiff_mul_right
  · have h : (fun y => φ.1 ((x, y) * (k, 1))) = fun y => φ.1 (x * k, y) :=
      funext fun y => by simp
    rw [h]
    exact hl (x * k)
  · simpa [mul_assoc] using hΓ γ hγ (g * (k, 1))
  · have h : g * (1, k') * (k, 1) = g * (k, 1) * (1, k') := Prod.ext (by simp) (by simp)
    rw [h]
    exact hK k' hk' (g * (k, 1))

/-- Right translation `φ ↦ φ(· (k, 1))` by `k ∈ GL_1(ℝ)` on `A`. -/
def translate (k : ℝˣ) : Module.End ℂ A1 where
  toFun φ := ⟨fun g => φ.1 (g * (k, 1)), translate_mem φ k⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- `K_∞ = O(1)` acting on `A` by right translation. -/
def translateRep : Representation ℂ signSubgroup A1 where
  toFun k := translate k
  map_one' := LinearMap.ext fun φ => Subtype.ext <| funext fun g => congrArg φ.1 (mul_one g)
  map_mul' k k' := LinearMap.ext fun φ => Subtype.ext <| funext fun g => by
    show φ.1 (g * (((k * k' : signSubgroup) : ℝˣ), 1)) = φ.1 (g * ((k : ℝˣ), 1) * ((k' : ℝˣ), 1))
    exact congrArg φ.1 (Prod.ext (by simp [mul_assoc]) (by simp))

theorem translate_translate_inv (k : ℝˣ) (φ : A1) : translate k (translate k⁻¹ φ) = φ :=
  Subtype.ext <| funext fun g => by
    show φ.1 (g * (k, 1) * (k⁻¹, 1)) = φ.1 g
    exact congrArg φ.1 (Prod.ext (by simp) (by simp))

theorem eulerA_translate (k : ℝˣ) (φ : A1) : eulerA (translate k φ) = translate k (eulerA φ) :=
  Subtype.ext <| funext fun g => by
    change deriv _ 0 = deriv _ 0
    congr 1
    funext t
    exact congrArg φ.1 (Prod.ext (by simp [mul_right_comm]) (by simp))

/-- The right regular `(𝔤, K_∞)`-action of `GL_1(ℝ)` on `A = C^∞(GL_1(ℚ)\GL_1(𝔸_ℚ))`:
`X ∈ 𝔤 = ℝ` acts by `X · d/dt φ(g e^t)|₀`, `k ∈ O(1)` by `φ ↦ φ(· (k, 1))`. -/
def rightRegularGL1 : GKAction (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) signSubgroup 1 A1 where
  lie := (scalarLieHom eulerA).toLinearMap
  map_lie X Y := (scalarLieHom eulerA).map_lie X Y
  rep := translateRep
  conj_eq k X := LinearMap.ext fun φ => by
    change gl1Coord X • translate k (eulerA (translate (k⁻¹ : signSubgroup) φ)) =
      gl1Coord X • eulerA φ
    rw [← eulerA_translate, Subgroup.coe_inv, translate_translate_inv]

/-- The `(𝔤, K_∞)`-action `rightRegularGL1` on `A = C^∞(GL_1(ℚ)\GL_1(𝔸_ℚ)/GL_1(𝔸ᶠ_ℚ))`, for
`G = GL_1` over `ℚ` with `K_∞ = O(1)` and its Lie algebra datum, is the right regular one:
`(Xφ)(g) = d/dt φ(g exp tX)|₀` and `(kφ)(g) = φ(g (k, 1))` (Getz–Hahn Def. 15.14). -/
theorem isRightRegular_gl1 : rightRegularGL1.IsRightRegular gl1Datum where
  lie_apply X φ := funext fun g => by
    change gl1Coord X • eulerFun φ g = deriv (fun t : ℝ => φ.1 (g.1 * expU (t * gl1Coord X), g.2)) 0
    exact (hasDerivAt_slice φ (gl1Coord X) g).deriv.symm
  rep_apply _ _ := rfl

end NT.Witnesses.NumberTheory.Automorphic.CuspidalCohomology
