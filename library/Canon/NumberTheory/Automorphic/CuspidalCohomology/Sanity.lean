import Canon.Lemmas.ComplementaryLemmas.Automorphic.EisensteinClass
import Canon.Lemmas.ComplementaryLemmas.PeriodIntegral
import Canon.Lemmas.ComplementaryLemmas.PeriodMeasureUnique
import Canon.Lemmas.ComplementaryLemmas.QuotientHaar.Idele
import Canon.Lemmas.ComplementaryLemmas.TrivialIsotypic
import Canon.NumberTheory.Automorphic.CuspidalCohomology
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.RingTheory.DedekindDomain.FiniteAdeleRing

open MeasureTheory TensorProduct LieModule.Cohomology AutomorphicRepresentation AutomorphicForm
open scoped Manifold ContDiff

noncomputable section

attribute [local instance] LieRing.ofAssociativeRing

namespace CuspidalCohomology.Sanity

section Generic

variable {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] {K : Type*} [Group K]
  {Ad : K →* Module.End ℝ 𝔤} {M : Type*} [AddCommGroup M] [Module ℂ M]

/-- The `0`-cochain `1 ⊗ m`, for `m ≠ 0` killed by `𝔤` and fixed by `K`, defines a
nonzero class in `H^0(𝔤, K; M)`. -/
theorem isNonzeroClass_const (a : GKAction 𝔤 K Ad M) (𝔨 : LieSubalgebra ℝ 𝔤) (m : M)
    (hm : m ≠ 0) (hX : ∀ X, a.lie X m = 0) (hk : ∀ k, a.rep k m = m) :
    a.IsNonzeroClass 𝔨 0 ((AlternatingMap.constOfIsEmpty ℝ 𝔤 (Fin 0) (1 : ℝ)).smulRight m) := by
  dsimp only [GKAction.IsNonzeroClass]
  refine ⟨Submodule.mem_inf.2 ⟨?_, ?_⟩, fun h => hm ?_⟩
  · simp only [gKCochain, relCochain, Submodule.mem_mk, AddSubmonoid.mem_mk,
      AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
    refine ⟨⟨fun _ i _ => i.elim0, fun x _ z => ?_⟩, fun k z => ?_⟩
    · rw [Fin.sum_univ_zero]
      show a.lie x ((1 : ℝ) • m) = 0
      rw [one_smul]
      exact hX x
    · show (1 : ℝ) • m = a.rep k ((1 : ℝ) • m)
      rw [one_smul, hk]
  · rw [LinearMap.mem_ker]
    ext x
    simp [differential, differentialAction, AlternatingMap.alternatizeUncurryFin_apply]
    exact hX (x 0)
  · simpa using DFunLike.congr_fun ((Submodule.mem_bot ℝ).1 h) Fin.elim0

/-- A cochain defining a nonzero class is nonzero. -/
theorem ne_zero_of_isNonzeroClass (a : GKAction 𝔤 K Ad M) (𝔨 : LieSubalgebra ℝ 𝔤) (q : ℕ)
    (f : 𝔤 [⋀^Fin q]→ₗ[ℝ] M) (h : a.IsNonzeroClass 𝔨 q f) : f ≠ 0 := by
  rintro rfl
  exact h.2 (zero_mem _)

/-- A nonzero class makes `H^q(𝔤, K; M)` nontrivial. -/
theorem nontrivial_cohomology (a : GKAction 𝔤 K Ad M) (𝔨 : LieSubalgebra ℝ 𝔤) (q : ℕ)
    (f : 𝔤 [⋀^Fin q]→ₗ[ℝ] M) (h : a.IsNonzeroClass 𝔨 q f) : Nontrivial (a.cohomology 𝔨 q) := by
  dsimp only [GKAction.IsNonzeroClass] at h
  exact ⟨⟨Submodule.Quotient.mk ⟨f, h.1⟩, 0, fun e =>
    h.2 (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 e))⟩⟩

/-- Every class is represented by a cocycle valued in `M`: `classesIn ⊤` is everything. -/
theorem classesIn_top (a : GKAction 𝔤 K Ad M) (𝔨 : LieSubalgebra ℝ 𝔤) (q : ℕ) :
    a.classesIn 𝔨 q ⊤ = ⊤ := by
  refine eq_top_iff.2 fun x _ => ?_
  induction x using Submodule.Quotient.induction_on with
  | H f => exact Submodule.subset_span ⟨f, fun _ => Submodule.mem_top, rfl⟩

/-- A sum of eigenvectors of different eigenvalues is no eigenvector. -/
theorem apply_add_ne_smul_add {f : Module.End ℂ M} {x y : M} (hx : x ≠ 0) (hy : y ≠ 0) {c d : ℂ}
    (hcd : c ≠ d) (hc : f x = c • x) (hd : f y = d • y) (e : ℂ) : f (x + y) ≠ e • (x + y) := by
  intro h
  have h1 : (c - e) • x = (e - d) • y := by
    rw [map_add, hc, hd, smul_add] at h
    linear_combination (norm := module) h
  have h2 : (c - e) • (c - d) • x = 0 := by
    have h3 := congrArg f h1
    rw [map_smul, map_smul, hc, hd] at h3
    linear_combination (norm := module) h3 - d • h1
  have h3 := sub_eq_zero.1 ((smul_eq_zero.1 h2).resolve_right
    (smul_ne_zero (sub_ne_zero.2 hcd) hx))
  rw [h3, sub_self, zero_smul, eq_comm, smul_eq_zero, or_iff_left hy, sub_eq_zero] at h1
  exact hcd (h3.trans h1)

variable (𝔤 K Ad) in
/-- The trivial `(𝔤, K)`-action on `ℂ`. -/
def trivialAction : GKAction 𝔤 K Ad ℂ where
  lie := 0
  map_lie _ _ := by simp
  rep := Representation.trivial ℂ K ℂ
  conj_eq _ _ := by simp

end Generic

/-- The character `ℂ_c` of `𝔤 = ℝ` (`X · z = X c z`), `K = 1`. -/
def charAction (c : ℂ) : GKAction ℝ Unit 1 ℂ where
  lie := LinearMap.toSpanSingleton ℝ (Module.End ℂ ℂ) (c • LinearMap.id)
  map_lie X Y := LinearMap.ext fun z => by
    simp only [LieRing.of_associative_ring_bracket, LinearMap.toSpanSingleton_apply,
      LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rep := Representation.trivial ℂ Unit ℂ
  conj_eq k X := by obtain rfl : k = 1 := Subsingleton.elim _ _; simp [← Module.End.one_eq_id]

/-- The `(𝔤, K)`-module of the weight-one character of `K = SO(2)`: `K` is the circle, acting on
`ℂ` by `k · z = kz` (`e^{iθ} ↦ e^{iθ}`), `𝔤 = Lie(SO(2)) = ℝ` with `Ad = 1`, `X` acting by its
derivative `X · z = iXz`. -/
def circleCharAction : GKAction ℝ Circle 1 ℂ where
  lie := LinearMap.toSpanSingleton ℝ (Module.End ℂ ℂ) (Complex.I • LinearMap.id)
  map_lie X Y := LinearMap.ext fun z => by
    simp only [LieRing.of_associative_ring_bracket, LinearMap.toSpanSingleton_apply,
      LinearMap.sub_apply, Module.End.mul_apply, LinearMap.smul_apply, LinearMap.id_apply,
      Complex.real_smul, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_mul]
    ring
  rep := (algebraMap ℂ (Module.End ℂ ℂ)).toMonoidHom.comp Circle.coeHom
  conj_eq k X := LinearMap.ext fun z => by
    have hk : (k : ℂ) * (k : ℂ)⁻¹ = 1 := mul_inv_cancel₀ (Circle.coe_ne_zero k)
    simp only [Module.End.mul_apply, MonoidHom.coe_comp, Function.comp_apply,
      RingHom.toMonoidHom_eq_coe, MonoidHom.coe_coe, Module.algebraMap_end_apply,
      LinearMap.toSpanSingleton_apply, LinearMap.smul_apply, LinearMap.id_apply,
      MonoidHom.one_apply, Module.End.one_apply, Complex.real_smul, smul_eq_mul]
    rw [show Circle.coeHom k = k from rfl, show Circle.coeHom k⁻¹ = (k : ℂ)⁻¹ from rfl]
    linear_combination (↑X * Complex.I * z) * hk

/-- The coefficient systems of `G = GL_1` on `𝔤 = ℝ`, `K = 1`: the differentials `X ↦ nX`
(`n ∈ ℤ`) of the algebraic characters `x ↦ x^n` of `GL_1`. -/
def gl1Coefficients : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], GKAction ℝ Unit 1 V → Prop :=
  fun V _ _ b => ∃ n : ℤ, ∀ (X : ℝ) (v : V), b.lie X v = ((n : ℂ) * X) • v

/-- `X ∈ ℝ` acts on `ℂ_c ⊗ V` by `(c + n)X` when it acts on `V` by `nX`. -/
theorem charAction_tensor_lie (c : ℂ) {V : Type*} [AddCommGroup V] [Module ℂ V]
    (b : GKAction ℝ Unit 1 V) (n : ℂ) (hb : ∀ (X : ℝ) (v : V), b.lie X v = (n * X) • v) (X : ℝ)
    (m : ℂ ⊗[ℂ] V) : ((charAction c).tensor b).lie X m = ((c + n) * X) • m := by
  induction m using TensorProduct.induction_on with
  | zero => simp only [map_zero, smul_zero]
  | tmul w v =>
    simp only [GKAction.tensor, charAction, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
      LinearMap.rTensor_tmul, LinearMap.lTensor_tmul, hb, LinearMap.toSpanSingleton_apply,
      LinearMap.smul_apply, LinearMap.id_apply, ← Complex.coe_smul, smul_tmul', tmul_smul,
      smul_smul]
    rw [← add_tmul, ← add_smul, show (X : ℂ) * c + n * X = (c + n) * X by ring]
  | add m m' hm hm' => rw [map_add, hm, hm', smul_add]

/-- On `𝔤 = ℝ`, `K = 1`, if `X` acts by `cX` with `c ≠ 0` then no cochain defines a
nonzero class (`H^•(ℝ; M) = 0`: `H^0 = ker`, `H^1 = coker` of an invertible map, `H^{≥2} = 0`). -/
theorem not_isNonzeroClass_of_lie_eq_smul {M : Type*} [AddCommGroup M] [Module ℂ M]
    (a : GKAction ℝ Unit 1 M) (c : ℂ) (hc : c ≠ 0)
    (h : ∀ (X : ℝ) (m : M), a.lie X m = (c * X) • m) (q : ℕ) (f : ℝ [⋀^Fin q]→ₗ[ℝ] M) :
    ¬ a.IsNonzeroClass ⊥ q f := by
  let _ := a.lieRingModule
  intro hf
  dsimp only [GKAction.IsNonzeroClass] at hf
  obtain ⟨hf, hnf⟩ := hf
  have hval : ∀ z : Fin q → ℝ, f z = (∏ i, z i) • f (fun _ => 1) := fun z => by
    simpa using f.map_smul_univ z (fun _ => 1)
  rcases q with _ | _ | n
  · apply hnf
    have h1 := congrArg (fun F => F (fun _ : Fin 1 => (1 : ℝ))) (LinearMap.mem_ker.1 hf.2)
    simp [differential, differentialAction, AlternatingMap.alternatizeUncurryFin_apply] at h1
    have hm : f (fun _ => 1) = 0 := by
      have he : ⁅(1 : ℝ), f (Fin.tail fun _ : Fin 1 => (1 : ℝ))⁆ =
          a.lie 1 (f (Fin.tail fun _ : Fin 1 => (1 : ℝ))) := rfl
      rw [he, h, smul_eq_zero] at h1
      rcases h1 with h1 | h1
      · exact absurd (by simpa using h1) hc
      · convert h1 using 2
    have h0 : f = 0 := AlternatingMap.ext fun z => by
      rw [hval z, hm, smul_zero, AlternatingMap.zero_apply]
    rw [h0]
    exact zero_mem _
  · apply hnf
    refine Submodule.mem_inf.2 ⟨hf.1, Submodule.mem_comap.2
      ⟨AlternatingMap.constOfIsEmpty ℝ ℝ (Fin 0) (c⁻¹ • f (fun _ => 1)), ?_, ?_⟩⟩
    · simp only [gKCochain, relCochain, Submodule.mem_mk, AddSubmonoid.mem_mk,
        AddSubsemigroup.mem_mk, Set.mem_ofPred_eq]
      refine ⟨⟨fun _ i _ => i.elim0, fun x hx z => ?_⟩, fun k z => ?_⟩
      · rw [Fin.sum_univ_zero, (LieSubalgebra.mem_bot x).1 hx, zero_lie]
      · obtain rfl : k = 1 := Subsingleton.elim _ _
        show _ = (a.rep 1).restrictScalars ℝ _
        simp only [AlternatingMap.constOfIsEmpty_apply, map_one, LinearMap.coe_restrictScalars,
          Module.End.one_apply]
    · ext
      simp [differential, differentialAction, AlternatingMap.alternatizeUncurryFin_apply]
      show a.lie 1 (c⁻¹ • f _) = f _
      rw [map_smul, h, smul_smul, Complex.ofReal_one, mul_one, inv_mul_cancel₀ hc, one_smul]
  · apply hnf
    have h0 : f = 0 := AlternatingMap.ext fun z => by
      rw [hval z, f.map_eq_zero_of_eq (fun _ => (1 : ℝ)) (i := 0) (j := 1) rfl (by simp),
        smul_zero, AlternatingMap.zero_apply]
    rw [h0]
    exact zero_mem _

/-- `1 ⊗ 1 ≠ 0` in `ℂ ⊗ ℂ`. -/
theorem one_tmul_one_ne_zero : (1 : ℂ) ⊗ₜ[ℂ] (1 : ℂ) ≠ 0 := fun h => by
  simpa using congrArg (TensorProduct.lid ℂ ℂ) h

/-- The trivial representation of `𝔤 = ℝ` is cohomological (`V = ℂ` trivial, `n = 0`,
`H^0 ≠ 0`). -/
theorem isCohomological_trivial : (trivialAction ℝ Unit 1).IsCohomological ⊥ gl1Coefficients :=
  ⟨ℂ, _, _, inferInstance, trivialAction ℝ Unit 1,
    ⟨0, fun X v => by simp [trivialAction]⟩, 0, _,
    isNonzeroClass_const _ _ _ one_tmul_one_ne_zero
      (fun X => by simp [GKAction.tensor, trivialAction])
      (fun k => by simp [GKAction.tensor, trivialAction, Representation.tprod_apply])⟩

/-- The algebraic character `ℂ_n` (`n ∈ ℤ`) of `𝔤 = ℝ` is cohomological, through the coefficient
system `V = ℂ_{-n}` of `GL_1`: `ℂ_n ⊗ ℂ_{-n}` is trivial (while `H^•(ℝ; ℂ_n) = 0` for `n ≠ 0`, so
`V` cannot be dropped). -/
theorem isCohomological_char (n : ℤ) : (charAction n).IsCohomological ⊥ gl1Coefficients :=
  ⟨ℂ, _, _, inferInstance, charAction (-n),
    ⟨-n, fun X v => by simp [charAction, Complex.real_smul]; ring⟩, 0, _,
    isNonzeroClass_const _ _ _ one_tmul_one_ne_zero
      (fun X => (TensorProduct.lid ℂ ℂ).injective
        (by simp [GKAction.tensor, charAction, Complex.real_smul]))
      (fun k => by simp [GKAction.tensor, charAction, Representation.tprod_apply])⟩

/-- The non-algebraic character `ℂ_i` of `𝔤 = ℝ` is not cohomological: on `ℂ_i ⊗ V`, `V` a
coefficient system `X ↦ nX` of `GL_1`, `X` acts by `(i + n)X` with `i + n ≠ 0`. -/
theorem not_isCohomological_charAction_I :
    ¬ (charAction Complex.I).IsCohomological ⊥ gl1Coefficients := by
  rintro ⟨V, _, _, _, b, ⟨n, hn⟩, q, f, hf⟩
  refine not_isNonzeroClass_of_lie_eq_smul _ (Complex.I + n) (fun h => ?_)
    (charAction_tensor_lie Complex.I b n hn) q f hf
  simpa using congrArg Complex.im h

section GL1

open IsDedekindDomain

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

/-- The integral finite adèles `Ẑ = ∏_p ℤ_p` as a set. -/
def integralAdeles : Set (FiniteAdeleRing ℤ ℚ) :=
  {a | ∀ v : HeightOneSpectrum ℤ, a v ∈ HeightOneSpectrum.adicCompletionIntegers ℚ v}

theorem isOpen_integralAdeles : IsOpen integralAdeles :=
  RestrictedProduct.isOpen_forall_mem (fun _ => Valued.isOpen_valuationSubring _)

theorem one_mem_integralAdeles : (1 : FiniteAdeleRing ℤ ℚ) ∈ integralAdeles := fun _ =>
  one_mem _

theorem mul_mem_integralAdeles {a b : FiniteAdeleRing ℤ ℚ} (ha : a ∈ integralAdeles)
    (hb : b ∈ integralAdeles) : a * b ∈ integralAdeles := fun v =>
  mul_mem (ha v) (hb v)

/-- `K = Ẑˣ = ∏_p ℤ_pˣ ≤ GL_1(𝔸ᶠ_ℚ)`: the finite idèles integral with integral inverse at every
place, the maximal compact open subgroup. -/
def zhatUnits : Subgroup FinIdeles where
  carrier := {u | (u : FiniteAdeleRing ℤ ℚ) ∈ integralAdeles ∧
    ((u⁻¹ : FinIdeles) : FiniteAdeleRing ℤ ℚ) ∈ integralAdeles}
  one_mem' := ⟨one_mem_integralAdeles, by simpa using one_mem_integralAdeles⟩
  mul_mem' {u w} hu hw := ⟨by simpa using mul_mem_integralAdeles hu.1 hw.1,
    by simpa [mul_comm] using mul_mem_integralAdeles hu.2 hw.2⟩
  inv_mem' {u} hu := ⟨hu.2, by simpa using hu.1⟩

theorem isOpen_zhatUnits : IsOpen (zhatUnits : Set FinIdeles) :=
  (isOpen_integralAdeles.preimage Units.continuous_val).inter
    (isOpen_integralAdeles.preimage Units.continuous_coe_inv)

/-- A function on `GL_1(𝔸ᶠ_ℚ)` invariant under right translation by the open `Ẑˣ` is
locally constant. -/
theorem isLocallyConstant_of_invariant {f : FinIdeles → ℂ}
    (h : ∀ k ∈ zhatUnits, ∀ y, f (y * k) = f y) : IsLocallyConstant f := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro y
  have hU : IsOpen ((y⁻¹ * ·) ⁻¹' (zhatUnits : Set FinIdeles)) :=
    isOpen_zhatUnits.preimage (continuous_const.mul continuous_id)
  filter_upwards [hU.mem_nhds (by simp [zhatUnits.one_mem])] with z hz
  simpa using h _ hz y

/-- `Γ = GL_1(ℚ) = ℚˣ`, embedded diagonally in `GL_1(ℝ) × GL_1(𝔸ᶠ_ℚ)`. -/
def gl1Rat : Subgroup (ℝˣ × FinIdeles) :=
  ((Units.map (algebraMap ℚ ℝ).toMonoidHom).prod
    (Units.map (algebraMap ℚ (FiniteAdeleRing ℤ ℚ)).toMonoidHom)).range

/-- `A = C^∞(GL_1(ℚ)\GL_1(𝔸_ℚ)/Ẑˣ)`. -/
abbrev A1 : Submodule ℂ (ℝˣ × FinIdeles → ℂ) :=
  smoothAutomorphicFunctions 𝓘(ℝ, ℝ) gl1Rat zhatUnits

theorem mem_A1 {φ : ℝˣ × FinIdeles → ℂ} : φ ∈ A1 ↔
    (∀ y, (fun x => φ (x, y)) ∈ smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ) ∧
    (∀ x, IsLocallyConstant fun y => φ (x, y)) ∧ (∀ γ ∈ gl1Rat, ∀ g, φ (γ * g) = φ g) ∧
    ∀ k ∈ zhatUnits, ∀ g, φ (g * (1, k)) = φ g :=
  Iff.rfl

/-- The slice `x ↦ φ(x, y)`, a smooth function on `ℝˣ`. -/
def slice (φ : A1) (y : FinIdeles) : smoothComplexFunctions 𝓘(ℝ, ℝ) ℝˣ :=
  ⟨fun x => φ.1 (x, y), (mem_A1.1 φ.2).1 y⟩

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
  · refine isLocallyConstant_of_invariant fun k hk y => ?_
    simp only [eulerFun]
    congr 1
    funext t
    simpa using hK k hk (x * expU t, y)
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

/-- The right regular `(𝔤, K_∞)`-action of `GL_1(ℝ)` on `A = C^∞(GL_1(ℚ)\GL_1(𝔸_ℚ)/Ẑˣ)`:
`X ∈ 𝔤 = ℝ` acts by `X · d/dt φ(g e^t)|₀`, `k ∈ O(1)` by `φ ↦ φ(· (k, 1))`. -/
def rightRegularGL1 : GKAction (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ) signSubgroup 1 A1 where
  lie := (scalarLieHom eulerA).toLinearMap
  map_lie X Y := (scalarLieHom eulerA).map_lie X Y
  rep := translateRep
  conj_eq k X := LinearMap.ext fun φ => by
    change gl1Coord X • translate k (eulerA (translate (k⁻¹ : signSubgroup) φ)) =
      gl1Coord X • eulerA φ
    rw [← eulerA_translate, Subgroup.coe_inv, translate_translate_inv]

/-- The right regular `(𝔤, K_∞)`-action of `G = GL_1` over `ℚ` at the compact open level
`K = Ẑˣ`, on `A = C^∞(GL_1(ℚ)\GL_1(𝔸_ℚ)/Ẑˣ) ≅ C^∞(ℝ_{>0})` (`𝔸ˣ = ℚˣ (ℝ_{>0} × Ẑˣ)`), with
`K_∞ = O(1)` and its Lie algebra datum: `(Xφ)(g) = d/dt φ(g exp tX)|₀` (the Euler operator
`x d/dx`, nonzero on `C^∞(ℝ_{>0})`) and `(kφ)(g) = φ(g (k, 1))` (Getz–Hahn Def. 15.14). -/
theorem isRightRegular_gl1 : rightRegularGL1.IsRightRegular gl1Datum where
  lie_apply X φ := funext fun g => by
    change gl1Coord X • eulerFun φ g =
      deriv (fun t : ℝ => φ.1 (g.1 * expU (t * gl1Coord X), g.2)) 0
    exact (hasDerivAt_slice φ (gl1Coord X) g).deriv.symm
  rep_apply _ _ := rfl

end GL1

section Period

/-- The measures of period integrals of finite volume are the finite invariant measures of an
automorphic quotient. -/
theorem isL2QuotientMeasure_iff {H : Type*} [Group H] [TopologicalSpace H] [MeasurableSpace H]
    [BorelSpace H] (L : Subgroup H) (ν : Measure (Quotient (QuotientGroup.rightRel L))) :
    IsL2QuotientMeasure L ν ↔ IsPeriodMeasure L ν ∧ IsFiniteMeasure ν := by
  constructor
  · intro h
    have := h.isFiniteMeasure
    exact ⟨⟨h.measure_preimage, h.ne_zero, inferInstance⟩, this⟩
  · exact fun ⟨h, hν⟩ => ⟨hν, h.ne_zero, h.measure_preimage⟩

variable {G H : Type*} [Group G] [Group H] [TopologicalSpace H] [MeasurableSpace H] [BorelSpace H]
  (ι : H →* G) (ΓH : Subgroup H) (A : Subgroup G)
  (ν : Measure (Quotient (QuotientGroup.rightRel (ΓH ⊔ A.comap ι))))

/-- The period integral is `χ⁻¹`-equivariant: `P_χ(φ(· h)) = χ(h)⁻¹ P_χ(φ)` for `h ∈ H(𝔸)`. For a
measure concentrated at one point this fails. -/
theorem periodIntegral_mul_right [MeasurableMul H] (hν : IsPeriodMeasure (ΓH ⊔ A.comap ι) ν)
    (χ : H →* ℂˣ) (φ : G → ℂ) (hχ : ∀ l ∈ ΓH ⊔ A.comap ι, χ l = 1)
    (hφ : ∀ l ∈ ΓH ⊔ A.comap ι, ∀ g, φ (ι l * g) = φ g) (h : H) :
    periodIntegral ι ΓH A ν χ (fun g => φ (g * ι h)) =
      ((χ h)⁻¹ : ℂˣ) * periodIntegral ι ΓH A ν χ φ :=
  ComplementaryLemmas.PeriodIntegral.periodIntegral_translate (hν.measure_preimage h) hχ hφ

/-- Over a compact quotient the period `P_1(1)` of the constant function, its volume, is not
zero. -/
theorem periodIntegral_one_ne_zero
    [CompactSpace (Quotient (QuotientGroup.rightRel (ΓH ⊔ A.comap ι)))]
    (hν : IsPeriodMeasure (ΓH ⊔ A.comap ι) ν) :
    periodIntegral ι ΓH A ν 1 (fun _ => 1) ≠ 0 := by
  have := hν.isFiniteMeasureOnCompacts
  have h1 : (ν Set.univ).toReal ≠ 0 :=
    ENNReal.toReal_ne_zero.2 ⟨Measure.measure_univ_ne_zero.2 hν.ne_zero, measure_ne_top _ _⟩
  simpa [periodIntegral, Measure.real] using h1

end Period

section Automorphic

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
  [TopologicalSpace H] {𝓜 : ModelWithCorners ℝ E H} {Ginf : Type*} [Group Ginf]
  [TopologicalSpace Ginf] [ChartedSpace H Ginf] [LieGroup 𝓜 ∞ Ginf] {Gfin : Type*} [Group Gfin]
  [TopologicalSpace Gfin] {Kinf : Subgroup Ginf} (D : LieGroup.LieAlgebraDatum 𝓜 Ginf)

omit [CompleteSpace E] [LieGroup 𝓜 ∞ Ginf] in
/-- For `Γ = G(𝔸)` every `φ ∈ A` is constant. -/
theorem eq_one_of_mem_top {K : Subgroup Gfin} {φ : Ginf × Gfin → ℂ}
    (hφ : φ ∈ smoothAutomorphicFunctions 𝓜 ⊤ K) (g : Ginf × Gfin) : φ g = φ 1 := by
  obtain ⟨-, -, hΓ, -⟩ := hφ
  simpa using (hΓ g⁻¹ (Subgroup.mem_top _) g).symm

omit [CompleteSpace E] [LieGroup 𝓜 ∞ Ginf] in
/-- For `K = G(𝔸^∞)` every `φ ∈ A` is independent of the finite variable. -/
theorem eq_fst_of_mem_top {Γ : Subgroup (Ginf × Gfin)} {φ : Ginf × Gfin → ℂ}
    (hφ : φ ∈ smoothAutomorphicFunctions 𝓜 Γ ⊤) (x : Ginf) (y : Gfin) : φ (x, y) = φ (x, 1) := by
  obtain ⟨-, -, -, hK⟩ := hφ
  simpa using (hK y⁻¹ (Subgroup.mem_top _) (x, y)).symm

variable {Ad : Kinf →* Module.End ℝ (GroupLieAlgebra 𝓜 Ginf)} {Γ : Subgroup (Ginf × Gfin)}
  {K : Subgroup Gfin} (𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf))

/-- The zero function is not a cohomological vector, for any class `𝒱` of coefficient systems. -/
theorem not_isCohomologicalVector_zero
    (𝒱 : ∀ (V : Type) [AddCommGroup V] [Module ℂ V], GKAction _ Kinf Ad V → Prop)
    (a : GKAction _ Kinf Ad (smoothAutomorphicFunctions 𝓜 Γ K)) (ha : a.IsRightRegular D) :
    ¬ IsCohomologicalVector D 𝔨 𝒱 a ha 0 := by
  rintro ⟨V, _, _, _, b, -, v, q, θ, f, hf, h⟩
  refine ne_zero_of_isNonzeroClass _ _ _ _ h (AlternatingMap.ext fun z => (hf z).trans ?_)
  rw [TensorProduct.zero_tmul, smul_zero]
  rfl

/-- Degree `0`: if `φ ⊗ v ≠ 0` is killed by `𝔤` and fixed by `K_∞`, then `φ` is `V`-cohomological
(with `q = 0`, `ω = 1`). -/
theorem isVCohomologicalVector_of_invariant
    (a : GKAction _ Kinf Ad (smoothAutomorphicFunctions 𝓜 Γ K)) (ha : a.IsRightRegular D)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (b : GKAction _ Kinf Ad V)
    (φ : smoothAutomorphicFunctions 𝓜 Γ K) (v : V) (h0 : φ ⊗ₜ[ℂ] v ≠ 0)
    (hX : ∀ X, (a.tensor b).lie X (φ ⊗ₜ v) = 0) (hk : ∀ k, (a.tensor b).rep k (φ ⊗ₜ v) = φ ⊗ₜ v) :
    IsVCohomologicalVector D 𝔨 a ha b φ := by
  refine ⟨v, 0, Fin.elim0, _, fun z => ?_, isNonzeroClass_const _ _ _ h0 hX hk⟩
  rw [Matrix.det_isEmpty, one_smul]
  exact one_smul ℝ (φ ⊗ₜ[ℂ] v)

/-- If `K_∞` acts trivially on `V`, then it acts by scalars on every `V`-cohomological vector `φ`,
since `φ θ¹ ∧ ⋯ ∧ θ^q ⊗ v` is invariant under `K_∞`. -/
theorem exists_rep_eq_smul_of_isVCohomologicalVector
    {a : GKAction _ Kinf Ad (smoothAutomorphicFunctions 𝓜 Γ K)} {ha : a.IsRightRegular D}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {b : GKAction _ Kinf Ad V} (hb : ∀ k, b.rep k = 1)
    {φ : smoothAutomorphicFunctions 𝓜 Γ K} (h : IsVCohomologicalVector D 𝔨 a ha b φ) (k : Kinf) :
    ∃ c : ℂ, a.rep k φ = c • φ := by
  obtain ⟨v, q, θ, f, hf, h⟩ := h
  obtain ⟨z, hz⟩ : ∃ z, f z ≠ 0 := by
    by_contra! h0
    exact ne_zero_of_isNonzeroClass _ _ _ _ h (AlternatingMap.ext h0)
  have h1 : f (fun i => Ad k (z i)) = (a.tensor b).rep k (f z) := h.1.1.2 k z
  rw [hf] at hz
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : Module.Dual ℂ V, ℓ v ≠ 0 := by
    by_contra! h0
    rw [(Module.forall_dual_apply_eq_zero_iff ℂ v).1 h0, tmul_zero, smul_zero] at hz
    exact hz rfl
  have h2 := congrArg (fun m => TensorProduct.rid ℂ _ (ℓ.lTensor _ m)) h1
  have hr : (a.tensor b).rep k (φ ⊗ₜ v) = a.rep k φ ⊗ₜ v := by
    change TensorProduct.map (a.rep k) (b.rep k) (φ ⊗ₜ v) = _
    rw [TensorProduct.map_tmul, hb, Module.End.one_apply]
  simp only [hf, map_smul, hr, LinearMap.lTensor_tmul, TensorProduct.rid_tmul] at h2
  have hd := left_ne_zero_of_smul hz
  refine ⟨(Matrix.of fun i j => θ i (z j)).det⁻¹ * (Matrix.of fun i j => θ i (Ad k (z j))).det, ?_⟩
  rw [smul_comm _ (ℓ v), smul_comm _ (ℓ v)] at h2
  rw [mul_smul, smul_right_injective _ hℓ h2, inv_smul_smul₀ hd]

/-- A sum of vectors on which some `k ∈ K_∞` acts by different scalars is not cohomological with
trivial coefficients. -/
theorem not_isVCohomologicalVector_add
    {a : GKAction _ Kinf Ad (smoothAutomorphicFunctions 𝓜 Γ K)} {ha : a.IsRightRegular D}
    {V : Type*} [AddCommGroup V] [Module ℂ V] {b : GKAction _ Kinf Ad V} (hb : ∀ k, b.rep k = 1)
    {φ ψ : smoothAutomorphicFunctions 𝓜 Γ K} (hφ : φ ≠ 0) (hψ : ψ ≠ 0) {k : Kinf} {c d : ℂ}
    (hcd : c ≠ d) (hc : a.rep k φ = c • φ) (hd : a.rep k ψ = d • ψ) :
    ¬ IsVCohomologicalVector D 𝔨 a ha b (φ + ψ) := fun h => by
  obtain ⟨e, he⟩ := exists_rep_eq_smul_of_isVCohomologicalVector D 𝔨 hb h k
  exact apply_add_ne_smul_add hφ hψ hcd hc hd e he

variable [MeasurableSpace Ginf] [MeasurableSpace Gfin] [BorelSpace Ginf] [BorelSpace Gfin]
  [SecondCountableTopologyEither Ginf Gfin] (Γ K) (A : Subgroup Ginf)
  (μ : Measure (Quotient (QuotientGroup.rightRel (Γ ⊔ A.prod ⊥))))
  (𝒩 : Set (Subgroup (Ginf × Gfin)))
  (μN : ∀ N : Subgroup (Ginf × Gfin), Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf N))))
  (hμN : ∀ N ∈ 𝒩, IsConstantTermMeasure Γ N (μN N)) (ν : Measure (Ginf × Gfin)) [ν.IsHaarMeasure]

/-- The smooth cuspidal vectors are smooth automorphic functions of level `K` and cuspidal. -/
theorem cuspidalSmoothVectors_le : cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K ≤
    smoothAutomorphicFunctions 𝓜 (Γ ⊔ A.prod ⊥) K ⊓ cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν :=
  iSup₂_le fun _ hU => hU.1

/-- Every `(𝔤, K_∞)`-stable subspace of `A ∩ L^{2,cusp}` consists of smooth cuspidal vectors. -/
theorem le_cuspidalSmoothVectors (U : Submodule ℂ (Ginf × Gfin → ℂ))
    (hU : U ≤ smoothAutomorphicFunctions 𝓜 (Γ ⊔ A.prod ⊥) K ⊓ cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν)
    (hX : ∀ X, ∀ φ ∈ U, gkAction 𝓜 Ginf Kinf D (.inl X) φ ∈ U)
    (hk : ∀ k, ∀ φ ∈ U, gkAction 𝓜 Ginf Kinf D (.inr (.inl k)) φ ∈ U) :
    U ≤ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K :=
  le_iSup₂_of_le (f := fun U (_ : U ≤ smoothAutomorphicFunctions 𝓜 (Γ ⊔ A.prod ⊥) K ⊓
      cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ∧
    (∀ X, ∀ φ ∈ U, gkAction 𝓜 Ginf Kinf D (.inl X) φ ∈ U) ∧
    ∀ k, ∀ φ ∈ U, gkAction 𝓜 Ginf Kinf D (.inr (.inl k)) φ ∈ U) => U) U ⟨hU, hX, hk⟩ le_rfl

/-- Characterisation 1 of nt-def-cuspidal-cohomology: the smooth cuspidal vectors are stable
under the right derivatives `(Xφ)(g) = d/dt φ(g exp tX)|₀` (the derivative is additive on sums of
functions smooth in `G(ℝ)`), so a right regular action on them can exist. -/
theorem gkAction_inl_mem_cuspidalSmoothVectors (X : GroupLieAlgebra 𝓜 Ginf)
    {φ : Ginf × Gfin → ℂ} (hφ : φ ∈ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K) :
    gkAction 𝓜 Ginf Kinf D (.inl X) φ ∈ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K := by
  have hd : ∀ ψ ∈ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K, ∀ x : Ginf × Gfin,
      DifferentiableAt ℝ (fun t : ℝ => ψ (x.1 * D.exp (t • X), x.2)) 0 := fun ψ hψ x =>
    (D.hasDerivAt X ⟨_, (cuspidalSmoothVectors_le D Γ K A μ 𝒩 μN hμN ν hψ).1.1 x.2⟩
      x.1).differentiableAt
  have hφ' := hφ
  rw [cuspidalSmoothVectors, iSup_subtype'] at hφ'
  suffices key : φ ∈ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K ∧
      gkAction 𝓜 Ginf Kinf D (.inl X) φ ∈ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K from
    key.2
  refine Submodule.iSup_induction _ (motive := fun ψ => ψ ∈ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN
    hμN ν K ∧ gkAction 𝓜 Ginf Kinf D (.inl X) ψ ∈ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K)
    hφ' ?_ ?_ ?_
  · rintro ⟨U, hU⟩ ψ hψ
    have hle := le_cuspidalSmoothVectors D Γ K A μ 𝒩 μN hμN ν U hU.1 hU.2.1 hU.2.2
    exact ⟨hle hψ, hle (hU.2.1 X ψ hψ)⟩
  · refine ⟨zero_mem _, ?_⟩
    have h0 : gkAction 𝓜 Ginf Kinf D (.inl X) (0 : Ginf × Gfin → ℂ) = 0 :=
      funext fun x => by simp [gkAction]
    rw [h0]
    exact zero_mem _
  · rintro ψ₁ ψ₂ ⟨h₁, h₁'⟩ ⟨h₂, h₂'⟩
    refine ⟨add_mem h₁ h₂, ?_⟩
    have hadd : gkAction 𝓜 Ginf Kinf D (.inl X) (ψ₁ + ψ₂) =
        gkAction 𝓜 Ginf Kinf D (.inl X) ψ₁ + gkAction 𝓜 Ginf Kinf D (.inl X) ψ₂ :=
      funext fun x => deriv_add (hd ψ₁ h₁ x) (hd ψ₂ h₂ x)
    rw [hadd]
    exact add_mem h₁' h₂'

/-- Characterisation 1 of nt-def-cuspidal-cohomology: the smooth cuspidal vectors are stable
under right translation by `K_∞`. -/
theorem gkAction_inr_mem_cuspidalSmoothVectors (k : Kinf) {φ : Ginf × Gfin → ℂ}
    (hφ : φ ∈ cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K) :
    gkAction 𝓜 Ginf Kinf D (.inr (.inl k)) φ ∈
      cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K := by
  have hφ' := hφ
  rw [cuspidalSmoothVectors, iSup_subtype'] at hφ'
  refine Submodule.iSup_induction _ (motive := fun ψ => gkAction 𝓜 Ginf Kinf D (.inr (.inl k)) ψ ∈
    cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K) hφ' ?_ (zero_mem _) ?_
  · rintro ⟨U, hU⟩ ψ hψ
    exact le_cuspidalSmoothVectors D Γ K A μ 𝒩 μN hμN ν U hU.1 hU.2.1 hU.2.2 (hU.2.2 k ψ hψ)
  · exact fun ψ₁ ψ₂ h₁ h₂ => add_mem h₁ h₂

variable {Γ K A μ 𝒩 μN hμN ν}
  (a : GKAction _ Kinf Ad (cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K))

/-- A nonzero smooth cuspidal vector killed by `𝔤` and fixed by `K_∞` makes
`H^0_cusp(Sh_K, ℂ)` nonzero. -/
theorem nontrivial_cuspidalCohomology_zero (ha : a.IsRightRegular D)
    (φ : cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K) (hφ : φ ≠ 0) (hX : ∀ X, a.lie X φ = 0)
    (hk : ∀ k, a.rep k φ = φ) :
    Nontrivial (cuspidalCohomology D 𝔨 a ha (trivialAction _ Kinf Ad) 0) :=
  nontrivial_cohomology _ _ _ _ <| isNonzeroClass_const _ _ (φ ⊗ₜ (1 : ℂ))
    (fun h => hφ (by simpa using congrArg (TensorProduct.rid ℂ _) h))
    (fun X => by simp [GKAction.tensor, trivialAction, hX])
    (fun k => by simp [GKAction.tensor, trivialAction, Representation.tprod_apply, hk])

/-- The isotypic component of the zero representation `π^∞ = 0` is zero. -/
theorem cuspidalCohomologyIsotypic_eq_bot (ha : a.IsRightRegular D) {V : Type*} [AddCommGroup V]
    [Module ℂ V] (b : GKAction _ Kinf Ad V) (q : ℕ) {Vf : Type*} [AddCommGroup Vf] [Module ℂ Vf]
    [Subsingleton Vf] (ρf : Representation ℂ Gfin Vf) :
    cuspidalCohomologyIsotypic D 𝔨 a ha b q ρf = ⊥ := by
  set I := isotypicSubspace ρf (fun y φ g => φ (g * (1, y)))
    (cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓ smoothInfFunctions 𝓜 Ginf Gfin)
  have hI : I = ⊥ := iSup₂_eq_bot.2 fun W ⟨_, e, _⟩ => by
    have := e.symm.toEquiv.subsingleton
    exact Submodule.eq_bot_of_subsingleton
  have h0 : Submodule.inclusion (inf_le_left (a := cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K)
      (b := I)) = 0 := by
    ext x
    have : (x : Ginf × Gfin → ℂ) = 0 := by simpa [hI] using x.2.2
    simp [this]
  refine eq_bot_iff.2 (Submodule.span_le.2 ?_)
  rintro _ ⟨f, hf, rfl⟩
  have hf0 : f = 0 := Subtype.ext <| AlternatingMap.ext fun z => by
    simpa [h0] using hf z
  simp [hf0]

/-- Degenerate case `V = 0`: the cuspidal cohomology with zero coefficients vanishes. -/
theorem subsingleton_cuspidalCohomology (ha : a.IsRightRegular D) {V : Type*} [AddCommGroup V]
    [Module ℂ V] [Subsingleton V] (b : GKAction _ Kinf Ad V) (q : ℕ) :
    Subsingleton (cuspidalCohomology D 𝔨 a ha b q) := by
  have h0 : ∀ x : cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K ⊗[ℂ] V, x = 0 := fun x => by
    induction x using TensorProduct.induction_on with
    | zero => rfl
    | tmul w v => rw [Subsingleton.elim v 0, tmul_zero]
    | add x y hx hy => rw [hx, hy, add_zero]
  refine ⟨fun x y => ?_⟩
  induction x using Submodule.Quotient.induction_on
  induction y using Submodule.Quotient.induction_on
  congr 1
  exact Subtype.ext (AlternatingMap.ext fun z => (h0 _).trans (h0 _).symm)

/-- When every smooth cuspidal vector of level `K` lies in the `π^∞`-isotypic subspace, the
`π^∞`-isotypic component is all of `H^q_cusp(Sh_K, V)`. -/
theorem cuspidalCohomologyIsotypic_eq_top (ha : a.IsRightRegular D) {V : Type*} [AddCommGroup V]
    [Module ℂ V] (b : GKAction _ Kinf Ad V) (q : ℕ) {Vf : Type*} [AddCommGroup Vf] [Module ℂ Vf]
    (ρf : Representation ℂ Gfin Vf)
    (h : cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K ≤ isotypicSubspace ρf
      (fun y φ g => φ (g * (1, y))) (cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓
        smoothInfFunctions 𝓜 Ginf Gfin)) :
    cuspidalCohomologyIsotypic D 𝔨 a ha b q ρf = ⊤ := by
  have hs : Function.Surjective (Submodule.inclusion (inf_le_left
      (a := cuspidalSmoothVectors Kinf D Γ A μ 𝒩 μN hμN ν K) (b := isotypicSubspace ρf
        (fun y φ g => φ (g * (1, y))) (cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓
          smoothInfFunctions 𝓜 Ginf Gfin)))) := fun x => ⟨⟨x.1, x.2, h x.2⟩, rfl⟩
  rw [cuspidalCohomologyIsotypic, LinearMap.range_eq_top.2 (LinearMap.rTensor_surjective V hs)]
  exact classesIn_top _ _ _

variable {Ad' : Representation ℝ Kinf (GroupLieAlgebra 𝓜 Ginf)}
  {𝔨' : LieSubalgebra ℝ (GroupLieAlgebra 𝓜 Ginf)} {expK : 𝔨' → Kinf} {Vi Vf : Type*}
  [AddCommGroup Vi] [Module ℂ Vi] [AddCommGroup Vf] [Module ℂ Vf]
  (hμ : IsL2QuotientMeasure (Γ ⊔ A.prod ⊥) μ) (Hg : Subgroup (Ginf × Gfin))
  (hHg : IsClosed (Hg : Set (Ginf × Gfin)))
  (ν' : Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg))))
  (hν' : IsPeriodMeasure (Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg) ν') (χ : Hg →ₜ* ℂˣ)
  (hχ : ∀ h ∈ Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg, χ h = 1)
  (Mi : GKModule (GroupLieAlgebra 𝓜 Ginf) Kinf Ad' 𝔨' expK Vi) (ρf : Representation ℂ Gfin Vf)

/-- A representation on a zero space `π_∞ ⊗ π^∞ = 0` is not distinguished. -/
theorem not_isDistinguished_of_subsingleton [Subsingleton (Vi ⊗[ℂ] Vf)] :
    ¬ IsDistinguished D Γ A μ 𝒩 μN hμN ν hμ Hg hHg ν' hν' χ hχ Mi ρf := by
  rintro ⟨φ, hφ, -, hP⟩
  have hI : isotypicSubspace (gkTensorAction Mi ρf) (gkAction 𝓜 Ginf Kinf D)
      (cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓ smoothInfFunctions 𝓜 Ginf Gfin) = ⊥ :=
    iSup₂_eq_bot.2 fun W ⟨_, e, _⟩ => by
      have := e.symm.toEquiv.subsingleton
      exact Submodule.eq_bot_of_subsingleton
  rw [hI, Submodule.mem_bot] at hφ
  subst hφ
  refine hP ?_
  simp only [periodIntegral, Pi.zero_apply, zero_mul]
  exact integral_zero _ _

/-- Periods see the action of `H(𝔸^∞)`: if `(1, y) ∈ H(𝔸)` acts on `π^∞` by a scalar other than
`χ(1, y)⁻¹`, then `π` is not `(H, χ)`-distinguished. With a measure that is not invariant this
fails. -/
theorem not_isDistinguished_of_smul [MeasurableMul Hg] {y : Gfin} (hy : (1, y) ∈ Hg) {c : ℂ}
    (hc : ρf y = c • LinearMap.id) (hχy : c * χ ⟨(1, y), hy⟩ ≠ 1) :
    ¬ IsDistinguished D Γ A μ 𝒩 μN hμN ν hμ Hg hHg ν' hν' χ hχ Mi ρf := by
  rintro ⟨φ, hφ, -, hP⟩
  have hL : φ ∈ automorphicL2 Γ (A.prod ⊥) μ := by
    have h1 : isotypicSubspace (gkTensorAction Mi ρf) (gkAction 𝓜 Ginf Kinf D)
        (cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓ smoothInfFunctions 𝓜 Ginf Gfin) ≤
        cuspidalL2 Γ (A.prod ⊥) μ 𝒩 μN hμN ν ⊓ smoothInfFunctions 𝓜 Ginf Gfin :=
      iSup₂_le fun W ⟨_, _, hW, _⟩ => hW
    exact (h1 hφ).1.1
  have h1 := ComplementaryLemmas.PeriodIntegral.periodIntegral_translate (ι := Hg.subtype)
    (ΓH := Γ.subgroupOf Hg) (A := A.prod ⊥) (χ := (χ : Hg →* ℂˣ)) (φ := φ)
    (hν'.measure_preimage ⟨(1, y), hy⟩) hχ
    (fun l hl g => ComplementaryLemmas.PeriodIntegral.apply_mul_of_mem_automorphicL2 hL
      (show (l : Ginf × Gfin) ∈ Γ ⊔ A.prod ⊥ from
        (sup_le (fun x hx => Subgroup.mem_sup_left hx) fun x hx => Subgroup.mem_sup_right hx :
          Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg ≤ (Γ ⊔ A.prod ⊥).subgroupOf Hg) hl) g)
  have h2 : (fun g => φ (g * Hg.subtype ⟨(1, y), hy⟩)) = fun g => c * φ g :=
    funext fun g => ComplementaryLemmas.apply_mul_of_mem_isotypicSubspace D hc hφ g
  have h3 : periodIntegral Hg.subtype (Γ.subgroupOf Hg) (A.prod ⊥) ν' χ (fun g => c * φ g) =
      c * periodIntegral Hg.subtype (Γ.subgroupOf Hg) (A.prod ⊥) ν' χ φ := by
    simp only [periodIntegral, mul_assoc]
    exact integral_const_mul _ _
  have h4 : ((χ ⟨(1, y), hy⟩)⁻¹ : ℂˣ) * (χ ⟨(1, y), hy⟩ : ℂ) = 1 := Units.inv_mul _
  rw [h2, h3] at h1
  refine hχy ?_
  have h5 := mul_right_cancel₀ hP h1
  rw [h5]
  exact h4

/-- Whether `π` is `(H, χ)`-distinguished does not depend on the invariant measure on the cosets:
for groups with a countable basis it is unique up to a factor. -/
theorem isDistinguished_measure_iff [IsTopologicalGroup Gfin] [LocallyCompactSpace Ginf]
    [LocallyCompactSpace Gfin] [SecondCountableTopology Ginf] [SecondCountableTopology Gfin]
    (hL : IsClosed ((Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg : Subgroup Hg) : Set Hg))
    {ν'' : Measure (Quotient (QuotientGroup.rightRel (Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg)))}
    (hν'' : IsPeriodMeasure (Γ.subgroupOf Hg ⊔ (A.prod ⊥).subgroupOf Hg) ν'') :
    IsDistinguished D Γ A μ 𝒩 μN hμN ν hμ Hg hHg ν' hν' χ hχ Mi ρf ↔
      IsDistinguished D Γ A μ 𝒩 μN hμN ν hμ Hg hHg ν'' hν'' χ hχ Mi ρf :=
  ComplementaryLemmas.isDistinguished_congr D Γ A μ 𝒩 μN hμN ν hμ Hg hHg hL hν' hν'' χ hχ Mi ρf

end Automorphic

section GLOnePeriod

open IsDedekindDomain ComplementaryLemmas

/-- The σ-algebra of `GL_1(ℝ)` is the Borel σ-algebra. -/
instance borelSpaceRealUnits : BorelSpace ℝˣ :=
  ⟨by
    change MeasurableSpace.comap Units.val _ = _
    rw [BorelSpace.measurable_eq (α := ℝ), ← borel_comap]
    congr 1
    exact (Units.isOpenEmbedding_val (R := ℝ)).isInducing.eq_induced.symm⟩

/-- `GL_1(ℝ)` is second countable. -/
instance secondCountableTopologyRealUnits : SecondCountableTopology ℝˣ :=
  Units.isOpenEmbedding_val.isEmbedding.secondCountableTopology

/-- `ℚˣ ℝ_{>0}` as a subgroup of `H(𝔸_ℚ)` for `H = G = GL_1` over `ℚ`. -/
abbrev gl1Periods : Subgroup (⊤ : Subgroup (ℝˣ × FinIdeles)) :=
  rationalIdeles.subgroupOf ⊤ ⊔ ((Units.posSubgroup ℝ).prod ⊥).subgroupOf ⊤

/-- `H(𝔸_ℚ) = ℚˣ ℝ_{>0} Ẑˣ`, since the class number of `ℚ` is one. -/
theorem gl1Periods_sup : gl1Periods ⊔ integralIdeles.subgroupOf ⊤ = ⊤ := by
  rw [gl1Periods, ← Subgroup.subgroupOf_sup le_top le_top, ← Subgroup.subgroupOf_sup le_top le_top,
    rationalIdeles_sup_sup, Subgroup.subgroupOf_self]

/-- `Ẑˣ` is compact as a subgroup of `H(𝔸_ℚ)`. -/
instance compactSpaceIntegralPeriods :
    CompactSpace (integralIdeles.subgroupOf (⊤ : Subgroup (ℝˣ × FinIdeles))) :=
  isCompact_iff_compactSpace.1 <| (IsClosed.isClosedEmbedding_subtypeVal isClosed_univ)
    |>.isCompact_preimage (isCompact_iff_compactSpace.2 compactSpace_integralIdeles)

variable [MeasurableSpace FinIdeles] [BorelSpace FinIdeles]

/-- The period integrals of `H = G = GL_1` over `ℚ` have a measure. -/
theorem exists_isPeriodMeasure_gl1 :
    ∃ ν' : Measure (Quotient (QuotientGroup.rightRel gl1Periods)), IsPeriodMeasure gl1Periods ν' :=
  ⟨_, ((isL2QuotientMeasure_iff _ _).1 (isL2QuotientMeasure_map_haar _ _ gl1Periods_sup)).1⟩

/-- `GL_1(𝔸_ℚ)` has a Haar measure. -/
theorem exists_isHaarMeasure_gl1 : ∃ ν : Measure (ℝˣ × FinIdeles), ν.IsHaarMeasure :=
  ⟨Measure.haar, inferInstance⟩

variable {Ad' : Representation ℝ signSubgroup (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)}
  {𝔨' : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, ℝ) ℝˣ)} {expK : 𝔨' → signSubgroup}
  (μ : Measure (Quotient (QuotientGroup.rightRel principalIdeles)))
  (hμ : IsL2QuotientMeasure principalIdeles μ)
  (μN : ∀ N : Subgroup (ℝˣ × FinIdeles),
    Measure (Quotient (QuotientGroup.rightRel (rationalIdeles.subgroupOf N))))
  (ν : Measure (ℝˣ × FinIdeles)) [ν.IsHaarMeasure]
  (ν' : Measure (Quotient (QuotientGroup.rightRel gl1Periods)))
  (hν' : IsPeriodMeasure gl1Periods ν')

/-- Periods of `H = G = GL_1` over `ℚ`: the trivial representation is `(GL_1, χ)`-distinguished for
the trivial quasi-character alone, whatever measure of period integrals is taken. -/
theorem isDistinguished_trivial_gl1_iff (χ : (⊤ : Subgroup (ℝˣ × FinIdeles)) →ₜ* ℂˣ)
    (hχ : ∀ h ∈ gl1Periods, χ h = 1) :
    IsDistinguished gl1Datum rationalIdeles (Units.posSubgroup ℝ) μ ∅ μN (fun _ h => h.elim) ν hμ ⊤
      isClosed_univ ν' hν' χ hχ (trivialGK Ad' 𝔨' expK) (Representation.trivial ℂ FinIdeles ℂ) ↔
        χ = 1 := by
  have hK (g : (⊤ : Subgroup (ℝˣ × FinIdeles))) :
      ∃ l ∈ gl1Periods, ∃ k ∈ integralIdeles.subgroupOf ⊤, l * k = g :=
    Subgroup.mem_sup.1 (gl1Periods_sup ▸ Subgroup.mem_top g)
  constructor
  · intro h
    by_contra hne
    obtain ⟨g, hg⟩ : ∃ g, χ g ≠ 1 := by
      by_contra! hall
      exact hne (ContinuousMonoidHom.ext hall)
    obtain ⟨l, hl, ⟨⟨x, u⟩, hu⟩, ⟨hx, -⟩, rfl⟩ := hK g
    obtain rfl : x = 1 := hx
    rw [map_mul, hχ l hl, one_mul] at hg
    refine not_isDistinguished_of_smul gl1Datum hμ ⊤ isClosed_univ ν' hν' χ hχ _ _ (y := u)
      (Subgroup.mem_top _) (c := 1) ?_ ?_ h
    · simp
    · rwa [one_mul, Ne, Units.val_eq_one]
  · rintro rfl
    have := hμ.isFiniteMeasure
    have hc : CompactSpace (Quotient (QuotientGroup.rightRel (rationalIdeles.subgroupOf ⊤ ⊔
        ((Units.posSubgroup ℝ).prod ⊥).comap (⊤ : Subgroup (ℝˣ × FinIdeles)).subtype))) := by
      refine ⟨((isCompact_iff_compactSpace.2 compactSpaceIntegralPeriods).image
        continuous_quotient_mk').of_isClosed_subset isClosed_univ fun q _ => ?_⟩
      induction q using Quotient.inductionOn' with
      | h g =>
        obtain ⟨l, hl, k, hk, rfl⟩ := hK g
        exact ⟨k, hk, Quotient.sound' (QuotientGroup.rightRel_apply.2
          (by rwa [mul_inv_cancel_right]))⟩
    refine ⟨fun _ => 1, one_mem_isotypicSubspace gl1Datum ⟨⟨⟨measurable_const,
      fun _ _ _ => rfl, fun _ _ => by simp, fun _ => ‖(1 : ℂ)‖, memLp_const _, fun _ => le_rfl⟩,
      fun _ h => h.elim⟩, fun _ => contMDiff_const⟩, fun _ => IsLocallyConstant.const 1, ?_⟩
    exact periodIntegral_one_ne_zero (⊤ : Subgroup (ℝˣ × FinIdeles)).subtype
      (rationalIdeles.subgroupOf ⊤) ((Units.posSubgroup ℝ).prod ⊥) ν' hν'

/-- For some quasi-character `χ` of `H = G = GL_1` over `ℚ`, trivial on `ℚˣ ℝ_{>0}`, the trivial
representation is not `(GL_1, χ)`-distinguished. -/
theorem exists_not_isDistinguished_gl1 : ∃ (χ : (⊤ : Subgroup (ℝˣ × FinIdeles)) →ₜ* ℂˣ)
    (hχ : ∀ h ∈ gl1Periods, χ h = 1), ¬ IsDistinguished gl1Datum rationalIdeles
      (Units.posSubgroup ℝ) μ ∅ μN (fun _ h => h.elim) ν hμ ⊤ isClosed_univ ν' hν' χ hχ
        (trivialGK Ad' 𝔨' expK) (Representation.trivial ℂ FinIdeles ℂ) := by
  obtain ⟨χ, hχ, h1, hne⟩ := exists_ideleCharacter_ne_one
  let χ' : (⊤ : Subgroup (ℝˣ × FinIdeles)) →ₜ* ℂˣ :=
    ⟨(Circle.toUnits.comp χ).comp (Subgroup.subtype ⊤), Units.continuous_iff.2
      ⟨continuous_subtype_val.comp (hχ.comp continuous_subtype_val),
        continuous_subtype_val.comp (hχ.comp continuous_subtype_val).inv⟩⟩
  have h2 : ∀ h ∈ gl1Periods, χ' h = 1 := fun h hh => by
    rw [gl1Periods, ← Subgroup.subgroupOf_sup le_top le_top] at hh
    exact (congrArg Circle.toUnits (h1 h hh)).trans (map_one _)
  refine ⟨χ', h2, fun h => hne (MonoidHom.ext fun g => Circle.ext ?_)⟩
  have h3 := (isDistinguished_trivial_gl1_iff μ hμ μN ν ν' hν' χ' h2).1 h
  exact congrArg Units.val (DFunLike.congr_fun h3 (⟨g, Subgroup.mem_top g⟩ : (⊤ : Subgroup _)))

end GLOnePeriod

section WeightTwo

open ComplementaryLemmas IsDedekindDomain
open scoped ModularForm

/-- The holomorphic differential of the upper half plane at `i`, as a complex-valued form on
the Lie algebra of `GL₂(ℝ)`. -/
def dzLinear : GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ →ₗ[ℝ] ℂ where
  toFun X := dzForm (@id PlaneEnd X)
  map_add' X Y := by
    change dzForm (@id PlaneEnd X + @id PlaneEnd Y) = _
    simp only [dzForm, map_add, Complex.ofReal_add]
    ring
  map_smul' c X := by
    change dzForm (c • @id PlaneEnd X) = _
    simp only [dzForm, map_smul, smul_eq_mul, Complex.ofReal_mul, RingHom.id_apply,
      Complex.real_smul]
    ring

variable (N : ℕ) [NeZero N]

/-- The smooth automorphic function of level `K₀(N)` on `GL₂(𝔸_ℚ)` of the Eisenstein series
`E₂(τ) - N E₂(Nτ)` of weight two. -/
def eisensteinVector : smoothAutomorphicFunctions 𝓘(ℝ, PlaneEnd)
    (rationalGroup ⊔ planeScalars.prod ⊥) (levelGroup N) :=
  slashLift (isOpen_levelGroup N) (mdifferentiable_eisensteinTwo N) (eisensteinTwo_slash_rational N)

/-- For `N > 1` the Eisenstein series `E₂(τ) - N E₂(Nτ)` of weight two gives a cohomological vector
on `GL₂(𝔸_ℚ)` with trivial coefficients, of degree one: its product with the holomorphic
differential `dz` is a nonzero class. -/
theorem isVCohomologicalVector_eisensteinVector (hN : 1 < N) :
    IsVCohomologicalVector (unitsDatum PlaneEnd) planeSkew
      (rightRegular (unitsDatum PlaneEnd) (isOpen_levelGroup N) (unitsDatum_exp_ad planeRotations))
      (isRightRegular_rightRegular _ _ _) (trivialAction _ planeRotations (unitsAd planeRotations))
      (eisensteinVector N) := by
  refine ⟨1, 1, fun _ => dzLinear,
    AlternatingMap.ofSubsingleton ℝ _ _ 0 (dzLinear.smulRight (eisensteinVector N ⊗ₜ (1 : ℂ))),
    fun z => ?_, isNonzeroClass_eisensteinTwo N hN _ (fun _ => rfl) (fun _ => rfl) _ fun X => rfl⟩
  rw [Matrix.det_fin_one]
  rfl

/-- The coefficient systems of `GL₂`: the actions on `V` that come from a representation `ρ`
of `GL₂(ℝ)` whose matrix coefficients are polynomials in the entries of `g` and `det(g)⁻¹`. -/
def planeCoefficients : ∀ (V : Type) [AddCommGroup V] [Module ℂ V],
    GKAction (GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ) planeRotations (unitsAd planeRotations) V →
      Prop :=
  fun V _ _ b => ∃ ρ : Representation ℂ PlaneEndˣ V,
    (∀ (v : V) (ℓ : Module.Dual ℂ V), ∃ (P : MvPolynomial (Fin 2 × Fin 2) ℂ) (n : ℕ),
      ∀ g : PlaneEndˣ, ((planeToGL g).det.val : ℂ) ^ n * ℓ (ρ g v) =
        P.eval fun i => (planeToGL g i.1 i.2 : ℂ)) ∧
    (∀ k : planeRotations, b.rep k = ρ k) ∧
    ∀ X (v : V) (ℓ : Module.Dual ℂ V),
      HasDerivAt (fun t : ℝ => ℓ (ρ ((unitsDatum PlaneEnd).exp (t • X)) v)) (ℓ (b.lie X v)) 0

/-- For `N > 1` the Eisenstein series `E₂(τ) - N E₂(Nτ)` gives a cohomological vector. -/
theorem isCohomologicalVector_eisensteinVector (hN : 1 < N) :
    IsCohomologicalVector (unitsDatum PlaneEnd) planeSkew planeCoefficients
      (rightRegular (unitsDatum PlaneEnd) (isOpen_levelGroup N) (unitsDatum_exp_ad planeRotations))
      (isRightRegular_rightRegular _ _ _) (eisensteinVector N) := by
  refine ⟨ℂ, _, _, inferInstance, _, ⟨1, fun v ℓ => ⟨.C (ℓ v), 0, fun g => ?_⟩, fun _ => rfl,
    fun X v ℓ => ?_⟩, isVCohomologicalVector_eisensteinVector N hN⟩
  · rw [pow_zero, one_mul, MvPolynomial.eval_C]
    rfl
  · exact (hasDerivAt_const (0 : ℝ) (ℓ v)).congr_deriv (map_zero ℓ).symm

/-- `SO(2)` acts on the vector of a form of weight two by the character `k ↦ (ci + d)⁻²`. -/
theorem rep_eisensteinVector (k : planeRotations) :
    (rightRegular (unitsDatum PlaneEnd) (isOpen_levelGroup N)
      (unitsDatum_exp_ad planeRotations)).rep k (eisensteinVector N) =
        (|(planeToGL (k : PlaneEndˣ)).det.val| *
          UpperHalfPlane.denom (planeToGL (k : PlaneEndˣ)) Complex.I ^ (-2 : ℤ)) •
            eisensteinVector N := by
  obtain ⟨h0, h1⟩ := entry_of_mem_planeRotations k.2
  set φ : PlaneEndˣ → ℂ :=
    fun g => (eisensteinTwo N ∣[(2 : ℤ)] planeToGL g) UpperHalfPlane.I with hφ
  refine Subtype.ext <| funext fun g => ?_
  change levelLift (rationalGroup ⊔ planeScalars.prod ⊥) (levelGroup N) φ (g.1 * k, g.2 * 1) =
    _ * levelLift (rationalGroup ⊔ planeScalars.prod ⊥) (levelGroup N) φ (g.1, g.2)
  rw [mul_one]
  rcases levelLift_slice (φ := φ) (slash_mul_invariant (eisensteinTwo_slash_rational N)) g.2 with
    ⟨a, ha⟩ | h
  · rw [ha, ha, ← mul_assoc a]
    simp only [hφ, slash_mul_conformal h0 h1]
    ring
  · rw [h, h, mul_zero]

/-- The rotation with entries `3/5` and `4/5`. -/
def fifthRotation : GL (Fin 2) ℝ :=
  ⟨!![3 / 5, -4 / 5; 4 / 5, 3 / 5], !![3 / 5, 4 / 5; -4 / 5, 3 / 5],
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num,
    by ext i j; fin_cases i <;> fin_cases j <;> norm_num⟩

theorem fifthRotation_mem : planeToGL.symm fifthRotation ∈ planeRotations := by
  have h : fifthRotation ∈ (Matrix.specialOrthogonalGroup (Fin 2) ℝ).units :=
    ⟨Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.2 (by norm_num),
      Matrix.of_mem_specialOrthogonalGroup_fin_two_iff.2 (by norm_num)⟩
  change planeToGL (planeToGL.symm fifthRotation) ∈ (Matrix.specialOrthogonalGroup (Fin 2) ℝ).units
  rwa [MulEquiv.apply_symm_apply]

/-- There are cohomological vectors with trivial coefficients on which an element of `K_∞` acts by a
number that is not real: the rotation with entries `3/5` and `4/5` acts on a form of weight two by
`(3/5 + 4i/5)⁻²`. -/
theorem exists_isVCohomologicalVector_im_ne_zero :
    ∃ (Γ : Subgroup (PlaneEndˣ × GL (Fin 2) (FiniteAdeleRing ℤ ℚ)))
      (K : Subgroup (GL (Fin 2) (FiniteAdeleRing ℤ ℚ))) (Kinf : Subgroup PlaneEndˣ)
      (𝔨 : LieSubalgebra ℝ (GroupLieAlgebra 𝓘(ℝ, PlaneEnd) PlaneEndˣ))
      (a : GKAction _ Kinf (unitsAd Kinf) (smoothAutomorphicFunctions 𝓘(ℝ, PlaneEnd) Γ K))
      (ha : a.IsRightRegular (unitsDatum PlaneEnd)) (b : GKAction _ Kinf (unitsAd Kinf) ℂ)
      (φ : smoothAutomorphicFunctions 𝓘(ℝ, PlaneEnd) Γ K) (k : Kinf) (c : ℂ),
      (∀ l, b.rep l = 1) ∧ c.im ≠ 0 ∧ a.rep k φ = c • φ ∧
        IsVCohomologicalVector (unitsDatum PlaneEnd) 𝔨 a ha b φ := by
  refine ⟨_, _, planeRotations, planeSkew, _, _, _, eisensteinVector 2, ⟨_, fifthRotation_mem⟩, _,
    fun _ => rfl, ?_, rep_eisensteinVector 2 _,
    isVCohomologicalVector_eisensteinVector 2 one_lt_two⟩
  have hd : fifthRotation.det.val = 1 := by
    change Matrix.det !![(3 / 5 : ℝ), -4 / 5; 4 / 5, 3 / 5] = 1
    rw [Matrix.det_fin_two_of]
    norm_num
  have hn : UpperHalfPlane.denom fifthRotation Complex.I = 4 / 5 * Complex.I + 3 / 5 := by
    simp [UpperHalfPlane.denom, fifthRotation]
  have h2 : (4 / 5 * Complex.I + 3 / 5) ^ (-2 : ℤ) = -7 / 25 - 24 / 25 * Complex.I := by
    rw [zpow_neg, zpow_ofNat]
    refine inv_eq_of_mul_eq_one_right ?_
    linear_combination (-(384 * Complex.I + 688) / 625) * Complex.I_sq
  change Complex.im (|(planeToGL (planeToGL.symm fifthRotation)).det.val| * _) ≠ 0
  rw [MulEquiv.apply_symm_apply, hd, hn, h2]
  norm_num

end WeightTwo

end CuspidalCohomology.Sanity
