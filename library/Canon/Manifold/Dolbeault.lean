/-
Dolbeault cohomology of a complex manifold in the degrees `(0, q)`.
-/
import Canon.Manifold.DeRham
import Canon.Lemmas.Manifold.ComplexModel
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Multilinear.TensorProduct

/-!
# Forms of type `(0, q)` and their Dolbeault cohomology

Let `X` be a complex manifold modelled on a complex normed space `E`.  A form of type `(0, q)`
is a complex valued form of degree `q` that is conjugate linear in every argument.  The operator
`∂̄` sends it to the component of type `(0, q + 1)` of its exterior derivative.

## Main definitions

* `Manifold.IsAntilinearForm η`: the alternating form `η` on a complex vector space is conjugate
  linear in each argument.
* `Manifold.antilinearPart η`: the component of type `(0, k)` of a form `η` of degree `k`.
* `Manifold.rotateForm c η`: the form `η` with all arguments multiplied by `c`.
* `Manifold.dolbeault η`: the form `∂̄η`, for a complex valued form of any type.
* `Manifold.DolbeaultCohomology E X q`: the cohomology `H^{0,q}(X)`.
* `Manifold.wedgeForms α β`: the wedge product of forms with values in a topological algebra.
* `Manifold.DolbeaultCohomology.IsWedgeProduct a b c`: `c` is the product of `a` and `b`.
-/

open scoped Manifold ContDiff
open Complex (I)

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

section Pointwise

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] {k : ℕ}

/-- A real alternating form of degree `k` on a complex vector space, with complex values, is of
type `(0, k)`: it is conjugate linear in every argument, that is, multiplying one argument by `i`
multiplies the value by `-i`. -/
def IsAntilinearForm (η : E [⋀^Fin k]→L[ℝ] V) : Prop :=
  ∀ (v : Fin k → E) (j : Fin k), η (Function.update v j (I • v j)) = -(I • η v)

/-- The component of type `(0, k)` of a real alternating form `η` of degree `k` on a complex
vector space, with complex values: the value of `η` on the antiholomorphic parts
`(v + i J v) / 2` of the arguments, multiplied out, that is, `2 ^ (-k)` times the sum over the
sets `s` of arguments of `i ^ |s|` times `η` with the arguments in `s` multiplied by `i`. -/
def antilinearPart (η : E [⋀^Fin k]→L[ℝ] V) : E [⋀^Fin k]→L[ℝ] V where
  toContinuousMultilinearMap := ((2 : ℂ) ^ k)⁻¹ • ∑ s : Finset (Fin k),
    (I ^ s.card) • η.toContinuousMultilinearMap.compContinuousLinearMap (fun i =>
      if i ∈ s then (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
      else ContinuousLinearMap.id ℝ E)
  map_eq_zero_of_eq' v i j hv hij := by
    classical
    have hcard : ∀ s : Finset (Fin k), (s.map (Equiv.swap i j).toEmbedding).card = s.card :=
      fun s => Finset.card_map _
    let F : Finset (Fin k) → V := fun s => I ^ s.card • η fun l =>
      if l ∈ s then I • v l else v l
    have hval : ∀ l, v (Equiv.swap i j l) = v l := fun l => by
      rcases eq_or_ne l i with rfl | hi
      · rw [Equiv.swap_apply_left, hv]
      · rcases eq_or_ne l j with rfl | hj
        · rw [Equiv.swap_apply_right, hv]
        · rw [Equiv.swap_apply_of_ne_of_ne hi hj]
    have hF : ∀ s : Finset (Fin k), F (s.map (Equiv.swap i j).toEmbedding) = -F s := by
      intro s
      simp only [F, hcard]
      rw [← smul_neg]
      congr 1
      have h := η.toAlternatingMap.map_swap (fun l => if l ∈ s then I • v l else v l) hij
      refine Eq.trans ?_ h
      change η _ = η _
      congr 1
      funext l
      have hl : l ∈ s.map (Equiv.swap i j).toEmbedding ↔ Equiv.swap i j l ∈ s := by
        rw [Finset.mem_map_equiv, Equiv.symm_swap]
      simp only [Function.comp_apply, hl, hval]
    have hsum : ∑ s, F s = -∑ s, F s := by
      rw [← Finset.sum_neg_distrib]
      refine Fintype.sum_equiv (Equiv.finsetCongr (Equiv.swap i j)) _ _ fun s => ?_
      simp only [Equiv.finsetCongr_apply, hF, neg_neg]
    have hzero : ∑ s, F s = 0 := by
      have := eq_neg_iff_add_eq_zero.1 hsum
      rw [← two_smul ℂ] at this
      exact (smul_eq_zero.1 this).resolve_left two_ne_zero
    change (((2 : ℂ) ^ k)⁻¹ • ∑ s : Finset (Fin k),
      (I ^ s.card) • η.toContinuousMultilinearMap.compContinuousLinearMap (fun i =>
        if i ∈ s then (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
        else ContinuousLinearMap.id ℝ E)) v = 0
    simp only [smul_apply, sum_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
    convert smul_zero ((2 : ℂ) ^ k)⁻¹
    refine Eq.trans (Finset.sum_congr rfl fun s _ => ?_) hzero
    refine congrArg (I ^ s.card • ·) ?_
    change η _ = η _
    congr 1
    funext l
    split <;> simp

theorem antilinearPart_apply (η : E [⋀^Fin k]→L[ℝ] V) (v : Fin k → E) :
    antilinearPart η v = ((2 : ℂ) ^ k)⁻¹ •
      ∑ s : Finset (Fin k), I ^ s.card • η fun i => if i ∈ s then I • v i else v i := by
  change (((2 : ℂ) ^ k)⁻¹ • ∑ s : Finset (Fin k),
    (I ^ s.card) • η.toContinuousMultilinearMap.compContinuousLinearMap (fun i =>
      if i ∈ s then (I • ContinuousLinearMap.id ℂ E).restrictScalars ℝ
      else ContinuousLinearMap.id ℝ E)) v = _
  simp only [smul_apply, sum_apply, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  congr 1
  refine Finset.sum_congr rfl fun s _ => ?_
  refine congrArg (I ^ s.card • ·) ?_
  change η _ = η _
  congr 1
  funext l
  split <;> simp

theorem antilinearPart_add (η θ : E [⋀^Fin k]→L[ℝ] V) :
    antilinearPart (η + θ) = antilinearPart η + antilinearPart θ := by
  ext v
  simp [antilinearPart_apply, Finset.sum_add_distrib, smul_add]

theorem antilinearPart_smul (c : ℂ) (η : E [⋀^Fin k]→L[ℝ] V) :
    antilinearPart (c • η) = c • antilinearPart η := by
  ext v
  simp [antilinearPart_apply, Finset.smul_sum, smul_comm c]

theorem isAntilinearForm_zero : IsAntilinearForm (0 : E [⋀^Fin k]→L[ℝ] V) := fun v j => by
  simp

theorem IsAntilinearForm.add {η θ : E [⋀^Fin k]→L[ℝ] V} (hη : IsAntilinearForm η)
    (hθ : IsAntilinearForm θ) : IsAntilinearForm (η + θ) := fun v j => by
  simp only [ContinuousAlternatingMap.add_apply]
  rw [hη v j, hθ v j, smul_add, neg_add]

theorem IsAntilinearForm.const_smul {η : E [⋀^Fin k]→L[ℝ] V} (c : ℂ) (hη : IsAntilinearForm η) :
    IsAntilinearForm (c • η) := fun v j => by
  simp only [ContinuousAlternatingMap.smul_apply]
  rw [hη v j, smul_neg, smul_comm]

/-- On a form of type `(0, k)`, multiplying all arguments by `-i` multiplies the value by
`i ^ k`. -/
theorem IsAntilinearForm.map_neg_I_smul {η : E [⋀^Fin k]→L[ℝ] V} (h : IsAntilinearForm η)
    (v : Fin k → E) : η (fun l => (-I) • v l) = I ^ k • η v := by
  have key : ∀ s : Finset (Fin k),
      η (fun l => if l ∈ s then (-I) • v l else v l) = I ^ s.card • η v := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      set w := fun l => if l ∈ s then (-I) • v l else v l with hw
      have e : (fun l => if l ∈ insert a s then (-I) • v l else v l) =
          Function.update w a ((-1 : ℝ) • (I • w a)) := by
        funext l
        rcases eq_or_ne l a with rfl | hl <;> simp [*]
      rw [e, η.map_update_smul, h, ih, Finset.card_insert_of_notMem ha, pow_succ', mul_smul,
        neg_one_smul, neg_neg]
  simpa using key Finset.univ

end Pointwise

section Wedge

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The product, in separate arguments, of two continuous multilinear maps `a` and `b` with values
in a topological algebra `A`: it sends a family of vectors with indices in `ι ⊕ κ` to the product in
`A` of `a` at the vectors with index in `ι`, on the left, and `b` at those with index in `κ`. -/
@[simps! apply]
def mulDomCoprod {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
    {ι κ : Type*} (a : ContinuousMultilinearMap ℝ (fun _ : ι => E) A)
    (b : ContinuousMultilinearMap ℝ (fun _ : κ => E) A) :
    ContinuousMultilinearMap ℝ (fun _ : ι ⊕ κ => E) A where
  toMultilinearMap := (LinearMap.mul' ℝ A).compMultilinearMap
    (a.toMultilinearMap.domCoprod b.toMultilinearMap)
  cont := (a.cont.comp (continuous_pi fun _ => continuous_apply _)).mul
    (b.cont.comp (continuous_pi fun _ => continuous_apply _))

/-- The wedge product of two alternating forms on a real vector space with values in a topological
algebra `A` over the real numbers: on `v₁, …, v_{p+q}` it is `1 / (p! q!)` times the sum over the
permutations `σ` of the sign of `σ` times the product in `A` of `a (v_{σ1}, …, v_{σp})`, on the
left, and `b` of the remaining `v_{σl}`. -/
def wedgeAt {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A] [IsTopologicalRing A]
    {p q : ℕ} (a : E [⋀^Fin p]→L[ℝ] A) (b : E [⋀^Fin q]→L[ℝ] A) : E [⋀^Fin (p + q)]→L[ℝ] A :=
  ((p.factorial : ℝ) * q.factorial)⁻¹ • ContinuousMultilinearMap.alternatization
    ((mulDomCoprod a.toContinuousMultilinearMap b.toContinuousMultilinearMap).domDomCongr
      finSumFinEquiv)

/-- The wedge product of two forms on a real manifold with values in a topological algebra `A` over
the real numbers, point by point, the values multiplied in `A` in the order of the factors,
normalised so that for one-forms `(α ∧ β) (u, v) = α u * β v - α v * β u`.

See more: standard textbooks
Convention: the sum over shuffles, that is `1 / (p! q!)` times the sum over all permutations; forms are given pointwise, smooth or not, on any model with corners; the algebra has a unit and continuous ring operations, and a complex algebra is taken as a real one. -/
def wedgeForms {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H} {X : Type*}
    [TopologicalSpace X] [ChartedSpace H X] {A : Type*} [Ring A] [Algebra ℝ A] [TopologicalSpace A]
    [IsTopologicalRing A] {p q : ℕ} (α : (x : X) → TangentSpace J x [⋀^Fin p]→L[ℝ] A)
    (β : (x : X) → TangentSpace J x [⋀^Fin q]→L[ℝ] A) :
    (x : X) → TangentSpace J x [⋀^Fin (p + q)]→L[ℝ] A := fun x =>
  show E [⋀^Fin (p + q)]→L[ℝ] A from
    wedgeAt (show E [⋀^Fin p]→L[ℝ] A from α x)
      (show E [⋀^Fin q]→L[ℝ] A from β x)

end Wedge

section Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] {X : Type*} [TopologicalSpace X]
  [ChartedSpace E X]
  [IsManifold 𝓘(ℂ, E) ω X]

/-- The form `η` with all its arguments multiplied by the complex number `c`. -/
def rotateForm {q : ℕ} (c : ℂ) (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ := fun x =>
  show E [⋀^Fin q]→L[ℝ] ℂ from
    (show E [⋀^Fin q]→L[ℝ] ℂ from η x).compContinuousLinearMap
      ((c • ContinuousLinearMap.id ℂ E).restrictScalars ℝ)

/-- The operator `∂̄` on the complex valued forms of a complex manifold, of any type: it sends a
form of type `(p, q)` to the component of type `(p, q + 1)` of its exterior derivative.  The
exterior derivative is `∂ + ∂̄`; multiplying the arguments by `i` after it and by `-i` before it
turns it into `i ∂ - i ∂̄`, so that `∂̄η` is half the sum of `dη` and `i` times that form.

See more: standard textbooks
Convention: no factorial factors, as for the exterior derivative; on a function `∂̄f (v) = (df v + i df (i v)) / 2`; meant for smooth forms. -/
def dolbeault {q : ℕ} (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] ℂ := fun x =>
  show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from
    (2 : ℂ)⁻¹ • ((show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from extDeriv 𝓘(ℝ, E) η x) +
      I • (show E [⋀^Fin (q + 1)]→L[ℝ] ℂ from
        rotateForm I (extDeriv 𝓘(ℝ, E) (rotateForm (-I) η)) x))

omit [IsManifold 𝓘(ℂ, E) ω X] in
/-- A form of type `(0, q)` with its arguments multiplied by `-i` is `i ^ q` times the form. -/
theorem rotateForm_neg_I {q : ℕ} {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ}
    (h : ∀ x, IsAntilinearForm (E := E) (η x)) : rotateForm (-I) η = I ^ q • η := by
  funext x
  exact ContinuousAlternatingMap.ext fun v => (h x).map_neg_I_smul v

/-- The exterior derivative commutes with complex multiples. -/
theorem extDeriv_complex_smul {q : ℕ} (c : ℂ)
    {η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ} (hη : IsSmoothForm 𝓘(ℝ, E) η)
    (x : X) : extDeriv 𝓘(ℝ, E) (c • η) x = c • extDeriv 𝓘(ℝ, E) η x := by
  have hu : UniqueDiffWithinAt ℝ (Set.range 𝓘(ℝ, E)) (extChartAt 𝓘(ℝ, E) x x) :=
    (𝓘(ℝ, E)).uniqueDiffOn _ (Set.mem_range_self _)
  have hs : formInChartB 𝓘(ℝ, E) x (c • η) = c • formInChartB 𝓘(ℝ, E) x η := rfl
  change extDerivWithin (formInChartB 𝓘(ℝ, E) x (c • η)) _ _ = c • extDerivWithin _ _ _
  rw [hs, extDerivWithin, extDerivWithin,
    fderivWithin_const_smul hu (hη.differentiableWithinAt x) c]
  ext v
  simp [ContinuousAlternatingMap.alternatizeUncurryFin_apply, Finset.mul_sum, mul_left_comm c]

variable (E X)

/-- The complex vector space of the smooth forms of type `(0, q)`. -/
def antilinearForms (q : ℕ) :
    Submodule ℂ ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) where
  carrier := {η | IsSmoothForm 𝓘(ℝ, E) η ∧ ∀ x, IsAntilinearForm (E := E) (η x)}
  add_mem' {a b} ha hb := ⟨ha.1.add hb.1, fun x => (ha.2 x).add (hb.2 x)⟩
  zero_mem' := ⟨isSmoothForm_zero, fun _ =>
    isAntilinearForm_zero (E := E) (V := ℂ)⟩
  smul_mem' c a ha := ⟨fun x₀ => by
      have h : formInChartB 𝓘(ℝ, E) x₀ (c • a) = c • formInChartB 𝓘(ℝ, E) x₀ a := rfl
      rw [h]
      exact (ha.1 x₀).const_smul c,
    fun x => (ha.2 x).const_smul c⟩

/-- The operator `∂̄` as a complex linear map on the smooth forms of type `(0, q)`. -/
def dolbeaultLinear (q : ℕ) :
    antilinearForms E X q →ₗ[ℂ]
      ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin (q + 1)]→L[ℝ] ℂ) where
  toFun η := dolbeault η.1
  map_add' η θ := by
    funext x
    have h1 : rotateForm (-I) (η.1 + θ.1) = rotateForm (-I) η.1 + rotateForm (-I) θ.1 := rfl
    have hs : ∀ ζ : antilinearForms E X q, IsSmoothForm 𝓘(ℝ, E) (rotateForm (-I) ζ.1) :=
      fun ζ => by
        rw [rotateForm_neg_I ζ.2.2]
        exact ((antilinearForms E X q).smul_mem _ ζ.2).1
    have e1 := congrFun (extDeriv_add η.2.1 θ.2.1) x
    have e2 := congrFun (extDeriv_add (hs η) (hs θ)) x
    refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
    change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) (η.1 + θ.1) x v +
        I * extDeriv 𝓘(ℝ, E) (rotateForm (-I) (η.1 + θ.1)) x (fun l => I • v l)) = _
    rw [h1, e1, e2]
    change (2 : ℂ)⁻¹ * ((extDeriv 𝓘(ℝ, E) η.1 x v + extDeriv 𝓘(ℝ, E) θ.1 x v) +
        I * (extDeriv 𝓘(ℝ, E) (rotateForm (-I) η.1) x (fun l => I • v l) +
          extDeriv 𝓘(ℝ, E) (rotateForm (-I) θ.1) x (fun l => I • v l))) =
      (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) η.1 x v +
          I * extDeriv 𝓘(ℝ, E) (rotateForm (-I) η.1) x (fun l => I • v l)) +
        (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) θ.1 x v +
          I * extDeriv 𝓘(ℝ, E) (rotateForm (-I) θ.1) x (fun l => I • v l))
    ring
  map_smul' c η := by
    funext x
    have h1 : rotateForm (-I) (c • η.1) = c • rotateForm (-I) η.1 := rfl
    have hs : IsSmoothForm 𝓘(ℝ, E) (rotateForm (-I) η.1) := by
      rw [rotateForm_neg_I η.2.2]
      exact ((antilinearForms E X q).smul_mem _ η.2).1
    refine ContinuousAlternatingMap.ext (M := E) fun v => ?_
    change (2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) (c • η.1) x v +
        I * extDeriv 𝓘(ℝ, E) (rotateForm (-I) (c • η.1)) x (fun l => I • v l)) = _
    rw [h1, extDeriv_complex_smul c η.2.1, extDeriv_complex_smul c hs]
    change (2 : ℂ)⁻¹ * (c * extDeriv 𝓘(ℝ, E) η.1 x v +
        I * (c * extDeriv 𝓘(ℝ, E) (rotateForm (-I) η.1) x (fun l => I • v l))) =
      c * ((2 : ℂ)⁻¹ * (extDeriv 𝓘(ℝ, E) η.1 x v +
        I * extDeriv 𝓘(ℝ, E) (rotateForm (-I) η.1) x (fun l => I • v l)))
    ring

/-- The `∂̄`-exact forms of type `(0, q)`: the forms `∂̄ζ` with `ζ` a smooth form of type
`(0, q - 1)`; in degree zero only the zero form. -/
def dolbeaultExactForms :
    (q : ℕ) → Submodule ℂ ((x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ)
  | 0 => ⊥
  | q + 1 => LinearMap.range (dolbeaultLinear E X q)

set_option backward.inferInstanceAs.wrap false in
/-- The Dolbeault cohomology `H^{0,q}(X)` of the complex manifold `X`: the smooth forms of type
`(0, q)` killed by `∂̄` modulo the forms `∂̄ζ`.  In degree zero nothing is divided out.

See more: standard textbooks
Convention: type `(0, q)` with coefficients the functions only (other bundles: `Manifold.TensorDolbeaultCohomology`); forms are complex valued real alternating forms given pointwise, of type `(0, q)` when conjugate linear in each argument; the manifold is modelled on a complex normed space `E`. -/
def DolbeaultCohomology (q : ℕ) : Type _ :=
  LinearMap.ker (dolbeaultLinear E X q) ⧸
    (dolbeaultExactForms E X q).comap ((antilinearForms E X q).subtype ∘ₗ
      (LinearMap.ker (dolbeaultLinear E X q)).subtype)
deriving AddCommGroup, Module ℂ

variable {E X}

/-- The class in `H^{0,q}(X)` of a `∂̄`-closed smooth form of type `(0, q)`. -/
def DolbeaultCohomology.mk {q : ℕ} :
    LinearMap.ker (dolbeaultLinear E X q) →ₗ[ℂ] DolbeaultCohomology E X q :=
  Submodule.mkQ _

/-- The class `c` is that of the form `η`: the form is smooth, of type `(0, q)` and `∂̄`-closed,
and `c` is its Dolbeault class.

See more: standard textbooks -/
def DolbeaultCohomology.IsClassOf {q : ℕ}
    (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) (c : DolbeaultCohomology E X q) :
    Prop :=
  ∃ (h : η ∈ antilinearForms E X q) (h' : dolbeaultLinear E X q ⟨η, h⟩ = 0),
    DolbeaultCohomology.mk ⟨⟨η, h⟩, LinearMap.mem_ker.2 h'⟩ = c

/-- A form of degree `q` read as a form of degree `r`, for `q = r`. -/
def castDegree {q r : ℕ} (h : q = r) (η : (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin q]→L[ℝ] ℂ) :
    (x : X) → TangentSpace 𝓘(ℝ, E) x [⋀^Fin r]→L[ℝ] ℂ :=
  h ▸ η

/-- The class `c` is the product of the classes `a` and `b` in the ring `H^{0,•}(X)`, under the wedge
product: for all forms `η` and `θ` representing `a` and `b`, the form `η ∧ θ` represents `c`.

See more: standard textbooks
Convention: classes of types `(0, p)` and `(0, q)` with coefficients the functions only, so no product with a class of another type, such as that of a Kähler form; the degrees are `p`, `q` and `r = p + q`; forms with equal degree written differently are identified. -/
def DolbeaultCohomology.IsWedgeProduct {p q r : ℕ} (a : DolbeaultCohomology E X p)
    (b : DolbeaultCohomology E X q) (c : DolbeaultCohomology E X r) : Prop :=
  ∃ h : p + q = r, ∀ η θ, DolbeaultCohomology.IsClassOf η a → DolbeaultCohomology.IsClassOf θ b →
    DolbeaultCohomology.IsClassOf (castDegree h (wedgeForms η θ)) c

end Complex

end Manifold

end
