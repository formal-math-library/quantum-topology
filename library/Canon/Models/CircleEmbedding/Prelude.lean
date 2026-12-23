import Mathlib.Geometry.Manifold.SmoothEmbedding
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

namespace KnotEmbedding

open Function Set Real Topology Manifold
open scoped ContDiff Manifold

local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)
local notation "E¹" => EuclideanSpace ℝ (Fin 1)
local notation "E²" => EuclideanSpace ℝ (Fin 2)

/-- The fields of a parametrized knot, for a bare map `f : S¹ → ℝ³`: injective, `t ↦ f (e^{it})`
smooth with nowhere-zero derivative. -/
def IsKnotMap (f : Circle → ℝ³) : Prop :=
  Injective f ∧ ContDiff ℝ ∞ (fun t => f (Circle.exp t)) ∧
    ∀ t, deriv (fun t => f (Circle.exp t)) t ≠ 0

/-- The fields of a parametrized link with `n` components, for a bare map. -/
def IsLinkMap {n : ℕ} (g : Fin n × Circle → ℝ³) : Prop :=
  Injective g ∧ (∀ i, ContDiff ℝ ∞ fun t => g (i, Circle.exp t)) ∧
    ∀ i t, deriv (fun t => g (i, Circle.exp t)) t ≠ 0

/-- A smooth embedding of `n` circles into `ℝ³`: a topological embedding of `Fin n × S¹` whose
every component is a smooth immersion of Mathlib's manifold `Circle`. (Mathlib puts no manifold
structure modelled on `ℝ¹` on `Fin n × Circle`; an immersion is a local notion, so it is asked
component by component.) -/
def IsSmoothLinkEmbedding {n : ℕ} (g : Fin n × Circle → ℝ³) : Prop :=
  IsEmbedding g ∧ ∀ i, IsImmersion (𝓡 1) 𝓘(ℝ, ℝ³) ∞ fun z => g (i, z)

/-- The embedding lemma for knots: the fields of a knot are exactly Mathlib's smooth
embedding `S¹ → ℝ³`. -/
def KnotIffSmoothEmbedding : Prop :=
  ∀ f : Circle → ℝ³, IsKnotMap f ↔ IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f

/-- The embedding lemma for links of `n` components. -/
def LinkIffSmoothEmbedding (n : ℕ) : Prop :=
  ∀ g : Fin n × Circle → ℝ³, IsLinkMap g ↔ IsSmoothLinkEmbedding g

/-- Step 1: a map of `S¹` is smooth for Mathlib's charts iff its lift `t ↦ f (e^{it})` is. -/
def LiftSmoothIff : Prop :=
  ∀ f : Circle → ℝ³,
    ContMDiff (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f ↔ ContDiff ℝ ∞ fun t => f (Circle.exp t)

/-- Step 1, the open half: a map of `S¹` with smooth lift `t ↦ f (e^{it})` is smooth for
Mathlib's charts. -/
def ContMDiffOfLift : Prop :=
  ∀ f : Circle → ℝ³,
    (ContDiff ℝ ∞ fun t => f (Circle.exp t)) → ContMDiff (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f

/-- Step 2a: the manifold derivative of `t ↦ e^{it}` is a linear bijection `ℝ → T S¹`. -/
def MfderivExpBijective : Prop :=
  ∀ t : ℝ, Bijective (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t)

/-- Step 2b: the manifold derivative of a smooth `f` on `S¹`, applied to the image of `1` under
the derivative of `t ↦ e^{it}`, is the tangent vector `deriv (f ∘ exp) t`. -/
def MfderivExpEq : Prop :=
  ∀ f : Circle → ℝ³, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f → ∀ t : ℝ,
    mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f (Circle.exp t) (mfderiv 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp t (1 : ℝ)) =
      deriv (fun t => f (Circle.exp t)) t

/-- Step 3, at a point: a map of `S¹` that is a smooth immersion at `z` has injective manifold
derivative at `z`. -/
def ImmersionAtInjective : Prop :=
  ∀ (f : Circle → ℝ³) (z : Circle), IsImmersionAt (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f z →
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f z)

/-- Step 3: a smooth immersion of `S¹` has injective manifold derivative everywhere. -/
def ImmersionInjective : Prop :=
  ∀ f : Circle → ℝ³, IsImmersion (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f →
    ∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f z)

/-- Step 4, at a point, with the fixed complement `ℝ²`: a smooth map of `S¹` with injective
manifold derivative at `z` is a smooth immersion at `z`, in charts where it reads
`u ↦ e (u, 0)` for a linear equivalence `e : ℝ¹ × ℝ² ≃ ℝ³`. -/
def InjectiveImmersionAt : Prop :=
  ∀ f : Circle → ℝ³, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f → ∀ z : Circle,
    Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f z) → IsImmersionAtOfComplement E² (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f z

/-- Step 4: a smooth map of `S¹` with injective manifold derivative everywhere is a smooth
immersion. -/
def InjectiveImmersion : Prop :=
  ∀ f : Circle → ℝ³, ContMDiff (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f →
    (∀ z, Injective (mfderiv (𝓡 1) 𝓘(ℝ, ℝ³) f z)) → IsImmersion (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f

/-- The calculus core of step 4: a curve `c` in `ℝ³`, smooth on an open set `U` of `ℝ¹`, with
injective derivative at `u₀ ∈ U`, is straightened near `u₀` by a chart of `ℝ³`: an open partial
homeomorphism `ψ`, smooth with smooth inverse, and a linear equivalence `e : ℝ¹ × ℝ² ≃ ℝ³` with
`ψ (c u) = e (u, 0)` for `u` near `u₀`. (Smoothness on an open set, not at the point alone: a
derivative at one point gives no neighbourhood of smoothness.) -/
def StraightenCurve : Prop :=
  ∀ (c : E¹ → ℝ³) (U : Set E¹) (u₀ : E¹), IsOpen U → u₀ ∈ U → ContDiffOn ℝ ∞ c U →
    Injective (fderiv ℝ c u₀) →
    ∃ (ψ : OpenPartialHomeomorph ℝ³ ℝ³) (e : (E¹ × E²) ≃L[ℝ] ℝ³),
      ContDiffOn ℝ ∞ ψ ψ.source ∧ ContDiffOn ℝ ∞ ψ.symm ψ.target ∧
        ∀ᶠ u in 𝓝 u₀, c u ∈ ψ.source ∧ ψ (c u) = e (u, 0)

/-- Step 4 follows from its pointwise form: the complement `ℝ²` is the same at every point. -/
theorem injectiveImmersion_of (h : InjectiveImmersionAt) : InjectiveImmersion :=
  fun f hf hi => IsImmersionOfComplement.isImmersion (F := E²) fun z => h f hf z (hi z)

/-- Step 3 follows from its pointwise form. -/
theorem immersionInjective_of (h : ImmersionAtInjective) : ImmersionInjective :=
  fun f hf z => h f z (hf.isImmersionAt z)

/-- A map of `S¹` whose lift `t ↦ f (e^{it})` is continuous is continuous: `t ↦ e^{it}` is a
surjective local homeomorphism, hence a quotient map. -/
theorem continuous_of_continuous_lift {X : Type*} [TopologicalSpace X] {f : Circle → X}
    (h : Continuous fun t => f (Circle.exp t)) : Continuous f :=
  (isLocalHomeomorph_circleExp.isOpenMap.isQuotientMap isLocalHomeomorph_circleExp.continuous
    Circle.exp_surjective).continuous_iff.2 h

/-- The fields of a knot give a topological (closed) embedding `S¹ → ℝ³`: `S¹` is compact. -/
theorem isEmbedding_of_isKnotMap {f : Circle → ℝ³} (h : IsKnotMap f) : IsEmbedding f :=
  (Continuous.isClosedEmbedding (continuous_of_continuous_lift h.2.1.continuous) h.1).isEmbedding

/-- The empty link: the target holds at `n = 0`, both directions, for every map. -/
theorem linkIffSmoothEmbedding_zero : LinkIffSmoothEmbedding 0 := by
  intro g
  constructor
  · intro _
    refine ⟨(Continuous.isClosedEmbedding ?_ fun p => p.1.elim0).isEmbedding,
      fun i => i.elim0⟩
    exact continuous_def.2 fun s _ => by
      rw [Set.eq_empty_of_isEmpty (g ⁻¹' s)]; exact isOpen_empty
  · intro _
    exact ⟨fun p => p.1.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- The link side, pinned to Mathlib's predicate at one component: the one-component link of `f`
is a smooth link embedding iff `f` is a smooth embedding. -/
theorem isSmoothLinkEmbedding_one_iff (f : Circle → ℝ³) :
    IsSmoothLinkEmbedding (fun p : Fin 1 × Circle => f p.2) ↔
      IsSmoothEmbedding (𝓡 1) 𝓘(ℝ, ℝ³) ∞ f := by
  constructor
  · rintro ⟨he, him⟩
    exact ⟨him 0, he.comp (isEmbedding_prodMkRight 0)⟩
  · intro h
    refine ⟨h.isEmbedding.comp (Homeomorph.uniqueProd (Fin 1) Circle).isEmbedding,
      fun _ => h.isImmersion⟩

/-- The fields side at one component: the one-component link of `f` carries the fields of a
link iff `f` carries the fields of a knot. -/
theorem isLinkMap_one_iff (f : Circle → ℝ³) :
    IsLinkMap (fun p : Fin 1 × Circle => f p.2) ↔ IsKnotMap f := by
  constructor
  · rintro ⟨hi, hc, hd⟩
    exact ⟨hi.comp (Prod.mk_right_injective 0), hc 0, hd 0⟩
  · rintro ⟨hi, hc, hd⟩
    exact ⟨fun p q h => Prod.ext (Subsingleton.elim _ _) (hi h), fun _ => hc, fun _ => hd⟩

/-- The plane circle `t ↦ (cos t, sin t, 0)`, as a bare map. -/
noncomputable def planeCircle (z : Circle) : ℝ³ := !₂[(z : ℂ).re, (z : ℂ).im, 0]

/-- The cusp `t ↦ (cos t, sin³ t, 0)`: smooth and injective, velocity zero at `t = 0`. -/
noncomputable def cusp (z : Circle) : ℝ³ := !₂[(z : ℂ).re, (z : ℂ).im ^ 3, 0]

/-- The figure eight `t ↦ (sin t, sin t cos t, 0)`: it passes twice through the origin. -/
noncomputable def eight (z : Circle) : ℝ³ := !₂[(z : ℂ).im, (z : ℂ).im * (z : ℂ).re, 0]

end KnotEmbedding
