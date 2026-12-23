import Canon.Lemmas.ExteriorAlgebra.Supercommute
import Canon.Lemmas.Supergeometry.Points
import Canon.Supergeometry.OddPath.Operations

/-!
# The points of a map `S × ℝ^{0|1} → X`

At a point of `S`, in a chart, a map `S × ℝ^{0|1} → X` gives a homomorphism over the image point
on the smooth functions of `X` and a derivation along it with anticommuting values: the
constant part and the coefficient of `θ` of the pullback.

## Main results

* `Supermanifold.OddPath.pointHom`, `Supermanifold.OddPath.pointDer`: the homomorphism and the
  derivation.
* `Supermanifold.OddPath.algebraMapInv_pointHom`: they lie over the image point.
* `Supermanifold.OddPath.chartEval_pullback`: on functions of an open set they are read from
  global functions with the same germ.
-/

open TopologicalSpace Set
open scoped Manifold ContDiff

noncomputable section

universe u

namespace Supermanifold.OddPath

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {X : Type u} [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ E H} [IsManifold I ∞ X] {S : Supermanifold.{u}}

/-- A smooth function on the manifold as one on the whole open set. -/
def toTop : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] C^∞⟮I, (⊤ : Opens X); 𝓘(ℝ), ℝ⟯ where
  toFun f := ⟨fun x => f x.1, f.contMDiff.comp contMDiff_subtype_val⟩
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The part free of `θ` of an element of `A[θ]`, as a homomorphism. -/
def constHom (A : SuperCommAlgebra.{u}) : A.adjoinOdd →ₐ[ℝ] A where
  toFun x := SuperCommAlgebra.ThetaPair.const x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl

/-- The coefficient of `θ` of an element of `A[θ]`, as a linear map. -/
def coeffLinear (A : SuperCommAlgebra.{u}) : A.adjoinOdd →ₗ[ℝ] A where
  toFun x := SuperCommAlgebra.ThetaPair.coeff x
  map_add' _ _ := rfl
  map_smul' r x := by
    rw [Algebra.smul_def]
    show (0 : A) * x.const + A.parity (algebraMap ℝ A r) * x.coeff = _
    rw [AlgEquiv.commutes, zero_mul, zero_add, ← Algebra.smul_def]
    rfl

/-- The constant part of the pullback of a global function, as a homomorphism. -/
def constGlobal (P : OddPath I X S) : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] S.functions ⊤ :=
  ((S.restrict (map_top (Opens.comap P.toContinuousMap)).ge).toAlgHom.comp (constHom _)).comp
    ((P.pullback ⊤).comp toTop)

/-- The coefficient of `θ` in the pullback of a global function, as a linear map. -/
def coeffGlobal (P : OddPath I X S) : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] S.functions ⊤ :=
  ((S.restrict (map_top (Opens.comap P.toContinuousMap)).ge).toAlgHom.toLinearMap.comp
    (coeffLinear _)).comp ((P.pullback ⊤).comp toTop).toLinearMap

/-- The constant part of the pullback of a global function. -/
theorem constGlobal_apply (P : OddPath I X S) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    P.constGlobal f = (P.onGlobal f).const :=
  rfl

/-- The constant parts are even. -/
theorem parity_constGlobal (P : OddPath I X S) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (S.functions ⊤).parity (P.constGlobal f) = P.constGlobal f := by
  show (S.functions ⊤).parity (S.restrict _ _) = S.restrict _ _
  refine ((S.restrict _).map_parity _).symm.trans (congrArg _ ?_)
  exact congrArg SuperCommAlgebra.ThetaPair.const (P.parity_pullback ⊤ _)

/-- The coefficients of `θ` are odd. -/
theorem parity_coeffGlobal (P : OddPath I X S) (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    (S.functions ⊤).parity (P.coeffGlobal f) = -P.coeffGlobal f := by
  show (S.functions ⊤).parity (S.restrict _ _) = -S.restrict _ _
  refine ((S.restrict _).map_parity _).symm.trans ?_
  rw [← map_neg]
  refine congrArg _ (neg_eq_iff_eq_neg.1 ?_)
  exact congrArg SuperCommAlgebra.ThetaPair.coeff (P.parity_pullback ⊤ _)

/-- The coefficient of `θ` is a derivation along the constant part. -/
theorem coeffGlobal_mul (P : OddPath I X S) (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    P.coeffGlobal (f * g) =
      P.coeffGlobal f * P.constGlobal g + P.constGlobal f * P.coeffGlobal g := by
  show S.restrict (map_top (Opens.comap P.toContinuousMap)).ge
    (SuperCommAlgebra.ThetaPair.coeff (P.pullback ⊤ (toTop (f * g)))) = _
  rw [map_mul toTop, map_mul (P.pullback ⊤)]
  show S.restrict (map_top (Opens.comap P.toContinuousMap)).ge
    ((P.pullback ⊤ (toTop f)).coeff * (P.pullback ⊤ (toTop g)).const +
    (S.functions _).parity (P.pullback ⊤ (toTop f)).const * (P.pullback ⊤ (toTop g)).coeff) = _
  have hc : ∀ h, (S.functions _).parity (P.pullback ⊤ h).const = (P.pullback ⊤ h).const :=
    fun h => congrArg SuperCommAlgebra.ThetaPair.const (P.parity_pullback ⊤ h)
  rw [hc, map_add, map_mul, map_mul]
  rfl

variable (P : OddPath I X S) {x₀ p : S.space} (hp : p ∈ S.chartDomain x₀)

/-- The homomorphism of the point `p`, in the chart at `x₀`. -/
def pointHom : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₐ[ℝ] ExteriorAlgebra ℝ (Fin S.oddDim → ℝ) :=
  (S.chartEval x₀ hp (Opens.mem_top p)).comp P.constGlobal

/-- The derivation of the point `p`, in the chart at `x₀`. -/
def pointDer : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯ →ₗ[ℝ] ExteriorAlgebra ℝ (Fin S.oddDim → ℝ) :=
  (S.chartEval x₀ hp (Opens.mem_top p)).toLinearMap.comp P.coeffGlobal

/-- The derivation of a point is a derivation along its homomorphism. -/
theorem pointDer_mul (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    P.pointDer hp (f * g) =
      P.pointDer hp f * P.pointHom hp g + P.pointHom hp f * P.pointDer hp g := by
  show S.chartEval x₀ hp _ (P.coeffGlobal (f * g)) = _
  rw [coeffGlobal_mul, map_add, map_mul, map_mul]
  rfl

/-- The values of the homomorphism of a point are central. -/
theorem commute_pointHom (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) (a : ExteriorAlgebra ℝ (Fin S.oddDim → ℝ)) :
    Commute (P.pointHom hp f) a := by
  refine (ExteriorAlgebra.commute_of_involute_eq_self a ?_).symm
  show CliffordAlgebra.involute (S.chartEval x₀ hp _ (P.constGlobal f)) =
    S.chartEval x₀ hp _ (P.constGlobal f)
  rw [← chartEval_parity, parity_constGlobal]

/-- The values of the derivation of a point anticommute. -/
theorem anticommute_pointDer (f g : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    P.pointDer hp f * P.pointDer hp g = -(P.pointDer hp g * P.pointDer hp f) := by
  have h : ∀ h, CliffordAlgebra.involute (P.pointDer hp h) = -P.pointDer hp h := fun h => by
    show CliffordAlgebra.involute (S.chartEval x₀ hp _ (P.coeffGlobal h)) =
      -S.chartEval x₀ hp _ (P.coeffGlobal h)
    rw [← chartEval_parity, parity_coeffGlobal, map_neg]
  exact ExteriorAlgebra.mul_eq_neg_mul_of_involute_eq_neg (h f) (h g)

/-- The kernel of the augmentation is nilpotent. -/
theorem ker_augmentation_pow :
    LinearMap.ker (ExteriorAlgebra.algebraMapInv
      (R := ℝ) (M := Fin S.oddDim → ℝ)).toLinearMap ^
        (Module.finrank ℝ (Fin S.oddDim → ℝ) + 1) = ⊥ :=
  ExteriorAlgebra.ker_algebraMapInv_pow_eq_bot

/-- **A point lies over the image of its body.** -/
theorem algebraMapInv_pointHom (f : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) :
    ExteriorAlgebra.algebraMapInv (P.pointHom hp f) = f (P.toContinuousMap p) := by
  set c := ExteriorAlgebra.algebraMapInv (P.pointHom hp f)
  by_contra hne
  let V : Opens X := ⟨{y | f y ≠ c}, (f.contMDiff.continuous.isOpen_preimage _ isOpen_ne)⟩
  have hpV : P.toContinuousMap p ∈ V := Ne.symm hne
  let u : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯ :=
    restrictFunction I (le_top : V ≤ ⊤) (toTop (f - algebraMap ℝ _ c))
  have hu : IsUnit u := by
    have hs : ContMDiff I 𝓘(ℝ) ∞ fun x : V => (f x.1 - c)⁻¹ :=
      ((f.contMDiff.comp contMDiff_subtype_val).sub contMDiff_const).inv₀
        fun x => sub_ne_zero.2 x.2
    refine IsUnit.of_mul_eq_one (⟨_, hs⟩ : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) ?_
    ext x
    show (f x.1 - c) * (f x.1 - c)⁻¹ = 1
    exact mul_inv_cancel₀ (sub_ne_zero.2 x.2)
  have hpV' : p ∈ Opens.comap P.toContinuousMap V := hpV
  refine S.algebraMapInv_chartEval_ne_zero x₀ hp hpV'
    ((hu.map (P.pullback V)).map (constHom _)) ?_
  have e : constHom _ (P.pullback V u) =
      S.restrict le_top (P.constGlobal (f - algebraMap ℝ _ c)) := by
    have e1 := congrArg (constHom (S.functions (Opens.comap P.toContinuousMap V)))
      (P.pullback_restrict (le_top : V ≤ ⊤) (toTop (f - algebraMap ℝ _ c)))
    refine e1.trans ?_
    show S.restrict _ _ = S.restrict _ (S.restrict _ _)
    rw [S.restrict_restrict]
    rfl
  rw [e, chartEval_restrict]
  show ExteriorAlgebra.algebraMapInv (P.pointHom hp (f - algebraMap ℝ _ c)) = 0
  rw [map_sub, map_sub, AlgHom.commutes, AlgHom.commutes]
  exact sub_self c

/-- The values of a function on an open set are those of a global function with the same germ. -/
theorem chartEval_pullback {V : Opens X} (hV : P.toContinuousMap p ∈ V)
    (f : C^∞⟮I, V; 𝓘(ℝ), ℝ⟯) (F : C^∞⟮I, X; 𝓘(ℝ), ℝ⟯) {W : Opens X}
    (hW : P.toContinuousMap p ∈ W) (hWV : W ≤ V) (h : ∀ y : W, f ⟨y.1, hWV y.2⟩ = F y.1) :
    S.chartEval x₀ hp (show p ∈ Opens.comap P.toContinuousMap V from hV) (P.pullback V f).const =
        P.pointHom hp F ∧
      S.chartEval x₀ hp (show p ∈ Opens.comap P.toContinuousMap V from hV) (P.pullback V f).coeff =
        P.pointDer hp F := by
  have hr : restrictFunction I hWV f = restrictFunction I (le_top : W ≤ ⊤)
      ⟨fun x => F x.1, F.contMDiff.comp contMDiff_subtype_val⟩ := by
    ext y
    exact h y
  have e : (S.restrict (OrderHomClass.mono (Opens.comap P.toContinuousMap) hWV)).adjoinOdd
      (P.pullback V f) =
      (S.restrict (OrderHomClass.mono (Opens.comap P.toContinuousMap)
        (le_top : W ≤ ⊤))).adjoinOdd
        (P.pullback ⊤ ⟨fun x => F x.1, F.contMDiff.comp contMDiff_subtype_val⟩) :=
    (P.pullback_restrict hWV f).symm.trans
      ((congrArg (P.pullback W) hr).trans (P.pullback_restrict le_top _))
  have hpW : p ∈ Opens.comap P.toContinuousMap W := hW
  constructor
  · have e1 := congrArg (fun x => S.chartEval x₀ hp hpW
      (SuperCommAlgebra.ThetaPair.const x)) e
    show _ = S.chartEval x₀ hp _ (S.restrict _ _)
    rw [chartEval_restrict]
    exact (S.chartEval_restrict x₀ _ hp hpW _).symm.trans
      (e1.trans (S.chartEval_restrict x₀ _ hp hpW _))
  · have e1 := congrArg (fun x => S.chartEval x₀ hp hpW
      (SuperCommAlgebra.ThetaPair.coeff x)) e
    show _ = S.chartEval x₀ hp _ (S.restrict _ _)
    rw [chartEval_restrict]
    exact (S.chartEval_restrict x₀ _ hp hpW _).symm.trans
      (e1.trans (S.chartEval_restrict x₀ _ hp hpW _))

end Supermanifold.OddPath

end
