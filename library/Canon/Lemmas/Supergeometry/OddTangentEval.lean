/-
The universal family over the odd tangent bundle.
-/
import Canon.Lemmas.Manifold.SuperPoint.OddTangentAlgebraForms
import Canon.Lemmas.Manifold.SuperPoint.Universal
import Canon.Lemmas.Supergeometry.OddTangentBase
import Canon.Supergeometry.OddPath.Operations
import Canon.Lemmas.Manifold.DifferentialForm.Pullback

/-!
# The universal family over `ΠTX`

The map `ΠTX × ℝ^{0|1} → X` pulls a function `f` back to `f + θ df`.  The functions on `ΠTX`
are linearly the forms of all degrees on `X`; multiplication by the two coefficients of the
pull-back of `f` is multiplication by `f` and wedge product with `df` (see
`Canon.Lemmas.Supergeometry.OddTangentForms`).

## Main definitions

* `Supermanifold.OddTangent.eval I X`: the universal family.
* `Supermanifold.OddTangent.unflattenEquiv I X`: its functions as families of exterior covectors.
-/

open Filter Set TopologicalSpace
open scoped Manifold ContDiff Topology
open Manifold.SuperPoint

set_option maxSynthPendingDepth 3

noncomputable section

universe u

namespace Manifold.SuperPoint

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The differential of the restriction of a function to an open set. -/
theorem covector_comp_val (V : Opens M) {g : M → ℝ} {y : V}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g y.1) :
    covector I (fun z : V => g z.1) y = covector I g y.1 := by
  have h := mfderiv_comp y hg ((contMDiff_subtype_val (n := ∞)).mdifferentiableAt (by simp))
  rw [mfderiv_opens_subtype_val] at h
  exact congrArg ContinuousLinearMap.toLinearMap h

/-- The differential of the restriction of a function to a smaller open set. -/
theorem covector_comp_inclusion {U V : Opens M} (hUV : U ≤ V) {g : V → ℝ} {y : U}
    (hg : MDifferentiableAt I 𝓘(ℝ, ℝ) g (Opens.inclusion hUV y)) :
    covector I (fun z : U => g (Opens.inclusion hUV z)) y =
      covector I g (Opens.inclusion hUV y) := by
  have h := mfderiv_comp y hg (Manifold.mdifferentiable_inclusion hUV y)
  rw [Manifold.mfderiv_inclusion] at h
  exact congrArg ContinuousLinearMap.toLinearMap h

/-- The differential only depends on the function near the point. -/
theorem covector_congr {f g : M → ℝ} {y : M} (h : f =ᶠ[𝓝 y] g) :
    covector I f y = covector I g y := by
  have h' := h.mfderiv_eq (I := I) (I' := 𝓘(ℝ, ℝ))
  exact congrArg ContinuousLinearMap.toLinearMap h'

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

omit [T2Space M] in
/-- A smooth function on an open set is, near each of its points, a global smooth function. -/
theorem exists_contMDiffMap_eventuallyEq_of_opens [T2Space M] {V : Opens M} (f : C^∞⟮I, V; ℝ⟯)
    (y : V) : ∃ G : C^∞⟮I, M; ℝ⟯, ∀ᶠ z in 𝓝 y, f z = G z.1 := by
  have hf : ∀ᶠ x in 𝓝 y.1, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (Function.extend Subtype.val (⇑f) 0) x := by
    filter_upwards [V.isOpen.mem_nhds y.2] with x hx
    refine (contMDiffAt_subtype_iff (x := ⟨x, hx⟩)).1 ?_
    exact f.contMDiff.contMDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun z => Subtype.val_injective.extend_apply (⇑f) 0 z)
  obtain ⟨G, hG⟩ := exists_contMDiffMap_eventuallyEq hf
  refine ⟨G, ?_⟩
  filter_upwards [(continuous_subtype_val.tendsto y).eventually hG] with z hz
  rw [hz, Subtype.val_injective.extend_apply]

/-- The family of a smooth function on an open set is a function on the odd tangent bundle. -/
theorem scalarFamily_mem_sections {V : Opens M} (f : C^∞⟮I, V; ℝ⟯) :
    scalarFamily (E := E) f ∈ oddTangentSections I V := fun y => by
  obtain ⟨G, hG⟩ := exists_contMDiffMap_eventuallyEq_of_opens f y
  exact ⟨_, scalarFamily_mem G, hG.mono fun z hz => congrArg (algebraMap ℝ _) hz⟩

/-- The family of the differential of a smooth function on an open set is a function on the odd
tangent bundle. -/
theorem covectorFamily_mem_sections {V : Opens M} (f : C^∞⟮I, V; ℝ⟯) :
    covectorFamily I f ∈ oddTangentSections I V := fun y => by
  obtain ⟨G, hG⟩ := exists_contMDiffMap_eventuallyEq_of_opens f y
  refine ⟨_, covectorFamily_mem G, hG.eventually_nhds.mono fun z hz => ?_⟩
  refine congrArg (ExteriorAlgebra.ι ℝ) ((covector_congr hz).trans ?_)
  exact covector_comp_val V (G.contMDiff.mdifferentiableAt (by simp))

end Manifold.SuperPoint

namespace Supermanifold.OddTangent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (X : Type u) [TopologicalSpace X] [ChartedSpace H X] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X]

variable {I X} in
/-- The function `f` as a function on the odd tangent bundle over `V`. -/
def constSection {V : Opens X} (f : C^∞⟮I, V; ℝ⟯) : flatSections I V :=
  flatten ⟨_, scalarFamily_mem_sections f⟩

variable {I X} in
/-- The differential of `f` as a function on the odd tangent bundle over `V`. -/
def coeffSection {V : Opens X} (f : C^∞⟮I, V; ℝ⟯) : flatSections I V :=
  flatten ⟨_, covectorFamily_mem_sections f⟩

variable {I X} in
omit [I.Boundaryless] [SecondCountableTopology X] in
/-- The value of the function part is that of the universal point. -/
theorem constSection_apply {V : Opens X} (f : C^∞⟮I, V; ℝ⟯) (y : V) :
    (constSection f).1 y = modelExterior E (universalHom I y f) := rfl

variable {I X} in
omit [I.Boundaryless] [SecondCountableTopology X] in
/-- The value of the differential part is that of the universal point. -/
theorem coeffSection_apply {V : Opens X} (f : C^∞⟮I, V; ℝ⟯) (y : V) :
    (coeffSection f).1 y = modelExterior E (universalDer I y f) := rfl

variable {I X} in
omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ X] [T2Space X]
  [SecondCountableTopology X] in
/-- The differential of a constant vanishes at the universal point. -/
theorem universalDer_one {V : Opens X} (y : V) :
    universalDer I y (1 : C^∞⟮I, V; ℝ⟯) = 0 := by
  have h := universalDer_mul y (1 : C^∞⟮I, V; ℝ⟯) 1
  simp only [mul_one, map_one (universalHom I y), one_mul] at h
  exact left_eq_add.1 h

variable {I X} in
/-- The pull-back of functions on an open set by the universal family. -/
def evalHom (V : Opens X) : C^∞⟮I, V; ℝ⟯ →ₐ[ℝ] (functionsOn I V).adjoinOdd where
  toFun f := SuperCommAlgebra.ThetaPair.mk (constSection f) (coeffSection f)
  map_one' := by
    refine SuperCommAlgebra.ThetaPair.ext (Subtype.ext (funext fun y => ?_))
      (Subtype.ext (funext fun y => ?_))
    · exact (constSection_apply 1 y).trans (by rw [map_one (universalHom I y), map_one]; rfl)
    · exact (coeffSection_apply 1 y).trans (by rw [universalDer_one, map_zero]; rfl)
  map_mul' f g := by
    refine SuperCommAlgebra.ThetaPair.ext (Subtype.ext (funext fun y => ?_))
      (Subtype.ext (funext fun y => ?_))
    · exact (constSection_apply _ y).trans (by rw [map_mul (universalHom I y), map_mul]; rfl)
    · refine (coeffSection_apply _ y).trans ?_
      show _ = (coeffSection f).1 y * (constSection g).1 y +
        CliffordAlgebra.involute ((constSection f).1 y) * (coeffSection g).1 y
      rw [universalDer_mul, constSection_apply, constSection_apply, coeffSection_apply,
        coeffSection_apply, map_add, map_mul, map_mul, universalHom_apply y f, AlgEquiv.commutes,
        AlgHom.commutes]
  map_zero' := by
    refine SuperCommAlgebra.ThetaPair.ext (Subtype.ext (funext fun y => ?_))
      (Subtype.ext (funext fun y => ?_))
    · exact (constSection_apply 0 y).trans (by rw [map_zero, map_zero]; rfl)
    · exact (coeffSection_apply 0 y).trans (by rw [map_zero, map_zero]; rfl)
  map_add' f g := by
    refine SuperCommAlgebra.ThetaPair.ext (Subtype.ext (funext fun y => ?_))
      (Subtype.ext (funext fun y => ?_))
    · exact (constSection_apply _ y).trans (by rw [map_add, map_add]; rfl)
    · exact (coeffSection_apply _ y).trans (by rw [map_add, map_add]; rfl)
  commutes' r := by
    refine SuperCommAlgebra.ThetaPair.ext (Subtype.ext (funext fun y => ?_))
      (Subtype.ext (funext fun y => ?_))
    · exact (constSection_apply _ y).trans (by rw [AlgHom.commutes, AlgEquiv.commutes]; rfl)
    · exact (coeffSection_apply _ y).trans
        (by rw [Algebra.algebraMap_eq_smul_one, map_smul, universalDer_one, smul_zero, map_zero]
            rfl)

variable {I X} in
omit [I.Boundaryless] [SecondCountableTopology X] in
/-- The pull-back by the universal family is even. -/
theorem parity_evalHom (V : Opens X) (f : C^∞⟮I, V; ℝ⟯) :
    (functionsOn I V).adjoinOdd.parity (evalHom V f) = evalHom V f := by
  refine SuperCommAlgebra.ThetaPair.ext (Subtype.ext (funext fun y => ?_))
    (Subtype.ext (funext fun y => ?_))
  · show CliffordAlgebra.involute ((constSection f).1 y) = (constSection f).1 y
    rw [constSection_apply, universalHom_apply, AlgEquiv.commutes, AlgHom.commutes]
  · show -CliffordAlgebra.involute ((coeffSection f).1 y) = (coeffSection f).1 y
    rw [coeffSection_apply, ← modelExterior_involute]
    show -modelExterior E (CliffordAlgebra.involute (ExteriorAlgebra.ι ℝ _)) = _
    rw [CliffordAlgebra.involute_ι, map_neg, neg_neg]
    rfl

variable {I X} in
omit [I.Boundaryless] [SecondCountableTopology X] in
/-- The pull-back by the universal family is natural in the open set. -/
theorem evalHom_restrict {U V : Opens X} (h : U ≤ V) (f : C^∞⟮I, V; ℝ⟯) :
    evalHom U (restrictFunction I h f) =
      (flatRestrict h).adjoinOdd (evalHom V f) := by
  refine SuperCommAlgebra.ThetaPair.ext (Subtype.ext (funext fun y => ?_))
    (Subtype.ext (funext fun y => ?_))
  · rfl
  · exact congrArg (fun φ => modelExterior E (ExteriorAlgebra.ι ℝ φ))
      (covector_comp_inclusion (g := ⇑f) h (f.contMDiff.mdifferentiableAt (by simp)))

/-- **The universal family** `ΠTX × ℝ^{0|1} → X`, pulling `f` back to `f + θ df`. -/
def eval : OddPath I X (base I X) where
  toContinuousMap := ContinuousMap.id X
  pullback V := evalHom V
  parity_pullback := parity_evalHom
  pullback_restrict := evalHom_restrict

/-- The functions on `ΠTX` with values in the cotangent exterior algebras. -/
def unflattenEquiv :
    (base I X).functions ⊤ ≃ₗ[ℝ] oddTangentSections I (⊤ : Opens X) where
  toFun a := unflatten (I := I) (X := X) (V := (⊤ : Opens X)) a
  map_add' _ _ := Subtype.ext (funext fun _ => map_add (modelExterior E).symm _ _)
  map_smul' c _ := Subtype.ext (funext fun _ => map_smul (modelExterior E).symm c _)
  invFun s := flatten (I := I) (X := X) (V := (⊤ : Opens X)) s
  left_inv a := flatten_unflatten (I := I) (X := X) (V := (⊤ : Opens X)) a
  right_inv s := unflatten_flatten (I := I) (X := X) (V := (⊤ : Opens X)) s

end Supermanifold.OddTangent
