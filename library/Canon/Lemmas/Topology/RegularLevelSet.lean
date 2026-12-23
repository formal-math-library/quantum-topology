/-
Regular level sets of real functions are locally homeomorphic to a hyperplane.
-/
import Mathlib.Analysis.Calculus.Implicit
import Mathlib.Topology.OpenPartialHomeomorph.Constructions
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Regular level sets

Let `G : E → ℝ` be strictly differentiable at a zero `a`, with non-zero derivative `G'`.  By
the implicit function theorem the zero set of `G` is, near `a`, homeomorphic to an open subset
of the hyperplane `ker G'`.  When `E` has dimension three this hyperplane is a plane, so the zero
set is a topological surface near `a`.

## Main statements

* `exists_openPartialHomeomorph_ker_of_hasStrictFDerivAt`: a chart of the zero set around `a`
  with values in `ker G'`.
* `exists_openPartialHomeomorph_euclidean_of_hasStrictFDerivAt`: for `finrank ℝ E = 3`, a chart
  with values in `EuclideanSpace ℝ (Fin 2)`.
-/

open Topology Set

section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- The zero set of a real function `G` is locally homeomorphic, around a zero `a` at which `G`
is strictly differentiable with non-zero derivative `G'`, to an open subset of the kernel of
`G'`. -/
theorem exists_openPartialHomeomorph_ker_of_hasStrictFDerivAt {G : E → ℝ} {G' : E →L[ℝ] ℝ}
    {a : E} (hG : HasStrictFDerivAt G G' a) (hG' : G' ≠ 0) (ha : G a = 0) :
    ∃ e : OpenPartialHomeomorph {q : E | G q = 0} G'.ker,
      (⟨a, ha⟩ : {q : E | G q = 0}) ∈ e.source := by
  classical
  have hsurj : G'.range = ⊤ := by
    have h0 : (G' : E →ₗ[ℝ] ℝ) ≠ 0 := fun h => hG' (ContinuousLinearMap.coe_injective h)
    exact Module.Dual.range_eq_top_of_ne_zero h0
  let φ : OpenPartialHomeomorph E (ℝ × G'.ker) := hG.implicitToOpenPartialHomeomorph G G' hsurj
  have hφ1 : ∀ x, (φ x).1 = G x := fun x => hG.implicitToOpenPartialHomeomorph_fst hsurj x
  have hφz : ∀ z : {q : E | G q = 0}, ((0 : ℝ), (φ z).2) = φ z := by
    intro z
    refine Prod.ext ?_ rfl
    rw [hφ1]
    exact z.2.symm
  have hinv : ∀ w : G'.ker, ((0 : ℝ), w) ∈ φ.target → G (φ.symm (0, w)) = 0 := by
    intro w hw
    rw [← hφ1, φ.right_inv hw]
  let inv : G'.ker → {q : E | G q = 0} := fun w =>
    if hw : ((0 : ℝ), w) ∈ φ.target then ⟨φ.symm (0, w), hinv w hw⟩ else ⟨a, ha⟩
  have hinv_val : ∀ w : G'.ker, ((0 : ℝ), w) ∈ φ.target → (inv w : E) = φ.symm (0, w) := by
    intro w hw
    simp only [inv, dif_pos hw]
  refine ⟨
    { toFun := fun z => (φ z).2
      invFun := inv
      source := {z | (z : E) ∈ φ.source}
      target := {w | ((0 : ℝ), w) ∈ φ.target}
      map_source' := fun z hz => by
        change ((0 : ℝ), (φ z).2) ∈ φ.target
        rw [hφz]
        exact φ.map_source hz
      map_target' := fun w hw => by
        change (inv w : E) ∈ φ.source
        rw [hinv_val w hw]
        exact φ.map_target hw
      left_inv' := fun z hz => by
        have h1 : ((0 : ℝ), (φ z).2) ∈ φ.target := by
          rw [hφz]
          exact φ.map_source hz
        apply Subtype.ext
        rw [hinv_val _ h1, hφz]
        exact φ.left_inv hz
      right_inv' := fun w hw => by
        rw [hinv_val w hw, φ.right_inv hw]
      open_source := φ.open_source.preimage continuous_subtype_val
      open_target := φ.open_target.preimage (by fun_prop)
      continuousOn_toFun := by
        refine continuous_snd.comp_continuousOn ?_
        exact φ.continuousOn.comp continuous_subtype_val.continuousOn (fun z hz => hz)
      continuousOn_invFun := by
        rw [Topology.IsInducing.subtypeVal.continuousOn_iff]
        have h1 : ContinuousOn (fun w : G'.ker => φ.symm ((0 : ℝ), w))
            {w | ((0 : ℝ), w) ∈ φ.target} :=
          φ.continuousOn_symm.comp (Continuous.continuousOn (by fun_prop)) (fun w hw => hw)
        refine h1.congr (fun w hw => ?_)
        exact hinv_val w hw }, ?_⟩
  exact hG.mem_implicitToOpenPartialHomeomorph_source hsurj

end

/-- The zero set of a real function `G` on a three-dimensional real normed space is locally
homeomorphic to the plane around a zero at which `G` is strictly differentiable with non-zero
derivative: the kernel of the derivative has dimension two. -/
theorem exists_openPartialHomeomorph_euclidean_of_hasStrictFDerivAt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (hE : Module.finrank ℝ E = 3) {G : E → ℝ} {G' : E →L[ℝ] ℝ} {a : E}
    (hG : HasStrictFDerivAt G G' a) (hG' : G' ≠ 0) (ha : G a = 0) :
    ∃ e : OpenPartialHomeomorph {q : E | G q = 0} (EuclideanSpace ℝ (Fin 2)),
      (⟨a, ha⟩ : {q : E | G q = 0}) ∈ e.source := by
  have : CompleteSpace E := FiniteDimensional.complete ℝ E
  obtain ⟨e, he⟩ := exists_openPartialHomeomorph_ker_of_hasStrictFDerivAt hG hG' ha
  have h0 : (G' : E →ₗ[ℝ] ℝ) ≠ 0 := fun h => hG' (ContinuousLinearMap.coe_injective h)
  have hker : Module.finrank ℝ G'.ker = 2 := by
    have h1 := Module.Dual.finrank_ker_add_one_of_ne_zero h0
    have h2 : Module.finrank ℝ G'.ker = Module.finrank ℝ (LinearMap.ker (G' : E →ₗ[ℝ] ℝ)) := rfl
    omega
  let ψ : G'.ker ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    ContinuousLinearEquiv.ofFinrankEq (hker.trans (finrank_euclideanSpace_fin).symm)
  exact ⟨e.transHomeomorph ψ.toHomeomorph, by simpa using he⟩
