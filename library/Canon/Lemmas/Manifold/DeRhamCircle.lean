/-
The angular form of the circle is closed and not exact.
-/
import Canon.Manifold.DeRham
import Canon.Lemmas.Manifold.TorusDeRham

/-!
# The angular form of the circle

On the circle, the flat torus of dimension one, the form `dx` is closed and is the derivative of
no function, so its class in de Rham cohomology is not zero.

## Main results

* `Manifold.FlatTorus.exists_mk_ne_zero_circle`: a closed form of degree one on the circle whose
  class is not zero.
-/

open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold.FlatTorus

/-- The form `dx` on the circle is the derivative of no function. -/
theorem constForm_one_notMem_exactForms :
    constForm (fun _ : Fin 1 => (1 : ℝ)) ∉ exactForms (𝓡 1) (FlatTorus 1) 1 := by
  rintro ⟨ζ, hζ⟩
  have hζf : ζ.1 = fun q : FlatTorus 1 => ContinuousAlternatingMap.constOfIsEmpty ℝ
      (TangentSpace (𝓡 1) q) (Fin 0) (ζ.1 q ![]) := by
    funext q
    ext v
    exact congrArg (ζ.1 q) (Subsingleton.elim v ![])
  have hfsm : ContMDiff (𝓡 1) 𝓘(ℝ, ℝ) ∞ fun q : FlatTorus 1 => ζ.1 q ![] :=
    (isSmoothForm_constOfIsEmpty_iff _).mp (hζf ▸ ζ.2)
  have hL : (∑ i : Fin 1, (EuclideanSpace.proj i).smulRight (1 : ℝ) :
      EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) = 0 := by
    refine eq_zero_of_forall_eq_extDeriv hfsm fun q v => ?_
    rw [← hζf]
    exact (congrArg (fun w : TangentSpace (𝓡 1) q [⋀^Fin 1]→L[ℝ] ℝ => w ![v])
      (congrFun hζ q).symm)
  have h := congrArg (fun T : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ =>
    T (EuclideanSpace.single 0 (1 : ℝ))) hL
  simp at h

set_option backward.inferInstanceAs.wrap false in
/-- A closed form of degree one on the circle whose class is not zero. -/
theorem exists_mk_ne_zero_circle :
    ∃ η : LinearMap.ker (extDerivLinear (𝓡 1) (FlatTorus 1) 1),
      (Submodule.Quotient.mk η : deRhamCohomology (𝓡 1) (FlatTorus 1) 1) ≠ 0 :=
  ⟨⟨⟨constForm (fun _ => (1 : ℝ)), isSmoothForm_constForm _⟩,
      LinearMap.mem_ker.2 (extDeriv_constForm _)⟩,
    fun h => constForm_one_notMem_exactForms
      (Submodule.mem_comap.1 ((Submodule.Quotient.mk_eq_zero _).1 h))⟩

end Manifold.FlatTorus

end
