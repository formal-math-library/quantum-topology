import Canon.Lemmas.MatrixFactorization.BasisIso
import Canon.Lemmas.MatrixFactorization.RepGlueDictionary
import Canon.Lemmas.MatrixFactorization.WideRep

/-!
# The base change along the identity representation

The base change of a graded factorization `X` along the identity representation, on one
generator of degree `0`, is `X` itself.  Hence a complex that consists of `X` alone is modelled,
through the base changes of `X` along matrix representations, by the identity representation:
this is the model from which the models of the complexes obtained from `X` by gluing are built.

* `MatrixFactorization.GradedFactorization.matBaseChangeOneIso`: the base change of `X` along
  the identity representation is `X`.
* `MatrixFactorization.Splitting.Model.ofSingle`: the model of a complex that consists of `X`
  alone.
-/

open CategoryTheory

namespace MatrixFactorization

variable {ι : Type} {n : ℕ} {w : MvPolynomial ι ℚ}

/-- In the identity representation a polynomial acts on vectors by multiplication. -/
theorem MatRep.one_toAlgHom_mulVec (w : MvPolynomial ι ℚ) (k : ℤ) (p : MvPolynomial ι ℚ)
    (v : (MatRep.one w k).C → MvPolynomial ι ℚ) :
    Matrix.mulVec ((MatRep.one w k).toAlgHom p) v = p • v := by
  have h : ∀ v' : Unit → MvPolynomial ι ℚ,
      Matrix.mulVec (p • (1 : Matrix Unit Unit (MvPolynomial ι ℚ))) v' = p • v' := fun v' => by
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
  exact (congrArg (fun M => Matrix.mulVec M v) (MatRep.one_toAlgHom w k p)).trans (h v)

namespace GradedFactorization

/-- The coordinates of an element of `X`, as an element of the base change of `X` along the
identity representation. -/
noncomputable def matBaseChangeOneLinear (X : GradedFactorization ι n w) :
    X.carrier →ₗ[MvPolynomial ι ℚ] (X.Gen →₀ ((MatRep.one w 0).C → MvPolynomial ι ℚ)) :=
  (Finsupp.mapRange.linearMap (LinearMap.pi fun _ : (MatRep.one w 0).C => LinearMap.id)) ∘ₗ
    X.basis.repr.toLinearMap

/-- The map `matBaseChangeOneLinear` sends `x` to the tensor `tmul` of `x` with the constant vector
`1` of the identity representation. -/
theorem matBaseChangeOneLinear_apply (X : GradedFactorization ι n w) (x : X.carrier) :
    X.matBaseChangeOneLinear x = (MatRep.one w 0).tmul X.basis x fun _ => 1 := by
  refine Finsupp.ext fun g => funext fun a => ?_
  rw [MatRep.tmul_apply, MatRep.one_toAlgHom_mulVec]
  simp [matBaseChangeOneLinear]

/-- The map `matBaseChangeOneLinear` sends a basis vector of `X` to the corresponding basis vector
of the base change of `X` along the identity representation. -/
theorem matBaseChangeOneLinear_basis (X : GradedFactorization ι n w) (g : X.Gen) :
    X.matBaseChangeOneLinear (X.basis g) = (MatRep.one w 0).basis X.Gen (g, PUnit.unit) := by
  rw [matBaseChangeOneLinear_apply, MatRep.tmul_basis]
  exact (congrArg (Finsupp.single g) (funext fun _ =>
    (Pi.single_eq_same (M := fun _ : Unit => MvPolynomial ι ℚ) PUnit.unit 1).symm)).trans
      (MatRep.basis_apply (ρ := MatRep.one w 0) g PUnit.unit).symm

/-- The map `matBaseChangeOneLinear` intertwines the differential of `X` with the map that this
differential induces on the base change of `X` along the identity representation. -/
theorem matBaseChangeOneLinear_d (X : GradedFactorization ι n w) (x : X.carrier) :
    X.matBaseChangeOneLinear (X.d x) =
      (MatRep.one w 0).mapLinear X.basis X.basis X.d (X.matBaseChangeOneLinear x) := by
  rw [matBaseChangeOneLinear_apply, matBaseChangeOneLinear_apply, MatRep.mapLinear_tmul]

/-- **The base change along the identity representation**: the base change of a graded
factorization along the identity representation on one generator of degree `0` is isomorphic to
the graded factorization. -/
noncomputable def matBaseChangeOneIso (X : GradedFactorization ι n w) :
    X.matBaseChange (MatRep.one w 0) ≅ X :=
  (isoOfBasisEquiv (N := X.matBaseChange (MatRep.one w 0)) X.matBaseChangeOneLinear
    (Equiv.prodPUnit X.Gen).symm X.matBaseChangeOneLinear_basis (fun _ => rfl)
    (fun g => add_zero (X.deg g)) X.matBaseChangeOneLinear_d).symm

end GradedFactorization

/-- **The model of a complex with one term.**  The complex that consists of the graded
factorization `X` alone, in cohomological degree `j`, is modelled through the base changes of
`X` by the identity representation, with the zero differential. -/
noncomputable def Splitting.Model.ofSingle (X : GradedFactorization ι n w) (j : ℤ) :
    ((Splitting.single X j).map (toHmfAll ι n w)).Model (repHmfFunctor X w) where
  obj _ := MatRep.one w 0
  D _ _ := 0
  iso _ := (toHmfAll ι n w).mapIso X.matBaseChangeOneIso.symm
  iso_mat t t' := by
    rw [Splitting.mat_eq_zero _ (by simp [Splitting.map, Splitting.single]), Limits.zero_comp,
      Functor.map_zero, Limits.comp_zero]

end MatrixFactorization
