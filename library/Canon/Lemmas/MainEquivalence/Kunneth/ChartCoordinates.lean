import Canon.Lemmas.MainEquivalence.Isogeny.AlgebraData
import Canon.Lemmas.MainEquivalence.Kunneth.RootedBundles

/-!
# Points of affine space as points of a spectrum

Let `R` be a polynomial algebra in `n` variables.  Then tuples of `n` elements of an algebra are the
points of the spectrum of `R` over it.

## Main definitions

* `MainEquivalence.chartCoordinates e`: the isomorphism, natural in the algebra.
-/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

namespace MainEquivalence

variable {k : Type u} [Field k] {R : CommAlgCat.{u} k} {n : ℕ}
  (e : MvPolynomial (Fin n) k ≃ₐ[k] R)

/-- Points of affine space are maps of algebras. -/
def affinePointEquiv (A : CommAlgCat.{u} k) : (Fin n → A) ≃ (R ⟶ A) where
  toFun z := affinePoint e z
  invFun f i := f.hom (e (MvPolynomial.X i))
  left_inv z := funext fun i => by
    change MvPolynomial.aeval z (e.symm (e (MvPolynomial.X i))) = z i
    rw [e.symm_apply_apply, MvPolynomial.aeval_X]
  right_inv f := by
    have h : MvPolynomial.aeval (fun i => f.hom (e (MvPolynomial.X i))) =
        f.hom.comp (e : _ →ₐ[k] R) := MvPolynomial.algHom_ext fun i => MvPolynomial.aeval_X _ i
    refine CommAlgCat.hom_ext (AlgHom.ext fun x => ?_)
    exact (DFunLike.congr_fun h (e.symm x)).trans (congrArg f.hom (e.apply_symm_apply x))

/-- **Points of affine space are points of its spectrum.** -/
def chartCoordinates : affineCoordinates k n ≅ (Scheme.schemePoints (CommRingCat.of k)).obj
    ((algSpec (CommRingCat.of k)).obj (op R)) ⋙ uliftFunctor.{u + 1} :=
  NatIso.ofComponents (fun A => (Equiv.ulift.trans ((affinePointEquiv e A).trans
    ((opEquiv (op A) (op R)).symm.trans ((algSpec.fullyFaithful
      (R := CommRingCat.of k)).homEquiv.trans Equiv.ulift.symm)))).toIso) fun {A B} f => by
    ext z
    refine congrArg ULift.up ((congrArg (fun g : R ⟶ B => (algSpec (CommRingCat.of k)).map g.op)
      (affinePoint_comp e z.down f).symm).trans ?_)
    exact Functor.map_comp _ _ _

end MainEquivalence
