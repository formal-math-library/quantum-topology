/-
The representations of the small quantum group as a relative tensor product.
-/
import Canon.Lemmas.StatementNotions.SmallHopf.ProjectiveGenerators
import Canon.Lemmas.StatementNotions.VectorProduct.Criterion
import Canon.Lemmas.StatementNotions.VectorProduct.Square
import Canon.Lemmas.StatementNotions.VectorProduct.Transport

/-!
# The representations of the small quantum group as a relative tensor product

Let `q` be a root of unity and `u_q` the small quantum group. The representations `Rep(G)` of the
group act on vector spaces through the forgetful functor and on `Rep_q(G)` through the quantum
Frobenius homomorphism. The relative tensor product of vector spaces and `Rep_q(G)` over `Rep(G)` is
the category of representations of `u_q`, by the functor that sends a vector space `V` and an object
`X` to `V ⊗ X`, on which `u_q` acts by its action on `X`.

* `StatementNotions.SmallHopf.balancedProduct hq`: the balanced functor.
* `StatementNotions.SmallHopf.isRelativeDeligneKellyProduct`: it is the relative tensor product.
-/

open CategoryTheory MonoidalCategory QuantumGroup PrTensor TensorCat
open FurtherNotions.ModuliAlgebra StatementNotions.VectorProduct

noncomputable section

namespace StatementNotions.SmallHopf

attribute [local instance] forgetMonoidal

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ}

/-- The balanced functor `(V, X) ↦ V ⊗ X` of a vector space and an object of `Rep_q(G)`, with values
in the representations of the small quantum group. It is the tensor product of `V` with the trivial
action and of the restriction of `X`. -/
def balancedProduct (hq : G.IsFrobeniusOrder q) :
    letI := rightActionThrough (ClassicalRep.forget (G := G) (k := ℂ))
    letI := leftActionThrough (ReductiveDatum.frobeniusPullback hq)
    TensorCat.BalancedFunctor ℂ (ClassicalRep G ℂ) (ModuleCat ℂ) (LocallyFiniteLusztigRep G ℂ q)
      (BialgebraRep ℂ (SmallHopf G q)) :=
  squareBalanced (squareIso hq) (isCocontinuousBilinear_squareFunctor G q).isRightExactBilinear

/-- **The representations of the small quantum group** are the relative tensor product of vector
spaces and `Rep_q(G)` over `Rep(G)`. -/
theorem isRelativeDeligneKellyProduct (hq : G.IsFrobeniusOrder q) :
    letI := rightActionThrough (ClassicalRep.forget (G := G) (k := ℂ))
    letI := leftActionThrough (ReductiveDatum.frobeniusPullback hq)
    IsRelativeDeligneKellyProduct ℂ (balancedProduct hq) := by
  have := Fact.mk hq
  let _ := rightActionThrough (ClassicalRep.forget (G := G) (k := ℂ))
  let _ := leftActionThrough (ReductiveDatum.frobeniusPullback hq)
  have hB := isCocontinuousBilinear_squareFunctor G q
  have hE := isCocontinuousLinear_equivModuleCat ℂ (SmallHopf G q)
  let E := BialgebraRep.equivModuleCat ℂ (SmallHopf G q)
  refine isRelativeDeligneKellyProduct_of_postcomp hB E hE ?_
  let B := (balancedProduct hq).postcomp E.functor (hE.isRightExactLinear ℂ)
  let i (m : LocallyFiniteLusztigRep G ℂ q) : (atField B).obj m ≅
    E.functor.obj ((restriction G q).obj m) := E.functor.mapIso (λ_ ((restriction G q).obj m))
  have h : IsGenerating B (projectiveObjects G q) :=
    { colimitsClosure_eq_top := colimitsClosure_projectiveObjects G q
      hasInnerHom := fun {m} hm n => by
        have := hm.1
        have := standardDual m
        exact (hasInnerHom_squareBalanced (squareIso hq) _
          (ReductiveDatum.pullbackPushforwardAdjunction hq) (bijective_pushforward hq) (m := m)
            (m' := mᘁ) n).postcomp E.functor _
      finite := fun {m} hm => by
        have : Module.Finite ℂ ((restriction G q).obj m) := hm.1
        have := finite_toModuleCat ((restriction G q).obj m)
        exact Module.Finite.equiv (i m).toLinearEquiv.symm
      projective := fun {m} hm => by
        have := Projective.of_iso (i m).symm ((E.map_projective_iff _).2 hm.2)
        exact ModuleCat.projective_of_module_projective _
      exists_retract := by
        obtain ⟨t, ht, s, r, hsr⟩ := exists_retract (G := G) (q := q)
        exact ⟨t, ht, s ≫ (i t).inv, (i t).hom ≫ r, by simp [hsr]⟩ }
  refine h.isRelativeDeligneKellyProduct
    ⟨fun V => (hB.1 V).comp ℂ hE, fun X => (hB.2 X).comp ℂ hE⟩ fun a => ?_
  let T := tensorRight ((ClassicalRep.forget (G := G) (k := ℂ)).obj a)
  exact ⟨inferInstanceAs T.Additive, inferInstanceAs (T.Linear ℂ),
    PrTensorLemmas.preservesColimits_tensorRight_moduleCat_commRing _⟩

end StatementNotions.SmallHopf

end
