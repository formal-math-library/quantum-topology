/-
The bimodule endofunctors of a finite bimodule category form a finite abelian category.
-/
import Canon.Lemmas.TensorCat.CentreFunctor.RightExact
import Canon.Lemmas.TensorCat.DeligneGenerators
import Canon.Lemmas.TensorCat.KongZheng.General.Cokernel
import Canon.Lemmas.TensorCat.KongZheng.General.FreeBimoduleFunctor
import Canon.Lemmas.TensorCat.KongZheng.General.MonadicFinite
import Canon.Lemmas.TensorCat.KongZheng.General.ProjectiveGenerator

/-!
# Finiteness of the category of bimodule endofunctors

Let `m₀` be a projective generator of a finite bimodule category `M`. Evaluation of bimodule
endofunctors at `m₀` reflects isomorphisms and preserves cokernels, and there is a free bimodule
endofunctor on every object of `M`. So the bimodule endofunctors form a finite abelian category.

* `TensorCat.FinBimodCat.isFiniteAbelian_endCat`: this statement.
-/

noncomputable section

namespace TensorCat.FinBimodCat

open CategoryTheory CategoryTheory.Limits

universe w v

variable {k : Type w} [Field k] {C D : FinTensorCat.{w, v, v} k} (M : FinBimodCat k C D)

/-- The bimodule endofunctors with composition in diagrammatic order form a finite abelian
category. -/
theorem isFiniteAbelian_oppositeEndCat : IsFiniteAbelian k M.oppositeEndCat := by
  let _ := IsLocallyFinite.toAbelian k M.carrier
  have := IsFiniteAbelian.enoughProjectives (k := k) (C := M.carrier)
  obtain ⟨m₀, h₀, h₀'⟩ := exists_projective_detecting_isZero
    (IsLocallyFinite.hasFiniteLength (k := k) (C := M.carrier))
    (IsFiniteAbelian.finite_simples (k := k) (C := M.carrier))
  let V := M.evalAt m₀
  have : V.Additive := ⟨rfl⟩
  have : V.Linear k := ⟨fun _ _ => rfl⟩
  have (m₁ : M.carrier) : HasInitial (StructuredArrow m₁ V) := by
    obtain ⟨x₀, u, -, hu⟩ := exists_free_bimoduleFunctor M.leftAction_bilinear
      M.rightAction_bilinear C.rigid D.rigid m₀ m₁
    choose g hg using fun Y : StructuredArrow m₁ V => (hu Y.right).2 Y.hom
    exact IsInitial.hasInitial (X := StructuredArrow.mk (S := m₁) (T := V) (Y := x₀) u)
      (IsInitial.ofUniqueHom (fun Y => StructuredArrow.homMk (g Y) (hg Y)) fun Y f =>
        StructuredArrow.hom_ext _ _ ((hu Y.right).1 ((StructuredArrow.w f).trans (hg Y).symm)))
  have : V.IsRightAdjoint := isRightAdjointOfStructuredArrowInitials V
  have : V.ReflectsIsomorphisms := ⟨fun {F G} f hf => by
    obtain ⟨_, _, _⟩ := F.isRightExactLinear
    obtain ⟨_, _, _⟩ := G.isRightExactLinear
    have : IsIso (f.1.app m₀) := hf
    exact BimoduleFunctor.isIso_of_isIso_val f (isIso_of_isIso_app_projective f.1 k
      (IsLocallyFinite.finite_hom (k := k)) h₀')⟩
  have : HasCokernels M.oppositeEndCat := ⟨fun f =>
    have ⟨_, _, _, ⟨h⟩, _⟩ := BimoduleCokernel.exists_cokernel f
    ⟨⟨_, h⟩⟩⟩
  have {F G : M.oppositeEndCat} (f : F ⟶ G) : PreservesColimit (parallelPair f 0) V := by
    obtain ⟨Q, p, w, ⟨h⟩, h'⟩ := BimoduleCokernel.exists_cokernel f
    obtain ⟨w', ⟨h''⟩⟩ := h' m₀
    exact preservesColimit_of_preserves_colimit_cocone h
      ((CokernelCofork.isColimitMapCoconeEquiv _ V).2 h'')
  exact IsFiniteAbelian.of_conservative k V

/-- **Finiteness of the bimodule endofunctors.** The bimodule endofunctors of a finite bimodule
category form a finite abelian category. -/
theorem isFiniteAbelian_endCat : IsFiniteAbelian k M.endCat := by
  have := M.isFiniteAbelian_oppositeEndCat
  let e : M.oppositeEndCat ≌ M.endCat := MonoidalOpposite.mopEquiv M.oppositeEndCat.carrier
  have : e.functor.Additive := ⟨rfl⟩
  have : e.functor.Linear k := ⟨fun _ _ => rfl⟩
  exact IsFiniteAbelian.of_equivalence k e

end TensorCat.FinBimodCat
