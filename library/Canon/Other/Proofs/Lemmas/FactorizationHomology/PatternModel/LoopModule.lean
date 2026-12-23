import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternMoverImage
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.Pattern.ObjectOfLoops

/-!
# The module of a cocone on the surface of a gluing pattern

Every cocone of modules on the surface of a gluing pattern has, at the front disc, loops round the
handles which obey the relations of the pattern. When a cocone of free modules moves the first of
two factors round the handles by the jumps, every such cocone is, at the front disc and compatibly
with the loops, that of the maps out into a module over the algebra of the pattern.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.GluingPattern.exists_module_discFrontLoop`
-/

open CategoryTheory Limits MonoidalCategory Opposite

noncomputable section

namespace Canon.GluingPattern

universe w v u

attribute [local instance] ModuleActions.linearOpposite

variable {k : Type w} [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [IsLocallyFinitelyPresentable.{v} A]
  [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {n : ℕ} {P : GluingPattern n} {F : CoendAlgebra A} {a : Mon A} {e : Fin n → (F.toMon ⟶ a)}

/-- Cocones of modules on the surface are, at the front disc, the maps out into modules over the
algebra of the pattern, compatibly with the loops round the handles. -/
theorem exists_module_discFrontLoop
    (hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
    (ha : IsPatternAlgebra P F a e) {σ : DiscCocone k A (actionMonad a A).Algebra P.orientation}
    (φ : σ.oneDisc P.frontDisc ≅ freeModule a)
    (hJ : ∀ i x y, σ.loopMap (P.discFrontLoop i) x y ≫ φ.hom.app (x ⊗ y) =
      φ.hom.app (x ⊗ y) ≫ freeJumpLoop a
        (fun x => freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x)) x y)
    {τ : DiscCocone k A (ModuleCat.{v} k)ᵒᵖ P.orientation} {N : A}
    (ψ : τ.oneDisc P.frontDisc ≅ (linearYonedaOp k A).obj (op N)) :
    ∃ (m : (actionMonad a A).Algebra)
      (η : (σ.postcomp ((linearYonedaOp k _).obj (op m))).oneDisc P.frontDisc ≅
        τ.oneDisc P.frontDisc),
      ∀ i x y, η.hom.app (x ⊗ y) ≫ τ.loopMap (P.discFrontLoop i) x y =
        (σ.postcomp ((linearYonedaOp k _).obj (op m))).loopMap (P.discFrontLoop i) x y ≫
          η.hom.app (x ⊗ y) :=
  DiscCocone.exists_module_of_loops hd φ P.discFrontLoop ha hJ ψ
    (fun i => DiscCocone.loopOperation_unit ψ (P.map_drop_discFrontLoop i))
    (fun i => DiscCocone.loopOperation_tensor ψ (P.isFrontLoop_discFrontLoop i)
      (P.map_pair_discFrontLoop i))
    (fun i j h => DiscCocone.loopOperation_unlinked ψ (P.isFrontLoop_discFrontLoop i)
      (P.isFrontLoop_discFrontLoop j) (P.tripleFrontLoop_unlinked P.readClass_loopTurn h))
    (fun i j h => DiscCocone.loopOperation_nested ψ (P.isFrontLoop_discFrontLoop i)
      (P.isFrontLoop_discFrontLoop j) (P.tripleFrontLoop_nested P.readClass_loopTurn h))
    fun i j h => DiscCocone.loopOperation_linked ψ (P.isFrontLoop_discFrontLoop i)
      (P.isFrontLoop_discFrontLoop j) (P.tripleFrontLoop_linked P.readClass_loopTurn h)

end Canon.GluingPattern

end
