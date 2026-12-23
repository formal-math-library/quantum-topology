import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.FrontLoopExtension
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternModel.LoopModule
import Canon.Other.Proofs.Lemmas.FactorizationHomology.Universal.DiscModels.NormalForm

/-!
# Every cocone on the surface of a gluing pattern is that of a module

A cocone of modules on the surface of a gluing pattern is, at the front disc, the maps out into an
object, on which its loops round the handles give the algebra of the pattern an action. When a
cocone of free modules moves the first of two factors round the handles by the jumps, the cocone of
maps out of its values into that module is thus isomorphic to the given one.

See more: Ben-Zvi, Brochier, Jordan, *Integrating quantum groups over surfaces*, Section 5.2.

## Main results

* `Canon.GluingPattern.essSurj_homModel`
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
  {σ : DiscCocone k A (actionMonad a A).Algebra P.orientation}
  (φ : σ.oneDisc P.frontDisc ≅ freeModule a)

include φ in
/-- When the loops round the handles act on free modules by the jumps, every cocone on the surface
is that of the maps out of the values into a module. -/
theorem essSurj_homModel (hd : ∀ x : A, IsFinitelyPresentable.{v} x → Nonempty (HasLeftDual x))
    (ha : IsPatternAlgebra P F a e)
    (hJ : ∀ i x y, σ.loopMap (P.discFrontLoop i) x y ≫ φ.hom.app (x ⊗ y) =
      φ.hom.app (x ⊗ y) ≫ freeJumpLoop a
        (fun x => freeModuleValue a ((CoendAlgebra.jumpIso (e i) hd).hom.app x)) x y) :
    (DiscCocone.homModel k σ).EssSurj where
  mem_essImage Y := by
    have : IsLocallyPresentable.{v} A :=
      ⟨⟨Cardinal.aleph0, Cardinal.fact_isRegular_aleph0, inferInstance⟩⟩
    obtain ⟨N, ⟨ψ⟩⟩ := ModuleCocone.valueOne_mem_essImage k A P.frontDisc Y.unop
    obtain ⟨m, η, hη⟩ := exists_module_discFrontLoop hd ha φ hJ
      (τ := Y.unop.cocone) (N := N.unop) ψ.symm
    obtain ⟨f, -⟩ := exists_hom_of_frontLoop η hη
    exact ⟨m, ⟨f.toIso.op.symm⟩⟩

end Canon.GluingPattern

end
