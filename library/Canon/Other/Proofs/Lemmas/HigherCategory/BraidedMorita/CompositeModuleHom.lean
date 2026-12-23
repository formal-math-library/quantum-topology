import Canon.Other.Proofs.HigherCategory.BraidedMorita.AlgebraComposition
import Canon.Other.Proofs.Lemmas.Category.BalancedDeligneKelly.Extension
import Canon.Other.Proofs.Lemmas.Category.CocontinuousLinear
import Canon.Other.Proofs.Lemmas.Category.CocontinuousModuleFunctor.Basic

/-!
# Transformations of module functors over a composite of central algebras

A transformation between cocontinuous module functors over a composite of central algebras
commutes with all lineators as soon as it commutes with those at the images of pairs, since these
generate the composite.

See more: Brochier, Jordan, Snyder, *On dualizability of braided tensor categories*,
Definition-Proposition 3.6.
-/

open CategoryTheory MonoidalCategory MonoidalLeftAction
open Functor.LaxLeftLinear

namespace Canon

universe w v u

variable {k : Type w} [CommRing k] {A B E : BraidedTensorCat.{w, v, u} k}
  {C : CentralAlgebra A B} {D : CentralAlgebra B E} {T : CentralAlgebra A E}
  (γ : CentralAlgebraComposition C D T)
  {M : Type u} [Category.{v} M] [Preadditive M] [Linear k M] [MonoidalLeftAction T.carrier M]
  {L : Type u} [Category.{v} L] [Preadditive L] [Linear k L] [IsLocallyPresentable.{v} L]
  [MonoidalLeftAction T.carrier L]

include γ in
/-- A transformation of cocontinuous module functors that commutes with the lineators at images
of pairs commutes with all of them. -/
theorem CentralAlgebraComposition.comm_μₗ_of_proj
    (hM : ∀ m : M, IsCocontinuousLinear k (MonoidalLeftAction.actionRight T.carrier m))
    (hL : ∀ l : L, IsCocontinuousLinear k (MonoidalLeftAction.actionRight T.carrier l))
    (F F' : CocontinuousModuleFunctor k T.carrier M L)
    (φ : F.obj.functor ⟶ F'.obj.functor)
    (h : ∀ (p : C.carrier × D.carrier) (m : M),
      μₗ F.obj.functor (γ.proj.obj p) m ≫ φ.app (γ.proj.obj p ⊙ₗ m) =
        γ.proj.obj p ⊴ₗ φ.app m ≫ μₗ F'.obj.functor (γ.proj.obj p) m)
    (q : T.carrier) (m : M) :
    μₗ F.obj.functor q m ≫ φ.app (q ⊙ₗ m) = q ⊴ₗ φ.app m ≫ μₗ F'.obj.functor q m :=
  letI := restrictRightAction C.rightFunctor C.carrier
  letI := restrictLeftAction D.leftFunctor D.carrier
  γ.universal.hom_ext (F := MonoidalLeftAction.actionRight T.carrier (F.obj.functor.obj m))
    (G := MonoidalLeftAction.actionRight T.carrier m ⋙ F'.obj.functor)
    (hL _) ((hM m).comp F'.isCocontinuousLinear)
    (fun q ↦ μₗ F.obj.functor q m ≫ φ.app (q ⊙ₗ m))
    (fun q ↦ q ⊴ₗ φ.app m ≫ μₗ F'.obj.functor q m)
    (fun u ↦ (μₗ_naturality_left_assoc F.obj.functor u m _).trans
      ((congrArg (_ ≫ ·) (φ.naturality (u ⊵ₗ m))).trans (Category.assoc _ _ _).symm))
    (fun u ↦ (action_exchange_assoc u (φ.app m) _).symm.trans
      ((congrArg (_ ≫ ·) (μₗ_naturality_left F'.obj.functor u m)).trans
        (Category.assoc _ _ _).symm))
    (fun c d ↦ h (c, d) m) q

omit [IsLocallyPresentable.{v} L] in
/-- Commuting with the lineators passes along isomorphisms of the acting object. -/
theorem comm_μₗ_of_iso {F F' : CocontinuousModuleFunctor k T.carrier M L}
    (φ : F.obj.functor ⟶ F'.obj.functor) {q q' : T.carrier} (e : q ≅ q') {m : M}
    (h : μₗ F.obj.functor q m ≫ φ.app (q ⊙ₗ m) = q ⊴ₗ φ.app m ≫ μₗ F'.obj.functor q m) :
    μₗ F.obj.functor q' m ≫ φ.app (q' ⊙ₗ m) = q' ⊴ₗ φ.app m ≫ μₗ F'.obj.functor q' m := by
  rw [← cancel_epi (e.hom ⊵ₗ F.obj.functor.obj m), μₗ_naturality_left_assoc, φ.naturality,
    reassoc_of% h, ← μₗ_naturality_left, action_exchange_assoc]

end Canon
