import Canon.Other.Proofs.Lemmas.Category.PresentableLinearCategory.ModPresentable
import Canon.Other.Proofs.Lemmas.FactorizationHomology.GluingPatternSurface
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.AssocLaws
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.BraidingLaws
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.FusionNatural
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.Unit
import Canon.Other.Proofs.Lemmas.FactorizationHomology.PatternCocone.ValueLinear

/-!
# The cocone of a gluing pattern

For jumps which exchange, are multiplicative and fix the unit, the values of families of discs on
the surface of a gluing pattern are the values of a cocone in the modules over the algebra.

## Main definitions

* `Canon.GluingPattern.patternCocone`: the cocone.
-/

open CategoryTheory Limits MonoidalCategory

noncomputable section

namespace Canon.GluingPattern

universe w v u

variable (k : Type w) [CommRing k] {A : Type u} [Category.{v} A] [MonoidalCategory A]
  [BraidedCategory A] [BalancedBraided A] [Preadditive A] [Linear k A] [MonoidalPreadditive A]
  [MonoidalLinear k A] [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)]
  {a : Mon A} {n : ℕ} (P : GluingPattern n) {J : Fin n → (freeModule a ≅ freeModule a)}
  (hJ : P.JumpsExchange J) (hmul : ∀ p, ListedMove.IsMultiplicativeJump (J p))
  (hone : ∀ p, (J p).hom.app (𝟙_ A) = 𝟙 _)

omit [∀ X : A, PreservesColimitsOfSize.{v, v} (tensorLeft X)] in
/-- The spaces of families of discs on the surface of a pattern are path connected. -/
theorem pathConnectedSpace_patternDiscs (r : ℕ) :
    PathConnectedSpace (DiscEmbeddings P.orientation r) :=
  pathConnectedSpace_discEmbeddings (Set.eq_univ_of_forall P.mem_manifoldInterior) P.orientation r

/-- The cocone of a gluing pattern in the modules over the algebra: a family of discs has the value
of its shadow, a free module on the product of the labels in the order of positions. -/
def patternCocone : DiscCocone k A (actionMonad a A).Algebra P.orientation where
  value := P.patternDiscValue hJ
  relabel := P.patternRelabel hJ
  fuse := P.patternFuse (isFusionNatural hJ hmul)
  unit := P.patternUnit hJ hone
  preservesColimits e X i :=
    have : ∀ Y : A, PreservesColimitsOfSize.{v, v} (tensorRight Y) := fun Y =>
      preservesColimits_of_natIso (BraidedCategory.tensorLeftIsoTensorRight Y)
    preservesColimits_patternDiscValue hJ e X i
  additive e X i := additive_patternDiscValue hJ e X i
  linear e X i := linear_patternDiscValue hJ e X i k
  relabel_one := patternRelabel_one hJ
  relabel_mul := patternRelabel_mul hJ
  fuse_relabel τ e X :=
    have := P.pathConnectedSpace_patternDiscs
    fuse_relabel_of_isShortDiscMap hJ (isShortDiscMap_patternRelabel hJ)
      (fun _ _ hb X => isShortDiscMap_patternFuse hJ (isFusionNatural hJ hmul) hb X) τ e X
  unit_relabel := patternUnit_relabel hJ hone
  fuse_fuse e a' b' c' d' T :=
    have := P.pathConnectedSpace_patternDiscs
    fuse_fuse_of_isShortDiscMap hJ (isShortDiscMap_patternRelabel hJ)
      (fun _ _ hb X => isShortDiscMap_patternFuse hJ (isFusionNatural hJ hmul) hb X) e a' b' c' d' T
  unit_unit := patternUnit_unit hJ hone
  fuse_unit e a' b' T :=
    have := P.pathConnectedSpace_patternDiscs
    fuse_unit_of_isShortDiscMap hJ (isShortDiscMap_patternRelabel hJ)
      (fun _ _ hb X => isShortDiscMap_patternFuse hJ (isFusionNatural hJ hmul) hb X)
      (fun e _ _ X => isShortDiscMap_patternUnit hJ hone e X) e a' b' T
  fuse_assoc e a' b' c' T :=
    have := P.pathConnectedSpace_patternDiscs
    patternFuse_assoc hJ (isFusionNatural hJ hmul) e a' b' c' T
  fuse_unit_left e a' T :=
    have := P.pathConnectedSpace_patternDiscs
    patternFuse_unit_left hJ hone (isFusionNatural hJ hmul) e a' T
  fuse_unit_right e a' T :=
    have := P.pathConnectedSpace_patternDiscs
    patternFuse_unit_right hJ hone (isFusionNatural hJ hmul) e a' T
  fuse_braiding e a' b' T :=
    have := P.pathConnectedSpace_patternDiscs
    fuse_braiding_of_isShortDiscMap hJ (isShortDiscMap_patternRelabel hJ)
      (fun _ _ hb X => isShortDiscMap_patternFuse hJ (isFusionNatural hJ hmul) hb X) e a' b' T
  turn_twist e a' T :=
    have := P.pathConnectedSpace_patternDiscs
    turn_twist hJ e a' T

end Canon.GluingPattern

end
