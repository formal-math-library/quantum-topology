import Canon.Lemmas.ClassicalLanglands.DModule.OpenImmersion.Transfer
import Canon.Lemmas.LanglandsSatake.Exact.ProductSquares
import Canon.Lemmas.LanglandsStatement.ExtensionByZero.ChartComparison
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ParameterChange
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.InverseImage.PullbackComposition

/-!
# Restrictions along squares of open immersions and translations

Restrictions along open immersions compose, so those along the two sides of a commutative square,
for instance of the translation and of the inclusion of the invertible parameters, agree. The open
part of invertible parameters meets an affine open in a quasi-compact one.

## Main results

* `LanglandsSatake.nonempty_restrictDModules_comp_iso`: restrictions compose.
* `LanglandsSatake.isCompact_inf_opensRange_away`: the open part is quasi-compact on affines.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands DerivedGeometry

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

section

variable {k : Type u} [Field k] [CharZero k]

/-- Restrictions along open immersions compose. -/
theorem nonempty_restrictDModules_comp_iso {V W X Y : Over (Spec (CommRingCat.of k))}
    [Smooth V.hom] [Smooth W.hom] [Smooth X.hom] [Smooth Y.hom] (i : V ⟶ X) (j : X ⟶ Y)
    (i' : V ⟶ W) (j' : W ⟶ Y) [IsOpenImmersion i.left] [IsOpenImmersion j.left]
    [IsOpenImmersion i'.left] [IsOpenImmersion j'.left] (h : i ≫ j = i' ≫ j') :
    Nonempty (restrictDModules j ⋙ restrictDModules i ≅
      restrictDModules j' ⋙ restrictDModules i') :=
  ⟨(NatIso.hcomp (sheafTensorTransferIso j) (sheafTensorTransferIso i)).symm ≪≫
    transferPullbackCompIso i j ≪≫ transferPullbackCongr h ≪≫
        (transferPullbackCompIso i' j').symm ≪≫
      NatIso.hcomp (sheafTensorTransferIso j') (sheafTensorTransferIso i')⟩

end

variable {k : Type u} [Field k] {R : Type u} [CommRing R] [Algebra k R]

/-- The open part meets an affine open in a quasi-compact one. -/
theorem isCompact_inf_opensRange_away {R' : Type u} [CommRing R'] [Algebra k R'] [Algebra R R']
    [IsScalarTower k R R'] (X : Over (Spec (CommRingCat.of k)))
    [IsOpenImmersion (parameterChange (IsScalarTower.toAlgHom k R R') X).left]
    (U : (X ⨯ baseOver k R).left.Opens) (hU : IsAffineOpen U) :
    IsCompact ((U ⊓ (parameterChange (IsScalarTower.toAlgHom k R R') X).left.opensRange :
      (X ⨯ baseOver k R).left.Opens) : Set (X ⨯ baseOver k R).left) := by
  let b := baseMap k (IsScalarTower.toAlgHom k R R')
  let j := (parameterChange (IsScalarTower.toAlgHom k R R') X).left
  have : IsAffineHom b.left :=
    inferInstanceAs (IsAffineHom (Spec.map (CommRingCat.ofHom _)))
  have : IsAffineHom j :=
    MorphismProperty.of_isPullback (P := @IsAffineHom)
      ((isPullback_prod_map_id X b).map (Over.forget _)).flip ‹_›
  rw [inf_comm, ← j.image_preimage_eq_opensRange_inf]
  exact (hU.preimage j).isCompact.image j.continuous

end SatakePackage.LanglandsSatake

end
