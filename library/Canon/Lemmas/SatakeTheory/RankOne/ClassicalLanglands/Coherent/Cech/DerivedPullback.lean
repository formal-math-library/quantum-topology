import Canon.Lemmas.MicrolocalSheaf.Derived.ExactAdjunction
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Coherent.Cech.KFlatModel
import Mathlib.CategoryTheory.Functor.Derived.Adjunction

/-!
# The derived inverse image and its adjunction with the derived direct image

For a morphism `f : X ⟶ Y` to a separated scheme with a finite affine cover, the inverse image of
the K-flat replacement is the left derived functor of the inverse image on derived categories of
quasi-coherent modules; it agrees with the inverse image on K-flat complexes and is left adjoint
to the derived direct image, without flatness of `f`.
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory Limits TopologicalSpace Opposite

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The inverse image of a K-flat complex of quasi-coherent modules is K-flat. -/
lemma qcKFlat_pullback {K : CochainComplex (qcProp Y).FullSubcategory ℤ} (hK : qcKFlat Y K) :
    qcKFlat X (((qcPullback f).mapHomologicalComplex (.up ℤ)).obj K) :=
  isKFlatQuasicoherent_pullback f hK

/-- Inverse image preserves quasi-isomorphisms between K-flat complexes. -/
lemma quasiIso_qcPullback_map {K L : CochainComplex (qcProp Y).FullSubcategory ℤ} (φ : K ⟶ L)
    (hK : qcKFlat Y K) (hL : qcKFlat Y L) [QuasiIso φ] :
    QuasiIso (((qcPullback f).mapHomologicalComplex (.up ℤ)).map φ) :=
  have := (quasiIso_qc_iff φ).1 inferInstance
  (quasiIso_qc_iff _).2
    (quasiIso_pullback f hK hL (((qcProp Y).ι.mapHomologicalComplex (.up ℤ)).map φ) :)

variable [Y.IsSeparated] {κ : Type u} [LinearOrder κ] [Fintype κ] {V : κ → Y.Opens}
  (hV : ∀ i, IsAffineOpen (V i)) (hcov : ⨆ i, V i = ⊤)

include hcov in
/-- The inverse image of the map to the Čech complex of sections is a quasi-isomorphism. -/
lemma quasiIso_qcPullback_toSectionsReplacement
    (K : CochainComplex (qcProp Y).FullSubcategory ℤ) :
    QuasiIso (((qcPullback f).mapHomologicalComplex (.up ℤ)).map
      ((toSectionsReplacement hV).app K)) :=
  (quasiIso_qc_iff _).2
    (quasiIso_pullback_toCechSections hV f hcov ((toQuasicoherentTerms Y).obj K) :)

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
