import Canon.Lemmas.ClassicalLanglands.Coherent.Cech.DerivedPushforward
import Canon.Lemmas.SatakeTheory.RankOne.IntegerShape

/-!
# The derived direct image along an affine morphism

Along an affine morphism the direct image is exact on quasi-coherent modules, so it agrees with
the derived direct image on every complex.

## Main results

* `Scheme.Modules.quasiIso_map_pushforward_of_isAffineHom`
* `Scheme.Modules.isIso_derivedPushforwardUnit_app_of_isAffineHom`
-/

attribute [local instance 10000] SatakeTheory.RankOne.integerSemigroup
  SatakeTheory.RankOne.integerCancel

universe w w' u

open CategoryTheory TopologicalSpace Opposite Limits

noncomputable section

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme.Modules

variable {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] [IsAffineHom f]

/-- Direct image along an affine morphism preserves quasi-isomorphisms of complexes of
quasi-coherent modules. -/
theorem quasiIso_map_pushforward_of_isAffineHom
    {K L : CochainComplex (qcProp X).FullSubcategory ℤ} (φ : K ⟶ L) [QuasiIso φ] :
    QuasiIso (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map φ) := by
  refine quasiIso_of_affineSections (fun _ : Unit ↦ (⊤ : Y.Opens)) ciSup_const _ fun W hW _ ↦ ?_
  have := preservesHomology_affineSections (hW.preimage f)
  exact (inferInstance : QuasiIso (((affineSections (f ⁻¹ᵁ W)).mapHomologicalComplex (.up ℤ)).map
    φ))

variable {ι : Type} [LinearOrder ι] [Fintype ι] (U : ι → X.Opens)
  [∀ s : Finset ι, QuasiCompact (s.inf U).ι]
  (hUf : ∀ s : Finset ι, s.Nonempty → ∀ W : Y.Opens, IsAffineOpen W →
    IsAffineOpen (s.inf U ⊓ f ⁻¹ᵁ W))
  [HasDerivedCategory.{w} (qcProp X).FullSubcategory]
  [HasDerivedCategory.{w'} (qcProp Y).FullSubcategory]

/-- Along an affine morphism the direct image is the derived direct image. -/
theorem isIso_derivedPushforwardUnit_app_of_isAffineHom (hU : ⨆ i, U i = ⊤)
    (K : CochainComplex (qcProp X).FullSubcategory ℤ) :
    IsIso ((derivedPushforwardUnit f U hUf).app K) := by
  have := quasiIso_cechUnit_app U hU K
  have := quasiIso_map_pushforward_of_isAffineHom f ((cechUnit U).app K)
  have := isIso_derivedPushforwardUnit_app f U hUf K
  have h := (derivedPushforwardUnit f U hUf).naturality ((cechUnit U).app K)
  have : IsIso (((qcPushforward f).mapHomologicalComplex (.up ℤ) ⋙ DerivedCategory.Q).map
      ((cechUnit U).app K)) :=
    (inferInstance : IsIso (DerivedCategory.Q.map
      (((qcPushforward f).mapHomologicalComplex (.up ℤ)).map ((cechUnit U).app K))))
  have : IsIso ((derivedPushforwardUnit f U hUf).app K ≫
      (DerivedCategory.Q ⋙ derivedPushforward f U hUf).map ((cechUnit U).app K)) := by
    erw [← h]
    infer_instance
  have : IsIso ((DerivedCategory.Q ⋙ derivedPushforward f U hUf).map ((cechUnit U).app K)) :=
    (inferInstance : IsIso ((derivedPushforward f U hUf).map
      (DerivedCategory.Q.map ((cechUnit U).app K))))
  exact IsIso.of_isIso_comp_right _
    ((DerivedCategory.Q ⋙ derivedPushforward f U hUf).map ((cechUnit U).app K))

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme.Modules
