import Canon.Lemmas.ClassicalLanglands.DModule.QuasicoherentExt
import Canon.Lemmas.LanglandsSatake.Fibre.KunnethFree
import Canon.Lemmas.LanglandsSatake.Kunneth.ProductChart
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Curve.OperatorExtension
import Canon.Lemmas.SatakeTheory.Existence.CrystalProducts.ExternalDModule

/-!
# Differential operators on a product

On a product of smooth schemes the differential operators, as a D-module, are the external product
of those on the factors: near every point the monomials in the derivations of a product frame are
the products of the monomials on the factors.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_external_operatorModule`
-/

universe u

open CategoryTheory Limits AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsSatake
  SheafOfModules
open scoped TensorProduct

noncomputable section

namespace SatakeTheory.CoarseFunctor

attribute [local instance] sectionsAlgebra stalkFunctionModule

variable {k : Type u} [Field k] [CharZero k]

/-- For a pairing with the stalks of an external product, the product of free modules on opens
whose product is the whole space is free there. -/
theorem isIso_freePairingHom_of_forall_mem {X Y Z : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] {p : Z ⟶ X} {q : Z ⟶ Y} (H : IsPullback p.left q.left X.hom Y.hom)
    {U : X.left.Opens} {V : Y.left.Opens} (h : ∀ z : Z.left, z ∈ prodOpen p q U V)
    {E : SheafOfModules.{u} (differentialOperatorSheaf Z)}
    (φ : DModulePairing p q (freeOn (differentialOperatorSheaf X) U)
      (freeOn (differentialOperatorSheaf Y) V) E)
    (hT : ∀ z : Z.left,
      letI := (p.left.stalkMap z).hom.toAlgebra
      letI := (q.left.stalkMap z).hom.toAlgebra
      ∃ T : (Z.left.presheaf.stalk z ⊗[X.left.presheaf.stalk (p.left z)]
            ↑(TopCat.Presheaf.stalk
              (freeOn (differentialOperatorSheaf X) U).val.presheaf (p.left z)))
          ⊗[Z.left.presheaf.stalk z]
            (Z.left.presheaf.stalk z ⊗[Y.left.presheaf.stalk (q.left z)]
            ↑(TopCat.Presheaf.stalk
              (freeOn (differentialOperatorSheaf Y) V).val.presheaf (q.left z))) →ₗ[
          Z.left.presheaf.stalk z] ↑(TopCat.Presheaf.stalk E.val.presheaf z),
        Function.Bijective T ∧ ∀ a b, T ((1 ⊗ₜ a) ⊗ₜ (1 ⊗ₜ b)) = germPairing φ z a b) :
    IsIso (freePairingHom φ) := by
  refine isIso_of_stalkAb _ fun z => (ConcreteCategory.isIso_iff_bijective _).2 ?_
  let := (p.left.stalkMap z).hom.toAlgebra
  let := (q.left.stalkMap z).hom.toAlgebra
  obtain ⟨T, hTb, hT1⟩ := hT z
  change Function.Bijective (stalkLinearMap (freePairingHom φ) z)
  obtain ⟨U', hxU, hU, r, ⟨c⟩⟩ := exists_isAffineOpen_coordinateSystem X (p.left z)
  obtain ⟨V', hyV, hV, s, ⟨e⟩⟩ := exists_isAffineOpen_coordinateSystem Y (q.left z)
  have hW := isAffineOpen_prodOpen H hU hV
  let c' := prodCoordinates H hU hV c e
  have hz : z ∈ prodOpen p q U' V' := ⟨hxU, hyV⟩
  obtain ⟨bX, hbX⟩ := exists_frameBasis (stalkFrame X hU c hxU) (fun _ _ => rfl) _
    (bijective_smul_germ_freeOnSection (show p.left z ∈ U from (h z).1))
  obtain ⟨bY, hbY⟩ := exists_frameBasis (stalkFrame Y hV e hyV) (fun _ _ => rfl) _
    (bijective_smul_germ_freeOnSection (show q.left z ∈ V from (h z).2))
  obtain ⟨bZ, hbZ⟩ := exists_frameBasis (stalkFrame Z hW c' hz) (fun _ _ => rfl) _
    (bijective_smul_germ_freeOnSection (h z))
  refine bijective_of_basis bZ
    (((bX.baseChange (Z.left.presheaf.stalk z)).tensorProduct
      (bY.baseChange (Z.left.presheaf.stalk z))).map (LinearEquiv.ofBijective T hTb))
    (splitExponent r s).toEquiv _ fun γ => ?_
  rw [Module.Basis.map_apply, Module.Basis.tensorProduct_apply', Module.Basis.baseChange_apply,
    Module.Basis.baseChange_apply, LinearEquiv.ofBijective_apply, hT1, hbX, hbY, hbZ]
  refine (map_smul ((DerivedTensor.moduleStalk (differentialOperatorSheaf Z).obj z).map
    (freePairingHom φ).val).hom _ _).trans ?_
  refine Eq.trans ?_ (opMonomial_smul_germPairing φ hU hV hW c e c'
    (prodCoordinates_coord H hU hV c e) hxU hyV γ _ _)
  refine congrArg (fun v : StalkModule Z E z => (stalkFrame Z hW c' hz).opMonomial γ • v) ?_
  refine (stalkLinearMap_germ (freePairingHom φ) (h z) _).trans ?_
  exact (congrArg (DerivedTensor.moduleGerm E.val _ z (h z)) (freePairingHom_app φ)).trans
    (germPairing_germ φ (h z).1 (h z).2 _ _).symm

variable (X Y : Over (Spec (CommRingCat.of k))) [Smooth X.hom] [Smooth Y.hom]

variable {X Y} in
/-- The external product of the free modules on the whole spaces is free on their product. -/
theorem isIso_freePairingHom_of_eq_top {U : X.left.Opens} {V : Y.left.Opens} (hU : U = ⊤)
    (hV : V = ⊤) :
    IsIso (freePairingHom (externalPairing X Y (freeOn (differentialOperatorSheaf X) U)
      (freeOn (differentialOperatorSheaf Y) V))) := by
  refine isIso_freePairingHom_of_forall_mem (isPullback_prod_left X Y)
    (fun z => ⟨hU ▸ trivial, hV ▸ trivial⟩) _ fun z => ?_
  let := ((prod.fst : X ⨯ Y ⟶ X).left.stalkMap z).hom.toAlgebra
  let := ((prod.snd : X ⨯ Y ⟶ Y).left.stalkMap z).hom.toAlgebra
  obtain ⟨T, hT, hTs, hT1⟩ := exists_boxStalkEquiv (M := freeOn (differentialOperatorSheaf X) U)
    (N := freeOn (differentialOperatorSheaf Y) V) z
  refine ⟨{ toFun := T, map_add' := map_add T, map_smul' := hTs }, hT, fun a b => ?_⟩
  obtain ⟨U', hzU, m, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (freeOn (differentialOperatorSheaf X) U).val.presheaf a
  obtain ⟨V', hzV, n, rfl⟩ := TopCat.Presheaf.exists_germ_eq
    (freeOn (differentialOperatorSheaf Y) V).val.presheaf b
  exact (hT1 hzU hzV m n).trans (germPairing_germ (externalPairing X Y
    (freeOn (differentialOperatorSheaf X) U) (freeOn (differentialOperatorSheaf Y) V))
    hzU hzV m n).symm

/-- **Differential operators on a product** are the external product of those on the factors. -/
theorem nonempty_external_operatorModule [Smooth (X ⨯ Y).hom] :
    Nonempty (((externalDModuleFunctor X Y).obj (operatorModule X)).obj (operatorModule Y) ≅
      operatorModule (X ⨯ Y)) := by
  obtain ⟨U, hU⟩ : ∃ U : X.left.Opens, U = ⊤ := ⟨_, rfl⟩
  obtain ⟨V, hV⟩ : ∃ V : Y.left.Opens, V = ⊤ := ⟨_, rfl⟩
  have := isIso_freePairingHom_of_eq_top hU hV
  have hW : prodOpen (prod.fst : X ⨯ Y ⟶ X) (prod.snd : X ⨯ Y ⟶ Y) U V = ⊤ := by
    subst hU hV
    exact top_inf_eq _
  let a : freeOn (differentialOperatorSheaf X) U ≅ (operatorModule X).obj :=
    eqToIso (congrArg (freeOn _) hU) ≪≫ freeOnTopIso
  let b : freeOn (differentialOperatorSheaf Y) V ≅ (operatorModule Y).obj :=
    eqToIso (congrArg (freeOn _) hV) ≪≫ freeOnTopIso
  exact ⟨ObjectProperty.isoMk _ ((((externalProduct X Y).mapIso a).app _ ≪≫
    ((externalProduct X Y).obj _).mapIso b).symm ≪≫ (asIso (freePairingHom (externalPairing X Y
      (freeOn (differentialOperatorSheaf X) U) (freeOn (differentialOperatorSheaf Y) V)))).symm ≪≫
    eqToIso (congrArg (freeOn _) hW) ≪≫ freeOnTopIso)⟩

end SatakeTheory.CoarseFunctor
