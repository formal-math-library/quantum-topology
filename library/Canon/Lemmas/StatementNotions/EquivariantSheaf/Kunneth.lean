/-
The Künneth formula for derived external products of equivariant sheaves.
-/
import Canon.AlgebraicGeometry.EquivariantSheaf.DerivedTensor
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductColimit
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.ExternalProductSections
import Canon.Lemmas.AlgebraicGeometry.EquivariantSheaf.SingleExternal
import Canon.Lemmas.Algebra.Homology.MapBifunctorTransport
import Canon.Lemmas.Homology.KunnethField

/-!
# The Künneth formula for derived external products

On every open the sections of the cohomology of `A ⊠ B` in degree `n` are the direct sum, over
`p + q = n`, of the tensor products of the sections of the cohomology of `A` in degree `p` and of
`B` in degree `q`.

## Main definitions and results

* `FurtherTheory.EquivariantSheaf.sectionsOver`: the sections on an open, of all weights.
* `FurtherTheory.EquivariantSheaf.nonempty_sections_homology_derivedExternalProduct`
-/

open CategoryTheory Limits ComplexShape TensorProduct DirectSum
open AlgebraicGeometry AlgebraicGeometry.GradedRingDiagram

noncomputable section

namespace FurtherTheory.EquivariantSheaf

variable {P Q : Type} [Preorder P] [Preorder Q] {X : GradedRingDiagram P}
  {Y : GradedRingDiagram Q}

/-- The sections on an open, of all weights, as a vector space. -/
def sectionsOver (U : P) : X.Modules ⥤ ModuleCat.{0} ℂ where
  obj M := ModuleCat.of ℂ (Tot M U)
  map φ := ModuleCat.ofHom (totMapLin U φ)
  map_id M := ModuleCat.hom_ext <| LinearMap.ext fun (y : Tot M U) =>
    DirectSum.ext_component ℂ fun d => totMapLin_apply (𝟙 M) y d
  map_comp {M N L} φ ψ := ModuleCat.hom_ext <| LinearMap.ext fun (y : Tot M U) =>
    DirectSum.ext_component ℂ fun d => by
      show totMapLin U (φ ≫ ψ) y d = totMapLin U ψ (totMapLin U φ y) d
      rw [totMapLin_apply, totMapLin_apply, totMapLin_apply]
      rfl

instance (U : P) : (sectionsOver (X := X) U).Additive where
  map_add {M N φ ψ} := ModuleCat.hom_ext <| LinearMap.ext fun (y : Tot M U) =>
    DirectSum.ext_component ℂ fun d => by
      show totMapLin U (φ + ψ) y d = (totMapLin U φ y + totMapLin U ψ y) d
      rw [DirectSum.add_apply, totMapLin_apply, totMapLin_apply, totMapLin_apply]
      rfl

instance (U : P) : (sectionsOver (X := X) U).PreservesHomology :=
  Functor.preservesHomology_of_map_exact _ fun _ hS =>
    (ShortComplex.moduleCat_exact_iff _).2 fun y hy => (External.exact_totMapLin hS U y).1 hy

section Coproducts

variable {J : Type} {K : Discrete J ⥤ X.Modules} {c : Cocone K} {U : P}
  (hc : ∀ B : X.Site, IsColimit ((CategoryTheory.Linear.RightModule.valueAt ℂ B).mapCocone c))
  (s : Cocone (K ⋙ sectionsOver U))

/-- A leg of a cocone on the sections. -/
def sectionsLeg (b : Discrete J) : Tot (K.obj b) U →ₗ[ℂ] s.pt :=
  (s.ι.app b).hom

/-- A cocone on the sections, on the part of one weight. -/
def weightCocone (d : ℤ) :
    Cocone (K ⋙ CategoryTheory.Linear.RightModule.valueAt ℂ (⟨U, d⟩ : X.Site)) where
  pt := s.pt
  ι := Discrete.natTrans fun b => ModuleCat.ofHom (sectionsLeg s b ∘ₗ totOf (K.obj b) U d)

/-- The map from the sections of one weight of a direct sum. -/
def sectionsDescPart (d : ℤ) : c.pt.obj.obj (⟨U, d⟩ : X.Site) →ₗ[ℂ] s.pt :=
  ((hc ⟨U, d⟩).desc (weightCocone s d)).hom

/-- The map from the sections of a direct sum. -/
def sectionsDesc : Tot c.pt U →ₗ[ℂ] s.pt :=
  DirectSum.toModule ℂ ℤ _ (sectionsDescPart hc s)

theorem sectionsDesc_totOf (d : ℤ) (x : c.pt.obj.obj (⟨U, d⟩ : X.Site)) :
    sectionsDesc hc s (totOf c.pt U d x) = sectionsDescPart hc s d x :=
  DirectSum.toModule_lof ..

/-- The sections of a direct sum are the direct sum of the sections. -/
def isColimitSections : IsColimit ((sectionsOver U).mapCocone c) where
  desc s := ModuleCat.ofHom (sectionsDesc hc s)
  fac s b := ModuleCat.hom_ext <| DirectSum.linearMap_ext ℂ fun d => LinearMap.ext fun x => by
    refine (congrArg (sectionsDesc hc s) (totMapLin_totOf (c.ι.app b) d x)).trans
      ((sectionsDesc_totOf hc s d _).trans ?_)
    exact ConcreteCategory.congr_hom ((hc ⟨U, d⟩).fac (weightCocone s d) b) x
  uniq s m hm := ModuleCat.hom_ext <| DirectSum.linearMap_ext ℂ fun d => LinearMap.ext fun x => by
    refine Eq.trans ?_ (sectionsDesc_totOf hc s d x).symm
    refine ConcreteCategory.congr_hom ((hc ⟨U, d⟩).uniq (weightCocone s d)
      (ModuleCat.ofHom (m.hom ∘ₗ totOf c.pt U d)) fun b => ModuleCat.hom_ext <|
        LinearMap.ext fun x => ?_) x
    refine Eq.trans ?_ (ConcreteCategory.congr_hom (hm b) (totOf (K.obj b) U d x))
    exact congrArg m.hom (totMapLin_totOf (c.ι.app b) d x).symm

end Coproducts

instance (J : Type) (U : P) : PreservesColimitsOfShape (Discrete J) (sectionsOver (X := X) U) where
  preservesColimit := ⟨fun hc => ⟨isColimitSections fun _ => isColimitOfPreserves _ hc⟩⟩

/-- **The sections of an external product are the tensor products of the sections.** -/
def sectionsOverExternalProductIso (U : P × Q) :
    sectionsOver (X := X) U.1 ⋙ MonoidalCategory.curriedTensor (ModuleCat.{0} ℂ) ⋙
        (Functor.whiskeringLeft _ _ _).obj (sectionsOver (X := Y) U.2) ≅
      externalProduct X Y ⋙ (Functor.whiskeringRight _ _ _).obj (sectionsOver U) :=
  NatIso.ofComponents
    (fun M => NatIso.ofComponents
      (fun N => (External.totEquivPairTot M N U).symm.toModuleIso)
      fun {_ N'} ψ => ModuleCat.hom_ext <| TensorProduct.ext' fun x y =>
        (((External.totMapLin_map_sectionTmul (𝟙 M) ψ U x y).trans
          (congrArg (fun t => External.sectionTmul M N' U t (totMapLin U.2 ψ y))
            (LinearMap.congr_fun (External.totMapLin_id M U.1) x)))).symm)
    fun {_ M'} φ => NatTrans.ext <| funext fun N => ModuleCat.hom_ext <|
      TensorProduct.ext' fun x y => (((External.totMapLin_map_sectionTmul φ (𝟙 N) U x y).trans
          (congrArg (fun t => External.sectionTmul M' N U (totMapLin U.1 φ x) t)
            (LinearMap.congr_fun (External.totMapLin_id N U.2) y)))).symm

/-- The complex of sections of a total external product is the tensor product of the complexes of
sections. -/
def sectionsExternalTotalIso (K : CochainComplex X.Modules ℤ) (L : CochainComplex Y.Modules ℤ)
    (U : P × Q) :
    HomologicalComplex.tensorObj
        (((sectionsOver U.1).mapHomologicalComplex (up ℤ)).obj K)
        (((sectionsOver U.2).mapHomologicalComplex (up ℤ)).obj L) ≅
      ((sectionsOver U).mapHomologicalComplex (up ℤ)).obj (((externalTotal X Y).obj K).obj L) :=
  ((Functor.mapBifunctorTotalTransportIso (sectionsOverExternalProductIso U)).app K).app L

/-- The cohomology of the sections is the sections of the cohomology. -/
def homologySectionsIso (K : CochainComplex X.Modules ℤ) (U : P) (n : ℤ) :
    (((sectionsOver U).mapHomologicalComplex (up ℤ)).obj K).homology n ≅
      (sectionsOver U).obj (K.homology n) :=
  (K.sc n).mapHomologyIso (sectionsOver U)

/-- The Künneth formula for complexes, on sections. -/
def kunnethSectionsEquiv (K : CochainComplex X.Modules ℤ) (L : CochainComplex Y.Modules ℤ)
    (U : P × Q) (n : ℤ) :
    (⨁ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
        Tot (K.homology pq.1.1) U.1 ⊗[ℂ] Tot (L.homology pq.1.2) U.2) ≃ₗ[ℂ]
      Tot ((((externalTotal X Y).obj K).obj L).homology n) U :=
  (DFinsupp.mapRange.linearEquiv fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} =>
      TensorProduct.congr (homologySectionsIso K U.1 pq.1.1).symm.toLinearEquiv
        (homologySectionsIso L U.2 pq.1.2).symm.toLinearEquiv) ≪≫ₗ
    LinearEquiv.ofBijective _ (CochainComplex.bijective_kunnethMap
      (((sectionsOver U.1).mapHomologicalComplex (up ℤ)).obj K)
      (((sectionsOver U.2).mapHomologicalComplex (up ℤ)).obj L) n) ≪≫ₗ
    ((HomologicalComplex.homologyMapIso (sectionsExternalTotalIso K L U) n) ≪≫
      homologySectionsIso _ U n).toLinearEquiv

/-- **The Künneth formula**: on every open the cohomology of `A ⊠ B` in degree `n` is the direct
sum over `p + q = n` of the tensor products of the cohomology of `A` in degree `p` and of `B` in
degree `q`. -/
theorem nonempty_sections_homology_derivedExternalProduct (A : DerivedCategory X.Modules)
    (B : DerivedCategory Y.Modules) (U : P × Q) (n : ℤ) :
    Nonempty ((⨁ pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n},
        Tot ((DerivedCategory.homologyFunctor X.Modules pq.1.1).obj A) U.1 ⊗[ℂ]
          Tot ((DerivedCategory.homologyFunctor Y.Modules pq.1.2).obj B) U.2) ≃ₗ[ℂ]
      Tot ((DerivedCategory.homologyFunctor (X.prod Y).Modules n).obj
        (((derivedExternalProduct X Y).obj A).obj B)) U) := by
  let K := DerivedCategory.Q.objPreimage A
  let L := DerivedCategory.Q.objPreimage B
  let a : DerivedCategory.Q.obj K ≅ A := DerivedCategory.Q.objObjPreimageIso A
  let b : DerivedCategory.Q.obj L ≅ B := DerivedCategory.Q.objObjPreimageIso B
  let e : (DerivedCategory.homologyFunctor (X.prod Y).Modules n).obj
        (((derivedExternalProduct X Y).obj A).obj B) ≅
      (((externalTotal X Y).obj K).obj L).homology n :=
    (DerivedCategory.homologyFunctor (X.prod Y).Modules n).mapIso
        (((derivedExternalProduct X Y).mapIso a.symm).app B ≪≫
          ((derivedExternalProduct X Y).obj (DerivedCategory.Q.obj K)).mapIso b.symm ≪≫
          (derivedExternalProductFlipIso X L).app K) ≪≫
      (DerivedCategory.homologyFunctorFactors (X.prod Y).Modules n).app _
  exact ⟨(DFinsupp.mapRange.linearEquiv fun pq : {pq : ℤ × ℤ // pq.1 + pq.2 = n} =>
      TensorProduct.congr
        ((sectionsOver U.1).mapIso ((DerivedCategory.homologyFunctor _ _).mapIso a.symm ≪≫
          (DerivedCategory.homologyFunctorFactors _ _).app K)).toLinearEquiv
        ((sectionsOver U.2).mapIso ((DerivedCategory.homologyFunctor _ _).mapIso b.symm ≪≫
          (DerivedCategory.homologyFunctorFactors _ _).app L)).toLinearEquiv) ≪≫ₗ
    kunnethSectionsEquiv K L U n ≪≫ₗ ((sectionsOver U).mapIso e.symm).toLinearEquiv⟩

end FurtherTheory.EquivariantSheaf

end
