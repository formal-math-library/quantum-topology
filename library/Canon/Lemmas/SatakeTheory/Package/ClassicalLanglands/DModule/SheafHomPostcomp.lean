import Canon.ClassicalLanglands.DModule.SheafHomComplex

/-!
# Functoriality of the sheaves of homomorphisms in the target

A map of the targets gives a natural map of the complexes of homomorphisms into them.  It is a
quasi-isomorphism when it is one between complexes with K-injective restrictions of scalars.

## Main results

* `ClassicalLanglands.SheafHomComplex.postcomp`: the natural map.
-/

noncomputable section

universe u v

open CategoryTheory Limits TopologicalSpace Opposite CochainComplex LanglandsStatement

namespace SatakePackage.ClassicalLanglands.SheafHomComplex

open _root_.ClassicalLanglands.SheafHomComplex

variable {T : TopCat.{u}} {R E S : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}
  {φ : R ⟶ E} {ψ : S ⟶ E}
  (hcomm : ∀ U r s, φ.hom.app U r * ψ.hom.app U s = ψ.hom.app U s * φ.hom.app U r)
  {I I' : CochainComplex (SheafOfModules.{u} E) ℤ} (g : I ⟶ I')

/-- A map of targets on the direct images from an open. -/
def targetMap (U : Opens T) : target φ I U ⟶ target φ I' U :=
  ((openDirectImage U).mapHomologicalComplex _).map
    (((SheafOfModules.restrictScalars.{u} φ).mapHomologicalComplex _).map g)

theorem targetMap_restrict {U U' : Opens T} (h : U' ≤ U) :
    targetRestrict φ I h ≫ targetMap g U' = targetMap g U ≫ targetRestrict φ I' h :=
  HomologicalComplex.hom_ext _ _ fun q => ((directImageRestrict h).naturality
    ((SheafOfModules.restrictScalars.{u} φ).map (g.f q))).symm

theorem targetMap_action (U : Opens T) (P : S.obj.obj (op U)) :
    targetAction hcomm I U P ≫ targetMap g U = targetMap g U ≫ targetAction hcomm I' U P :=
  HomologicalComplex.hom_ext _ _ fun q => SheafOfModules.hom_ext (PresheafOfModules.hom_ext
    fun W => ModuleCat.hom_ext (LinearMap.ext fun t =>
      ((g.f q).val.app (op (U ⊓ W.unop))).hom.map_smul
        (ψ.hom.app (op (U ⊓ W.unop)) (S.obj.map (homOfLE (inf_le_left : U ⊓ W.unop ≤ U)).op P))
        (show (I.X q).val.obj (op (U ⊓ W.unop)) from t)))

variable (K : CochainComplex (SheafOfModules.{u} R) ℤ)

/-- Composition after a map of targets, on cochains of degree `n`. -/
def postcompApp (n : ℤ) : cochainSheaf hcomm I K n ⟶ cochainSheaf hcomm I' K n :=
  ⟨PresheafOfModules.homMk
    { app := fun U => AddCommGrpCat.ofHom (AddMonoidHom.mk'
        (fun z : Sections I K n φ U.unop =>
          z.comp (HomComplex.Cochain.ofHom (targetMap g U.unop)) (add_zero n))
        fun z z' => HomComplex.Cochain.add_comp _ _ _ _)
      naturality := fun U V i => AddCommGrpCat.hom_ext (AddMonoidHom.ext
        fun z : Sections I K n φ U.unop => HomComplex.Cochain.ext _ _ fun p q hpq => by
          change ((z.comp (HomComplex.Cochain.ofHom (targetRestrict φ I i.unop.le))
              (add_zero n)).comp (HomComplex.Cochain.ofHom (targetMap g V.unop))
              (add_zero n)).v p q hpq =
            ((z.comp (HomComplex.Cochain.ofHom (targetMap g U.unop)) (add_zero n)).comp
              (HomComplex.Cochain.ofHom (targetRestrict φ I' i.unop.le)) (add_zero n)).v p q hpq
          simp only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
            Category.assoc, ← HomologicalComplex.comp_f, targetMap_restrict]) }
    fun U P (z : Sections I K n φ U.unop) => HomComplex.Cochain.ext _ _ fun p q hpq => by
      change ((z.comp (HomComplex.Cochain.ofHom (targetAction hcomm I U.unop P))
          (add_zero n)).comp (HomComplex.Cochain.ofHom (targetMap g U.unop))
          (add_zero n)).v p q hpq =
        ((z.comp (HomComplex.Cochain.ofHom (targetMap g U.unop)) (add_zero n)).comp
          (HomComplex.Cochain.ofHom (targetAction hcomm I' U.unop P)) (add_zero n)).v p q hpq
      simp only [HomComplex.Cochain.comp_zero_cochain_v, HomComplex.Cochain.ofHom_v,
        Category.assoc, ← HomologicalComplex.comp_f, targetMap_action]⟩

/-- Composition after a map of targets. -/
def postcompMap : complex hcomm I K ⟶ complex hcomm I' K where
  f n := postcompApp hcomm g K n
  comm' n m _ := SheafOfModules.hom_ext (PresheafOfModules.hom_ext fun U =>
    ModuleCat.hom_ext (LinearMap.ext fun z : Sections I K n φ U.unop =>
      HomComplex.δ_comp_ofHom z (targetMap g U.unop) m))

/-- A map of targets gives a natural map of the functors. -/
def postcomp : functor hcomm I ⟶ functor hcomm I' where
  app K := postcompMap hcomm g K.unop
  naturality K L f := HomologicalComplex.hom_ext _ _ fun n => SheafOfModules.hom_ext
    (PresheafOfModules.hom_ext fun U => ModuleCat.hom_ext (LinearMap.ext
      fun z : Sections I K.unop n φ U.unop =>
        HomComplex.Cochain.comp_assoc_of_third_is_zero_cochain (HomComplex.Cochain.ofHom f.unop) z
          (HomComplex.Cochain.ofHom (targetMap g U.unop)) (zero_add n)))

end SatakePackage.ClassicalLanglands.SheafHomComplex

end
