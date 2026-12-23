import Canon.Lemmas.SatakeTheory.RankOne.LanglandsSpectral.RK1.ClassifyingGm
import Canon.Lemmas.SatakeTheory.RankOne.LanglandsStatement.RankOne.PicardPoints.SectionMaps

/-!
# Sections along morphisms of the classifying stack of `𝔾ₘ`

A morphism of points of the classifying stack of line bundles carries global sections to global
sections, compatibly with composition.

Original citation: Laumon, Moret-Bailly, Champs algébriques.
See more: Stacks Project, Lemma 95.16.1, case X = B.

## Main definitions

* `LanglandsSpectral.CurveClasses.transportSection`: the carried section.
* `LanglandsSpectral.CurveClasses.trivialSection`: the unit of the trivial point.

## Main results

* `LanglandsSpectral.CurveClasses.transportSection_comp`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry Opposite DerivedGeometry
open SatakeTheory.RankOne.LanglandsSpectral.RK1 (classifyingGm classifyingGmPoints gmBundle)
open AlgebraicGeometry.Scheme.Modules (pullbackCompCongrIso pullbackSectionHom)
open scoped CategoryTheory.Bicategory

namespace SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

/-- The coherence of the classifying stack along an equal composite. -/
theorem classifyingStackGm_mapComp_eq {B : Scheme.{u}} {a b c : LocallyDiscrete (Over B)ᵒᵖ}
    {p : a ⟶ b} {q : b ⟶ c} {r : a ⟶ c} (h : r = p ≫ q)
    (e : q.as.unop.left ≫ p.as.unop.left = r.as.unop.left) (x : (classifyingStackGm B).obj a) :
    (eqToHom (congrArg (fun p => ((classifyingStackGm B).map p).toFunctor.obj x) h) ≫
      ((classifyingStackGm B).mapComp p q).hom.toNatTrans.app x).iso.hom.hom =
      (pullbackCompCongrIso e x.of.obj).inv := by
  subst h
  rw [eqToHom_refl, Category.id_comp]
  refine (LineBundleTensor.lineBundleStack_mapComp (Over.forget B) p q x).trans ?_
  obtain ⟨h', hm⟩ := LineBundleTensor.moduleInverseImage_mapComp (Over.forget B) p q x.of.obj
  exact hm.trans (Scheme.Modules.pullbackCompCongrIso_inv e x.of.obj).symm

/-- A global section carried along a map out of an inverse image. -/
def carriedSection {X Y : Scheme.{u}} (g : X ⟶ Y) {L : Y.Modules} {L' : X.Modules}
    (u : (Scheme.Modules.pullback g).obj L ⟶ L') (s : Γ(L, ⊤)) : Γ(L', ⊤) :=
  u.app ⊤ (pullbackSectionHom g L (show (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) s)

/-- Sections carried along a composite. -/
theorem carriedSection_comp {X Y Z : Scheme.{u}} {g₁ : X ⟶ Y} {g₂ : Y ⟶ Z} {g₃ : X ⟶ Z}
    (e : g₁ ≫ g₂ = g₃) {L : Z.Modules} {L' : Y.Modules} {L'' : X.Modules}
    {u₂ : (Scheme.Modules.pullback g₂).obj L ⟶ L'} {u₁ : (Scheme.Modules.pullback g₁).obj L' ⟶ L''}
    {w : (Scheme.Modules.pullback g₃).obj L ⟶ L''}
    (hw : w = (pullbackCompCongrIso e L).inv ≫ (Scheme.Modules.pullback g₁).map u₂ ≫ u₁)
    (s : Γ(L, ⊤)) : carriedSection g₃ w s = carriedSection g₁ u₁ (carriedSection g₂ u₂ s) :=
  Scheme.Modules.app_pullbackSection_of_eq e hw _ _ _ s

variable {k : CommRingCat.{u}}

/-- The map of spectra of a map of algebras. -/
abbrev specMap {R S : CommAlgCat.{u} k} (f : R ⟶ S) := ((algSpec k).map f.op).left

/-- Maps of spectra compose. -/
theorem specMap_comp {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T) :
    specMap g ≫ specMap f = specMap (f ≫ g) := by
  simp [specMap]

/-- The coherence of the classifying stack on algebras. -/
theorem classifyingGmPoints_mapComp {R S T : CommAlgCat.{u} k} (f : R ⟶ S) (g : S ⟶ T)
    (x : (classifyingGmPoints k).obj ⟨R⟩) :
    (((classifyingGmPoints k).mapComp f.toLoc g.toLoc).hom.toNatTrans.app x).iso.hom.hom =
      (pullbackCompCongrIso (specMap_comp f g) x.of.obj).inv := by
  have e : ((algSpec k).rightOp.map (f ≫ g)).toLoc =
      ((algSpec k).rightOp.map f).toLoc ≫ ((algSpec k).rightOp.map g).toLoc :=
    congrArg Quiver.Hom.toLoc ((algSpec k).rightOp.map_comp f g)
  exact (congrArg (fun t => t.iso.hom.hom) (Pseudofunctor.toPseudofunctor_comp_mapComp
    (algSpec k).rightOp (classifyingStackGm (Spec k)) f g e x)).trans
      (classifyingStackGm_mapComp_eq e (specMap_comp f g) x)

variable {a b c : (classifyingGm k).obj}

/-- A global section carried along a morphism of points of the classifying stack. -/
def transportSection (φ : a ⟶ b) (s : Γ((gmBundle a).1, ⊤)) : Γ((gmBundle b).1, ⊤) :=
  carriedSection (specMap φ.base) φ.fiber.iso.hom.hom s

/-- Inverse image in the classifying stack on modules. -/
theorem map_module {R S : CommAlgCat.{u} k} (f : R ⟶ S) {x y : (classifyingGmPoints k).obj ⟨R⟩}
    (u : x ⟶ y) :
    (((classifyingGmPoints k).map f.toLoc).toFunctor.map u).iso.hom.hom =
      (Scheme.Modules.pullback (specMap f)).map u.iso.hom.hom := rfl

/-- Composition in the fibres on modules. -/
theorem comp_module {R : CommAlgCat.{u} k} {x y z : (classifyingGmPoints k).obj ⟨R⟩} (u : x ⟶ y)
    (v : y ⟶ z) :
    (u ≫ v).iso.hom.hom = u.iso.hom.hom ≫ v.iso.hom.hom := rfl

/-- The map of modules of a composite of morphisms of points. -/
theorem hom_comp_module (φ : a ⟶ b) (ψ : b ⟶ c) :
    (φ ≫ ψ).fiber.iso.hom.hom =
      (pullbackCompCongrIso (specMap_comp φ.base ψ.base) a.fiber.of.obj).inv ≫
      (Scheme.Modules.pullback (specMap ψ.base)).map φ.fiber.iso.hom.hom ≫
        ψ.fiber.iso.hom.hom := by
  have e : (φ ≫ ψ).fiber =
      ((classifyingGmPoints k).mapComp φ.base.toLoc ψ.base.toLoc).hom.toNatTrans.app a.fiber ≫
      ((classifyingGmPoints k).map ψ.base.toLoc).toFunctor.map φ.fiber ≫ ψ.fiber := rfl
  rw [e, ← classifyingGmPoints_mapComp φ.base ψ.base a.fiber]
  refine (comp_module _ _).trans (congrArg (_ ≫ ·) ((comp_module _ _).trans ?_))
  exact congrArg (· ≫ _) (map_module _ _)

/-- **Carried sections compose.** -/
theorem transportSection_comp (φ : a ⟶ b) (ψ : b ⟶ c) (s : Γ((gmBundle a).1, ⊤)) :
    transportSection (φ ≫ ψ) s = transportSection ψ (transportSection φ s) :=
  carriedSection_comp (specMap_comp φ.base ψ.base) (L := a.fiber.of.obj)
    (L' := b.fiber.of.obj) (L'' := c.fiber.of.obj) (u₂ := φ.fiber.iso.hom.hom)
    (u₁ := ψ.fiber.iso.hom.hom) (hom_comp_module φ ψ) s

/-- The unit section of the trivial line bundle of the trivial point. -/
def trivialSection (R : CommAlgCat.{u} k) :
    Γ((gmBundle ((LanglandsSpectral.RK1.trivialPointGm k).obj R)).1, ⊤) :=
  pullbackSectionHom ((algSpec k).obj (op R)).hom (SheafOfModules.unit (Spec k).ringCatSheaf)
    (show (⊤ : Scheme.Opens _) ≤ _ ⁻¹ᵁ ⊤ from le_rfl) (1 : Γ(Spec k, ⊤))

/-- Carried sections are semilinear. -/
theorem carriedSection_smul {X Y : Scheme.{u}} (g : X ⟶ Y) {L : Y.Modules} {L' : X.Modules}
    (u : (Scheme.Modules.pullback g).obj L ⟶ L') (r : Γ(Y, ⊤)) (s : Γ(L, ⊤)) :
    carriedSection g u (r • s) =
      g.appLE ⊤ ⊤ (show (⊤ : X.Opens) ≤ g ⁻¹ᵁ ⊤ from le_rfl) r • carriedSection g u s :=
  (congrArg (u.app ⊤) (Scheme.Modules.pullbackSection_smul L _ r s)).trans (u.app_smul _ _)

end SatakeTheory.RankOne.LanglandsSpectral.CurveClasses

end
