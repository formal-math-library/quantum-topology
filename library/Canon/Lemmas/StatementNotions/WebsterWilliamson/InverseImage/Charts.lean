import Canon.Lemmas.StatementNotions.WebsterWilliamson.InverseImage.System
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Site.DirectImage
import Canon.Lemmas.StatementNotions.WebsterWilliamson.Transport.OpenUnits
import Canon.StatementNotions.WebsterWilliamson.WeilSystemLinear

/-!
# Smooth inverse images of Weil sheaves, on charts and as systems

The inverse image of a Weil sheaf under a smooth map of quotient stacks does not depend on whether
Weil sheaves are sheaves on the charts or projective systems with a Frobenius isomorphism. So it is
exact, and it has both adjoints.

## Main definitions

* `WebsterWilliamson.inverseImageSystemIso F hφ R`
-/

open CategoryTheory Functor Limits

noncomputable section

namespace WebsterWilliamson

open QuotientStack LisseEtale
open Charts

variable {k : Type} [Field k] [Fintype k] {S T : QuotientStack k} {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {φ : Map S T} (hφ : φ.IsSmooth) {R : Type} [CommRing R]
  {p q : LisseEtale S F}

/-- A smooth scheme over the source gives the same chart of the target in two ways. -/
def imageChart (p : LisseEtale S F) (m : ℕ) :
    ((lisseMap F hφ).obj p).toChart m ⟶ (QuotientStack.chartMap hφ).obj (p.toChart m) :=
  .mk (p := ((lisseMap F hφ).obj p).toChart m) (q := (QuotientStack.chartMap hφ).obj (p.toChart m))
    (AlgHom.id k p.ring) 0 (fun _ ↦ rfl) 1 ((one_smul _ _).trans (mapPoint_id _).symm) le_rfl

instance (m : ℕ) : IsIso (imageChart hφ p m) := by
  have h₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have h₂ : (0 : ℤ) + 0 = 0 := rfl
  have h₃ : (mapGroup (AlgHom.id k p.ring) 1 : T.Group p.ring) * 1 = 1 := by rw [map_one, mul_one]
  let g : (QuotientStack.chartMap hφ).obj (p.toChart m) ⟶ ((lisseMap F hφ).obj p).toChart m :=
    .mk (p := (QuotientStack.chartMap hφ).obj (p.toChart m))
      (q := ((lisseMap F hφ).obj p).toChart m) (AlgHom.id k p.ring) 0 (fun _ ↦ rfl) 1
      ((one_smul _ _).trans (mapPoint_id _).symm) le_rfl
  exact ⟨g, Chart.Hom.ext h₁ h₂ h₃, Chart.Hom.ext h₁ h₂ h₃⟩

theorem imageChart_comp (f : p ⟶ q) {m n : ℕ} (h : m ≤ n) :
    imageChart hφ p m ≫ (QuotientStack.chartMap hφ).map (LisseEtale.chartMap f h) =
      LisseEtale.chartMap ((lisseMap F hφ).map f) h ≫ imageChart hφ q n := by
  have h₁ : (AlgHom.id k p.ring).comp f.algHom = f.algHom.comp (AlgHom.id k q.ring) := rfl
  have h₂ : (0 : ℤ) + 0 = 0 + 0 := rfl
  have h₃ : mapGroup (AlgHom.id k p.ring) (φ.onGroup _ f.translation) * 1 =
      mapGroup f.algHom 1 * φ.onGroup _ f.translation := by
    rw [mapGroup_id, map_one, mul_one, one_mul]
  exact Chart.Hom.ext h₁ h₂ h₃

theorem imageChart_comp_conj (p : LisseEtale S F) (m : ℕ) :
    imageChart hφ p m ≫ (QuotientStack.chartMap hφ).map (p.chartConj m) =
      ((lisseMap F hφ).obj p).chartConj m ≫
        imageChart hφ ((conj (Chart.frobenius k F).symm).obj p) m := by
  have h₁ : (AlgHom.id k p.ring).comp (AlgHom.id k p.ring) = AlgHom.id k p.ring := rfl
  have h₂ : (0 : ℤ) + 1 = 1 + 0 := rfl
  have h₃ : mapGroup (AlgHom.id k p.ring) (φ.onGroup p.ring 1) * 1 =
      mapGroup (AlgHom.id k p.ring) 1 * 1 := by rw [map_one]
  exact Chart.Hom.ext h₁ h₂ h₃

variable (M : WeilSheaf T F R)

theorem map_imageChart_comp (f : p ⟶ q) {m n : ℕ} (h : m ≤ n) :
    M.obj.map ((QuotientStack.chartMap hφ).map (LisseEtale.chartMap f h)).op ≫
        M.obj.map (imageChart hφ p m).op =
      M.obj.map (imageChart hφ q n).op ≫
        M.obj.map (LisseEtale.chartMap ((lisseMap F hφ).map f) h).op :=
  (M.obj.map_comp _ _).symm.trans ((congrArg (fun g ↦ M.obj.map g.op)
    (imageChart_comp hφ f h)).trans (M.obj.map_comp _ _))

theorem map_imageChart_comp_conj (p : LisseEtale S F) (m : ℕ) :
    M.obj.map ((QuotientStack.chartMap hφ).map (p.chartConj m)).op ≫
        M.obj.map (imageChart hφ p m).op =
      M.obj.map (imageChart hφ ((conj (Chart.frobenius k F).symm).obj p) m).op ≫
        M.obj.map (((lisseMap F hφ).obj p).chartConj m).op :=
  (M.obj.map_comp _ _).symm.trans ((congrArg (fun g ↦ M.obj.map g.op)
    (imageChart_comp_conj hφ p m)).trans (M.obj.map_comp _ _))

/-- The map between the two inverse images of a sheaf on the charts as a system. -/
def inverseImageMap :
    (QuotientStack.inverseImage hφ R ⋙ toSystem S F R).obj M ⟶
      (toSystem T F R ⋙ Weil.inverseImage F hφ R).obj M :=
  ObjectProperty.homMk
    { f :=
        { app m := ObjectProperty.homMk
            { app p := M.obj.map (imageChart hφ p.unop m.unop).op
              naturality _ _ f := map_imageChart_comp hφ M f.unop le_rfl }
          naturality m _ h := ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
            (map_imageChart_comp hφ M (𝟙 p.unop) h.unop.le).trans
              (congrArg (fun g ↦ M.obj.map (imageChart hφ p.unop m.unop).op ≫
                M.obj.map (LisseEtale.chartMap g h.unop.le).op)
                  ((lisseMap F hφ).map_id p.unop)))) }
      h := NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _ (NatTrans.ext (funext fun p ↦
        (congrArg (M.obj.map (imageChart hφ ((conj _).obj p.unop) m.unop).op ≫ ·)
          (Category.id_comp _)).trans (map_imageChart_comp_conj hφ M p.unop m.unop).symm))) }

instance : IsIso (inverseImageMap hφ M) :=
  isIso_of_isIso_app _ fun m p ↦ inferInstanceAs
    (IsIso (M.obj.map (imageChart hφ p.unop m.unop).op))

variable (F R)

/-- The inverse image of sheaves on the charts is the inverse image of systems. -/
def inverseImageSystemIso : QuotientStack.inverseImage hφ R ⋙ toSystem S F R ≅
    toSystem T F R ⋙ Weil.inverseImage F hφ R :=
  NatIso.ofComponents (fun M ↦ asIso (inverseImageMap hφ M)) fun α ↦ ObjectProperty.hom_ext _
    (Endofunctor.Algebra.Hom.ext (NatTrans.ext (funext fun m ↦ ObjectProperty.hom_ext _
      (NatTrans.ext (funext fun p ↦ (α.hom.naturality (imageChart hφ p.unop m.unop).op).symm)))))

instance : (QuotientStack.inverseImage (F := F) hφ R).IsLeftAdjoint := by
  have (q : (Chart T F)ᵒᵖ) : HasLimitsOfShape
      (StructuredArrow q (QuotientStack.chartMap (F := F) hφ).op) (ModuleCat.{0} R) :=
    hasLimitsOfShape_of_essentiallySmall.{0, 0} _ _
  exact ((QuotientStack.chartMap hφ).sheafAdjunctionCocontinuous (ModuleCat.{0} R)
    (etaleTopology S F) (etaleTopology T F)).isLeftAdjoint

instance : (QuotientStack.inverseImage (F := F) hφ R).IsRightAdjoint := by
  have (q : (Chart T F)ᵒᵖ) : HasColimitsOfShape
      (CostructuredArrow (QuotientStack.chartMap (F := F) hφ).op q) (ModuleCat.{0} R) :=
    hasColimitsOfShape_of_essentiallySmall.{0, 0} _ _
  exact ((QuotientStack.chartMap hφ).sheafAdjunctionContinuous (ModuleCat.{0} R)
    (etaleTopology S F) (etaleTopology T F)).isRightAdjoint

instance : (Weil.inverseImage F hφ R).IsLeftAdjoint :=
  have := isLeftAdjoint_of_iso (inverseImageSystemIso F hφ R)
  isLeftAdjoint_of_iso (F := (toSystem T F R).inv ⋙ toSystem T F R ⋙ Weil.inverseImage F hφ R)
    ((toSystem T F R).asEquivalence.invFunIdAssoc _)

instance : (Weil.inverseImage F hφ R).IsRightAdjoint :=
  have := isRightAdjoint_of_iso (inverseImageSystemIso F hφ R)
  isRightAdjoint_of_iso (F := (toSystem T F R).inv ⋙ toSystem T F R ⋙ Weil.inverseImage F hφ R)
    ((toSystem T F R).asEquivalence.invFunIdAssoc _)

instance : (Weil.inverseImage F hφ R).Additive where

instance : (Weil.inverseImage F hφ R).Linear R where

instance : PreservesFiniteLimits (Weil.inverseImage F hφ R) :=
  have := (Adjunction.ofIsRightAdjoint (Weil.inverseImage F hφ R)).rightAdjoint_preservesLimits
  inferInstance

instance : PreservesFiniteColimits (Weil.inverseImage F hφ R) :=
  have := (Adjunction.ofIsLeftAdjoint (Weil.inverseImage F hφ R)).leftAdjoint_preservesColimits
  inferInstance

end WebsterWilliamson
