import Canon.Lemmas.ComparisonTheorems.TCPresentation.Duskin.ValueTransformations
import Canon.Lemmas.PrTensor.Proofs.PrOp2.ChartDiagrams
import Canon.Lemmas.PrTensor.Proofs.PrOp2.Readings

/-!
# Transformations of diagrams of charts

The transformations of diagrams of charts are transformations of their categories.  If a functor of
two variables has values in the charts, its 1-cells give transformations of diagrams of families,
and the spines read these as the transformations of the charts.

## Main definitions

* `PrTensor.PrOp2.Chart.pointsFunctor`: the transformations of the categories of charts.
* `PrTensor.PrOp2.Chart.valueTransIso`: the transformations of 1-cells are read as those of the
  charts.
-/

universe w w₁ v₁ u₁

noncomputable section

open CategoryTheory Bicategory Simplicial SSet Published2.DuskinNerve
open ComparisonTheorems.TCPresentation (CatDiagram CatTrans Diagrams valueComp valueComp_comp valueMap
  valueSquare valueTrans valuesAt)

namespace PrTensor.PrOp2.Chart

variable {k : Type w} [Field k] {K : SSet.{w + 2}}

section Points

variable {X Y : Diagrams K (Chart.{w} k)}

/-- The transformation of the categories that a transformation of diagrams of charts is. -/
def pointsTrans (σ : X ⟶ Y) : CatTrans (points X.as) (points Y.as) where
  app s := (σ.app s).functor
  naturality e := (functorIso (σ.naturality e)).symm
  naturality_comp {x y z e f g} t p := by
    have h : (σ.app z).functor.map ((X.as.comp t).hom.natTrans.app p) ≫
          (σ.naturality g).hom.natTrans.app p =
        𝟙 _ ≫ (σ.naturality f).hom.natTrans.app ((X.as.map e).functor.obj p) ≫ 𝟙 _ ≫
          (Y.as.map f).functor.map ((σ.naturality e).hom.natTrans.app p) ≫ 𝟙 _ ≫
            (Y.as.comp t).hom.natTrans.app ((σ.app x).functor.obj p) :=
      congrArg (fun α => NatTrans.app (Hom₂.natTrans α) p) (σ.naturality_comp t)
    exact eq_inv_comp_inv_comp ((Y.as.map f).functor.mapIso ((functorIso (σ.naturality e)).app p))
      ((functorIso (σ.naturality f)).app _) ((functorIso (σ.naturality g)).app p) h

/-- The categories of charts, on transformations of diagrams and their modifications. -/
def pointsFunctor : (X ⟶ Y) ⥤ CatTrans (points X.as) (points Y.as) where
  obj := pointsTrans
  map {σ τ} α :=
    { app := fun s => (α.app s).natTrans
      naturality := fun {x y} e p => by
        have h : (α.app y).natTrans.app ((X.as.map e).functor.obj p) ≫
              (τ.naturality e).hom.natTrans.app p =
            (σ.naturality e).hom.natTrans.app p ≫
              (Y.as.map e).functor.map ((α.app x).natTrans.app p) :=
          congrArg (fun β => NatTrans.app (Hom₂.natTrans β) p) (α.naturality e)
        exact comp_inv_eq_inv_comp ((functorIso (σ.naturality e)).app p)
          ((functorIso (τ.naturality e)).app p) h }
  map_id _ := rfl
  map_comp _ _ := rfl

end Points

variable {B : Type u₁} [Bicategory.{w₁, v₁} B] {C : Type (w + 2)} [Category.{0} C]
  (Φ : StrictlyUnitaryPseudofunctor (B × LocallyDiscrete C) (Chart.{w} k))

/-- The 2-cells between the values of composites are read as those between the charts. -/
theorem valueComp_hom_app {x y z : B} {f : x ⟶ y} {g : y ⟶ z} {h : x ⟶ z} (c : f ≫ g ≅ h)
    {p q r : C} {u : p ⟶ q} {v : q ⟶ r} {w : p ⟶ r} (e : u ≫ v = w)
    (a : (Φ.obj (x, ⟨p⟩)).carrier) :
    (valueComp (Φ.comp (realize k)) c e).hom.natTrans.app ((Φ.obj (x, ⟨p⟩)).spine.obj a) ≫
        (realization ((valueMap Φ x z w).obj h)).reading.hom.app a =
      (realization ((valueMap Φ y z v).obj g)).hom.functor.map
          ((realization ((valueMap Φ x y u).obj f)).reading.hom.app a) ≫
        (realization ((valueMap Φ y z v).obj g)).reading.hom.app
            (((valueMap Φ x y u).obj f).functor.obj a) ≫
          (Φ.obj (z, ⟨r⟩)).spine.map ((valueComp Φ c e).hom.natTrans.app a) := by
  have h₁ := realize₂_app (valueComp Φ c e).hom a
  have h₂ := realizeComp_inv_app ((valueMap Φ x y u).obj f) ((valueMap Φ y z v).obj g) a
  rw [valueComp_comp]
  refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₁).trans ?_)
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₂).trans (Category.assoc _ _ _))

/-- Two isomorphisms to one object that are read by the same morphism. -/
theorem comp_hom_comp_inv_eq {E F : Type*} [Category E] [Category F] (S : F ⥤ E) {x₁ x₂ x : E}
    {y₁ y₂ y : F} {l : x₁ ≅ x} {r : x₂ ≅ x} {l' : y₁ ≅ y} {r' : y₂ ≅ y} {ε : x ⟶ S.obj y}
    {p₁ : x₁ ⟶ S.obj y₁} {p₂ : x₂ ⟶ S.obj y₂} (h₁ : l.hom ≫ ε = p₁ ≫ S.map l'.hom)
    (h₂ : r.hom ≫ ε = p₂ ≫ S.map r'.hom) :
    p₂ ≫ S.map (r'.hom ≫ l'.inv) = (r.hom ≫ l.inv) ≫ p₁ := by
  have h₃ : ε ≫ S.map l'.inv = l.inv ≫ p₁ := by
    rw [Iso.eq_inv_comp, ← Category.assoc, h₁, Category.assoc, ← S.map_comp, Iso.hom_inv_id,
      S.map_id, Category.comp_id]
  rw [S.map_comp, ← Category.assoc, ← h₂, Category.assoc, h₃, Category.assoc]

/-- The squares of the values of a 1-cell are read as those of the charts. -/
theorem valueSquare_inv_app {x y : B} (f : x ⟶ y) {p q : C} (u : p ⟶ q)
    (a : (Φ.obj (x, ⟨p⟩)).carrier) :
    (realization ((valueMap Φ y y u).obj (𝟙 y))).hom.functor.map
          ((realization ((valueMap Φ x y (𝟙 p)).obj f)).reading.hom.app a) ≫
        (realization ((valueMap Φ y y u).obj (𝟙 y))).reading.hom.app
            (((valueMap Φ x y (𝟙 p)).obj f).functor.obj a) ≫
          (Φ.obj (y, ⟨q⟩)).spine.map ((valueSquare Φ f u).inv.natTrans.app a) =
      ((valueSquare (Φ.comp (realize k)) f u).inv.natTrans.app ((Φ.obj (x, ⟨p⟩)).spine.obj a) ≫
          (realization ((valueMap Φ x y (𝟙 q)).obj f)).hom.functor.map
            ((realization ((valueMap Φ x x u).obj (𝟙 x))).reading.hom.app a)) ≫
        (realization ((valueMap Φ x y (𝟙 q)).obj f)).reading.hom.app
          (((valueMap Φ x x u).obj (𝟙 x)).functor.obj a) := by
  have h₁ := valueComp_hom_app Φ (λ_ f) (Category.comp_id u) a
  have h₂ := valueComp_hom_app Φ (ρ_ f) (Category.id_comp u) a
  have h := comp_hom_comp_inv_eq (Φ.obj (y, ⟨q⟩)).spine
    (l := (natIso (valueComp (Φ.comp (realize k)) (λ_ f) (Category.comp_id u))).app
      ((Φ.obj (x, ⟨p⟩)).spine.obj a))
    (r := (natIso (valueComp (Φ.comp (realize k)) (ρ_ f) (Category.id_comp u))).app
      ((Φ.obj (x, ⟨p⟩)).spine.obj a))
    (l' := (functorIso (valueComp Φ (λ_ f) (Category.comp_id u))).app a)
    (r' := (functorIso (valueComp Φ (ρ_ f) (Category.id_comp u))).app a)
    (h₁.trans (Category.assoc _ _ _).symm) (h₂.trans (Category.assoc _ _ _).symm)
  exact (Category.assoc _ _ _).symm.trans (h.trans (Category.assoc _ _ _).symm)

variable (P : K ⟶ nerve C)

/-- The transformation of diagrams of families of a 1-cell is read as that of the charts. -/
def valueTransIso (x y : B) :
    valueTrans (Φ.comp (realize k)) P x y ⋙ readFunctor (valueSpines Φ P x) ≅
      valueTrans Φ P x y ⋙ pointsFunctor ⋙ CatTrans.postcomp (valueSpines Φ P y) :=
  NatIso.ofComponents (fun f => CatTrans.isoMk
    (fun s => (realization ((valueMap Φ x y (𝟙 (nerveEquiv (P.app _ s)))).obj f)).reading)
      fun e a => by
        refine (congrArg (_ ≫ ·) (CatTrans.compNaturality_hom_app _ _ e a)).trans (Eq.trans ?_
          (congrArg (· ≫ _) (CatTrans.compNaturality_hom_app _ _ e a)).symm)
        exact valueSquare_inv_app Φ f (nerve.homEquiv (e.map P)) a)
    fun η => CatTrans.hom_ext fun s a => realize₂_app ((valueMap Φ x y (𝟙 _)).map η) a

end PrTensor.PrOp2.Chart
