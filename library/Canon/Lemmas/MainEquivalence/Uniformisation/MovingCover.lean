import Canon.Lemmas.MainEquivalence.Hecke.PointCharts
import Canon.Lemmas.MainEquivalence.Uniformisation.OffPoint

/-!
# The disc at a moving point of a curve

A point of an affine open with a coordinate, with values in an algebra, has a disc with the
functions of power series.  Together with the complement of the graph of the point it covers the
curve, naturally in the algebra and the point.

## Main definitions

* `SatakeTheory.MainEquivalence.MovingPoint`: the algebras with a point.
* `SatakeTheory.MainEquivalence.movingCover`: the covering.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral Opposite SatakeTheory.OpenWindow
open LanglandsStatement.PuncturedDiscData (testHom_id testHom_comp)
open BeilinsonDrinfeldGrassmannian (HasGlueCharts)
open SatakeTheory.PointFibre (puncture)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))}

/-- The algebras with a point of an open part of a curve. -/
structure MovingPoint (V : X.left.Opens) where
  /-- The algebra. -/
  algebra : CommAlgCat.{u} k
  /-- The point. -/
  point : testScheme algebra ⟶ X
  le_preimage : ⊤ ≤ point.left ⁻¹ᵁ V

namespace MovingPoint

variable {V : X.left.Opens}

instance : Category (MovingPoint V) where
  Hom A B := { f : A.algebra ⟶ B.algebra // B.point = testHom f ≫ A.point }
  id A := ⟨𝟙 _, by rw [testHom_id, Category.id_comp]⟩
  comp f g := ⟨f.1 ≫ g.1, g.2.trans ((congrArg (_ ≫ ·) f.2).trans (by
    rw [testHom_comp, Category.assoc]))⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

variable (V) in
/-- The algebra of a point. -/
def toAlg : MovingPoint V ⥤ CommAlgCat.{u} k where
  obj A := A.algebra
  map f := f.1

end MovingPoint

variable {V : X.left.Opens}

/-- The disc lies in the open part. -/
theorem MovingPoint.isDiscIn (A : MovingPoint V) : IsDiscIn V (pointDisc A.point) where
  punctured := rfl
  card_points := Finset.card_singleton _
  le_preimage _ hq := (Finset.mem_singleton.1 hq) ▸ A.le_preimage

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] {s : Γ(X.left, V)}
  (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s) (I : Type u) [Fintype I] [Nonempty I]

section Disc

variable (A : MovingPoint V) {B : MovingPoint V}

/-- The disc of series in the curve. -/
def movingι : discOver k A.algebra ⟶ X ⊗ testScheme A.algebra :=
  seriesOn hV hs (D := pointDisc A.point) A.isDiscIn ≫ pointDiscι A.point

variable {A} in
theorem movingι_naturality (f : A ⟶ B) :
    discOverMap f.1 ≫ movingι hV hs A = movingι hV hs B ≫ X ◁ testHom f.1 := by
  refine (Category.assoc _ _ _).symm.trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
  refine (congrArg (· ≫ pointDiscι A.point) (seriesOn_naturality hV hs A.isDiscIn B.isDiscIn
    (PointSection.discMap f.1 f.2))).symm.trans ?_
  exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (PointSection.discMap_comp f.1
    f.2 (isDiscToCurve_pointDiscι _) (isDiscToCurve_pointDiscι _)))

/-- The punctured disc of series off the point. -/
def movingBand : puncturedDiscOver k A.algebra ⟶ graphsComplement fun _ : I => A.point :=
  seriesOff hV hs (D := pointDisc A.point) A.isDiscIn ≫
    pointBand (x := A.point) (y := fun _ : I => A.point) fun _ => rfl

theorem isPullback_movingBand : IsPullback (movingBand hV hs I A)
    (puncturedDiscInclusion k A.algebra) (graphsComplementι _) (movingι hV hs A) := by
  have h₁ : IsPullback (seriesOff hV hs (D := pointDisc A.point) A.isDiscIn)
      (puncturedDiscInclusion k A.algebra) (functionsTestHom X (puncture (pointDisc A.point)))
      (seriesOn hV hs (D := pointDisc A.point) A.isDiscIn) :=
    IsPullback.of_horiz_isIso ⟨seriesOff_comp hV hs A.isDiscIn⟩
  exact h₁.paste_horiz
    (isPullback_pointBand (x := A.point) (y := fun _ : I => A.point) fun _ => rfl)

theorem hasGlueCharts_movingι :
    HasGlueCharts (graphsComplementι fun _ : I => A.point) (movingι hV hs A) := by
  have : IsOpenImmersion (𝟙 (X ⊗ testScheme A.algebra) : X ⊗ testScheme A.algebra ⟶ _).left := by
    rw [Over.id_left]
    infer_instance
  exact (exists_pointCharts (x := A.point) (y := fun _ : I => A.point) (fun _ => rfl)
    (isDiscToCurve_pointDiscι A.point)).1.of_isPullback (c₀ := 𝟙 _) (pU := 𝟙 _)
      (pD := seriesOn hV hs (D := pointDisc A.point) A.isDiscIn)
      (IsPullback.of_horiz_isIso ⟨(Category.id_comp _).trans (Category.comp_id _).symm⟩)
      (IsPullback.of_horiz_isIso ⟨(Category.comp_id _).symm⟩)

variable {A} in
theorem movingBand_naturality (f : A ⟶ B) : puncturedDiscOverMap f.1 ≫ movingBand hV hs I A =
    movingBand hV hs I B ≫ graphsComplementMap (testHom f.1) _ _ fun _ => f.2 :=
  graphsComplement.hom_ext (by
    rw [Category.assoc, (isPullback_movingBand hV hs I A).w, Category.assoc, graphsComplementMap_ι,
      reassoc_of% (isPullback_movingBand hV hs I B).w, ← movingι_naturality,
      reassoc_of% puncturedDiscOverMap_comp f.1])

end Disc

/-- **The disc at a moving point** in an open part with a coordinate, and the complement of its
graph. -/
def movingCover : DiscFamily (MovingPoint.toAlg V) X where
  off :=
    { obj := fun A => graphsComplement fun _ : I => A.unop.point
      map := fun f => graphsComplementMap (testHom f.unop.1) _ _ fun _ => f.unop.2
      map_id := fun A => graphsComplement.hom_ext (by
        rw [graphsComplementMap_ι, Category.id_comp]
        exact (congrArg (_ ≫ X ◁ ·) (testHom_id _)).trans (by
          rw [MonoidalCategory.whiskerLeft_id, Category.comp_id]))
      map_comp := fun f g => graphsComplement.hom_ext (by
        rw [graphsComplementMap_ι, Category.assoc, graphsComplementMap_ι,
          reassoc_of% graphsComplementMap_ι, ← MonoidalCategory.whiskerLeft_comp]
        exact congrArg (_ ≫ X ◁ ·) (testHom_comp _ _)) }
  disc :=
    { obj := fun A => discOver k A.unop.algebra
      map := fun f => discOverMap f.unop.1
      map_id := fun A => discOverMap_id A.unop.algebra
      map_comp := fun f g => discOverMap_comp g.unop.1 f.unop.1 }
  meet :=
    { obj := fun A => puncturedDiscOver k A.unop.algebra
      map := fun f => puncturedDiscOverMap f.unop.1
      map_id := fun A => puncturedDiscOverMap_id A.unop.algebra
      map_comp := fun f g => puncturedDiscOverMap_comp' g.unop.1 f.unop.1 }
  offMap :=
    { app := fun A => graphsComplementι _
      naturality := fun A B f => graphsComplementMap_ι _ _ _ fun _ => f.unop.2 }
  discMap :=
    { app := fun A => movingι hV hs A.unop
      naturality := fun A B f => movingι_naturality hV hs f.unop }
  toOff :=
    { app := fun A => movingBand hV hs I A.unop
      naturality := fun A B f => movingBand_naturality hV hs I f.unop }
  toDisc :=
    { app := fun A => puncturedDiscInclusion k A.unop.algebra
      naturality := fun A B f => puncturedDiscOverMap_comp f.unop.1 }
  isPullback A := isPullback_movingBand hV hs I A.unop
  hasGlueCharts A := hasGlueCharts_movingι hV hs I A.unop

end SatakeTheory.MainEquivalence

end
