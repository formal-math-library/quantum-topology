/-
The plane of a class of points.
-/
import Canon.Lemmas.PrTensor.Proofs.SegalPlanes.Laws

/-!
# The plane of a class of points
-/

noncomputable section

open CategoryTheory Canon

namespace BraidedDualizability.BrTensModel.SegalPlanePoints

open TensModel PrePlanePoint

universe u

variable {k : Type u} [Field k] {P Q : Type} [Preorder P] [Preorder Q] {B : PrePlane k P Q}
  (W : SegalPlanePoints B)

/-- Composition along `Q` as a product of the collages on `P`. -/
def product {p q r : Q} (g : p ≤ q) (g' : q ≤ r) : CollageProduct (W.row p q g).collage
    (W.row q r g').collage (W.row p r (g.trans g')).collage where
  functor := B.vcomp g g'
  cocontinuous_left := B.vcocontinuous_left g g'
  cocontinuous_right := B.vcocontinuous_right g g'
  interchange h h' := W.interchange h h' g g'
  unitIso := W.unitProduct g g'
  interchange_naturality h h' _ _ f _ _ e _ _ f' _ _ e' :=
    W.interchange_naturality (chain₂ h h') (chain₂ g g') f e f' e'
  interchange_assoc h h' h'' X Y X' Y' X'' Y'' :=
    W.interchange_assoc (chain₃ h h' h'') (chain₂ g g') X Y X' Y' X'' Y''
  interchange_lu h X Y := W.interchange_leftUnitor (chain₁ h) (chain₂ g g') X Y
  interchange_ru h X Y := W.interchange_rightUnitor (chain₁ h) (chain₂ g g') X Y

/-- The units along `Q` as a point of the collage on `P`. -/
def unitPoint (p : Q) : CollagePoint (W.row p p le_rfl).collage where
  cell := B.vunit p
  compIso h h' := W.vunitComposite h h' p
  unitIso i := W.unitComparison i p
  compIso_assoc h h' h'' := W.vunitComposite_assoc (chain₃ h h' h'') (chain₀ p)
  compIso_lu h := W.vunitComposite_leftUnitor (chain₁ h) (chain₀ p)
  compIso_ru h := W.vunitComposite_rightUnitor (chain₁ h) (chain₀ p)

/-- The plane of a class of points. -/
def plane : Plane k P Q where
  row p q g := (W.row p q g).collage
  vprod := W.product
  vpoint := W.unitPoint
  vassoc g g' g'' _ _ h := (W.col _ _ h).assoc g g' g''
  vassoc_naturality_left g g' g'' _ _ h := (W.col _ _ h).collage.assoc_naturality_left g g' g''
  vassoc_naturality_middle g g' g'' _ _ h := (W.col _ _ h).collage.assoc_naturality_middle g g' g''
  vassoc_naturality_right g g' g'' _ _ h := (W.col _ _ h).collage.assoc_naturality_right g g' g''
  vleftUnitor g _ _ h := (W.col _ _ h).collage.leftUnitor g
  vrightUnitor g _ _ h := (W.col _ _ h).collage.rightUnitor g
  vpentagon g g' g'' e _ _ h := (W.col _ _ h).collage.pentagon g g' g'' e
  vtriangle g g' _ _ h := (W.col _ _ h).collage.triangle g g'
  vassoc_comp g g' g'' _ _ _ h h' X Y Z X' Y' Z' :=
    W.vassoc_comp (chain₂ h h') (chain₃ g g' g'') X Y Z X' Y' Z'
  vassoc_unit g g' g'' i := W.vassoc_unit (chain₀ i) (chain₃ g g' g'')
  vleftUnitor_comp g _ _ _ h h' X X' := W.vleftUnitor_comp' (chain₂ h h') (chain₁ g) X X'
  vrightUnitor_comp g _ _ _ h h' X X' := W.vrightUnitor_comp' (chain₂ h h') (chain₁ g) X X'
  vleftUnitor_unit g i := W.vleftUnitor_unit (chain₀ i) (chain₁ g)
  vrightUnitor_unit g i := W.vrightUnitor_unit (chain₀ i) (chain₁ g)

variable {W} {m n : ℕ} {x : Fin (m + 1) →o P} {y : Fin (n + 1) →o Q} {w : PrePlanePoint B x y}

/-- The points of the class are points of the plane. -/
def point (hw : W.mem w) : PlanePoint (W.plane.restrict x y) where
  row _ _ g := SegalPoints.point (row_mem hw g)
  vcompIso g g' s t h := w.vcompIso g g' s t h
  vunitIso u s t h := w.vunitIso u s t h
  vcompIso_assoc g g' g'' _ _ h := (SegalPoints.point (col_mem hw h)).compIso_assoc g g' g''
  vcompIso_lu g _ _ h := (SegalPoints.point (col_mem hw h)).compIso_lu g
  vcompIso_ru g _ _ h := (SegalPoints.point (col_mem hw h)).compIso_ru g
  vcompIso_comp g g' _ _ _ h h' := by
    have e := interchange_vstar hw h h' g g' (𝟙 _) (𝟙 _) (𝟙 _) (𝟙 _)
    rw [star_id, star_id, vstar_id, vstar_id] at e
    exact e
  vcompIso_unit g g' s := unitProduct_vstar hw s g g'
  vunitIso_comp u _ _ _ h h' := vunitComposite_comp hw h h' u
  vunitIso_unit u s := unitComparison_comp hw s u

end BraidedDualizability.BrTensModel.SegalPlanePoints
