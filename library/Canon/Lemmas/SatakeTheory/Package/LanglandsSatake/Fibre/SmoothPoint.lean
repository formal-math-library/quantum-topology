import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.SmoothPullbackSystem
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PointUnitSections

/-!
# The point among smooth spaces

The point is terminal among smooth spaces with smooth maps, the inverse image of its functions on
a space are the functions there, and its functions multiply: `s^* O ≅ O ⊠ O` takes `1` to `1 ⊠ 1`.

## Main definitions

* `LanglandsSatake.SmoothSpace.point`, `LanglandsSatake.SmoothSpace.pointIsTerminal`
* `LanglandsSatake.pointSquareUnit`: the multiplication of the functions of the point.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry
  ClassicalLanglands

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] sectionsAlgebra

variable (k : Type u) [Field k]

namespace SmoothSpace

open _root_.LanglandsSatake.SmoothSpace

/-- The point. -/
abbrev point : SmoothSpace k :=
  ⟨Over.mk (𝟙 (Spec (CommRingCat.of k))), inferInstanceAs (Smooth (𝟙 _))⟩

instance smooth_point_hom : Smooth (point k).toOver.hom :=
  (point k).smooth

instance smooth_point_mk : Smooth (Over.mk (𝟙 (Spec (CommRingCat.of k)))).hom :=
  (point k).smooth

variable {k}

/-- The map of a smooth space to the point. -/
abbrev toPoint (P : SmoothSpace k) : P ⟶ point k :=
  ⟨Over.homMk P.toOver.hom (Category.comp_id _), P.smooth⟩

variable (k) in
/-- The point is terminal. -/
def pointIsTerminal : IsTerminal (point k) :=
  IsTerminal.ofUniqueHom toPoint fun P m => hom_ext (Over.OverMorphism.ext <| by
    simpa using Over.w m.map)

/-- Maps to the point are the canonical one. -/
theorem map_eq_toPoint {P : SmoothSpace k} (m : P ⟶ point k) : m = toPoint P :=
  (pointIsTerminal k).hom_ext _ _

end SmoothSpace

open SmoothSpace

variable [CharZero k]

variable {k} in
/-- An isomorphism moved along an equality of maps carries what it carries. -/
theorem Carries.eqToIso_trans {X Y : Over (Spec (CommRingCat.of k))}
    {E : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    {E' : SheafOfModules.{u} (differentialOperatorSheaf X)} {f f' : X ⟶ Y} (e : f' = f)
    {i : (modulePullback f).obj E ≅ E'} {V : Y.left.Opens} {s : DSections E V}
    {V' : X.left.Opens} {s' : DSections E' V'} (h : Carries f i.hom s s') :
    Carries f' (eqToIso (congrArg (fun g => (modulePullback g).obj E) e) ≪≫ i).hom s s' := by
  subst e
  simpa using h

/-- The functions of the point. -/
abbrev SmoothSpace.pointModule : (point k).Modules :=
  structureModule (point k).toOver

variable {k}

/-- The inverse image of the functions of the point along a map are the functions. -/
def pullPointModuleIso {P : SmoothSpace k} (p : P ⟶ point k) :
    ((smoothPullbackSystem k).pull p).obj (SmoothSpace.pointModule k) ≅ structureModule P.toOver :=
  transferPullbackEvalIso p.map

omit [CharZero k] in
/-- The map of `pt × pt` to the point is the first projection. -/
theorem toPoint_square_map : (toPoint ((point k).prod (point k))).map =
    (prod.fst : (point k).toOver ⨯ (point k).toOver ⟶ (point k).toOver) :=
  Over.mkIdTerminal.hom_ext _ _

variable (k) in
/-- **The product of the functions of the point**, for the map of `pt × pt` to the point. -/
def pointSquareUnit :
    (modulePullback (toPoint ((point k).prod (point k))).map).obj (SmoothSpace.pointModule k) ≅
      ((externalProduct (point k).toOver (point k).toOver).obj (SmoothSpace.pointModule k)).obj
        (SmoothSpace.pointModule k) :=
  eqToIso (congrArg (fun f => (modulePullback f).obj (SmoothSpace.pointModule k))
      toPoint_square_map) ≪≫
    (externalProductStructureIso (point k).toOver (point k).toOver
      (SmoothSpace.pointModule k)).symm

variable (k) in
/-- The product takes `1` to `1 ⊠ 1`. -/
theorem carries_pointSquareUnit :
    Carries (toPoint ((point k).prod (point k))).map (pointSquareUnit k).hom
      (oneSection (point k).toOver ⊤)
      ((externalPairing (point k).toOver (point k).toOver (SmoothSpace.pointModule k)
        (SmoothSpace.pointModule k)).app ⊤ ⊤
        (oneSection (point k).toOver ⊤) (oneSection (point k).toOver ⊤)) :=
  (carries_structureProductUnit (point k).toOver).eqToIso_trans
    (i := (externalProductStructureIso _ _ _).symm) toPoint_square_map

end SatakePackage.LanglandsSatake

end
