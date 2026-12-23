import Canon.Lemmas.LanglandsTheory.LoopPosition.DiscSeries
import Canon.Lemmas.SatakeTheory.Existence.Spinor.DiscCoordinate
import Canon.Lemmas.SatakeTheory.PointFibre.Charts

/-!
# Series on discs around a moving point

Functions on the disc around one moving point of a curve are power series over the parameters in a
function that generates the ideal of the point, and those on the punctured disc are Laurent series.
In an affine open with a coordinate there is such a function for all points at once, the coordinate
less its value at the point, and the series are natural in the parameters.

## Main definitions

* `SatakeTheory.OpenWindow.IsDiscIn`: discs around one point of an open.
* `SatakeTheory.OpenWindow.openSeries`, `SatakeTheory.OpenWindow.openLaurent`: functions as series.

## Main results

* `SatakeTheory.OpenWindow.openSeries_comp`, `SatakeTheory.OpenWindow.openLaurent_comp`: naturality.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open ClassicalLanglands LanglandsStatement LanglandsStatement.PuncturedDiscData
open LanglandsSpectral LanglandsTheory
open SatakeTheory.PointFibre (puncture allPunctured)
open scoped PowerSeries LaurentSeries

namespace SatakeTheory.OpenWindow

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}

variable (V) in
/-- A disc around one point of an open. -/
structure IsDiscIn (D : PuncturedDiscData X) : Prop where
  punctured : D.punctured = ∅
  card_points : D.points.card = 1
  le_preimage (q : testScheme D.algebra ⟶ X) : q ∈ D.points → ⊤ ≤ q.left ⁻¹ᵁ V

namespace IsDiscIn

variable {D : PuncturedDiscData X} (hD : IsDiscIn V D)

include hD in
theorem exists_mem : ∃ q, q ∈ D.points :=
  Finset.card_pos.1 (hD.card_points ▸ one_pos)

/-- The point. -/
def point : testScheme D.algebra ⟶ X := hD.exists_mem.choose

theorem point_mem : hD.point ∈ D.points := hD.exists_mem.choose_spec

theorem eq_point {q : testScheme D.algebra ⟶ X} (hq : q ∈ D.points) : q = hD.point :=
  (Finset.card_le_one.1 hD.card_points.le) _ hq _ hD.point_mem

theorem le_preimage_point : ⊤ ≤ hD.point.left ⁻¹ᵁ V := hD.le_preimage _ hD.point_mem

theorem testHom_comp_point {E : PuncturedDiscData X} (hE : IsDiscIn V E) (f : D ⟶ E) :
    testHom f.map ≫ hD.point = hE.point := by
  obtain ⟨p, hp, e⟩ := f.exists_eq _ hE.point_mem
  rw [← hD.eq_point hp, e]

end IsDiscIn

variable [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] (s : Γ(X.left, V))
  {D E : PuncturedDiscData X} (hD : IsDiscIn V D) (hE : IsDiscIn V E)

/-- The function less its value at the point. -/
def openCoordinate : (functionsFunctor.obj D : Type u) :=
  curveValue (discCurvePoint D) (le_preimage_discCurvePoint hD.le_preimage) s -
    D.baseHom (curveValue hD.point hD.le_preimage_point s)

/-- The coordinates of discs restrict to each other. -/
theorem map_openCoordinate (f : D ⟶ E) :
    (functionsFunctor.map f).hom (openCoordinate s hD) = openCoordinate s hE := by
  rw [openCoordinate, map_sub, map_curveValue (testHom_discCurvePoint f) _
    (le_preimage_discCurvePoint hE.le_preimage), PuncturedDiscData.functionsFunctor_baseHom]
  exact congrArg (fun c => _ - E.baseHom c)
    (map_curveValue (hD.testHom_comp_point hE f) hD.le_preimage_point hE.le_preimage_point s)

variable {s} (hV : IsAffineOpen V) (hs : IsCoordinate X.hom s)

include hV hs in
theorem span_openCoordinate : graphsFunctionsIdeal D = Ideal.span {openCoordinate s hD} :=
  graphsFunctionsIdeal_eq_span_coordinate hD.punctured hD.card_points hD.point_mem hV _ _ hs

include hV hs in
theorem exists_openSeries :
    ∃ (φ : (functionsFunctor.obj D : Type u) ≃ₐ[k] (D.algebra : Type u)⟦X⟧)
      (ψ : (functionsFunctor.obj (allPunctured D) : Type u) ≃ₐ[k] (D.algebra : Type u)⸨X⸩),
      φ (openCoordinate s hD) = PowerSeries.X ∧ (∀ c, φ (D.baseHom c) = PowerSeries.C c) ∧
        ∀ r, ψ ((functionsFunctor.map (puncture D)).hom r) =
          LaurentSeries.ofPowerSeriesAlgHom k _ (φ r) :=
  exists_discSeries hD.punctured hD.card_points (span_openCoordinate hD hV hs) (puncture D) rfl

/-- The functions on the disc as power series in the coordinate. -/
def openSeries : (functionsFunctor.obj D : Type u) ≃ₐ[k] (D.algebra : Type u)⟦X⟧ :=
  (exists_openSeries hD hV hs).choose

/-- The functions on the punctured disc as Laurent series in the coordinate. -/
def openLaurent :
    (functionsFunctor.obj (allPunctured D) : Type u) ≃ₐ[k] (D.algebra : Type u)⸨X⸩ :=
  (exists_openSeries hD hV hs).choose_spec.choose

theorem openSeries_openCoordinate : openSeries hD hV hs (openCoordinate s hD) = PowerSeries.X :=
  (exists_openSeries hD hV hs).choose_spec.choose_spec.1

theorem openSeries_baseHom (c : D.algebra) :
    openSeries hD hV hs (D.baseHom c) = PowerSeries.C c :=
  (exists_openSeries hD hV hs).choose_spec.choose_spec.2.1 c

theorem openLaurent_puncture (r : (functionsFunctor.obj D : Type u)) :
    openLaurent hD hV hs ((functionsFunctor.map (puncture D)).hom r) =
      LaurentSeries.ofPowerSeriesAlgHom k _ (openSeries hD hV hs r) :=
  (exists_openSeries hD hV hs).choose_spec.choose_spec.2.2 r

/-- **The series of a coordinate are natural in the parameters.** -/
theorem openSeries_comp (f : D ⟶ E) :
    (openSeries hE hV hs).toAlgHom.comp (functionsFunctor.map f).hom =
      (PowerSeries.mapAlgHom f.map.hom).comp (openSeries hD hV hs).toAlgHom :=
  discSeries_natural hD.punctured hD.card_points (span_openCoordinate hD hV hs) _
    (openSeries_openCoordinate hD hV hs) (openSeries_baseHom hD hV hs) f _
    (by rw [map_openCoordinate s hD hE, openSeries_openCoordinate]) (openSeries_baseHom hE hV hs)

/-- **So are the Laurent series.** -/
theorem openLaurent_comp (f : D ⟶ E) (f' : allPunctured D ⟶ allPunctured E)
    (hf : f'.map = f.map) :
    (openLaurent hE hV hs).toAlgHom.comp (functionsFunctor.map f').hom =
      (LaurentSeries.mapAlgHom f.map.hom).comp (openLaurent hD hV hs).toAlgHom :=
  discLaurent_natural hD.punctured (span_openCoordinate hD hV hs) (puncture D) rfl _ _
    (openLaurent_puncture hD hV hs) f f' (puncture E)
    (PuncturedDiscData.Hom.ext ((congrArg (_ ≫ ·) hf).trans
      ((Category.id_comp _).trans (Category.comp_id _).symm))) _ _
    (openLaurent_puncture hE hV hs) (openSeries_comp hD hE hV hs f)

end SatakeTheory.OpenWindow

end
