import Canon.Lemmas.SatakeTheory.OpenWindow.Ambient
import Canon.Lemmas.SatakeTheory.OpenWindow.MovingClass
import Canon.Lemmas.SatakeTheory.PointWindow.LevelClass

/-!
# Points of an open of a curve with classes of loops

A point of an affine open of a curve with the class of a loop of level `N` is a point of the ambient
of one moving label, and the maps between such points are the maps of algebras that take the points
of the curve and the classes to each other.

## Main definitions and results

* `SatakeTheory.OpenWindow.liftOpen`: points of the curve in an open.
* `SatakeTheory.OpenWindow.labelledPoint`: the point of the ambient, with
  `SatakeTheory.OpenWindow.map_labelledPoint_eq_iff`.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry ClassicalLanglands LanglandsStatement HopfAlgebra
open DerivedGeometry Opposite
open SatakeTheory.OneLabel

namespace SatakeTheory.OpenWindow

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {V : X.left.Opens}
  {R S : CommAlgCat.{u} k}

variable (V) in
/-- The inclusion of an open of the curve. -/
abbrev openCurveι : openCurve V ⟶ X := Over.homMk V.ι

section Label

variable {u : testScheme R ⟶ X} (hu : ⊤ ≤ u.left ⁻¹ᵁ V) {v : testScheme S ⟶ X}
  (hv : ⊤ ≤ v.left ⁻¹ᵁ V)

/-- A point of a curve in an open as a point of the open. -/
def liftOpen : testScheme R ⟶ openCurve V :=
  Over.homMk (IsOpenImmersion.lift V.ι u.left (by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨p, rfl⟩
    exact hu trivial)) (by
      change _ ≫ V.ι ≫ X.hom = _
      rw [← Category.assoc, IsOpenImmersion.lift_fac, Over.w u])

theorem liftOpen_comp : liftOpen hu ≫ openCurveι V = u :=
  Over.OverMorphism.ext (IsOpenImmersion.lift_fac _ _ _)

theorem eq_of_comp_openCurveι {a b : testScheme R ⟶ openCurve V}
    (h : a ≫ openCurveι V = b ≫ openCurveι V) : a = b :=
  Over.OverMorphism.ext ((cancel_mono V.ι).1 (congrArg Over.Hom.left h))

theorem map_liftOpen_eq_iff (g : R ⟶ S) :
    testHom g ≫ liftOpen hu = liftOpen hv ↔ testHom g ≫ u = v := by
  refine ⟨fun h => ?_, fun h => eq_of_comp_openCurveι ?_⟩
  · rw [← liftOpen_comp hu, ← liftOpen_comp hv, ← h]
    exact (Category.assoc _ _ _).symm
  · rw [liftOpen_comp, ← h, Category.assoc, liftOpen_comp]

theorem le_preimage_openCurve (a : testScheme R ⟶ openCurve V) :
    ⊤ ≤ (a ≫ openCurveι V).left ⁻¹ᵁ V := fun p _ => V.range_ι.le ⟨a.left p, rfl⟩

end Label

variable {H : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FinitePresentation k H]
  {ρ : MatrixRealisation k H} {N : ℕ} {u : testScheme R ⟶ X} (hu : ⊤ ≤ u.left ⁻¹ᵁ V)
  {v : testScheme S ⟶ X} (hv : ⊤ ≤ v.left ⁻¹ᵁ V) {c : (torsorGrassmannian (hopfGroup k H)).obj R}
  (hc : IsLoopClass ρ N c) {d : (torsorGrassmannian (hopfGroup k H)).obj S}
  (hd : IsLoopClass ρ N d)

/-- **The point of the ambient** of a point of the open and a class of level `N`. -/
def labelledPoint : testScheme R ⟶ openAmbient V ρ N :=
  prod.lift (liftOpen hu) (classWindow hc)

/-- **Maps of points of the ambient** are maps of algebras that take points and classes to each
other. -/
theorem map_labelledPoint_eq_iff (g : R ⟶ S) :
    testHom g ≫ labelledPoint hu hc = labelledPoint hv hd ↔
      testHom g ≫ u = v ∧ (torsorGrassmannian (hopfGroup k H)).map g c = d := by
  have h₂ : testHom g ≫ classWindow hc = classWindow hd ↔
      (torsorGrassmannian (hopfGroup k H)).map g c = d :=
    (Eq.congr_left (map_classWindow hc g)).trans (classWindow_eq_iff _ hd)
  rw [labelledPoint, labelledPoint, prod.comp_lift, ← map_liftOpen_eq_iff hu hv, ← h₂]
  exact ⟨fun h => ⟨(prod.lift_fst _ _).symm.trans ((congrArg (· ≫ prod.fst) h).trans
    (prod.lift_fst _ _)), (prod.lift_snd _ _).symm.trans ((congrArg (· ≫ prod.snd) h).trans
    (prod.lift_snd _ _))⟩, fun h => congrArg₂ prod.lift h.1 h.2⟩

end SatakeTheory.OpenWindow

end
