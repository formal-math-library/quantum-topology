import Canon.Lemmas.Supergeometry.LineLocalIsometry

/-!
# Isometries on open subsets of families of super Euclidean lines

## Main definitions

* `Supermanifold.LineFamily.Isometry.comp`: the composite of two isometries.
* `Supermanifold.LineFamily.Isometry.lift`: an isometry with values in an open subset.
-/

open TopologicalSpace Set

noncomputable section

universe u

namespace Supermanifold.LineFamily

variable {S'' S' S : Supermanifold.{u}} {f : Hom S' S} {f' : Hom S'' S'} {Y'' : LineFamily S''}
  {Y' : LineFamily S'} {Y : LineFamily S}

theorem Isometry.proj_apply (φ : Isometry f Y' Y) (y : Y'.total.space) :
    Y.proj (φ.map y) = f (Y'.proj y) :=
  congrArg (fun k : Hom Y'.total S => k y) φ.proj_comp

/-- The composite of two isometries. -/
def Isometry.comp (ψ : Isometry f Y' Y) (φ : Isometry f' Y'' Y') : Isometry (f.comp f') Y'' Y where
  map := ψ.map.comp φ.map
  proj_comp := (congrArg (Hom.comp · φ.map) ψ.proj_comp).trans (congrArg f.comp φ.proj_comp)
  isometricAt c'' hc'' c hc y hy hy' := by
    obtain ⟨c', hc', h⟩ := Y'.exists_chart (φ.map y)
    exact (φ.isometricAt c'' hc'' c' hc' y hy h).trans
      ((ψ.isometricAt c' hc' c hc (φ.map y) h hy').map φ.proj_comp)

/-- An isometry with values in an open subset, as an isometry to this subset. -/
def Isometry.lift (φ : Isometry f Y' Y) {U : Opens Y.total.space} (h : ∀ y, φ.map y ∈ U) :
    Isometry f Y' (Y.sub U) where
  map := φ.map.lift h
  proj_comp := (congrArg Y.proj.comp (incl_comp_lift φ.map h)).trans φ.proj_comp
  isometricAt := by
    rintro c' hc' _ ⟨c, hc, rfl⟩ y hy hy'
    exact (congrArg (fun k => c'.IsometricAt Y'.proj (c.pullback k) y)
      (incl_comp_lift φ.map h)).mpr (φ.isometricAt c' hc' c hc y hy hy')

/-- An isometry on an open subset is a local isometry. -/
theorem Isometry.isIsometry_sub {U : Opens Y'.total.space} (φ : Isometry f (Y'.sub U) Y) :
    IsIsometry f Y' Y ⟨U, φ.map⟩ :=
  ⟨φ.proj_comp, fun c' hc' c hc y hy hy' => φ.isometricAt _ ⟨c', hc', rfl⟩ c hc y hy hy'⟩

end Supermanifold.LineFamily

end
