/-
Naturality of the Thom class and of the Euler class of a line bundle atlas.
-/
import Canon.Lemmas.OpenCochains.ZeroSection

/-!
# Naturality of the Thom class of a line bundle

A map between the total spaces of two line bundle atlases that on every fibre is a non-zero
multiple of the identity pulls the Thom class back to the Thom class and, when it lies over a map
of the bases, the Euler class back to the Euler class.

## Main results

* `OpenCochains.LineAtlas.map_thomClass`, `OpenCochains.LineAtlas.map_euler`.
-/

open AlgebraicTopology Set

namespace OpenCochains.LineAtlas

variable {R : Type} [CommRing R] {B B' W W' : Type} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace W] [TopologicalSpace W'] {q : C(W, B)} {q' : C(W', B')} {D : Set W}
  {D' : Set W'} (A : LineAtlas q D) (A' : LineAtlas q' D')

/-- A map of total spaces that on every fibre is a non-zero multiple of the identity. -/
def IsFibrewise (F : C(W', W)) : Prop :=
  ∀ (i : ℕ) (x : ↥(A'.U i)), ∃ (j : ℕ) (y : ↥(A.U j)) (g : ℂ), g ≠ 0 ∧
    F.comp (A'.fibre i x) = (A.fibre j y).comp (scalarMap g)

variable {A A'}

/-- A fibrewise map pulls the Thom class back to the Thom class. -/
theorem map_thomClass {F : C(W', W)} (hF : IsFibrewise A A' F) (hD : MapsTo F D' D) :
    relativeCohomology.map R R 2 F hD (A.thomClass R) = A'.thomClass R := by
  refine A'.eq_thomClass fun i x => ?_
  obtain ⟨j, y, g, hg, h⟩ := hF i x
  have hm : MapsTo ((A.fibre j y).comp (scalarMap g)) ({0}ᶜ : Set ℂ) D :=
    (A.mapsTo_fibre j y).comp (mapsTo_scalarMap hg)
  have hF' : MapsTo (F.comp (A'.fibre i x)) ({0}ᶜ : Set ℂ) D := fun _ hz =>
    hD (A'.mapsTo_fibre i x hz)
  rw [relativeCohomology.map_map R R 2 _ _ _ _ _ hF',
    relativeCohomology.map_congr R R 2 hF' hm h,
    ← relativeCohomology.map_map R R 2 _ _ (A.mapsTo_fibre j y) (mapsTo_scalarMap hg),
    A.map_fibre_thomClass, map_mul_complexClass R hg]

/-- A fibrewise map over a map of the bases respects the zero sections. -/
theorem comp_zeroSection_eq {F : C(W', W)} (hF : IsFibrewise A A' F) {f : C(B', B)}
    (hf : q.comp F = f.comp q') : F.comp A'.zeroSection = A.zeroSection.comp f := by
  ext b
  obtain ⟨i, hi⟩ := mem_iUnion.1 (A'.cover.symm ▸ mem_univ b : b ∈ ⋃ i, A'.U i)
  obtain ⟨j, y, g, -, h⟩ := hF i ⟨b, hi⟩
  have h0 : F (A'.zeroOn i ⟨b, hi⟩) = A.zeroOn j y := by
    have e : F (A'.fibre i ⟨b, hi⟩ 0) = A.fibre j y (g * 0) := congrFun (congrArg (⇑) h) 0
    rw [mul_zero] at e
    exact e
  have hb : f b = y.1 := by
    have e := congrFun (congrArg (⇑) hf) (A'.zeroOn i ⟨b, hi⟩)
    change q (F (A'.zeroOn i ⟨b, hi⟩)) = f (q' (A'.zeroOn i ⟨b, hi⟩)) at e
    rw [h0] at e
    exact ((congrArg f (A'.proj_chart i (⟨b, hi⟩, 0))).symm.trans e.symm).trans
      (A.proj_chart j (y, 0))
  change F (A'.zeroSection (⟨b, hi⟩ : ↥(A'.U i)).1) = A.zeroSection (f b)
  rw [A'.zeroSection_apply, hb, A.zeroSection_apply, h0]

/-- A fibrewise map over a map of the bases pulls the Euler class back to the Euler class. -/
theorem map_euler {F : C(W', W)} (hF : IsFibrewise A A' F) (hD : MapsTo F D' D) {f : C(B', B)}
    (hf : q.comp F = f.comp q') :
    singularCohomologyB.map R R 2 f (A.euler R) = A'.euler R := by
  obtain ⟨η, hη⟩ := Submodule.Quotient.mk_surjective _ (A.thomClass R)
  have hη' : (Submodule.Quotient.mk (relativeCocycleMap R R 2 F hD η) :
      relativeCohomology R W' R D' 2) = A'.thomClass R := by
    rw [← relativeCohomology.map_mk, hη, map_thomClass hF hD]
  rw [← A.eulerClass_zeroSection η hη, ← A'.eulerClass_zeroSection _ hη', eulerClass, eulerClass,
    singularCohomologyB.map_map, ← comp_zeroSection_eq hF hf, ← singularCohomologyB.map_map]
  rfl

end OpenCochains.LineAtlas
