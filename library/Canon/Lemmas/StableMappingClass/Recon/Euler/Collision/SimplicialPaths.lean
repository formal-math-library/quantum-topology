import Canon.Lemmas.StableMappingClass.Classifying.Cohomology
import Canon.Lemmas.StableMappingClass.Recon.Bridge.SimplicialClasses
import Canon.Lemmas.StableMappingClass.Recon.Euler.Collision.Vanishing

/-!
# Simplicial collision paths

A map of a simplicial set to the singular simplices of a small copy of the space of curves that
comes, simplex by simplex and naturally, with paths of pointed curves from the section to the
smooth curves kills the cotangent class.  Such paths live in a small space, the paths in a small
copy of the space of curves with one more point.

## Main definitions

* `StableMappingClass.Recon.PathSpace j j₂ M i pt`: curves with such a path, in small copies.

## Main results

* `StableMappingClass.Recon.cohomologyMap_psiClass_eq_zero_of_paths`: the vanishing.
-/

open CategoryTheory Simplicial Opposite AlgebraicTopology ModuliIntersectionData
open StableMappingClass.Classifying StableMappingClass.Moduli
open scoped unitInterval

noncomputable section

namespace StableMappingClass.Recon

variable {g m : ℕ} (M : ModuliIntersectionData.{1}) {Y Y₂ : Type} [TopologicalSpace Y]
  [TopologicalSpace Y₂] (i : Fin (m + 1)) (pt : M.space 0 3)
  (j : C(Y, M.space g (m + 1))) (j₂ : C(Y₂, M.space g (m + 2)))

/-- A point with a path of pointed curves from its section to the smooth curves. -/
abbrev PathSpace : Type :=
  {q : Y × C(I, Y₂) // j₂ (q.2 0) = sectionMap M i pt (j q.1) ∧
    j₂ (q.2 1) ∉ M.toModularGluingData.boundary g (m + 2)}

/-- The curve of a path. -/
def pathBase : C(PathSpace M i pt j j₂, Y) :=
  ⟨fun q => q.1.1, continuous_fst.comp continuous_subtype_val⟩

variable {M}

/-- **A map that factors through the paths kills the cotangent class.** -/
theorem cohomologyMap_psiClass_eq_zero_of_paths (hM : M.IsDeligneMumford)
    (h : 2 < 2 * g + (m + 1)) {X : SSet.{0}}
    (v : X ⟶ TopCat.toSSet.obj (TopCat.of Y))
    (u : X ⟶ TopCat.toSSet.obj (TopCat.of (PathSpace M i pt j j₂)))
    (hu : u ≫ TopCat.toSSet.map (TopCat.ofHom (pathBase M i pt j j₂)) = v) :
    cohomologyMap ℂ v 2 (simplicialClass 2 (cohomologyRingTransport ℂ j (M.psiClass i))) = 0 := by
  let F : C(PathSpace M i pt j j₂ × I, M.space g (m + 2)) :=
    j₂.comp ⟨fun w => w.1.1.2 w.2, continuous_eval.comp
      ((continuous_snd.comp (continuous_subtype_val.comp continuous_fst)).prodMk continuous_snd)⟩
  have h0 := transport_psiClass_eq_zero hM h i pt (j.comp (pathBase M i pt j j₂)) F
    (fun q => q.2.1) fun q => q.2.2
  rw [← hu, cohomologyMap_comp, cohomologyMap_simplicialClass, ComplexCohomology.pullback,
    ← cohomologyRingTransport_eq_map, cohomologyRingTransport_cohomologyRingTransport, h0,
    map_zero, map_zero]

end StableMappingClass.Recon
