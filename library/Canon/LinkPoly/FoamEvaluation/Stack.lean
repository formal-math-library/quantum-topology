/-
Stacking foams between webs.
-/
import Canon.LinkPoly.FoamEvaluation.StackData
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackLaws
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackLink
import Canon.Lemmas.LinkPoly.FoamEvaluation.StackEmbedded
import Mathlib.Data.Fintype.BigOperators

/-!
# Stacking

A foam from `Γ₀` to `Γ₁` followed by a foam from `Γ₁` to `Γ₂` is a foam from `Γ₀` to `Γ₂`: the
first is squeezed into the lower half of the slab, the second into the upper half.  A facet of the
result is glued from facets of the two, and its decoration is the product of theirs.

## Main definitions

* `GlFoam.FoamBetween.stack`: the composite of two foams between webs.
-/

namespace GlFoam

open Triangulation

/-- A decoration of a facet of thickness `l` as one of a facet of the same thickness `l'`. -/
def castDecoration {l l' : ℕ} (h : l = l') :
    MvPolynomial.symmetricSubalgebra (Fin l) ℤ → MvPolynomial.symmetricSubalgebra (Fin l') ℤ :=
  fun p => h ▸ p

namespace FoamBetween

variable {Γ₀ Γ₁ Γ₂ : PlaneWeb} (F : FoamBetween Γ₀ Γ₁) (G : FoamBetween Γ₁ Γ₂)

/-- The thickness of a facet of a stack. -/
noncomputable def stackThickness : Facet (F.stackVertex G) → ℕ :=
  Quot.lift (F.stackLabel G) (F.stackLabel_eq_of_regularAdj G)

/-- The facet of a stack that contains a facet of the lower foam. -/
noncomputable def lowerPart : Facet F.vertex → Facet (F.stackVertex G) :=
  Quot.lift (fun t => facetOf (F.stackVertex G) (Fin.castAdd G.numTriangles t))
    fun _ _ h => Quot.sound (F.regularAdj_castAdd G h)

/-- The facet of a stack that contains a facet of the upper foam. -/
noncomputable def upperPart : Facet G.vertex → Facet (F.stackVertex G) :=
  Quot.lift (fun t => facetOf (F.stackVertex G) (Fin.natAdd F.numTriangles t))
    fun _ _ h => Quot.sound (F.regularAdj_natAdd G h)

/-- The facet of a stack around a facet of the lower foam has its thickness. -/
theorem stackThickness_lowerPart (f : Facet F.vertex) :
    F.thickness f = F.stackThickness G (F.lowerPart G f) := by
  induction f using Quot.ind with
  | _ t =>
    show F.thickness (F.toFoam.facet t) = F.stackLabel G (Fin.castAdd G.numTriangles t)
    rw [stackLabel, Fin.append_left]

/-- The facet of a stack around a facet of the upper foam has its thickness. -/
theorem stackThickness_upperPart (f : Facet G.vertex) :
    G.thickness f = F.stackThickness G (F.upperPart G f) := by
  induction f using Quot.ind with
  | _ t =>
    show G.thickness (G.toFoam.facet t) = F.stackLabel G (Fin.natAdd F.numTriangles t)
    rw [stackLabel, Fin.append_right]

open Classical in
/-- The decoration of a facet of a stack: the product of the decorations of the facets of the two
foams that lie in it. -/
noncomputable def stackDecoration (f : Facet (F.stackVertex G)) :
    MvPolynomial.symmetricSubalgebra (Fin (F.stackThickness G f)) ℤ :=
  (∏ᶠ (g : Facet F.vertex) (h : F.lowerPart G g = f),
      castDecoration ((F.stackThickness_lowerPart G g).trans (congrArg _ h)) (F.decoration g)) *
    ∏ᶠ (g : Facet G.vertex) (h : F.upperPart G g = f),
      castDecoration ((F.stackThickness_upperPart G g).trans (congrArg _ h)) (G.decoration g)

/-- The composite of a foam from `Γ₀` to `Γ₁` and a foam from `Γ₁` to `Γ₂`: the first squeezed
into the lower half of the slab and the second into the upper half, each facet of the composite
decorated by the product of the decorations of the facets glued into it.

See more: robert-wagner-closed-formula-evaluation p.39
See more: robert-wagner-closed-formula-evaluation p.20
Convention: the foams are squeezed by affine maps of the height, without smoothing, the product collars being kept as collars. -/
noncomputable def stack : FoamBetween Γ₀ Γ₂ where
  numTriangles := F.numTriangles + G.numTriangles
  vertex := F.stackVertex G
  prev := F.stackNext G
  vertex_injective := F.stackVertex_injective G
  triangle_injective := F.stack_triangle_injective G
  sides_le := F.stack_sides_le G
  regular_opposite := F.stack_regular_opposite G
  prev_of_not_binding := F.stack_prev_of_not_binding G
  prev_of_binding := F.stack_prev_of_binding G
  exists_thick := F.stack_exists_thick G
  thickness := F.stackThickness G
  thickness_pos f := by induction f using Quot.ind with | _ t => exact F.stackLabel_pos G t
  flow := F.stack_flow G
  link := F.stack_link G
  compatible := F.stack_compatible G
  decoration := F.stackDecoration G
  embedded := ⟨F.stack_injOn G, F.stack_affineIndependent G, F.stack_inter G,
    F.stack_rightHandOrder G⟩
  mem_slab := F.stack_mem_slab G
  lower_collar := F.stack_lower_collar G
  upper_collar := F.stack_upper_collar G
  boundary_mem_planes := F.stack_boundary_mem_planes G

end FoamBetween

end GlFoam
