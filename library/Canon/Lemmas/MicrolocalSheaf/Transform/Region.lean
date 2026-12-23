import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Topology.Category.TopCat.Opens
import Mathlib.Topology.Category.TopCat.Basic
import Mathlib.Topology.Sets.Closeds
import Mathlib.Topology.ContinuousMap.Algebra

/-!
# The regions of the two transforms of a profile

For a profile `ψ` on `E` with parameters in `P` the forward transform integrates over the open
balls `‖w‖ ^ 2 < 1 + ψ (p, z - w, w)` and the backward one over the closed balls
`‖w‖ ^ 2 ≤ 1 + ψ (p, x, w)`; in both the integration variable `w` is the displacement.
-/

universe u

open TopologicalSpace CategoryTheory

noncomputable section

namespace MicrolocalSheaf.Transform

variable {E : Type u} [NormedAddCommGroup E] {P : Type u} [TopologicalSpace P]

variable (E P) in
/-- The space of base points and parameters. -/
abbrev base : TopCat.{u} := TopCat.of (E × P)

variable (E P) in
/-- The space of displacements, base points and parameters. -/
abbrev total : TopCat.{u} := TopCat.of (E × E × P)

variable (E P) in
/-- The projection forgetting the displacement. -/
def proj : total E P ⟶ base E P :=
  TopCat.ofHom ⟨fun v ↦ v.2, continuous_snd⟩

@[simp]
theorem proj_apply (v : E × E × P) : (proj E P).hom v = v.2 := rfl

variable (E P) in
/-- The source `(z - w, p)` of the forward transform. -/
def backwardShiftMap : total E P ⟶ base E P :=
  TopCat.ofHom ⟨fun v ↦ (v.2.1 - v.1, v.2.2), by fun_prop⟩

@[simp]
theorem backwardShiftMap_apply (v : E × E × P) :
    (backwardShiftMap E P).hom v = (v.2.1 - v.1, v.2.2) := rfl

variable (E P) in
/-- The source `(x + w, p)` of the backward transform. -/
def forwardShiftMap : total E P ⟶ base E P :=
  TopCat.ofHom ⟨fun v ↦ (v.2.1 + v.1, v.2.2), by fun_prop⟩

@[simp]
theorem forwardShiftMap_apply (v : E × E × P) :
    (forwardShiftMap E P).hom v = (v.2.1 + v.1, v.2.2) := rfl

/-- The open region of the forward transform of a profile. -/
def openRegion (ψ : C(P × E × E, ℝ)) : Opens (total E P) :=
  ⟨{v | ‖v.1‖ ^ 2 < 1 + ψ (v.2.2, v.2.1 - v.1, v.1)}, isOpen_lt (by fun_prop) (by fun_prop)⟩

/-- Membership in the open region. -/
theorem mem_openRegion {ψ : C(P × E × E, ℝ)} {v : E × E × P} :
    v ∈ openRegion ψ ↔ ‖v.1‖ ^ 2 < 1 + ψ (v.2.2, v.2.1 - v.1, v.1) := Iff.rfl

/-- The closed region of the backward transform of a profile. -/
def closedRegion (ψ : C(P × E × E, ℝ)) : Closeds (total E P) :=
  ⟨{v | ‖v.1‖ ^ 2 ≤ 1 + ψ (v.2.2, v.2.1, v.1)}, isClosed_le (by fun_prop) (by fun_prop)⟩

/-- Membership in the closed region. -/
theorem mem_closedRegion {ψ : C(P × E × E, ℝ)} {v : E × E × P} :
    v ∈ closedRegion ψ ↔ ‖v.1‖ ^ 2 ≤ 1 + ψ (v.2.2, v.2.1, v.1) := Iff.rfl

/-- A profile bounded by one gives an open region of displacements of norm at most two. -/
theorem openRegion_subset {ψ : C(P × E × E, ℝ)} (h : ∀ v, ψ v ≤ 1) :
    (openRegion ψ : Set (E × E × P)) ⊆ Metric.closedBall 0 2 ×ˢ Set.univ := fun v hv ↦ by
  refine ⟨mem_closedBall_zero_iff.2 ?_, Set.mem_univ _⟩
  nlinarith [mem_openRegion.1 hv, h (v.2.2, v.2.1 - v.1, v.1), norm_nonneg v.1]

/-- A profile bounded by one gives a closed region of displacements of norm at most two. -/
theorem closedRegion_subset {ψ : C(P × E × E, ℝ)} (h : ∀ v, ψ v ≤ 1) :
    (closedRegion ψ : Set (E × E × P)) ⊆ Metric.closedBall 0 2 ×ˢ Set.univ := fun v hv ↦ by
  refine ⟨mem_closedBall_zero_iff.2 ?_, Set.mem_univ _⟩
  nlinarith [mem_closedRegion.1 hv, h (v.2.2, v.2.1, v.1), norm_nonneg v.1]

/-- Change of parameters. -/
def paramMap {Q : Type u} [TopologicalSpace Q] (g : C(Q, P)) : base E Q ⟶ base E P :=
  TopCat.ofHom ⟨fun y ↦ (y.1, g y.2), by fun_prop⟩

/-- Change of parameters on the space with a displacement. -/
def totalParamMap {Q : Type u} [TopologicalSpace Q] (g : C(Q, P)) : total E Q ⟶ total E P :=
  TopCat.ofHom ⟨fun v ↦ (v.1, v.2.1, g v.2.2), by fun_prop⟩

/-- A profile with changed parameters. -/
def pullProfile {Q : Type u} [TopologicalSpace Q] (g : C(Q, P)) (ψ : C(P × E × E, ℝ)) :
    C(Q × E × E, ℝ) :=
  ψ.comp ⟨fun v ↦ (g v.1, v.2), by fun_prop⟩

/-- The projection commutes with changes of parameters. -/
theorem totalParamMap_proj {Q : Type u} [TopologicalSpace Q] (g : C(Q, P)) :
    totalParamMap g ≫ proj E P = proj E Q ≫ paramMap g := rfl

/-- The source of the forward transform commutes with changes of parameters. -/
theorem totalParamMap_backwardShiftMap {Q : Type u} [TopologicalSpace Q] (g : C(Q, P)) :
    totalParamMap g ≫ backwardShiftMap E P = backwardShiftMap E Q ≫ paramMap g := rfl

/-- The source of the backward transform commutes with changes of parameters. -/
theorem totalParamMap_forwardShiftMap {Q : Type u} [TopologicalSpace Q] (g : C(Q, P)) :
    totalParamMap g ≫ forwardShiftMap E P = forwardShiftMap E Q ≫ paramMap g := rfl

/-- The open region of a profile with changed parameters. -/
theorem map_openRegion {Q : Type u} [TopologicalSpace Q] (g : C(Q, P)) (ψ : C(P × E × E, ℝ)) :
    (Opens.map (totalParamMap g)).obj (openRegion ψ) = openRegion (pullProfile g ψ) := rfl

/-- The closed region of a profile with changed parameters. -/
theorem preimage_closedRegion {Q : Type u} [TopologicalSpace Q] (g : C(Q, P))
    (ψ : C(P × E × E, ℝ)) :
    (closedRegion ψ).preimage (totalParamMap g).hom.continuous =
      closedRegion (pullProfile g ψ) := rfl

end MicrolocalSheaf.Transform
