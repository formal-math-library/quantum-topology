/-
Oriented three-manifolds with torus ends and their first homology.
-/
import Canon.Manifold.Orientation
import Canon.Lemmas.CassonGordon.ZeroSurgery.CircleClasses
import Canon.Lemmas.SingularHomology.FirstHomologyUnion
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.LocalDiffeomorph
import Mathlib.GroupTheory.Torsion

/-!
# Three-manifolds with torus ends

A compact oriented three-manifold bounded by tori is read through its interior: an oriented
boundaryless manifold with finitely many torus ends, outside which it is compact.  In this form
pieces are the open sets of a cover and the manifolds with cylindrical ends of the analysis.

## Main definitions

* `SeibergWitten.TorsionSide.TorusManifold`: the manifolds.
* `SeibergWitten.TorsionSide.TorusManifold.H`: first homology modulo torsion.
* `SeibergWitten.TorsionSide.TorusManifold.IsAdmissible`: classes which are non-zero, also on
  every end torus.

## Main results

* `SeibergWitten.TorsionSide.TorusManifold.compactSpace_of_numEnds_eq_zero`
* `SeibergWitten.TorsionSide.TorusManifold.map_mem_zmultiples_core`: a map which factors through
  a product of the circle and a real normed space has image in the multiples of the core.
-/

open scoped Manifold ContDiff
open Set SingularHomology

noncomputable section

namespace SeibergWitten.TorsionSide

/-- The torus. -/
abbrev Torus : Type := Circle × Circle

/-- The model of the torus times the line. -/
abbrev endModel :=
  ((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ)

/-- The inclusion of the zero section of a product with a real normed space. -/
def zeroSection (Y F : Type*) [TopologicalSpace Y] [NormedAddCommGroup F] : C(Y, Y × F) :=
  ⟨fun y => (y, 0), by fun_prop⟩

/-- A map to a product with a real normed space is homotopic to its shadow in the zero section. -/
theorem homotopic_zeroSection {X Y F : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : C(X, Y × F)) :
    f.Homotopic ((zeroSection Y F).comp (ContinuousMap.fst.comp f)) :=
  ⟨{ toFun := fun p => ((f p.2).1, (1 - (p.1 : ℝ)) • (f p.2).2)
     continuous_toFun := by fun_prop
     map_zero_left := fun x => by simp
     map_one_left := fun x => by simp [zeroSection] }⟩

/-- An oriented three-manifold with torus ends, compact outside them: the interior of a compact
oriented three-manifold bounded by tori, with collars. -/
structure TorusManifold where
  /-- The space. -/
  carrier : Type
  [topologicalSpace : TopologicalSpace carrier]
  [t2Space : T2Space carrier]
  [secondCountable : SecondCountableTopology carrier]
  [chartedSpace : ChartedSpace (EuclideanSpace ℝ (Fin 3)) carrier]
  [isManifold : IsManifold (𝓡 3) ∞ carrier]
  /-- The orientation. -/
  orientation : Manifold.Orientation (𝓡 3) carrier
  /-- The number of ends. -/
  numEnds : ℕ
  /-- The ends, the coordinate growing towards the missing boundary. -/
  torusEnd : Fin numEnds → C(Torus × ℝ, carrier)
  /-- An end is open and embedded. -/
  isOpenEmbedding_torusEnd : ∀ i, Topology.IsOpenEmbedding (torusEnd i)
  /-- An end is smooth, as is its inverse. -/
  isLocalDiffeomorph_torusEnd : ∀ i, IsLocalDiffeomorph endModel (𝓡 3) ∞ (torusEnd i)
  /-- Different ends are disjoint. -/
  disjoint_torusEnd : Pairwise fun i j => Disjoint (range (torusEnd i)) (range (torusEnd j))
  /-- The closed half of an end is closed. -/
  isClosed_image_torusEnd : ∀ i, IsClosed (torusEnd i '' {p | 0 ≤ p.2})
  /-- The manifold is compact outside the open halves of its ends. -/
  isCompact_compl : IsCompact (⋃ i, torusEnd i '' {p | 0 < p.2})ᶜ

-- Abbreviations: the kernel then compares the spaces of two manifolds without their ends.
set_option warn.classDefReducibility false in
@[instance] abbrev instTopologicalSpaceCarrier (E : TorusManifold) :
    TopologicalSpace E.carrier :=
  E.topologicalSpace

instance (E : TorusManifold) : T2Space E.carrier := E.t2Space

instance (E : TorusManifold) : SecondCountableTopology E.carrier := E.secondCountable

set_option warn.classDefReducibility false in
@[instance] abbrev instChartedSpaceCarrier (E : TorusManifold) :
    ChartedSpace (EuclideanSpace ℝ (Fin 3)) E.carrier :=
  E.chartedSpace

instance (E : TorusManifold) : IsManifold (𝓡 3) ∞ E.carrier := E.isManifold

namespace TorusManifold

variable (E M : TorusManifold)

/-- A piece without ends is a closed manifold. -/
theorem compactSpace_of_numEnds_eq_zero (h : E.numEnds = 0) : CompactSpace E.carrier := by
  have hE : IsEmpty (Fin E.numEnds) := by
    rw [h]
    infer_instance
  refine ⟨?_⟩
  simpa using E.isCompact_compl

/-- The torus of an end. -/
def torus (i : Fin E.numEnds) : C(Torus, E.carrier) :=
  (E.torusEnd i).comp (zeroSection Torus ℝ)

/-- The first homology modulo torsion. -/
abbrev H : Type :=
  integralH1 E.carrier ⧸ AddCommGroup.torsion (integralH1 E.carrier)

/-- The class modulo torsion of a homology class. -/
def classMap : integralH1 E.carrier →+ E.H :=
  QuotientAddGroup.mk' _

theorem surjective_classMap : Function.Surjective E.classMap :=
  QuotientAddGroup.mk'_surjective _

/-- A class of `H¹` is admissible when it is non-zero and is non-zero on every end torus.  The
first condition only matters without ends: the zero class of a closed piece is on the wall, and
the series of the classes on its two sides may differ. -/
def IsAdmissible (α : E.H →+ ℤ) : Prop :=
  α ≠ 0 ∧ ∀ i, ∃ c : integralH1 Torus, α (E.classMap (integralH1.map (E.torus i) c)) ≠ 0

/-- On a closed piece the admissible classes are the non-zero ones. -/
theorem isAdmissible_of_numEnds_eq_zero (h : E.numEnds = 0) {α : E.H →+ ℤ} (hα : α ≠ 0) :
    E.IsAdmissible α :=
  ⟨hα, fun i => absurd i.isLt (by omega)⟩

variable {E M}

/-- The map on homology modulo torsion of a continuous map. -/
def mapH (f : C(E.carrier, M.carrier)) : E.H →+ M.H :=
  QuotientAddGroup.map _ _ (integralH1.map f).toAddMonoidHom fun _ hx =>
    (integralH1.map f).toAddMonoidHom.isOfFinAddOrder hx

theorem mapH_classMap (f : C(E.carrier, M.carrier)) (c : integralH1 E.carrier) :
    mapH f (E.classMap c) = M.classMap (integralH1.map f c) :=
  rfl

/-- The class of the core of an embedded product of the circle and a real normed space. -/
def coreClass {F : Type} [NormedAddCommGroup F] (g : C(Circle × F, M.carrier)) : M.H :=
  M.classMap (integralH1.map (g.comp (zeroSection Circle F)) integralH1.circleGenerator)

/-- A map which factors through a product of the circle and a real normed space has image in
the multiples of the core. -/
theorem map_mem_zmultiples_core {X F : Type} [TopologicalSpace X] [NormedAddCommGroup F]
    [NormedSpace ℝ F] (g : C(Circle × F, M.carrier)) (f : C(X, Circle × F))
    (c : integralH1 X) :
    M.classMap (integralH1.map (g.comp f) c) ∈ AddSubgroup.zmultiples (coreClass g) := by
  rw [integralH1.map_eq_of_homotopic ((ContinuousMap.Homotopic.refl g).comp
    (homotopic_zeroSection f)), ← ContinuousMap.comp_assoc, integralH1.map_comp_apply]
  obtain ⟨k, hk⟩ := integralH1.exists_zsmul_circleGenerator
    (integralH1.map (ContinuousMap.fst.comp f) c)
  exact ⟨k, by rw [hk, map_zsmul, map_zsmul]; rfl⟩

end TorusManifold

end SeibergWitten.TorsionSide

end
