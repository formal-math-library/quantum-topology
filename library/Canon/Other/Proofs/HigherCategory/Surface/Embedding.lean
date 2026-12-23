import Canon.Other.Proofs.HigherCategory.SimplicialSpace.Index
import Canon.Other.Proofs.HigherCategory.SimplicialSpace.TopologicalSimplex
import Canon.Other.Proofs.Lemmas.Manifold.OpensDifferential
import Canon.Other.Proofs.Manifold.SurfaceWithCorners
import Mathlib.AlgebraicTopology.SimplicialCategory.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.UnitInterval

/-!
# Surfaces and their spaces of framed or oriented embeddings

The topological category of finitary surfaces with corners, framed or oriented, with disjoint
union, is presented over finite pointed sets: over `⟨m⟩` an object is an `m`-tuple of disjoint
open parts of a surface, of which maps see only these parts.
-/

open CategoryTheory MonoidalCategory Opposite Module Set TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Canon

/-- A tuple of framed or oriented finitary surfaces with corners, indexed by a finite pointed set:
disjoint open parts of one structured surface, one for each point other than the base point.


-/
structure LabelledSurface (k : SurfaceStructureKind) (X : SegalGamma) where
  /-- The surface containing the parts. -/
  space : Type
  [topology : TopologicalSpace space]
  [t2 : T2Space space]
  [charted : ChartedSpace (EuclideanQuadrant 2) space]
  [isManifold : IsManifold surfaceModel ∞ space]
  /-- Its framing or orientation. -/
  tangent : SurfaceStructure space k
  /-- The parts. -/
  part : Fin X.card → Opens space
  disjoint : Pairwise fun i j ↦ Disjoint (part i) (part j)
  finitary : ∀ i, IsFinitarySurface (part i : Set space)

namespace LabelledSurface

variable {k : SurfaceStructureKind} {X Y Z : SegalGamma}

instance (A : LabelledSurface k X) : TopologicalSpace A.space := A.topology
instance (A : LabelledSurface k X) : T2Space A.space := A.t2
instance (A : LabelledSurface k X) : ChartedSpace (EuclideanQuadrant 2) A.space := A.charted
instance (A : LabelledSurface k X) : IsManifold surfaceModel ∞ A.space := A.isManifold

/-- The union of the parts, an open surface. -/
abbrev support (A : LabelledSurface k X) : Opens A.space := ⨆ i, A.part i

/-- Disjoint union along a map of finite pointed sets: parts with one image are united and those
sent to the base point are forgotten. -/
def push (f : X ⟶ Y) (A : LabelledSurface k X) : LabelledSurface k Y where
  space := A.space
  tangent := A.tangent
  part j := ⨆ i : {i // f.toFun i = some j}, A.part i
  disjoint j j' hne := by
    refine Opens.coe_disjoint.1 (Set.disjoint_left.2 fun x hx hx' ↦ ?_)
    obtain ⟨⟨i, hi⟩, hxi⟩ := Opens.mem_iSup.1 hx
    obtain ⟨⟨i', hi'⟩, hxi'⟩ := Opens.mem_iSup.1 hx'
    refine (Opens.coe_disjoint.2 (A.disjoint fun h ↦ hne ?_)).le_bot ⟨hxi, hxi'⟩
    exact Option.some.inj (hi.symm.trans ((congrArg f.toFun h).trans hi'))
  finitary j := IsFinitarySurface.iSup_opens
    (fun _ _ hne ↦ A.disjoint fun h ↦ hne (Subtype.ext h)) fun i ↦ A.finitary i

theorem push_id (A : LabelledSurface k X) : A.push (𝟙 X) = A := by
  obtain ⟨space, tangent, part, hd, hf⟩ := A
  simp only [push]
  congr 1
  funext j
  refine le_antisymm (iSup_le fun i ↦ le_of_eq (congrArg part (Option.some.inj i.2))) ?_
  exact le_iSup (fun i : {i // (𝟙 X : X ⟶ X).toFun i = some j} ↦ part i) ⟨j, rfl⟩

theorem push_comp (f : X ⟶ Y) (g : Y ⟶ Z) (A : LabelledSurface k X) :
    A.push (f ≫ g) = (A.push f).push g := by
  obtain ⟨space, tangent, part, hd, hf⟩ := A
  simp only [push]
  congr 1
  funext c
  refine le_antisymm (iSup_le fun i ↦ ?_) (iSup_le fun j ↦ iSup_le fun i ↦ ?_)
  · obtain ⟨j, hj, hc⟩ := Option.bind_eq_some_iff.1 i.2
    exact le_trans (le_iSup (fun a : {a // f.toFun a = some j} ↦ part a) ⟨i.1, hj⟩)
      (le_iSup (fun b : {b // g.toFun b = some c} ↦
        ⨆ a : {a // f.toFun a = some b.1}, part a.1) ⟨j, hc⟩)
  · exact le_iSup (fun a : {a // (f ≫ g).toFun a = some c} ↦ part a)
      ⟨i.1, Option.bind_eq_some_iff.2 ⟨j.1, i.2, j.2⟩⟩

/-- The vectors of the framing of a framed surface, in the preferred charts. -/
def frame (A : LabelledSurface .framed X) (a : Fin 2) (x : A.space) : EuclideanSpace ℝ (Fin 2) :=
  SurfaceFraming.vec (M := A.space) A.tangent a x

/-- The orientation of an oriented surface at a point. -/
def orientation (A : LabelledSurface .oriented X) (x : A.space) :
    Orientation ℝ (EuclideanSpace ℝ (Fin 2))
      (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
  (show ManifoldOrientation surfaceModel A.space from A.tangent).orient x

theorem support_push_le (f : X ⟶ Y) (A : LabelledSurface k X) :
    (A.push f).support ≤ A.support :=
  iSup_le fun _ ↦ iSup_le fun i ↦ le_iSup A.part i.1

end LabelledSurface

/-- The differential of a map between open subsets of surfaces, in the preferred charts. -/
noncomputable abbrev opensDifferential {M N : Type} [TopologicalSpace M]
    [ChartedSpace (EuclideanQuadrant 2) M] [TopologicalSpace N]
    [ChartedSpace (EuclideanQuadrant 2) N] {U : Opens M} {V : Opens N} (f : U → V) (x : U) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  mfderiv surfaceModel surfaceModel f x

/-- What an `l`-simplex of embeddings carries beyond the maps. For framed surfaces it is a homotopy
from the framing of the source to the one pulled back from the target, recorded by the invertible
matrices which express the source framing in the moving one: the identity at time `0` and at time
`1` the differential read in the two frames. For oriented surfaces it says that orientations are
preserved.


-/
def EmbeddingChange : ∀ (k : SurfaceStructureKind) {X : SegalGamma} (A B : LabelledSurface k X)
    (l : ℕ), C(TopologicalSimplex l × A.support, B.support) → Type
  | .framed, _, A, B, l, f =>
    {h : C((TopologicalSimplex l × A.support) × I, Matrix (Fin 2) (Fin 2) ℝ) //
      (∀ q, (h q).det ≠ 0) ∧ (∀ p, h (p, 0) = 1) ∧
      ∀ p a, opensDifferential (fun x ↦ f (p.1, x)) p.2 (A.frame a p.2.1) =
        ∑ b, h (p, 1) b a • B.frame b (f p).1}
  | .oriented, _, A, B, _, f =>
    PLift (∀ p, PreservesOrientation (opensDifferential (fun x ↦ f (p.1, x)) p.2).toLinearMap
      (A.orientation p.2.1) (B.orientation (f p).1))

/-- An `l`-simplex of the space of embeddings of tuples of framed or oriented surfaces: a
continuous family over the topological `l`-simplex of smooth open embeddings carrying each part
into the part of the same index, with framing homotopies or preserving orientations.


-/
structure SurfaceEmbeddingFamily {k : SurfaceStructureKind} {X : SegalGamma}
    (A B : LabelledSurface k X) (l : ℕ) where
  /-- The family of embeddings. -/
  toFun : C(TopologicalSimplex l × A.support, B.support)
  isOpenEmbedding : ∀ s, Topology.IsOpenEmbedding fun x : A.support ↦ toFun (s, x)
  smooth : ∀ s, ContMDiff surfaceModel surfaceModel ∞ fun x : A.support ↦ toFun (s, x)
  bijective_differential : ∀ p : TopologicalSimplex l × A.support,
    Function.Bijective (opensDifferential (fun x ↦ toFun (p.1, x)) p.2)
  part_mem : ∀ s (x : A.support) i, x.1 ∈ A.part i → (toFun (s, x)).1 ∈ B.part i
  /-- The homotopies of framings, or the preservation of orientations. -/
  change : EmbeddingChange k A B l toFun

namespace EmbeddingChange

variable {X : SegalGamma} {l l' : ℕ}

/-- The change pulled back along a map of simplices. -/
noncomputable def comap : ∀ {k : SurfaceStructureKind} {A B : LabelledSurface k X}
    {f : C(TopologicalSimplex l × A.support, B.support)}
    (u : C(TopologicalSimplex l', TopologicalSimplex l)), EmbeddingChange k A B l f →
      EmbeddingChange k A B l'
        (f.comp ⟨fun p ↦ (u p.1, p.2), (u.continuous.comp continuous_fst).prodMk continuous_snd⟩)
  | .framed, _, _, _, u, h =>
    ⟨h.1.comp ⟨fun q ↦ ((u q.1.1, q.1.2), q.2),
      ((u.continuous.comp (continuous_fst.comp continuous_fst)).prodMk
        (continuous_snd.comp continuous_fst)).prodMk continuous_snd⟩,
    fun _ ↦ h.2.1 _, fun _ ↦ h.2.2.1 _, fun p a ↦ h.2.2.2 (u p.1, p.2) a⟩
  | .oriented, _, _, _, u, h => ⟨fun p ↦ h.down (u p.1, p.2)⟩

end EmbeddingChange

namespace SurfaceEmbeddingFamily

variable {k : SurfaceStructureKind} {X Y : SegalGamma} {A B C D : LabelledSurface k X} {l l' : ℕ}

theorem mdifferentiable (f : SurfaceEmbeddingFamily A B l) (s : TopologicalSimplex l) :
    MDifferentiable surfaceModel surfaceModel fun x : A.support ↦ f.toFun (s, x) :=
  (f.smooth s).mdifferentiable (by simp)

/-- The family pulled back along a continuous map of simplices. -/
noncomputable def comap (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (f : SurfaceEmbeddingFamily A B l) : SurfaceEmbeddingFamily A B l' where
  toFun := f.toFun.comp
    ⟨fun p ↦ (u p.1, p.2), (u.continuous.comp continuous_fst).prodMk continuous_snd⟩
  isOpenEmbedding s := f.isOpenEmbedding (u s)
  smooth s := f.smooth (u s)
  bijective_differential p := f.bijective_differential (u p.1, p.2)
  part_mem s := f.part_mem (u s)
  change := f.change.comap u

/-- The homotopy of framings of a family of framed embeddings. -/
def homotopy {A B : LabelledSurface .framed X} (f : SurfaceEmbeddingFamily A B l) :
    C((TopologicalSimplex l × A.support) × I, Matrix (Fin 2) (Fin 2) ℝ) :=
  f.change.1

theorem ext_framed {A B : LabelledSurface .framed X} {f g : SurfaceEmbeddingFamily A B l}
    (h : f.toFun = g.toFun) (h' : ∀ q, f.homotopy q = g.homotopy q) : f = g := by
  obtain ⟨f, _, _, _, _, c⟩ := f
  obtain ⟨g, _, _, _, _, c'⟩ := g
  obtain rfl : f = g := h
  obtain rfl : c = c' := Subtype.ext (ContinuousMap.ext h')
  rfl

theorem ext_oriented {A B : LabelledSurface .oriented X} {f g : SurfaceEmbeddingFamily A B l}
    (h : f.toFun = g.toFun) : f = g := by
  obtain ⟨f, _, _, _, _, ⟨_⟩⟩ := f
  obtain ⟨g, _, _, _, _, ⟨_⟩⟩ := g
  obtain rfl : f = g := h
  rfl

theorem comap_id (f : SurfaceEmbeddingFamily A B l) :
    f.comap (ContinuousMap.id _) = f := by
  cases k with
  | framed => exact ext_framed rfl fun _ ↦ rfl
  | oriented => exact ext_oriented rfl

theorem comap_comap {l'' : ℕ} (u : C(TopologicalSimplex l', TopologicalSimplex l))
    (v : C(TopologicalSimplex l'', TopologicalSimplex l')) (f : SurfaceEmbeddingFamily A B l) :
    f.comap (u.comp v) = (f.comap u).comap v := by
  cases k with
  | framed => exact ext_framed rfl fun _ ↦ rfl
  | oriented => exact ext_oriented rfl

end SurfaceEmbeddingFamily

/-- The space of embeddings between two tuples of surfaces, as the simplicial set of continuous
families.

-/
noncomputable def surfaceEmbeddingSpace {k : SurfaceStructureKind} {X : SegalGamma}
    (A B : LabelledSurface k X) : SSet.{0} where
  obj L := SurfaceEmbeddingFamily A B L.unop.len
  map u := ↾fun f ↦ f.comap (TopologicalSimplex.map u.unop)
  map_id _ := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change f.comap _ = f
    rw [unop_id, TopologicalSimplex.map_id]
    exact f.comap_id
  map_comp u v := ConcreteCategory.hom_ext _ _ fun f ↦ by
    change f.comap _ = (f.comap _).comap _
    rw [unop_comp, TopologicalSimplex.map_comp]
    exact SurfaceEmbeddingFamily.comap_comap _ _ f

end Canon
