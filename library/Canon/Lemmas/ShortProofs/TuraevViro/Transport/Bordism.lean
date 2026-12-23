/-
A triangulated cobordism with corners carried along isomorphisms.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.Transport.Surface

/-!
# Triangulated cobordisms under isomorphisms

A triangulation of a collapsed cobordism is one of the cobordism whose ends are read through
isomorphisms of surfaces, between the carried triangulations, with the same state sum.

## Main definitions

* `ShortProofs.TuraevViroExtended.relabelTargetTriangulation`, `relabelSourceTriangulation`: the
  carried triangulations.

## Main results

* `ShortProofs.TuraevViroExtended.value_relabelTargetTriangulation`,
  `value_relabelSourceTriangulation`: their values.
-/

open scoped Manifold ContDiff
open BordismB

universe w v u

noncomputable section

namespace ShortProofs.TuraevViroExtended

open CategoryTheory MonoidalCategory TensorCat TuraevViro

variable {N : ClosedOrientedManifold 1} {reversed : Bool}
  {S S' U : BordismB (ClosedOrientedManifold.empty 1) N} {ι : Type} {p : ι → N.carrier}
  {W : TwoBordism S S'} {T : SurfaceTriangulation reversed S p}
  {T' : SurfaceTriangulation reversed S' p} (K : CobordismTriangulation W T T')

/-- An isomorphism of the target surfaces carries a triangulation of a cobordism to one of the
cobordism with that target, ending in the carried triangulation. -/
def relabelTargetTriangulation (q : CollarDiffeo S' U) :
    CobordismTriangulation (W.relabelTarget q.toDiffeomorph q.preserves q.inCollar q.outCollar) T
      (transportSurface T' q) where
  triangulation := K.triangulation
  relative := copyRelative (P := _) rfl (positiveOrderings_eq T' q) rfl K.relative
  source_point x hx hy := by
    have key : ∀ f, f = K.relative.source → ∀ hy : (stdSimplex.map f x :
        Fin K.triangulation.numVertices → ℝ) ∈ K.triangulation.complex.stdRealization,
        K.triangulation.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)) := by
      rintro f rfl hy
      exact K.source_point x hx hy
    exact key _ (source_copyRelative rfl (positiveOrderings_eq T' q) rfl K.relative) hy
  target_point x hx hy := by
    have key : ∀ f, f = K.relative.target → ∀ hy : (stdSimplex.map f x :
        Fin K.triangulation.numVertices → ℝ) ∈ K.triangulation.complex.stdRealization,
        K.triangulation.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩)) := by
      rintro f rfl hy
      exact K.target_point x hx hy
    refine (key _ (target_copyRelative rfl (positiveOrderings_eq T' q) rfl K.relative) hy).trans
      (congrArg (fun a => Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, a))) ?_)
    exact (q.toDiffeomorph.symm_apply_apply _).symm

/-- An isomorphism of the source surfaces carries a triangulation of a cobordism to one of the
cobordism with that source, starting in the carried triangulation. -/
def relabelSourceTriangulation (q : CollarDiffeo S U) :
    CobordismTriangulation
      (W.relabelSource q.symm.toDiffeomorph q.symm.preserves q.symm.inCollar q.symm.outCollar)
      (transportSurface T q) T' where
  triangulation := K.triangulation
  relative := copyRelative (positiveOrderings_eq T q) (P' := _) rfl rfl K.relative
  source_point x hx hy := by
    have key : ∀ f, f = K.relative.source → ∀ hy : (stdSimplex.map f x :
        Fin K.triangulation.numVertices → ℝ) ∈ K.triangulation.complex.stdRealization,
        K.triangulation.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, T.triangulation.toHomeomorph ⟨_, hx⟩)) := by
      rintro f rfl hy
      exact K.source_point x hx hy
    refine (key _ (source_copyRelative (positiveOrderings_eq T q) rfl rfl K.relative) hy).trans
      (congrArg (fun a => Quot.mk _ (W.sourceCollar (⟨0, le_rfl⟩, a))) ?_)
    exact (q.toDiffeomorph.symm_apply_apply _).symm
  target_point x hx hy := by
    have key : ∀ f, f = K.relative.target → ∀ hy : (stdSimplex.map f x :
        Fin K.triangulation.numVertices → ℝ) ∈ K.triangulation.complex.stdRealization,
        K.triangulation.toHomeomorph ⟨_, hy⟩ =
          Quot.mk _ (W.targetCollar (⟨0, le_rfl⟩, T'.triangulation.toHomeomorph ⟨_, hx⟩)) := by
      rintro f rfl hy
      exact K.target_point x hx hy
    exact key _ (target_copyRelative (positiveOrderings_eq T q) rfl rfl K.relative) hy

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]
  [RigidCategory C] [PivotalCategoryB C] [IsSpherical C] [IsFusion k C]
  (Y : ι → Center C)
  (r : {r : SimpleClass C → k // (∀ i, r i ^ 2 • 𝟙 (𝟙_ C) = PivotalCategoryB.dim i.out) ∧
    (∀ i, r (SimpleClass.dual k i) = r i) ∧ r (SimpleClass.unit k C) = 1})
  (D : {D : k // TensorCat.IsGlobalDimension k C D})

/-- The state sum into the carried target is the old one followed by the identification. -/
theorem map_relabelTargetTriangulation (q : CollarDiffeo S' U) (x : T.closure.space k Y) :
    (relabelTargetTriangulation K q).relative.map k Y r D x =
      transportEquiv T' q k Y (K.relative.map k Y r D x) :=
  map_copyRelative k (P := _) rfl (positiveOrderings_eq T' q) rfl K.relative Y r D x

/-- The state sum out of the carried source is the old one after the identification. -/
theorem map_relabelSourceTriangulation (q : CollarDiffeo S U) (x : T.closure.space k Y) :
    (relabelSourceTriangulation K q).relative.map k Y r D (transportEquiv T q k Y x) =
      K.relative.map k Y r D x :=
  map_copyRelative k (positiveOrderings_eq T q) (P' := _) rfl rfl K.relative Y r D x

set_option maxHeartbeats 1000000 in
-- comparing the cell decompositions of the two triangulations unfolds both
/-- The value into the carried target is the old one followed by the identification. -/
theorem value_relabelTargetTriangulation (q : CollarDiffeo S' U) (x : T.closure.space k Y) :
    (relabelTargetTriangulation K q).value k Y r D x =
      transportEquiv T' q k Y (K.value k Y r D x) :=
  (congrArg ((transportSurface T' q).closure.projector k Y ⟨r.1, r.2.1⟩)
    (map_relabelTargetTriangulation K k Y r D q x)).trans
    (transportEquiv_projector T' q k Y ⟨r.1, r.2.1⟩ _).symm

/-- The value out of the carried source is the old one after the identification. -/
theorem value_relabelSourceTriangulation (q : CollarDiffeo S U) (x : T.closure.space k Y) :
    (relabelSourceTriangulation K q).value k Y r D (transportEquiv T q k Y x) =
      K.value k Y r D x :=
  congrArg (T'.closure.projector k Y ⟨r.1, r.2.1⟩) (map_relabelSourceTriangulation K k Y r D q x)

end ShortProofs.TuraevViroExtended
