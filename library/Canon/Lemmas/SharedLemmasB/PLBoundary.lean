import Canon.BlobComplex.Manifold
import Canon.Lemmas.TopManifold.NhdsChart
import Canon.StatementNotions.PLManifold

/-!
# The boundary of a piecewise-linear manifold and of the underlying topological manifold

The blob complex is defined for compact topological manifolds, `BlobComplex.Manifold`, and for
compact piecewise-linear ones, `PLBlob.Manifold`.  Forgetting the piecewise-linear structure leads
from the second kind to the first, and the two notions of a boundary agree: the boundary of the
underlying topological manifold is the topological manifold underlying the boundary.

## Main results

* `SharedLemmasB.toTopological`: the topological manifold underlying a piecewise-linear one.
* `SharedLemmasB.boundaryHomeo`: the two boundaries are homeomorphic, over the inclusions.
* `SharedLemmasB.boundaryHomeo_boundary`: the homeomorphisms are compatible with those that a
  piecewise-linear homeomorphism induces on the boundaries.
-/

open Set Topology

noncomputable section

namespace SharedLemmasB

variable {k : ℕ}

open PLBlob (cube)

/-- The cube of one dimension more is the product of the cube and the unit interval. -/
def cubeSucc (k : ℕ) : cube (k + 1) ≃ₜ cube k × unitInterval :=
  Continuous.homeoOfEquivCompactToT2
    (f := { toFun := fun z => (⟨fun i => z.1 i.succ, fun i => z.2.1 i.succ, fun i => z.2.2 i.succ⟩,
              ⟨z.1 0, z.2.1 0, z.2.2 0⟩)
            invFun := fun p => ⟨Fin.cons p.2.1 p.1.1,
              fun i => Fin.cases p.2.2.1 (fun i => p.1.2.1 i) i,
              fun i => Fin.cases p.2.2.2 (fun i => p.1.2.2 i) i⟩
            left_inv := fun z => Subtype.ext (Fin.cons_self_tail z.1)
            right_inv := fun _ => rfl })
    (((continuous_pi fun i => (continuous_apply (i : Fin k).succ).comp
      continuous_subtype_val).subtype_mk _).prodMk
        (((continuous_apply 0).comp continuous_subtype_val).subtype_mk _))

/-- The cube is a topological manifold. -/
theorem isTopologicalManifold_cube : ∀ k : ℕ, TopManifold.IsTopologicalManifold k (cube k)
  | 0 => TopManifold.isTopologicalManifold_zero_iff.2 ⟨inferInstance, inferInstance⟩
  | k + 1 => (BlobComplex.Manifold.isTopologicalManifold_prodInterval
      ⟨cube k, isTopologicalManifold_cube k⟩).of_homeomorph (cubeSucc k).symm

/-- A compact piecewise-linear manifold is a topological manifold: its charts to cubes, followed
by charts of the cubes, are topological charts. -/
theorem isTopologicalManifold (X : PLBlob.Manifold k) : TopManifold.IsTopologicalManifold k X := by
  refine ⟨inferInstance, inferInstance, fun x => ?_⟩
  obtain ⟨B, hBX, hBx, ⟨e⟩⟩ := X.isLocallyCube x x.2
  have g : ↥(Subtype.val ⁻¹' B : Set X) ≃ₜ (univ : Set (cube k)) :=
    ((IsEmbedding.subtypeVal (p := (· ∈ X.carrier))).homeomorphOfSubsetRange
      (hBX.trans Subtype.range_coe.superset)).trans
        (e.toHomeomorph.trans (Homeomorph.Set.univ _).symm)
  obtain ⟨Φ, hΦ, -, -⟩ := TopManifold.exists_chart_of_nhds_homeomorph
    (preimage_coe_mem_nhds_subtype.2 hBx) isOpen_univ g
  rcases (isTopologicalManifold_cube k).2.2 (Φ x) with ⟨Ψ, hΨ⟩ | ⟨h, Ψ, hΨ, h0⟩
  · exact Or.inl ⟨Φ.trans Ψ, by simpa using ⟨hΦ, hΨ⟩⟩
  · exact Or.inr ⟨h, Φ.trans Ψ, by simpa using ⟨hΦ, hΨ⟩, h0⟩

/-- The topological manifold underlying a compact piecewise-linear manifold. -/
def toTopological (X : PLBlob.Manifold k) : BlobComplex.Manifold k :=
  ⟨X, isTopologicalManifold X⟩

/-- **The two notions of a boundary agree**: the topological manifold underlying the boundary of a
piecewise-linear manifold is the boundary of the underlying topological manifold. -/
def boundaryHomeo (X : PLBlob.Manifold (k + 1)) :
    toTopological X.boundary ≃ₜ (toTopological X).boundary where
  toFun x := ⟨X.incl x, PLBlob.Manifold.mem_range_incl_iff.1 ⟨x, rfl⟩⟩
  invFun y := ⟨y.1.1, (PLBlob.mem_boundarySet_iff y.1).2 y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_inclusion X.boundary_subset).subtype_mk _
  continuous_invFun := Continuous.subtype_mk (continuous_subtype_val (p := (· ∈ X.carrier)) |>.comp
    (toTopological X).boundaryIncl.continuous) _

/-- The homeomorphism of the two boundaries lies over their inclusions into the manifold. -/
theorem boundaryIncl_boundaryHomeo (X : PLBlob.Manifold (k + 1)) (x : X.boundary) :
    (toTopological X).boundaryIncl (boundaryHomeo X x) = X.incl x :=
  rfl

/-- A piecewise-linear homeomorphism induces the same map on the boundary in both senses. -/
theorem boundaryHomeo_boundary {X Y : PLBlob.Manifold (k + 1)} (e : X.Homeo Y) (x : X.boundary) :
    boundaryHomeo Y (e.boundary x) =
      BlobComplex.Manifold.boundaryMap (X := toTopological X) (Y := toTopological Y)
        e.toHomeomorph (boundaryHomeo X x) :=
  rfl

end SharedLemmasB
