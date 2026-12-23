/-
Dehn surgery along an embedded solid torus, as a relation between topological spaces.
-/
import Canon.Manifold3.DehnFilling

/-!
# Dehn surgery along a solid torus

A knot with a closed tubular neighbourhood in a space `M` is given by an embedding `ν` of the
solid torus `S¹ × D²`, that is `Circle × Metric.closedBall (0 : ℂ) 1`, into `M` which maps the
open solid torus onto an open set; the knot is the image of the core `S¹ × {0}`.  On the boundary
torus there are the meridian `u ↦ ν (1, u)` and the longitude `u ↦ ν (u, 1)` of the solid torus.

* `Manifold3.IsDehnSurgeryAlong ν p q W`: the space `W` is obtained from `M` by removing the image
  of the open solid torus and gluing a solid torus back, so that its meridian is glued onto the
  curve that runs `p` times along the meridian and `q` times along the longitude, for coprime
  integers `p` and `q`.

No smoothness is involved: `ν` is a topological embedding.
-/

namespace Manifold3

/-- The closed curve `u ↦ (u ^ q, u ^ p)` on the boundary torus `S¹ × ∂D²` of the solid torus
`S¹ × D²`: as `u` runs once around the circle, it runs `p` times around the disc factor and `q`
times around the circle factor. -/
noncomputable def IsDehnSurgeryAlong.slope (p q : ℤ) (u : Circle) :
    Circle × Metric.closedBall (0 : ℂ) 1 :=
  (u ^ q, ⟨((u ^ p : Circle) : ℂ), mem_closedBall_zero_iff.mpr (Circle.norm_coe (u ^ p)).le⟩)

/-- `IsDehnSurgeryAlong ν p q W` says that the space `W` is obtained from the space `M` by Dehn
surgery along the solid torus `ν : S¹ × D² → M` with slope `p μ + q λ`, where `μ` is the meridian
`u ↦ ν (1, u)` and `λ` is the longitude `u ↦ ν (u, 1)` of the solid torus: the map `ν` is a
topological embedding that maps the open solid torus onto an open subset of `M`, so that its
image is a neighbourhood of the knot `ν (S¹ × {0})`; the integers `p` and `q` are coprime; and
`W` is a Dehn filling (`IsDehnFilling`) of the complement of the image of the open solid torus,
along the image of the boundary torus, with the slope given by the simple closed curve
`u ↦ ν (u ^ q, u ^ p)`.  So the image of the open solid torus around the knot is removed, and a
solid torus is glued back with its meridian along a curve of class `p μ + q λ`.

The pairs `(p, q)` and `(-p, -q)` give the same curve up to its direction, and `(1, 0)` is the
meridian itself.  A Dehn filling along the curve `u ↦ ν (u ^ q, u ^ p)` exists only for coprime
`p` and `q`.

See more: kegel-legendrian-knot-complement p.4
See more: kegel-legendrian-knot-complement p.5
Convention: the meridian `u ↦ ν (1, u)` and the longitude `u ↦ ν (u, 1)` are those of the parametrisation `ν`, and a slope is given by its coordinates `(p, q)` in them; no orientation of `M` is used, so the sign of `p / q` depends on `ν`; the image of the open unit discs is removed. -/
def IsDehnSurgeryAlong {M : Type*} [TopologicalSpace M]
    (ν : Circle × Metric.closedBall (0 : ℂ) 1 → M) (p q : ℤ) (W : Type*) [TopologicalSpace W] :
    Prop :=
  Topology.IsEmbedding ν ∧ IsOpen (ν '' {x | ‖(x.2 : ℂ)‖ < 1}) ∧ IsCoprime p q ∧
    ∃ c : Circle → ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ,
      (∀ u, (c u : M) = ν (IsDehnSurgeryAlong.slope p q u)) ∧
        IsDehnFilling ↥(ν '' {x | ‖(x.2 : ℂ)‖ < 1})ᶜ
          (fun _ : Fin 1 => Subtype.val ⁻¹' (ν '' {x | ‖(x.2 : ℂ)‖ = 1})) (fun _ => c) W

end Manifold3
