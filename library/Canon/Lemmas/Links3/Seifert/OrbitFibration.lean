/-
Circle actions whose orbits are the fibres of a Seifert fibration.
-/
import Canon.Lemmas.Manifold3.SeifertFibred.Basic
import Canon.Lemmas.FurtherNotions.OpenSolidTorus
import Canon.Manifold.Orientation.ModelChange

/-!
# Seifert fibrations by the orbits of a circle action

A circle action on an oriented 3-manifold is locally linear when every point lies inside an
embedded solid torus `D² × S¹` on which the circle acts by `(z, w) ↦ (θ ^ p z, θ ^ q w)` with
coprime `p` and `q ≠ 0`.  Then the orbits are the fibres of a Seifert fibration.

## Main definitions

* `Published3.IsLinearTube e p q`: the action is linear with the weights `p`, `q` on the solid
  torus.

## Main results

* `Published3.IsLinearTube.exists_nhds`: the solid torus is a fibred solid torus neighbourhood of
  the orbits inside it.
* `Published3.isOrientableManifold_of_orientation`: oriented manifolds without boundary.
-/

open Metric Set Topology Manifold3
open scoped Manifold

namespace Published3

variable {M : Type*} [TopologicalSpace M]

/-- An oriented 3-manifold without boundary is an orientable 3-manifold. -/
theorem isOrientableManifold_of_orientation [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) 1 M] [T2Space M] [SecondCountableTopology M]
    (o : Manifold.Orientation (𝓡 3) M) : IsOrientableManifold M :=
  (IsOrientableManifold.of_isOrientable (M := Manifold.OverHalfSpace 3 M)
    ⟨Manifold.OverHalfSpace.orientation 3 o⟩).of_homeomorph
      (Manifold.ModelChange.homeomorph _ M _).symm

variable [MulAction Circle M]

/-- The solid torus `e` is embedded and the circle acts on it linearly, with the coprime weights `p`
on the disc and `q ≠ 0` on the core. -/
structure IsLinearTube (e : closedBall (0 : ℂ) 1 × Circle → M) (p q : ℤ) : Prop where
  isClosedEmbedding : IsClosedEmbedding e
  isCoprime : IsCoprime p q
  ne_zero : q ≠ 0
  smul_eq : ∀ (θ : Circle) (z : closedBall (0 : ℂ) 1) (w : Circle), θ • e (z, w) =
    e (⟨(θ ^ p : Circle), mem_closedBall_zero_iff.2 (Circle.norm_coe _).le⟩ * z, θ ^ q * w)

namespace IsLinearTube

variable {e : closedBall (0 : ℂ) 1 × Circle → M} {p q : ℤ}

/-- Two points of the solid torus lie in one orbit when they lie on one fibre of the fibred solid
torus. -/
theorem orbitRel_iff (h : IsLinearTube e p q) (x y : closedBall (0 : ℂ) 1 × Circle) :
    MulAction.orbitRel Circle M (e x) (e y) ↔ fibredSolidTorus p q x y := by
  refine Iff.trans ?_ ⟨(fibredSolidTorus p q).symm, (fibredSolidTorus p q).symm⟩
  rw [MulAction.orbitRel_apply, MulAction.mem_orbit_iff]
  refine exists_congr fun θ => ?_
  rw [show y = (y.1, y.2) from rfl, h.smul_eq]
  refine ⟨fun h' => ?_, fun h' => congrArg e (Prod.ext (Subtype.ext h'.1.symm) h'.2.symm)⟩
  have h1 := h.isClosedEmbedding.injective h'
  exact ⟨(congrArg (fun x : closedBall (0 : ℂ) 1 × Circle => (x.1 : ℂ)) h1).symm,
    (congrArg Prod.snd h1).symm⟩

/-- An orbit that meets the solid torus lies in it. -/
theorem mem_range (h : IsLinearTube e p q) {x y : M} (hx : x ∈ range e)
    (hy : MulAction.orbitRel Circle M x y) : y ∈ range e := by
  obtain ⟨⟨z, w⟩, rfl⟩ := hx
  obtain ⟨θ, hθ⟩ := (MulAction.orbitRel Circle M).symm hy
  exact ⟨_, (h.smul_eq θ z w).symm.trans hθ⟩

/-- The solid torus is a fibred solid torus neighbourhood of the orbits inside it. -/
theorem exists_nhds [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] (h : IsLinearTube e p q)
    {x : closedBall (0 : ℂ) 1 × Circle} (hx : ‖(x.1 : ℂ)‖ < 1) :
    ∃ (N : Set M) (p q : ℤ) (e' : N ≃ₜ closedBall (0 : ℂ) 1 × Circle),
      N ∈ 𝓝ˢ {y | (MulAction.orbitRel Circle M).r y (e x)} ∧
        (∀ a ∈ N, ∀ b, (MulAction.orbitRel Circle M).r a b → b ∈ N) ∧ IsCoprime p q ∧ q ≠ 0 ∧
          ∀ a b : N, (MulAction.orbitRel Circle M).r a b ↔
            (fibredSolidTorus p q).r (e' a) (e' b) := by
  refine ⟨range e, p, q, h.isClosedEmbedding.isEmbedding.toHomeomorph.symm, ?_,
    fun a ha b hab => h.mem_range ha hab, h.isCoprime, h.ne_zero, fun a b => ?_⟩
  · have ho := FurtherNotions.isOpen_image_openSolidTorus h.isClosedEmbedding.continuous
      h.isClosedEmbedding.injective
    refine mem_nhdsSet_iff_forall.2 fun y hy => Filter.mem_of_superset (ho.mem_nhds ?_)
      (image_subset_range _ _)
    obtain ⟨y, rfl⟩ := h.mem_range (mem_range_self x) ((MulAction.orbitRel Circle M).symm hy)
    obtain ⟨θ, h1, -⟩ := (h.orbitRel_iff y x).1 hy
    refine ⟨y, ?_, rfl⟩
    rw [h1, norm_mul, Circle.norm_coe, one_mul] at hx
    exact hx
  · rw [← h.orbitRel_iff]
    have ha : ∀ a : range e, e (h.isClosedEmbedding.isEmbedding.toHomeomorph.symm a) = a := fun a =>
      congrArg Subtype.val (h.isClosedEmbedding.isEmbedding.toHomeomorph.apply_symm_apply a)
    rw [ha, ha]

end IsLinearTube

end Published3
