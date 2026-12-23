/-
The solid torus as a smooth 3-manifold with boundary over the half-space.
-/
import Canon.Lemmas.Manifold.ProdHalfSpace
import Canon.Manifold.Models.ClosedBall
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.ContMDiff.Constructions


/-!
# The solid torus

`Manifold3.SolidTorus` is the product `S¹ × D²` of Mathlib's circle and the closed unit disc
`Manifold.ClosedBall 2`, charted over `EuclideanHalfSpace 3`: a compact connected smooth
3-manifold with boundary in the setting used for 3-manifolds in this library.  It serves as a
concrete example in tests.

* `SolidTorus.ofProd`: the identity from the product, with its product smooth structure, is a
  diffeomorphism; `SolidTorus.mk`, `SolidTorus.angle`, `SolidTorus.disc` are the point with given
  coordinates and the two coordinates.
* `SolidTorus.boundary_eq`, `SolidTorus.interior_eq`: the boundary is the torus of points whose
  disc coordinate has norm one.
* `SolidTorus.core`, `SolidTorus.meridianDisc`: the core circle and a meridian disc, as smooth
  maps.
* `SolidTorus.toComplexModel`: the homeomorphism with `Metric.closedBall (0 : ℂ) 1 × Circle`.
-/

open scoped Manifold ContDiff Topology
open Set Manifold

noncomputable section

namespace Manifold3

/-- The bijection of coordinates `(t; y₀, y₁) ↦ (y₀, y₁, t)` used to chart the solid torus:
the two coordinates of the disc factor come first, the circle coordinate last. -/
def solidTorusCoord : Fin 1 ⊕ Fin 2 ≃ Fin 3 :=
  (Equiv.sumComm (Fin 1) (Fin 2)).trans finSumFinEquiv

/-- The coordinate `0` of the disc factor is the coordinate `0` of the solid torus. -/
theorem solidTorusCoord_inr_zero : solidTorusCoord (Sum.inr 0) = 0 := rfl

/-- The solid torus `S¹ × D²`: the product of the circle and the closed unit disc, charted over
the half-space of dimension three. -/
abbrev SolidTorus : Type :=
  EuclideanProdOverHalfSpace solidTorusCoord solidTorusCoord_inr_zero (Circle × ClosedBall 2)

namespace SolidTorus

/-- The identity map from the product `S¹ × D²` with its product smooth structure onto the
solid torus, as a diffeomorphism. -/
def ofProd : (Circle × ClosedBall 2) ≃ₘ^∞⟮(𝓡 1).prod (𝓡∂ 2), 𝓡∂ 3⟯ SolidTorus :=
  EuclideanProdOverHalfSpace.diffeomorph solidTorusCoord solidTorusCoord_inr_zero
    (Circle × ClosedBall 2) ∞

/-- The point of the solid torus with circle coordinate `w` and disc coordinate `x`. -/
def mk (w : Circle) (x : ClosedBall 2) : SolidTorus := ofProd (w, x)

/-- The circle coordinate of a point of the solid torus. -/
def angle (p : SolidTorus) : Circle := (ofProd.symm p).1

/-- The disc coordinate of a point of the solid torus. -/
def disc (p : SolidTorus) : ClosedBall 2 := (ofProd.symm p).2

/-- The circle coordinate of `mk w x` is `w`. -/
@[simp] theorem angle_mk (w : Circle) (x : ClosedBall 2) : angle (mk w x) = w := rfl

/-- The disc coordinate of `mk w x` is `x`. -/
@[simp] theorem disc_mk (w : Circle) (x : ClosedBall 2) : disc (mk w x) = x := rfl

/-- A point of the solid torus is determined by its two coordinates. -/
@[simp] theorem mk_angle_disc (p : SolidTorus) : mk (angle p) (disc p) = p := rfl

/-- Two points of the solid torus with the same coordinates are equal. -/
theorem ext {p q : SolidTorus} (h₁ : angle p = angle q) (h₂ : disc p = disc q) : p = q := by
  rw [← mk_angle_disc p, ← mk_angle_disc q, h₁, h₂]

/-- The circle coordinate is smooth. -/
theorem contMDiff_angle : ContMDiff (𝓡∂ 3) (𝓡 1) ∞ angle :=
  contMDiff_fst.comp ofProd.symm.contMDiff

/-- The disc coordinate is smooth. -/
theorem contMDiff_disc : ContMDiff (𝓡∂ 3) (𝓡∂ 2) ∞ disc :=
  contMDiff_snd.comp ofProd.symm.contMDiff

section

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {N : Type*} [TopologicalSpace N] [ChartedSpace H' N]

/-- A map into the solid torus is smooth as soon as its two coordinates are. -/
theorem contMDiff_mk {f : N → Circle} {g : N → ClosedBall 2} (hf : ContMDiff J (𝓡 1) ∞ f)
    (hg : ContMDiff J (𝓡∂ 2) ∞ g) : ContMDiff J (𝓡∂ 3) ∞ fun y => mk (f y) (g y) :=
  ofProd.contMDiff.comp (hf.prodMk hg)

end

/-- The boundary of the solid torus consists of the points whose disc coordinate has norm one:
it is the torus `S¹ × S¹`. -/
theorem boundary_eq : (𝓡∂ 3).boundary SolidTorus = {p | ‖(disc p).val‖ = 1} := by
  have h := EuclideanProdOverHalfSpace.boundary_eq solidTorusCoord solidTorusCoord_inr_zero
    (Circle × ClosedBall 2)
  rw [ModelWithCorners.boundary_of_boundaryless_left, ClosedBall.boundary_eq] at h
  rw [h]
  ext p
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact hq.2
  · intro hp
    exact ⟨(angle p, disc p), ⟨mem_univ _, hp⟩, rfl⟩

/-- The interior of the solid torus consists of the points whose disc coordinate has norm less
than one. -/
theorem interior_eq : (𝓡∂ 3).interior SolidTorus = {p | ‖(disc p).val‖ < 1} := by
  rw [← ModelWithCorners.compl_boundary, boundary_eq]
  ext p
  simp only [mem_compl_iff, mem_ofPred]
  exact ⟨fun h => lt_of_le_of_ne (disc p).norm_val_le h, fun h => h.ne⟩

/-- The core circle `S¹ × {0}` of the solid torus, as a map from the circle. -/
def core (w : Circle) : SolidTorus := mk w (ClosedBall.mk 0 (by simp))

/-- The core circle is smooth. -/
theorem contMDiff_core : ContMDiff (𝓡 1) (𝓡∂ 3) ∞ core :=
  contMDiff_mk contMDiff_id contMDiff_const

/-- The core circle lies in the interior of the solid torus. -/
theorem core_mem_interior (w : Circle) : core w ∈ (𝓡∂ 3).interior SolidTorus := by
  rw [interior_eq]
  simp [core]

/-- The meridian disc `{1} × D²` of the solid torus, as a map from the closed disc. -/
def meridianDisc (x : ClosedBall 2) : SolidTorus := mk 1 x

/-- The meridian disc is smooth. -/
theorem contMDiff_meridianDisc : ContMDiff (𝓡∂ 2) (𝓡∂ 3) ∞ meridianDisc :=
  contMDiff_mk contMDiff_const contMDiff_id

/-- The meridian disc meets the boundary of the solid torus exactly along its boundary circle. -/
theorem meridianDisc_mem_boundary_iff (x : ClosedBall 2) :
    meridianDisc x ∈ (𝓡∂ 3).boundary SolidTorus ↔ x ∈ (𝓡∂ 2).boundary (ClosedBall 2) := by
  rw [boundary_eq, ClosedBall.boundary_eq]
  rfl

/-- The closed unit disc of `ℂ` is homeomorphic to the closed unit ball of `ℝ²`, through the
coordinates `z ↦ (re z, im z)`. -/
def complexDisc : Metric.closedBall (0 : ℂ) 1 ≃ₜ ClosedBall 2 :=
  Complex.orthonormalBasisOneI.repr.toHomeomorph.subtype fun z => by
    simp

/-- The solid torus is homeomorphic to the product `D² × S¹` of the closed unit disc of `ℂ` and
the circle, the form in which it is used as a purely topological model. -/
def toComplexModel : SolidTorus ≃ₜ Metric.closedBall (0 : ℂ) 1 × Circle :=
  (ofProd.toHomeomorph.symm.trans (Homeomorph.prodComm Circle (ClosedBall 2))).trans
    (complexDisc.symm.prodCongr (Homeomorph.refl Circle))

/-- The circle factor of the topological model is the circle coordinate. -/
theorem toComplexModel_snd (p : SolidTorus) : (toComplexModel p).2 = angle p := rfl

/-- The norm of the disc factor of the topological model is the norm of the disc coordinate. -/
theorem norm_toComplexModel_fst (p : SolidTorus) :
    ‖((toComplexModel p).1 : ℂ)‖ = ‖(disc p).val‖ := by
  change ‖(Complex.orthonormalBasisOneI.repr.symm (disc p).val : ℂ)‖ = _
  exact LinearIsometryEquiv.norm_map _ _

/-- The solid torus is a smooth manifold with boundary over the half-space of dimension
three. -/
theorem isManifold : IsManifold (𝓡∂ 3) ∞ SolidTorus := inferInstance

/-- The solid torus is compact. -/
theorem compactSpace : CompactSpace SolidTorus := inferInstance

/-- The solid torus is connected. -/
theorem connectedSpace : ConnectedSpace SolidTorus := inferInstance

/-- The solid torus is Hausdorff. -/
theorem t2Space : T2Space SolidTorus := inferInstance

/-- The solid torus is second countable. -/
theorem secondCountableTopology : SecondCountableTopology SolidTorus := inferInstance

/-- The solid torus has a boundary point, so it is not a closed manifold. -/
theorem boundary_nonempty : ((𝓡∂ 3).boundary SolidTorus).Nonempty := by
  refine ⟨mk 1 (ClosedBall.mk (EuclideanSpace.single 0 1) (by simp)), ?_⟩
  rw [boundary_eq]
  simp

end SolidTorus

end Manifold3
