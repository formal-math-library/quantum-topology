/-
Re-parametrisations of the faces of an ideal triangulation, and their lifts.
-/
import Canon.Lemmas.FareySet.IsotopyInvariance
import Canon.Lemmas.Surface.IdealRealization.SideVertex

/-!
# Re-parametrisations of the faces of an ideal triangulation

An ideal triangulation of a surface is given with characteristic maps of its faces.  Composing
every characteristic map with a homeomorphism of the ideal triangle that maps each of the three
sides onto itself gives an ideal triangulation with the same faces, edges and table of sides:
a *re-parametrisation*.  The straight diagonal exchange
(`Surface.IdealTriangulation.diagonalExchange`) depends on the parametrisation of the two faces
of the square, so that a smooth ideal triangulation is re-parametrised before its diagonals are
exchanged.

This file defines the re-parametrisations and shows that they have the same lifts to a
universal cover of the surface: the same map of corners, and lifts of the faces with the same
cusps at the vertices.

## Main definitions

* `Surface.IdealTriangulation.IsFaceReparam T T'`: `T'` is `T` with its faces re-parametrised
  by homeomorphisms of the ideal triangle that keep the sides.

## Main statements

* `FareySet.HasFaceLifts.of_isFaceReparam`: lifts of the faces of an ideal triangulation give
  lifts of the faces of its re-parametrisations.
-/

open Filter Topology Surface

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The ideal triangulation `T'` is a *re-parametrisation* of `T`: the two have the same table
of sides, and every face of `T'` is the face of `T` with the same index composed with a
homeomorphism of the ideal triangle that maps every side onto itself. -/
def IsFaceReparam (T T' : IdealTriangulation S F E) : Prop :=
  T'.side = T.side ∧ ∀ f : F, ∃ κ : idealTriangle ≃ₜ idealTriangle,
    (∀ x, T'.faceMap f x = T.faceMap f (κ x)) ∧
    ∀ (k : Fin 3) (x : idealTriangle),
      ((κ x : idealTriangle) : Fin 3 → ℝ) k = 0 ↔ (x : Fin 3 → ℝ) k = 0

/-- Homeomorphisms of the ideal triangle that fix the three sides pointwise give a
re-parametrisation. -/
theorem IsFaceReparam.of_forall_side_eq {T T' : IdealTriangulation S F E}
    (hside : T'.side = T.side)
    (h : ∀ f : F, ∃ κ : idealTriangle ≃ₜ idealTriangle,
      (∀ x, T'.faceMap f x = T.faceMap f (κ x)) ∧
      ∀ (k : Fin 3) (x : idealTriangle), (x : Fin 3 → ℝ) k = 0 → κ x = x) :
    T.IsFaceReparam T' := by
  refine ⟨hside, fun f => ?_⟩
  obtain ⟨κ, hκ, hfix⟩ := h f
  refine ⟨κ, hκ, fun k x => ⟨fun hx => ?_, fun hx => by rw [hfix k x hx]; exact hx⟩⟩
  have h2 : κ (κ x) = κ x := hfix k (κ x) hx
  rw [← κ.injective h2]
  exact hx

end IdealTriangulation

end Surface

namespace FareySet

open IdealTriangulation

variable {S X : Type*} [TopologicalSpace S] [TopologicalSpace X] {C : Type*} [CircularOrder C]
  {G : Type*} [Group G] [MulAction G C] {p : X → S} {cusp : C → Filter X} {ι : Type*} {n : ℕ}
  {label : Sym2 C → Option ι} {μ μ₁ : Surface.IdealTriangulation S (Fin n) ι}
  {π : C × C × C → Fin n × Fin 3}

/-- The lifts of the faces of an ideal triangulation of the surface give lifts of the faces of
its re-parametrisations, with the same cusps at the vertices. -/
theorem HasFaceLifts.of_isFaceReparam (hL : HasFaceLifts p cusp label μ π)
    (h : μ.IsFaceReparam μ₁) : HasFaceLifts p cusp label μ₁ π := by
  intro v x y hc
  obtain ⟨L, hLc, hLp, hLv, hLx, hLy⟩ := hL v x y hc
  obtain ⟨κ, hκf, hκs⟩ := h.2 (π (v, x, y)).1
  have hκt : ∀ j : Fin 3, Tendsto κ
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ)))
      (comap (fun z : idealTriangle => (z : Fin 3 → ℝ) j) (𝓝 (1 : ℝ))) := fun j =>
    tendsto_comap_iff.2
      (Surface.FaceIsotopy.tendsto_coord_of_side κ (fun k z hz => (hκs k z).2 hz) j)
  refine ⟨fun z => L (κ z), hLc.comp κ.continuous, fun z => ?_, hLv.comp (hκt _),
    hLx.comp (hκt _), hLy.comp (hκt _)⟩
  rw [hLp, hκf]

/-- A map of corners for an ideal triangulation of the surface is a map of corners for its
re-parametrisations. -/
theorem IdealTriangulation.IsCornerMap.of_isFaceReparam (hπ : IsCornerMap G label μ.side π)
    (h : μ.IsFaceReparam μ₁) : IsCornerMap G label μ₁.side π := by
  rw [h.1]
  exact hπ

end FareySet
