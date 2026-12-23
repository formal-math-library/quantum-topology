/-
Boundaries of coloured ribbon diagrams over an arbitrary surface, after Cooke, Excision of skein
categories and factorisation homology, Definition 1.5 (I): the general form, of which the
boundaries over the square are a case.
-/
import Canon.RibbonGraph.Boundary
import Canon.RibbonGraph.Surface.Boundary
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.LinearAlgebra.Determinant

/-!
# Boundaries of ribbon diagrams over a surface

The objects of the category of ribbon diagrams over a surface are the finite sets of framed,
coloured and directed points of the surface. Here the surface is an open subset `U` of a manifold
`M`, which may be all of `M`; a framed point is a non-zero tangent vector of `M`, whose base
point is the position of the point.

Over the square the objects are `RibbonGraphB.Boundary`. This file gives the general form, which
the skein category of a surface uses, and shows that the boundaries over the square are its case
of the open square in the plane.

## Main definitions

* `RibbonGraphB.openSquareOpens`: the open square as an open subset of the plane.
* `RibbonGraphB.Boundary.surfaceEquiv`: the boundaries over the square are the boundaries over
  the open square of the plane.
* `RibbonGraphB.Boundary.mapSurface`: the image of a boundary over the square under an embedding
  of the square into a surface.
-/

open Set Bundle TopologicalSpace
open scoped Manifold

universe u

namespace RibbonGraphB

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  (I : ModelWithCorners ℝ E H) {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The open square is an open subset of the plane. -/
theorem isOpen_openSquare : IsOpen openSquare :=
  isOpen_Ioo.prod isOpen_Ioo

/-- The open square `(0, 1)²` as an open subset of the plane. -/
def openSquareOpens : Opens (ℝ × ℝ) :=
  ⟨openSquare, isOpen_openSquare⟩

/-- The plane has one chart, and the change of charts from it to itself has determinant `1` at
every point. -/
theorem det_fderiv_plane_transition (e e' : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ))
    (he : e ∈ atlas (ℝ × ℝ) (ℝ × ℝ)) (he' : e' ∈ atlas (ℝ × ℝ) (ℝ × ℝ)) (x : ℝ × ℝ) :
    (fderiv ℝ (e.symm ≫ₕ e') x).det = 1 := by
  rw [chartedSpaceSelf_atlas] at he he'
  subst he he'
  have h : (fderiv ℝ ((OpenPartialHomeomorph.refl (ℝ × ℝ)).symm ≫ₕ
      OpenPartialHomeomorph.refl (ℝ × ℝ)) x) = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
    have : ((OpenPartialHomeomorph.refl (ℝ × ℝ)).symm ≫ₕ
      OpenPartialHomeomorph.refl (ℝ × ℝ) : ℝ × ℝ → ℝ × ℝ) = id := by
      ext y <;> simp
    rw [this]
    exact fderiv_id
  rw [h]
  simp [ContinuousLinearMap.det]

/-- The determinant of a linear map of the plane, by the images of the standard basis. -/
theorem det_plane (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) :
    L.det = (L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2 := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix (Module.Basis.finTwoProd ℝ),
    Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply]

variable {C : Type u}

/-- A boundary over the square as a boundary over the open square of the plane: the point at
the position `p` with the framing `v` becomes the tangent vector `v` of the plane at `p`, and
colours and directions are kept. -/
def Boundary.toSurface (A : Boundary C) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C where
  pts := (fun a => ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2)) '' A.pts
  finite := A.finite.image _
  mem_surface := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.mem_openSquare a ha
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact A.framing_ne_zero a ha
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [A.position_injective a ha b hb h]

/-- A boundary over the open square of the plane as a boundary over the square: the tangent
vector `v` of the plane at `p` becomes the point at the position `p` with the framing `v`. -/
def SurfaceBoundary.toSquare (B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C) :
    Boundary C where
  pts := (fun b => ((b.1.proj, b.1.snd, b.2) : (ℝ × ℝ) × (ℝ × ℝ) × C × Bool)) '' B.pts
  finite := B.finite.image _
  mem_openSquare := by
    rintro _ ⟨b, hb, rfl⟩
    exact B.mem_surface b hb
  framing_ne_zero := by
    rintro _ ⟨b, hb, rfl⟩
    exact B.framing_ne_zero b hb
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    rw [B.position_injective a ha b hb h]

/-- The points of the boundary over the open square of the plane that a boundary over the
square is. -/
theorem Boundary.mem_toSurface_pts (A : Boundary C) (p v : ℝ × ℝ) (X : C) (ε : Bool) :
    ((⟨p, v⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), X, ε) ∈ A.toSurface.pts ↔
      (p, v, X, ε) ∈ A.pts := by
  constructor
  · rintro ⟨a, ha, h⟩
    have h1 : a.1 = p := congrArg (fun z => z.1.proj) h
    have h2 : a.2.2 = (X, ε) := congrArg Prod.snd h
    have h3 : a.2.1 = v := by
      have h4 := congrArg Prod.fst h
      simp only at h4
      subst h1
      exact eq_of_heq (TotalSpace.mk.inj h4).2
    have e : a = (p, v, X, ε) := by
      rw [← h1, ← h3, ← h2]
    rw [← e]
    exact ha
  · intro h
    exact ⟨(p, v, X, ε), h, rfl⟩

/-- The boundaries over the square are the boundaries over the open square of the plane. -/
def Boundary.surfaceEquiv : Boundary C ≃ SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) openSquareOpens C where
  toFun := Boundary.toSurface
  invFun := SurfaceBoundary.toSquare
  left_inv A := by
    have h : A.toSurface.toSquare.pts = A.pts := by
      ext a
      constructor
      · rintro ⟨_, ⟨b, hb, rfl⟩, rfl⟩
        exact hb
      · intro ha
        exact ⟨_, ⟨a, ha, rfl⟩, rfl⟩
    revert h
    generalize A.toSurface.toSquare = A'
    intro h
    cases A
    cases A'
    simp only at h
    subst h
    rfl
  right_inv B := by
    have h : B.toSquare.toSurface.pts = B.pts := by
      ext b
      constructor
      · rintro ⟨_, ⟨c, hc, rfl⟩, rfl⟩
        exact hc
      · intro hb
        exact ⟨_, ⟨b, hb, rfl⟩, rfl⟩
    revert h
    generalize B.toSquare.toSurface = B'
    intro h
    cases B
    cases B'
    simp only at h
    subst h
    rfl

/-- The image of a boundary over the square under an embedding of the square into a surface:
positions are moved by the map, framings by its differential, and colours and directions are
kept. The map `f` of the plane into `M` is required to be injective on the open square, to send
it into `U`, and to have an injective differential at each of its points. -/
def Boundary.mapSurface (A : Boundary C) (f : ℝ × ℝ → M) (U : Opens M)
    (hU : ∀ p ∈ openSquare, f p ∈ U) (hinj : InjOn f openSquare)
    (hd : ∀ p ∈ openSquare, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p)) :
    SurfaceBoundary I U C where
  pts := (fun a => ((⟨f a.1, mfderiv 𝓘(ℝ, ℝ × ℝ) I f a.1 a.2.1⟩ : TangentBundle I M), a.2.2)) ''
    A.pts
  finite := A.finite.image _
  mem_surface := by
    rintro _ ⟨a, ha, rfl⟩
    exact hU a.1 (A.mem_openSquare a ha)
  framing_ne_zero := by
    rintro _ ⟨a, ha, rfl⟩
    exact (map_ne_zero_iff _ (hd a.1 (A.mem_openSquare a ha))).2 (A.framing_ne_zero a ha)
  position_injective := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩ h
    have e : a.1 = b.1 := hinj (A.mem_openSquare a ha) (A.mem_openSquare b hb) h
    rw [A.position_injective a ha b hb e]

end RibbonGraphB
