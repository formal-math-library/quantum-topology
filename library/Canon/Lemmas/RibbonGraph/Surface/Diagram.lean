/-
Coloured ribbon diagrams over an arbitrary oriented surface, after Cooke, Excision of skein
categories and factorisation homology, Definition 1.3: the general form, of which the diagrams
over the square are a case.
-/
import Canon.RibbonGraph.Diagram
import Canon.RibbonGraph.Surface.Diagram
import Canon.RibbonGraph.Surface.BoundaryMap
import Canon.Lemmas.RibbonGraph.Surface.Boundary
import Canon.Lemmas.RibbonGraph.Witness
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv
import Mathlib.Geometry.Manifold.MFDeriv.SpecificFunctions
import Mathlib.Geometry.Manifold.VectorBundle.Tangent

/-!
# Ribbon diagrams over a surface

A coloured ribbon diagram over a surface `Σ` is a coloured ribbon graph embedded in `Σ × [0, 1]`.
Here the surface is an open subset `U` of an oriented surface `M`, which may be all of `M`: a
manifold modelled on the plane whose changes of charts preserve orientation
(`RibbonGraphB.IsOrientedAtlas`). Points of `M × ℝ` are pairs `(p, t)` of a point of the surface
and a height. A tangent vector of `M × ℝ` at `(p, t)` is written `(ξ₁, ξ₂, τ)`, where `(ξ₁, ξ₂)`
is a tangent vector of `M` at `p`, read in the chart of `M` at `p`, and `τ` is a real number.

Over the square the diagrams are `RibbonGraphB.Diagram`. This file gives the general form, which
the skein category of a surface uses, and shows that the diagrams over the square are its case
of the open square in the plane.

## Main definitions

* `RibbonGraphB.SurfaceDiagram.vertical`: a vertical ribbon over a point of any surface.
* `RibbonGraphB.SurfaceDiagram.restrict`: a diagram that lies over a smaller open subset is a
  diagram over it.
* `RibbonGraphB.SurfaceDiagram.map`: the image of a diagram under an orientation-preserving
  embedding `f` of surfaces, by the map `f × id`; `RibbonGraphB.SurfaceDiagram.figure_map`: its
  figure is the image of the figure.
* `RibbonGraphB.Diagram.toSurface`, `RibbonGraphB.SurfaceDiagram.ofSurface`: a diagram over the
  square as a diagram over the open square of the plane, and back.
* `RibbonGraphB.Diagram.surfaceEquiv`: the diagrams over the square are the diagrams over the open
  square of the plane.
* `RibbonGraphB.annulusOpens`: an open annulus in the square.
-/

open CategoryTheory MonoidalCategory Set Bundle TopologicalSpace
open scoped ContDiff Topology Manifold

universe v u

noncomputable section

namespace RibbonGraphB

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (ℝ × ℝ) M]

/-! ### A diagram over every surface -/

section Vertical

/-- The boundary over the surface `U` with the single point framed by the non-zero tangent
vector `ξ`, of colour `X` and direction `ε`. -/
def SurfaceBoundary.single (U : Opens M) (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (X : C) (ε : Bool) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := {(ξ, X, ε)}
  finite := finite_singleton _
  mem_surface := by
    rintro a rfl
    exact hξ
  framing_ne_zero := by
    rintro a rfl
    exact hv
  position_injective := by
    rintro a rfl b rfl -
    rfl

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M]

/-- Over every oriented surface there are diagrams: the diagram of one vertical ribbon over the
base point of the non-zero tangent vector `ξ` of the surface `U`, framed by `ξ`, coloured by `X`
and directed upwards exactly when `ε = true`. It is the identity of the object with that single
point. -/
def SurfaceDiagram.vertical (U : Opens M) (ξ : TangentBundle 𝓘(ℝ, ℝ × ℝ) M) (hξ : ξ.proj ∈ U)
    (hv : ξ.snd ≠ 0) (X : C) (ε : Bool) :
    SurfaceDiagram U (SurfaceBoundary.single U ξ hξ hv X ε)
      (SurfaceBoundary.single U ξ hξ hv X ε) where
  graph := strandGraph ε
  colouring := ⟨fun _ => X, fun c => c.elim0⟩
  strand := fun _ s => (ξ.proj, s)
  framing := fun _ _ => ((ξ.snd : ℝ × ℝ).1, (ξ.snd : ℝ × ℝ).2, 0)
  plaque := fun c => c.elim0
  boundary_covered := by
    intro top a ha
    have ha' : a = (ξ, X, ε) := by cases top <;> exact ha
    subst ha'
    exact ⟨((0 : Fin 1), top), strandGraph_isFree ε _, rfl⟩
  plaque_upward := fun c => c.elim0
  strand_contMDiff := fun _ => ⟨contMDiff_const, contDiff_id⟩
  framing_contMDiff := fun _ =>
    ⟨(contMDiff_const : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞ fun _ : ℝ => ξ), contDiff_const⟩
  plaque_contMDiff := fun c => c.elim0
  framing_independent := by
    intro r s _
    have e : spaceDeriv (fun s : ℝ => ((ξ.proj, s) : M × ℝ)) s 1 = (0, 0, 1) := by
      unfold spaceDeriv
      rw [mfderiv_const]
      exact Prod.ext rfl (Prod.ext rfl (by simp))
    rw [e]
    have hv' : (ξ.snd : ℝ × ℝ) ≠ 0 := hv
    exact linearIndependent_vertical hv' one_ne_zero
  plaque_immersion := fun c => c.elim0
  annular_periodic := by
    intro r hr
    exact absurd hr (by simp)
  strand_injective := by
    intro r r' s s' _ _ h
    exact ⟨Subsingleton.elim (α := Fin 1) r r', Or.inl (congrArg Prod.snd h)⟩
  plaque_injective := fun c => c.elim0
  strand_plaque := fun _ c => c.elim0
  legs_attached := fun c => c.elim0
  strand_mem := by
    intro r s hs h
    have h0 : s ≠ 0 := h false (strandGraph_isFree ε _)
    have h1 : s ≠ 1 := h true (strandGraph_isFree ε _)
    exact ⟨hξ, lt_of_le_of_ne hs.1 (Ne.symm h0), lt_of_le_of_ne hs.2 h1⟩
  plaque_mem := fun c => c.elim0
  free_end := by
    rintro ⟨r, e⟩ -
    refine ⟨e, (ξ, X, ε), by cases e <;> rfl, rfl, ?_, rfl, rfl, ?_⟩
    · cases e <;> cases ε <;> rfl
    · exact Filter.Eventually.of_forall fun s => ⟨rfl, rfl⟩

end Vertical

/-! ### Smaller surfaces -/

section Restrict

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- A boundary over a surface is determined by its points. -/
theorem SurfaceBoundary.ext_pts {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}
    (h : A.pts = B.pts) : A = B := by
  cases A
  cases B
  simp only at h
  subst h
  rfl

/-- A boundary over the surface `V` all of whose points lie in the open set `U`, as a boundary
over `U`. -/
def SurfaceBoundary.restrict {V : Opens M} (A : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C) (U : Opens M)
    (hA : ∀ a ∈ A.pts, a.1.proj ∈ U) : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C where
  pts := A.pts
  finite := A.finite
  mem_surface := hA
  framing_ne_zero := A.framing_ne_zero
  position_injective := A.position_injective

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {V : Opens M}
  {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) V C}

/-- The points of the bottom and of the top of a diagram are points of the diagram. -/
theorem boundary_mem_support (S : SurfaceDiagram V A B) (top : Bool)
    (a : TangentBundle 𝓘(ℝ, ℝ × ℝ) M × C × Bool) (ha : a ∈ (if top then B else A).pts) :
    (a.1.proj, level top) ∈ S.support := by
  obtain ⟨b, -, h⟩ := S.boundary_covered top a ha
  exact Or.inl (mem_iUnion.2 ⟨b.1, level b.2, level_mem_Icc b.2, h⟩)

/-- A diagram over the surface `V` all of whose points lie over the open set `U`, as a diagram
over `U`, with the same ribbons, coupons and framing. -/
def restrict (S : SurfaceDiagram V A B) (U : Opens M) (hS : ∀ p ∈ S.support, p.1 ∈ U) :
    SurfaceDiagram U (A.restrict U fun a ha => hS _ (S.boundary_mem_support false a ha))
      (B.restrict U fun a ha => hS _ (S.boundary_mem_support true a ha)) where
  graph := S.graph
  colouring := S.colouring
  strand := S.strand
  framing := S.framing
  plaque := S.plaque
  boundary_covered top a ha := S.boundary_covered top a (by cases top <;> exact ha)
  plaque_upward := S.plaque_upward
  strand_contMDiff := S.strand_contMDiff
  framing_contMDiff := S.framing_contMDiff
  plaque_contMDiff := S.plaque_contMDiff
  framing_independent := S.framing_independent
  plaque_immersion := S.plaque_immersion
  annular_periodic := S.annular_periodic
  strand_injective := S.strand_injective
  plaque_injective := S.plaque_injective
  strand_plaque := S.strand_plaque
  legs_attached := S.legs_attached
  strand_mem r s hs h :=
    ⟨hS _ (Or.inl (mem_iUnion.2 ⟨r, s, hs, rfl⟩)), (S.strand_mem r s hs h).2⟩
  plaque_mem c q hq := ⟨hS _ (Or.inr (mem_iUnion.2 ⟨c, q, hq, rfl⟩)), (S.plaque_mem c q hq).2⟩
  free_end b hb := by
    obtain ⟨top, a, ha, h⟩ := S.free_end b hb
    exact ⟨top, a, by cases top <;> exact ha, h⟩

end SurfaceDiagram

end Restrict

/-! ### Embeddings of surfaces -/

section Map

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (ℝ × ℝ) N]

/-- The linear map `(ξ₁, ξ₂, τ) ↦ (L (ξ₁, ξ₂), τ)` of space, for a linear map `L` of the
plane. -/
def liftPlane (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (L.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))).prod
    (((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (L.comp ((ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))).prod
      ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ))))

theorem liftPlane_apply (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (w : ℝ × ℝ × ℝ) :
    liftPlane L w = ((L (w.1, w.2.1)).1, (L (w.1, w.2.1)).2, w.2.2) :=
  rfl

/-- A linear map of the plane is determined by the images of the standard basis. -/
theorem apply_plane (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (u : ℝ × ℝ) :
    L u = u.1 • L (1, 0) + u.2 • L (0, 1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

/-- The determinant of the images of three vectors of space under `RibbonGraphB.liftPlane L` is
the determinant of `L` times the determinant of the vectors. -/
theorem det3_liftPlane (L : ℝ × ℝ →L[ℝ] ℝ × ℝ) (a b c : ℝ × ℝ × ℝ) :
    det3 (liftPlane L a) (liftPlane L b) (liftPlane L c) = L.det * det3 a b c := by
  simp only [liftPlane_apply, det3]
  rw [apply_plane L (a.1, a.2.1), apply_plane L (b.1, b.2.1), apply_plane L (c.1, c.2.1),
    det_plane]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

/-- A linear map of the plane with positive determinant is injective. -/
theorem injective_of_det_pos {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : 0 < L.det) :
    Function.Injective L := by
  rw [injective_iff_map_eq_zero]
  intro u hu
  rw [det_plane] at hL
  rw [apply_plane L u] at hu
  have h1 : u.1 * (L (1, 0)).1 + u.2 * (L (0, 1)).1 = 0 := by simpa using congrArg Prod.fst hu
  have h2 : u.1 * (L (1, 0)).2 + u.2 * (L (0, 1)).2 = 0 := by simpa using congrArg Prod.snd hu
  have e1 : u.1 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2) = 0 := by
    linear_combination (L (0, 1)).2 * h1 - (L (0, 1)).1 * h2
  have e2 : u.2 * ((L (1, 0)).1 * (L (0, 1)).2 - (L (0, 1)).1 * (L (1, 0)).2) = 0 := by
    linear_combination (L (1, 0)).1 * h2 - (L (1, 0)).2 * h1
  exact Prod.ext ((mul_eq_zero.1 e1).resolve_right hL.ne') ((mul_eq_zero.1 e2).resolve_right hL.ne')

/-- For a linear map `L` of the plane with positive determinant, `RibbonGraphB.liftPlane L` is
injective. -/
theorem liftPlane_injective {L : ℝ × ℝ →L[ℝ] ℝ × ℝ} (hL : 0 < L.det) :
    Function.Injective (liftPlane L) := by
  intro u v h
  simp only [liftPlane_apply] at h
  have h1 : L (u.1, u.2.1) = L (v.1, v.2.1) :=
    Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.1) h)
  have h2 := injective_of_det_pos hL h1
  exact Prod.ext (congrArg Prod.fst h2 :)
    (Prod.ext (congrArg Prod.snd h2 :) (congrArg (fun z => z.2.2) h))

/-- The differential of the map `f × id` of `M × ℝ` to `N × ℝ` at the points over `p`, for a map
`f` of surfaces: `(ξ₁, ξ₂, τ) ↦ (df (ξ₁, ξ₂), τ)`, with the tangent vectors of the surfaces read
in the charts at `p` and at `f p`. -/
def mapDeriv (f : M → N) (p : M) : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  liftPlane (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)

theorem det3_mapDeriv (f : M → N) (p : M) (a b c : ℝ × ℝ × ℝ) :
    det3 (mapDeriv f p a) (mapDeriv f p b) (mapDeriv f p c) =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det * det3 a b c :=
  det3_liftPlane _ a b c

theorem mapDeriv_injective {f : M → N} {p : M}
    (h : 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    Function.Injective (mapDeriv f p) :=
  liftPlane_injective h

/-- The chain rule for `RibbonGraphB.spaceDeriv`: the differential of the image of a map into
`M × ℝ` under `f × id`, for a map `f` of surfaces. -/
theorem spaceDeriv_map {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : M → N}
    {g : F → M × ℝ} {x : F}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (g x).1)
    (hg : MDifferentiableAt 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y).1) x) (w : F) :
    spaceDeriv (fun y => (f (g y).1, (g y).2)) x w = mapDeriv f (g x).1 (spaceDeriv g x w) := by
  have h' : mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => f (g y).1) x w =
      mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (g x).1
        (mfderiv 𝓘(ℝ, F) 𝓘(ℝ, ℝ × ℝ) (fun y => (g y).1) x w) :=
    congrArg (fun T => T w) (mfderiv_comp x hf hg)
  refine Prod.ext ?_ (Prod.ext ?_ rfl)
  · exact (congrArg Prod.fst h' :)
  · exact (congrArg Prod.snd h' :)

/-- A curve attached to a base of a square stays attached when both are moved by `f × id`, for
a differentiable map `f` of surfaces whose differential has a positive determinant at the point
of attachment. -/
theorem IsSurfaceLegAt.map {γ : ℝ → M × ℝ} {ν : ℝ → ℝ × ℝ × ℝ} {κ : ℝ × ℝ → M × ℝ}
    {e top : Bool} {x : ℝ} {f : M → N}
    (hf : ∀ p, MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)
    (hdet : 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f (κ (x, level top)).1 :
      ℝ × ℝ →L[ℝ] ℝ × ℝ).det)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s => (γ s).1) (level e))
    (hκ : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) (fun q => (κ q).1) (x, level top))
    (h : IsSurfaceLegAt γ ν κ e top x) :
    IsSurfaceLegAt (fun s => (f (γ s).1, (γ s).2)) (fun s => mapDeriv f (γ s).1 (ν s))
      (fun q => (f (κ q).1, (κ q).2)) e top x := by
  obtain ⟨h1, ⟨a, b, hb, h2⟩, h3⟩ := h
  have e1 := spaceDeriv_map (hf (γ (level e)).1) hγ 1
  have e2 := fun w => spaceDeriv_map (hf (κ (x, level top)).1) hκ w
  refine ⟨by simp only [h1], ⟨a, b, hb, ?_⟩, ?_⟩
  · rw [e1, e2, e2, ← map_smul, h2, h1, map_add, map_smul, map_smul]
  · rw [e2, e2]
    show 0 < det3 _ _ (mapDeriv f (γ (level e)).1 (ν (level e)))
    rw [h1, det3_mapDeriv]
    exact mul_pos hdet h3

/-- The image of a figure in `M × ℝ` under `f × id`, for a map `f` of surfaces: points `(p, t)`
become `(f p, t)`, tangent and framing vectors are moved by the differential, squares by
composition, and colours are kept. -/
def SurfaceFigure.map (f : M → N) (T : SurfaceFigure M C) : SurfaceFigure N C :=
  ((fun z => ((f z.1.1, z.1.2), mapDeriv f z.1.1 z.2.1, mapDeriv f z.1.1 z.2.2.1, z.2.2.2)) ''
      T.1,
    (fun w => ((fun q => (f (w.1 q).1, (w.1 q).2)), w.2)) '' T.2)

namespace SurfaceDiagram

variable [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ N]
  [IsOrientedAtlas N] {U : Opens M} {A B : SurfaceBoundary 𝓘(ℝ, ℝ × ℝ) U C}

/-- The points of the ribbons of a diagram over the surface `U` lie over `U`. -/
theorem strand_fst_mem (S : SurfaceDiagram U A B) (r : Fin S.graph.ribbons) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : (S.strand r s).1 ∈ U := by
  by_cases h : ∀ e, S.graph.IsFree (r, e) → s ≠ level e
  · exact (S.strand_mem r s hs h).1
  · push Not at h
    obtain ⟨e, he, rfl⟩ := h
    obtain ⟨top, a, ha, -, -, h3, -⟩ := S.free_end (r, e) he
    rw [h3]
    cases top
    · exact A.mem_surface a ha
    · exact B.mem_surface a ha

/-- The image of a diagram over the surface `U` under an orientation-preserving embedding of
`U` into a surface `V`: the points `(p, t)` of its ribbons and coupons become `(f p, t)`, the
framing vectors are moved by the differential of `f`, and the graph and its colouring are kept.
The map `f` is smooth, injective on `U`, sends `U` into `V`, and its differential has a
positive determinant at each point of `U`. -/
def map (S : SurfaceDiagram U A B) (f : M → N) (V : Opens N)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    SurfaceDiagram V (A.map f V hV hinj fun p hp => injective_of_det_pos (hdet p hp))
      (B.map f V hV hinj fun p hp => injective_of_det_pos (hdet p hp)) where
  graph := S.graph
  colouring := S.colouring
  strand r s := (f (S.strand r s).1, (S.strand r s).2)
  framing r s := mapDeriv f (S.strand r s).1 (S.framing r s)
  plaque c q := (f (S.plaque c q).1, (S.plaque c q).2)
  boundary_covered := by
    intro top a ha
    have ha' : ∃ a₀ ∈ (if top then B else A).pts,
        (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a₀.1, a₀.2) = a := by cases top <;> exact ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha'
    obtain ⟨b, hb, h⟩ := S.boundary_covered top a₀ ha₀
    exact ⟨b, hb, by rw [h]; rfl⟩
  plaque_upward c q hq := S.plaque_upward c q hq
  strand_contMDiff r := ⟨hf.comp (S.strand_contMDiff r).1, (S.strand_contMDiff r).2⟩
  framing_contMDiff r :=
    ⟨(ContMDiff.contMDiff_tangentMap hf le_rfl).comp (S.framing_contMDiff r).1,
      (S.framing_contMDiff r).2⟩
  plaque_contMDiff c := ⟨hf.comp (S.plaque_contMDiff c).1, (S.plaque_contMDiff c).2⟩
  framing_independent r s hs := by
    rw [spaceDeriv_map (hf.mdifferentiableAt (by simp))
      ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))]
    have h := (S.framing_independent r s hs).map' (mapDeriv f (S.strand r s).1).toLinearMap
      (LinearMap.ker_eq_bot.2 (mapDeriv_injective (hdet _ (S.strand_fst_mem r hs))))
    have e : ![mapDeriv f (S.strand r s).1 (spaceDeriv (S.strand r) s 1),
        mapDeriv f (S.strand r s).1 (S.framing r s)] =
        ⇑(mapDeriv f (S.strand r s).1) ∘ ![spaceDeriv (S.strand r) s 1, S.framing r s] := by
      funext i
      fin_cases i <;> rfl
    rw [e]
    exact h
  plaque_immersion c q hq := by
    have e : spaceDeriv (fun y => (f (S.plaque c y).1, (S.plaque c y).2)) q =
        fun w => mapDeriv f (S.plaque c q).1 (spaceDeriv (S.plaque c) q w) :=
      funext (spaceDeriv_map (hf.mdifferentiableAt (by simp))
        ((S.plaque_contMDiff c).1.mdifferentiableAt (by simp)))
    rw [e]
    exact (mapDeriv_injective (hdet _ (S.plaque_mem c q hq).1)).comp (S.plaque_immersion c q hq)
  annular_periodic r hr :=
    ⟨fun s => by simp only [(S.annular_periodic r hr).1 s],
      fun s => by simp only [(S.annular_periodic r hr).1 s, (S.annular_periodic r hr).2 s]⟩
  strand_injective r r' s s' hs hs' h :=
    S.strand_injective r r' s s' hs hs' (Prod.ext
      (hinj (S.strand_fst_mem r hs) (S.strand_fst_mem r' hs') (congrArg Prod.fst h :))
      (congrArg Prod.snd h :))
  plaque_injective c c' q q' hq hq' h :=
    S.plaque_injective c c' q q' hq hq' (Prod.ext
      (hinj (S.plaque_mem c q hq).1 (S.plaque_mem c' q' hq').1 (congrArg Prod.fst h :))
      (congrArg Prod.snd h :))
  strand_plaque r c s q hs hq h :=
    S.strand_plaque r c s q hs hq (Prod.ext
      (hinj (S.strand_fst_mem r hs) (S.plaque_mem c q hq).1 (congrArg Prod.fst h :))
      (congrArg Prod.snd h :))
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
    refine ⟨xs, h1, h2, ?_⟩
    rw [List.forall₂_iff_zip] at h3 ⊢
    refine ⟨h3.1, fun {b x} hbx => ?_⟩
    have hx := h2 x (List.of_mem_zip hbx).2
    exact (h3.2 hbx).map (fun p => hf.mdifferentiableAt (by simp))
      (hdet _ (S.plaque_mem c _ ⟨⟨hx.1.le, hx.2.le⟩, level_mem_Icc top⟩).1)
      ((S.strand_contMDiff b.1).1.mdifferentiableAt (by simp))
      ((S.plaque_contMDiff c).1.mdifferentiableAt (by simp))
  strand_mem r s hs h := ⟨hV _ (S.strand_mem r s hs h).1, (S.strand_mem r s hs h).2⟩
  plaque_mem c q hq := ⟨hV _ (S.plaque_mem c q hq).1, (S.plaque_mem c q hq).2⟩
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := S.free_end b hb
    refine ⟨top, (tangentMap 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f a.1, a.2), ?_, h1, h2, ?_, ?_, ?_⟩
    · cases top <;> exact ⟨a, ha, rfl⟩
    · simp only [h3]
      rfl
    · simp only [h3, h4]
      rfl
    · filter_upwards [h5] with s hs
      refine ⟨?_, ?_⟩
      · simp only [hs.1]
        rfl
      · simp only [hs.1, hs.2, h3]

/-- The points of the image of a diagram under an embedding of surfaces are the images of its
points. -/
theorem support_map (S : SurfaceDiagram U A B) (f : M → N) (V : Opens N)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    (S.map f V hf hV hinj hdet).support = (fun p : M × ℝ => (f p.1, p.2)) '' S.support := by
  simp only [support, map, image_union, image_iUnion, image_image]

/-- The figure of the image of a diagram under an embedding of surfaces is the image of its
figure. -/
theorem figure_map (S : SurfaceDiagram U A B) (f : M → N) (V : Opens N)
    (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ f) (hV : ∀ p ∈ U, f p ∈ V) (hinj : InjOn f U)
    (hdet : ∀ p ∈ U, 0 < (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p : ℝ × ℝ →L[ℝ] ℝ × ℝ).det) :
    (S.map f V hf hV hinj hdet).figure = S.figure.map f := by
  refine Prod.ext ?_ ?_
  · ext z
    simp only [figure, SurfaceFigure.map, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      simp only [map, map_add, map_smul]
      rw [spaceDeriv_map (hf.mdifferentiableAt (by simp))
        ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))]
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      simp only [map, map_add, map_smul]
      rw [spaceDeriv_map (hf.mdifferentiableAt (by simp))
        ((S.strand_contMDiff r).1.mdifferentiableAt (by simp))]
  · simp only [figure, SurfaceFigure.map]
    rw [← range_comp]
    rfl

end SurfaceDiagram

end Map

/-! ### The square -/

/-- The plane, with its single chart, has an oriented atlas. -/
instance instIsOrientedAtlasPlane : IsOrientedAtlas (ℝ × ℝ) where
  det_pos e he e' he' x _ := by
    rw [det_fderiv_plane_transition e e' he he' x]
    exact one_pos

/-- The differential of a map into the plane times the line, as in `RibbonGraphB.spaceDeriv`, is
its derivative. -/
theorem spaceDeriv_plane {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ × ℝ × ℝ} {x : F} (hf : DifferentiableAt ℝ f x) (w : F) :
    spaceDeriv (M := ℝ × ℝ) (fun y => (((f y).1, (f y).2.1), (f y).2.2)) x w =
      fderiv ℝ f x w := by
  have h1 : DifferentiableAt ℝ (fun y => (f y).1) x := hf.fst
  have h2 : DifferentiableAt ℝ (fun y => (f y).2) x := hf.snd
  have h21 : DifferentiableAt ℝ (fun y => (f y).2.1) x := h2.fst
  unfold spaceDeriv
  simp only [mfderiv_eq_fderiv]
  rw [DifferentiableAt.fderiv_prodMk h1 h21]
  have e1 : fderiv ℝ (fun y => (f y).1) x w = (fderiv ℝ f x w).1 := by
    rw [fderiv.fst hf]; rfl
  have e2 : fderiv ℝ (fun y => (f y).2.1) x w = (fderiv ℝ f x w).2.1 := by
    rw [fderiv.fst h2, ContinuousLinearMap.comp_apply, fderiv.snd hf]; rfl
  have e3 : fderiv ℝ (fun y => (f y).2.2) x w = (fderiv ℝ f x w).2.2 := by
    rw [fderiv.snd h2, ContinuousLinearMap.comp_apply, fderiv.snd hf]; rfl
  exact Prod.ext e1 (Prod.ext e2 e3)

/-- A curve of tangent vectors of the plane is smooth exactly when its base point and its vector
are smooth. -/
theorem contMDiff_tangent_plane_iff {p v : ℝ → ℝ × ℝ} :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ).tangent ∞
        (fun s => (⟨p s, v s⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ))) ↔
      ContDiff ℝ ∞ p ∧ ContDiff ℝ ∞ v := by
  rw [← contMDiff_iff_contDiff, ← contMDiff_iff_contDiff]
  simp only [ContMDiff, contMDiffAt_totalSpace, trivializationAt_model_space_apply]
  exact forall_and

/-- Writing a point `(x, y, t)` of space as the pair of the point `(x, y)` of the plane and the
height `t` loses nothing. -/
theorem surfacePt_injective :
    Function.Injective fun p : ℝ × ℝ × ℝ => (((p.1, p.2.1), p.2.2) : (ℝ × ℝ) × ℝ) := by
  intro p q h
  exact Prod.ext (congrArg (fun z => z.1.1) h)
    (Prod.ext (congrArg (fun z => z.1.2) h) (congrArg (fun z => z.2) h))

variable {A B : Boundary C}

/-- A diagram over the square as a diagram over the open square of the plane: the point
`(x, y, t)` of space becomes the point `(x, y)` of the plane at the height `t`, and the graph,
its colouring and the framing vectors are kept. -/
def Diagram.toSurface (D : Diagram A B) :
    SurfaceDiagram openSquareOpens A.toSurface B.toSurface where
  graph := D.graph
  colouring := D.colouring
  strand r s := (((D.strand r s).1, (D.strand r s).2.1), (D.strand r s).2.2)
  framing := D.framing
  plaque c q := (((D.plaque c q).1, (D.plaque c q).2.1), (D.plaque c q).2.2)
  boundary_covered := by
    intro top a ha
    have ha' : a ∈ (if top then B else A).toSurface.pts := by cases top <;> exact ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha'
    obtain ⟨b, hb, h⟩ := D.boundary_covered top a₀ ha₀
    exact ⟨b, hb, by rw [h]⟩
  plaque_upward c q hq := by
    rw [spaceDeriv_plane ((D.plaque_contDiff c).differentiable (by simp) q)]
    exact D.plaque_upward c q hq
  strand_contMDiff r :=
    ⟨contMDiff_iff_contDiff.2 ((D.strand_contDiff r).fst.prodMk (D.strand_contDiff r).snd.fst),
      (D.strand_contDiff r).snd.snd⟩
  framing_contMDiff r :=
    ⟨contMDiff_tangent_plane_iff.2
      ⟨(D.strand_contDiff r).fst.prodMk (D.strand_contDiff r).snd.fst,
        (D.framing_contDiff r).fst.prodMk (D.framing_contDiff r).snd.fst⟩,
      (D.framing_contDiff r).snd.snd⟩
  plaque_contMDiff c :=
    ⟨contMDiff_iff_contDiff.2 ((D.plaque_contDiff c).fst.prodMk (D.plaque_contDiff c).snd.fst),
      (D.plaque_contDiff c).snd.snd⟩
  framing_independent r s hs := by
    rw [spaceDeriv_plane ((D.strand_contDiff r).differentiable (by simp) s)]
    exact D.framing_independent r s hs
  plaque_immersion c q hq := by
    have e : spaceDeriv (M := ℝ × ℝ)
        (fun y => (((D.plaque c y).1, (D.plaque c y).2.1), (D.plaque c y).2.2)) q =
        fun w => fderiv ℝ (D.plaque c) q w :=
      funext (spaceDeriv_plane ((D.plaque_contDiff c).differentiable (by simp) q))
    rw [e]
    exact D.plaque_immersion c q hq
  annular_periodic r hr :=
    ⟨fun s => by beta_reduce; rw [(D.annular_periodic r hr).1 s], (D.annular_periodic r hr).2⟩
  strand_injective r r' s s' hs hs' h :=
    D.strand_injective r r' s s' hs hs' (surfacePt_injective h)
  plaque_injective c c' q q' hq hq' h :=
    D.plaque_injective c c' q q' hq hq' (surfacePt_injective h)
  strand_plaque r c s q hs hq h := D.strand_plaque r c s q hs hq (surfacePt_injective h)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := D.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp ?_⟩
    rintro b x ⟨hb1, ⟨a, b', hb', hb2⟩, hb3⟩
    have hκ := fun w => spaceDeriv_plane
      ((D.plaque_contDiff c).differentiable (by simp) (x, level top)) w
    have hγ := spaceDeriv_plane
      ((D.strand_contDiff b.1).differentiable (by simp) (level b.2)) 1
    refine ⟨by beta_reduce; rw [hb1], ⟨a, b', hb', ?_⟩, ?_⟩
    · rw [hγ, hκ, hκ]
      exact hb2
    · rw [hκ, hκ]
      exact hb3
  strand_mem r s hs h := D.strand_mem_openCube r s hs h
  plaque_mem c q hq := D.plaque_mem_openCube c q hq
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := D.free_end b hb
    refine ⟨top, ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2), ?_, h1, h2, ?_,
      h4, ?_⟩
    · cases top <;> exact ⟨a, ha, rfl⟩
    · beta_reduce
      rw [h3]
    · filter_upwards [h5] with s hs
      exact ⟨Prod.ext hs.1 hs.2.1, hs.2.2⟩

/-- Writing the pair of a point `(x, y)` of the plane and a height `t` as the point `(x, y, t)`
of space loses nothing. -/
theorem spacePt_injective :
    Function.Injective fun p : (ℝ × ℝ) × ℝ => ((p.1.1, p.1.2, p.2) : ℝ × ℝ × ℝ) := by
  intro p q h
  exact Prod.ext (Prod.ext (congrArg (fun z => z.1) h) (congrArg (fun z => z.2.1) h))
    (congrArg (fun z => z.2.2) h)

/-- A diagram over the open square of the plane as a diagram over the square: the point `(x, y)`
of the plane at the height `t` becomes the point `(x, y, t)` of space, and the graph, its
colouring and the framing vectors are kept. -/
def SurfaceDiagram.ofSurface (S : SurfaceDiagram openSquareOpens A.toSurface B.toSurface) :
    Diagram A B where
  graph := S.graph
  colouring := S.colouring
  strand r s := ((S.strand r s).1.1, (S.strand r s).1.2, (S.strand r s).2)
  framing := S.framing
  plaque c q := ((S.plaque c q).1.1, (S.plaque c q).1.2, (S.plaque c q).2)
  boundary_covered := by
    intro top a ha
    have ha' : ((⟨a.1, a.2.1⟩ : TangentBundle 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ)), a.2.2) ∈
        (if top then B.toSurface else A.toSurface).pts := by
      cases top <;> exact ⟨a, ha, rfl⟩
    obtain ⟨b, hb, h⟩ := S.boundary_covered top _ ha'
    exact ⟨b, hb, by rw [h]⟩
  plaque_upward c q hq := by
    have hc : ContDiff ℝ ∞ fun y => (S.plaque c y).1 :=
      contMDiff_iff_contDiff.1 (S.plaque_contMDiff c).1
    have hd : ContDiff ℝ ∞
        fun y => ((S.plaque c y).1.1, (S.plaque c y).1.2, (S.plaque c y).2) :=
      hc.fst.prodMk (hc.snd.prodMk (S.plaque_contMDiff c).2)
    rw [← spaceDeriv_plane (hd.differentiable (by simp) q)]
    exact S.plaque_upward c q hq
  strand_contDiff r :=
    (contMDiff_iff_contDiff.1 (S.strand_contMDiff r).1).fst.prodMk
      ((contMDiff_iff_contDiff.1 (S.strand_contMDiff r).1).snd.prodMk (S.strand_contMDiff r).2)
  framing_contDiff r :=
    (contMDiff_tangent_plane_iff.1 (S.framing_contMDiff r).1).2.fst.prodMk
      ((contMDiff_tangent_plane_iff.1 (S.framing_contMDiff r).1).2.snd.prodMk
        (S.framing_contMDiff r).2)
  plaque_contDiff c :=
    (contMDiff_iff_contDiff.1 (S.plaque_contMDiff c).1).fst.prodMk
      ((contMDiff_iff_contDiff.1 (S.plaque_contMDiff c).1).snd.prodMk (S.plaque_contMDiff c).2)
  framing_independent r s hs := by
    have hc : ContDiff ℝ ∞ fun y => (S.strand r y).1 :=
      contMDiff_iff_contDiff.1 (S.strand_contMDiff r).1
    have hd : ContDiff ℝ ∞
        fun y => ((S.strand r y).1.1, (S.strand r y).1.2, (S.strand r y).2) :=
      hc.fst.prodMk (hc.snd.prodMk (S.strand_contMDiff r).2)
    have e := spaceDeriv_plane (hd.differentiable (by simp) s) 1
    have h := S.framing_independent r s hs
    rw [show spaceDeriv (S.strand r) s 1 = _ from e] at h
    exact h
  plaque_immersion c q hq := by
    have hc : ContDiff ℝ ∞ fun y => (S.plaque c y).1 :=
      contMDiff_iff_contDiff.1 (S.plaque_contMDiff c).1
    have hd : ContDiff ℝ ∞
        fun y => ((S.plaque c y).1.1, (S.plaque c y).1.2, (S.plaque c y).2) :=
      hc.fst.prodMk (hc.snd.prodMk (S.plaque_contMDiff c).2)
    have e : spaceDeriv (S.plaque c) q = fun w => fderiv ℝ
        (fun y => ((S.plaque c y).1.1, (S.plaque c y).1.2, (S.plaque c y).2)) q w :=
      funext (spaceDeriv_plane (hd.differentiable (by simp) q))
    have h := S.plaque_immersion c q hq
    rw [e] at h
    exact h
  annular_periodic r hr :=
    ⟨fun s => by beta_reduce; rw [(S.annular_periodic r hr).1 s], (S.annular_periodic r hr).2⟩
  strand_injective r r' s s' hs hs' h :=
    S.strand_injective r r' s s' hs hs' (spacePt_injective h)
  plaque_injective c c' q q' hq hq' h :=
    S.plaque_injective c c' q q' hq hq' (spacePt_injective h)
  strand_plaque r c s q hs hq h := S.strand_plaque r c s q hs hq (spacePt_injective h)
  legs_attached c top := by
    obtain ⟨xs, h1, h2, h3⟩ := S.legs_attached c top
    refine ⟨xs, h1, h2, h3.imp ?_⟩
    rintro b x ⟨hb1, ⟨a, b', hb', hb2⟩, hb3⟩
    have hc : ContDiff ℝ ∞ fun y => (S.plaque c y).1 :=
      contMDiff_iff_contDiff.1 (S.plaque_contMDiff c).1
    have hd : ContDiff ℝ ∞
        fun y => ((S.plaque c y).1.1, (S.plaque c y).1.2, (S.plaque c y).2) :=
      hc.fst.prodMk (hc.snd.prodMk (S.plaque_contMDiff c).2)
    have hc' : ContDiff ℝ ∞ fun y => (S.strand b.1 y).1 :=
      contMDiff_iff_contDiff.1 (S.strand_contMDiff b.1).1
    have hd' : ContDiff ℝ ∞
        fun y => ((S.strand b.1 y).1.1, (S.strand b.1 y).1.2, (S.strand b.1 y).2) :=
      hc'.fst.prodMk (hc'.snd.prodMk (S.strand_contMDiff b.1).2)
    have hκ : ∀ w, spaceDeriv (S.plaque c) (x, level top) w = _ := fun w =>
      spaceDeriv_plane (hd.differentiable (by simp) (x, level top)) w
    have hγ : spaceDeriv (S.strand b.1) (level b.2) 1 = _ :=
      spaceDeriv_plane (hd'.differentiable (by simp) (level b.2)) 1
    rw [hκ, hκ] at hb3
    rw [hγ, hκ, hκ] at hb2
    exact ⟨by beta_reduce; rw [hb1], ⟨a, b', hb', hb2⟩, hb3⟩
  strand_mem_openCube r s hs h := S.strand_mem r s hs h
  plaque_mem_openCube c q hq := S.plaque_mem c q hq
  free_end b hb := by
    obtain ⟨top, a, ha, h1, h2, h3, h4, h5⟩ := S.free_end b hb
    have ha' : a ∈ (if top then B else A).toSurface.pts := by cases top <;> exact ha
    obtain ⟨a₀, ha₀, rfl⟩ := ha'
    refine ⟨top, a₀, ha₀, h1, h2, ?_, h4, ?_⟩
    · beta_reduce
      rw [h3]
    · filter_upwards [h5] with s hs
      exact ⟨congrArg Prod.fst hs.1, congrArg Prod.snd hs.1, hs.2⟩

/-- The diagrams over the square are the diagrams over the open square of the plane. -/
def Diagram.surfaceEquiv :
    Diagram A B ≃ SurfaceDiagram openSquareOpens A.toSurface B.toSurface where
  toFun := Diagram.toSurface
  invFun := SurfaceDiagram.ofSurface
  left_inv D := by
    cases D
    rfl
  right_inv S := by
    cases S
    rfl

/-- The points of the diagram over the open square of the plane that a diagram over the square
is are its points, read in the plane times the line. -/
theorem Diagram.support_toSurface (D : Diagram A B) :
    D.toSurface.support =
      (fun p : ℝ × ℝ × ℝ => (((p.1, p.2.1), p.2.2) : (ℝ × ℝ) × ℝ)) '' D.support := by
  simp only [SurfaceDiagram.support, Diagram.support, Diagram.toSurface, image_union,
    image_iUnion, image_image]

/-- A figure in space as a figure in the plane times the line: the point `(x, y, t)` becomes the
point `(x, y)` of the plane at the height `t`, and vectors and colours are kept. -/
def Figure.toSurface (T : Figure C) : SurfaceFigure (ℝ × ℝ) C :=
  ((fun z => (((z.1.1, z.1.2.1), z.1.2.2), z.2)) '' T.1,
    (fun w => ((fun q => (((w.1 q).1, (w.1 q).2.1), (w.1 q).2.2)), w.2)) '' T.2)

/-- The figure of the diagram over the open square of the plane that a diagram over the square
is is its figure, read in the plane times the line. -/
theorem Diagram.figure_toSurface (D : Diagram A B) :
    D.toSurface.figure = D.figure.toSurface := by
  have hγ : ∀ r s, spaceDeriv (D.toSurface.strand r) s 1 = deriv (D.strand r) s := fun r s =>
    spaceDeriv_plane ((D.strand_contDiff r).differentiable (by simp) s) 1
  have hγ' : ∀ (r : Fin D.graph.ribbons) s,
      spaceDeriv (D.toSurface.strand r) s 1 = deriv (D.strand r) s := hγ
  refine Prod.ext ?_ ?_
  · ext z
    simp only [SurfaceDiagram.figure, Diagram.figure, Diagram.strandFigure, Figure.toSurface,
      mem_ofPred_eq, mem_image]
    constructor
    · rintro ⟨r, s, hs, a, ha, b, hb, c, rfl⟩
      refine ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, ?_⟩
      rw [hγ]
      rfl
    · rintro ⟨_, ⟨r, s, hs, a, ha, b, hb, c, rfl⟩, rfl⟩
      refine ⟨r, s, hs, a, ha, b, hb, c, ?_⟩
      rw [hγ']
      rfl
  · ext z
    simp only [SurfaceDiagram.figure, Diagram.figure, Diagram.couponFigure, Figure.toSurface,
      mem_range, mem_image]
    constructor
    · rintro ⟨c, rfl⟩
      exact ⟨_, ⟨c, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨c, rfl⟩, rfl⟩
      exact ⟨c, rfl⟩

omit [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C] in
/-- The image of a boundary over the square under an embedding of the square into a surface,
`RibbonGraphB.Boundary.mapSurface`, is the image of the boundary over the open square of the
plane that it is. -/
theorem Boundary.toSurface_map (A : Boundary C) (f : ℝ × ℝ → M) (U : Opens M)
    (hU : ∀ p ∈ openSquare, f p ∈ U) (hinj : InjOn f openSquare)
    (hd : ∀ p ∈ openSquare, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) f p)) :
    A.toSurface.map f U hU hinj hd = A.mapSurface 𝓘(ℝ, ℝ × ℝ) f U hU hinj hd := by
  apply SurfaceBoundary.ext_pts
  show _ '' (_ '' A.pts) = _ '' A.pts
  rw [image_image]
  rfl

/-! ### An annulus -/

/-- The open annulus between the circles of radii `1 / 8` and `3 / 8` about the centre
`(1 / 2, 1 / 2)` of the square, an open subset of the plane. -/
def annulusOpens : Opens (ℝ × ℝ) :=
  ⟨{p | 1 / 64 < (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2 ∧
      (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2 < 9 / 64}, by
    have hc : Continuous fun p : ℝ × ℝ => (p.1 - 1 / 2) ^ 2 + (p.2 - 1 / 2) ^ 2 := by fun_prop
    exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)⟩

end RibbonGraphB

end
