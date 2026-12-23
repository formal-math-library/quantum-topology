/-
Closures of sutured manifolds without a function to the circle.
-/
import Canon.Lemmas.Manifold.AngularFibre
import Canon.Sutured.Closure

/-!
# The gluing maps of a closure

A closure of a sutured manifold consists of the maps of the two pieces to the closed manifold, with
a smooth surface as the common image of the tops and the bottoms, and of a function to the circle
that has this surface as its regular fibre over one.  Here are the maps alone.

## Main definitions

* `Sutured.IsSmoothSurface S`: smooth surfaces in a 3-manifold.
* `Sutured.SuturedManifold.Gluing γ oY`: the maps of a closure.
* `Sutured.SuturedManifold.Gluing.surface`: their surface.
* `Sutured.SuturedManifold.Gluing.IsFibre G R`: the surface is `R`, which is given as a fibre.
* `Sutured.SuturedManifold.Closure.toGluing`: the maps of a closure.
-/

open scoped Manifold ContDiff
open Module Set Topology
open InstantonFloer.Admissible (FibreSurface)

noncomputable section

namespace Sutured

section SmoothSurface

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y]

variable (I) in
/-- The set `S` is a smooth surface in the 3-manifold `Y`: near each of its points it is the zero
set of a smooth function whose differential there is not zero. -/
def IsSmoothSurface (S : Set Y) : Prop :=
  ∀ y ∈ S, ∃ f : Y → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ mfderiv I 𝓘(ℝ, ℝ) f y ≠ 0 ∧
    ∀ᶠ z in 𝓝 y, f z = 0 ↔ z ∈ S

/-- A regular fibre of a circle-valued function is a smooth surface. -/
theorem isSmoothSurface_of_fibre {θ : Y → ℂ} {S : Set Y} (hθ : ContMDiff I 𝓘(ℝ, ℂ) ∞ θ)
    (h1 : ∀ y, ‖θ y‖ = 1) (hS : ∀ y, θ y = 1 ↔ y ∈ S)
    (hr : ∀ y, θ y = 1 → Manifold.angularForm I θ y ≠ 0) : IsSmoothSurface I S := fun y hy =>
  have hy1 := (hS y).2 hy
  ⟨_, Complex.imCLM.contMDiff.comp hθ,
    Manifold.mfderiv_im_ne_zero ((hθ y).mdifferentiableAt (by simp)) hy1 (hr y hy1),
    (Manifold.eventually_im_eq_zero_iff hθ.continuous.continuousAt h1 hy1).mono
      fun z hz => hz.trans (hS z)⟩

end SmoothSurface

namespace SuturedManifold

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {Y : Type*} [TopologicalSpace Y] [ChartedSpace H Y] [IsManifold I ∞ Y]

/-- The maps of the two pieces of a closure of `(M, γ)` to the closed manifold `Y`: the product
`[-1, 1] × T` is glued to `M` along the annuli, and the two closed surfaces so obtained are
identified and become a smooth surface of `Y`. -/
structure Gluing (γ : SuturedManifold o) (oY : Manifold.Orientation I Y) where
  /-- The auxiliary surface `T`. -/
  T : Type
  /-- Its topology. -/
  [topT : TopologicalSpace T]
  /-- The genus of `T`. -/
  genusT : ℕ
  /-- `T` is compact, connected and orientable of this genus, with one boundary circle for each
  suture. -/
  isOfType : Surface.IsOfType T genusT γ.numAnnuli 0
  /-- The boundary circle of `T` that is glued to the `i`-th annulus. -/
  edge : Fin γ.numAnnuli → C(Circle, T)
  /-- The boundary circles are embedded. -/
  edge_isEmbedding : ∀ i, IsEmbedding (edge i)
  /-- Different sutures get different circles. -/
  edge_disjoint : Pairwise fun i j => Disjoint (range (edge i)) (range (edge j))
  /-- The circles make up the boundary of `T`. -/
  boundary_eq : TopManifold.boundary 2 T = ⋃ i, range (edge i)
  /-- The map of `M` to `Y`. -/
  inclM : C(M, Y)
  /-- The map of `[-1, 1] × T` to `Y`. -/
  inclT : C(Icc (-1 : ℝ) 1 × T, Y)
  /-- The annuli `[-1, 1] × ∂T` are glued to the annuli of `γ`. -/
  glue : ∀ i z (t : Icc (-1 : ℝ) 1), inclT (t, edge i z) = inclM (γ.collar i (z, (t : ℝ)))
  /-- The two pieces fill `Y`. -/
  cover : range inclM ∪ range inclT = univ
  /-- Away from `R₋` no two points of `M` are identified. -/
  injOn_inclM_plus : InjOn inclM γ.rMinusᶜ
  /-- Away from `R₊` no two points of `M` are identified. -/
  injOn_inclM_minus : InjOn inclM γ.rPlusᶜ
  /-- Away from `{-1} × T` no two points of the product are identified. -/
  injOn_inclT_plus : InjOn inclT {p | (p.1 : ℝ) ≠ -1}
  /-- Away from `{1} × T` no two points of the product are identified. -/
  injOn_inclT_minus : InjOn inclT {p | (p.1 : ℝ) ≠ 1}
  /-- Away from the bottom the pieces meet only in the annuli. -/
  meet_plus : ∀ x ∉ γ.rMinus, ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ -1 → ∀ y,
    inclM x = inclT (t, y) → ∃ i z, y = edge i z ∧ x = γ.collar i (z, (t : ℝ))
  /-- Away from the top the pieces meet only in the annuli. -/
  meet_minus : ∀ x ∉ γ.rPlus, ∀ t : Icc (-1 : ℝ) 1, (t : ℝ) ≠ 1 → ∀ y,
    inclM x = inclT (t, y) → ∃ i z, y = edge i z ∧ x = γ.collar i (z, (t : ℝ))
  /-- The top surface and the bottom surface have one image. -/
  top_eq_bottom : inclM '' γ.rPlus ∪ inclT '' {p | (p.1 : ℝ) = 1} =
    inclM '' γ.rMinus ∪ inclT '' {p | (p.1 : ℝ) = -1}
  /-- The map of `M` is smooth off the corners. -/
  contMDiffOn_inclM : ContMDiffOn (𝓡∂ 3) I ∞ inclM γ.cornersᶜ
  /-- Off the corners the differential carries positive bases to positive bases. -/
  positive : ∀ x ∉ γ.corners,
    ∃ (b : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace (𝓡∂ 3) x))
      (b' : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 3)))) ℝ (TangentSpace I (inclM x))),
      b.orientation = o.toFun x ∧ b'.orientation = oY.toFun (inclM x) ∧
        ∀ j, b' j = mfderiv (𝓡∂ 3) I inclM x (b j)
  /-- The common image `R̄` of the two surfaces is smooth. -/
  isSmoothSurface : IsSmoothSurface I (inclM '' γ.rPlus ∪ inclT '' {p | (p.1 : ℝ) = 1})

/-- The topology of the auxiliary surface. -/
instance Gluing.instTopologicalSpace {γ : SuturedManifold o} {oY : Manifold.Orientation I Y}
    (G : γ.Gluing oY) : TopologicalSpace G.T :=
  G.topT

variable {γ : SuturedManifold o} {oY : Manifold.Orientation I Y}

/-- The common image of the tops and of the bottoms. -/
def Gluing.surface (G : γ.Gluing oY) : Set Y :=
  G.inclM '' γ.rPlus ∪ G.inclT '' {p | (p.1 : ℝ) = 1}

/-- The surface `R`, given as the fibre of a map to the circle, is that of the maps with the
orientation of `R₊`: it has the same points, and the map to the circle turns anticlockwise in the
directions that leave `M` through `R₊`. -/
def Gluing.IsFibre (G : γ.Gluing oY) (R : FibreSurface I Y) : Prop :=
  R.carrier = G.surface ∧ ∀ x ∈ γ.rPlus \ γ.annuli, ∀ ν : TangentSpace (𝓡∂ 3) x,
    Manifold.IsOutwardPointing (𝓡∂ 3) x ν →
      0 < R.dualForm (G.inclM x) fun _ => mfderiv (𝓡∂ 3) I G.inclM x ν

/-- The maps of a closure. -/
def Closure.toGluing (C : γ.Closure oY) : γ.Gluing oY :=
  { C with
    isSmoothSurface := isSmoothSurface_of_fibre C.contMDiff_dual C.norm_dual C.dual_eq_one
      C.dual_regular }

/-- The surface of a closure is that of its maps, with the orientation of `R₊`. -/
theorem Closure.isFibre_fibreSurface (C : γ.Closure oY) : C.toGluing.IsFibre C.fibreSurface :=
  ⟨C.carrier_fibreSurface, C.dual_outward⟩

/-- Maps with a function that has their surface as a regular fibre make a closure. -/
def Gluing.toClosure (G : γ.Gluing oY) (R : FibreSurface I Y) (h : G.IsFibre R) : γ.Closure oY :=
  { G with
    dual := R.map
    contMDiff_dual := R.2.2.1
    norm_dual := R.2.2.2.1
    dual_eq_one := Set.ext_iff.1 (R.2.1.symm.trans h.1)
    dual_regular := R.2.2.2.2
    dual_outward := h.2 }

end SuturedManifold

end Sutured

end
