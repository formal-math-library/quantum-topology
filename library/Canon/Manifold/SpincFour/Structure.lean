/-
Spin-c structures on oriented Riemannian four-manifolds, by spinor frames and Clifford
multiplication.
-/
import Canon.Manifold.Orientation
import Mathlib.Analysis.Complex.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Riemannian
import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# Spin-c structures in dimension four

A spin-c structure on an oriented Riemannian four-manifold amounts to two Hermitian bundles of
rank two, the positive and negative spinors `S⁺` and `S⁻`, with a Clifford multiplication
`γ : TX → Hom(S⁺, S⁻)` which satisfies `γ(v)* γ(v) = |v|²` and, on a positive orthonormal basis,
`γ(e₀)* γ(e₁) γ(e₂)* γ(e₃) = -1`.  The bundles are given here by unitary transition matrices
over an open cover, as a `VectorBundleCore` is, and `γ` by a family of matrices in each frame.

A section is a function with values in `ℂ²` giving, at each point `x`, the coordinates in the
frame chosen at `x`; it is smooth when its coordinates in every frame are.

## Main definitions

* `Manifold.SpincStructureFour g o`: spin-c structures for the metric `g` and orientation `o`.
* `Manifold.SpincStructureFour.plusSections S`: the smooth positive spinors.
* `Manifold.SpincStructureFour.minusSections S`: the smooth negative spinors.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]

/-- A **spin-c structure** on the four-manifold `M` with Riemannian metric `g` and orientation
`o`: an open cover with unitary transition matrices of two Hermitian rank two bundles, the
positive spinors `S⁺` and the negative spinors `S⁻`, and the matrices of a smooth bundle map
`γ : TM → Hom(S⁺, S⁻)`, linear on each tangent space, such that `γ(v)ᴴ γ(v) = g(v, v)` and
`γ(b 0)ᴴ γ(b 1) γ(b 2)ᴴ γ(b 3) = -1` for every positively oriented orthonormal basis `b`.

The Clifford multiplication on `S⁺ ⊕ S⁻` is `c(v) = (0, -γ(v)ᴴ; γ(v), 0)`, of square
`-g(v, v)`, and the orientation condition says that `-c(b 0) c(b 1) c(b 2) c(b 3)` is `1` on
`S⁺`.

Original citation: Salamon, Spin geometry and Seiberg-Witten invariants; Morgan, The Seiberg-Witten equations.
See more: standard notion (Lin, A Morse-Bott approach to monopole Floer homology and the Triangulation
conjecture, arXiv:1404.4561, Chapter 1, Section 1, spin-c structures; after Salamon, 1996)
Convention: bundles are given by transition matrices over a cover, with a chosen frame at each point; matrices count only on their open sets; `S⁺` is where `-c(b 0) c(b 1) c(b 2) c(b 3)` is `1` for a positive orthonormal basis, and `c(v)² = -g(v, v)`. -/
structure SpincStructureFour
    (g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
      (fun x : M => TangentSpace (𝓡 4) x))
    (o : Orientation (𝓡 4) M) where
  /-- The indices of the cover. -/
  Index : Type
  /-- The open sets of the cover. -/
  baseSet : Index → Set M
  /-- They are open. -/
  isOpen_baseSet : ∀ i, IsOpen (baseSet i)
  /-- The index of the frame used at a point. -/
  indexAt : M → Index
  /-- That frame is defined at the point. -/
  mem_baseSet_at : ∀ x, x ∈ baseSet (indexAt x)
  /-- The transition matrices of `S⁺`: coordinates in the frame `j` times `coordPlus i j` are
  coordinates in the frame `i`. -/
  coordPlus : Index → Index → M → Matrix (Fin 2) (Fin 2) ℂ
  /-- The transition matrices of `S⁻`. -/
  coordMinus : Index → Index → M → Matrix (Fin 2) (Fin 2) ℂ
  /-- The transition matrices of `S⁺` are unitary. -/
  coordPlus_mem_unitaryGroup : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j,
    coordPlus i j x ∈ unitaryGroup (Fin 2) ℂ
  /-- The transition matrices of `S⁻` are unitary. -/
  coordMinus_mem_unitaryGroup : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j,
    coordMinus i j x ∈ unitaryGroup (Fin 2) ℂ
  /-- The cocycle law for `S⁺`. -/
  coordPlus_mul : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    coordPlus i j x * coordPlus j k x = coordPlus i k x
  /-- The cocycle law for `S⁻`. -/
  coordMinus_mul : ∀ i j k, ∀ x ∈ baseSet i ∩ baseSet j ∩ baseSet k,
    coordMinus i j x * coordMinus j k x = coordMinus i k x
  /-- The transition matrices of `S⁺` are smooth. -/
  contMDiffOn_coordPlus : ∀ i j a b,
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => coordPlus i j x a b) (baseSet i ∩ baseSet j)
  /-- The transition matrices of `S⁻` are smooth. -/
  contMDiffOn_coordMinus : ∀ i j a b,
    ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun x => coordMinus i j x a b) (baseSet i ∩ baseSet j)
  /-- Clifford multiplication from `S⁺` to `S⁻` in each frame. -/
  clifford : Index → (x : M) → TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ
  /-- Clifford multiplication is smooth. -/
  contMDiffOn_clifford : ∀ i a b, ContMDiffOn (𝓡 4).tangent 𝓘(ℝ, ℂ) ∞
    (fun p : TangentBundle (𝓡 4) M => clifford i p.proj p.2 a b)
    (TotalSpace.proj ⁻¹' baseSet i)
  /-- Clifford multiplication is independent of the frame. -/
  clifford_coordChange : ∀ i j, ∀ x ∈ baseSet i ∩ baseSet j, ∀ v,
    clifford i x v * coordPlus i j x = coordMinus i j x * clifford j x v
  /-- Clifford multiplication by a unit vector is unitary. -/
  conjTranspose_clifford_mul : ∀ i, ∀ x ∈ baseSet i, ∀ v,
    (clifford i x v)ᴴ * clifford i x v = (g.inner x v v : ℂ) • 1
  /-- The volume element acts as `-1` on `S⁺`. -/
  clifford_orientation : ∀ i, ∀ x ∈ baseSet i, ∀ b : Basis (Fin 4) ℝ (TangentSpace (𝓡 4) x),
    (∀ k l, g.inner x (b k) (b l) = if k = l then 1 else 0) →
      (b.reindex (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x →
        (clifford i x (b 0))ᴴ * clifford i x (b 1) * (clifford i x (b 2))ᴴ * clifford i x (b 3) =
          -1

namespace SpincStructureFour

variable {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} (S : SpincStructureFour g o)

/-- The coordinates in the frame `i` of the positive spinor field `ψ`, which is given at each
point in the frame chosen there. -/
def plusCoord (i : S.Index) (ψ : M → Fin 2 → ℂ) (x : M) : Fin 2 → ℂ :=
  S.coordPlus i (S.indexAt x) x *ᵥ ψ x

/-- The coordinates in the frame `i` of the negative spinor field `ψ`, which is given at each
point in the frame chosen there. -/
def minusCoord (i : S.Index) (ψ : M → Fin 2 → ℂ) (x : M) : Fin 2 → ℂ :=
  S.coordMinus i (S.indexAt x) x *ᵥ ψ x

/-- The complex vector space `Γ(S⁺)` of **smooth positive spinors**: the families of vectors
whose coordinates in every frame are smooth.

See more: standard notion (smooth sections of a vector bundle given by transition functions)
Convention: a section is given at each point in the frame chosen there, as a function to `ℂ²`. -/
def plusSections : Submodule ℂ (M → Fin 2 → ℂ) where
  carrier := {ψ | ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (S.plusCoord i ψ) (S.baseSet i)}
  add_mem' {ψ φ} hψ hφ i := ((hψ i).add (hφ i)).congr fun x _ => by
    simp [plusCoord, mulVec_add]
  zero_mem' i := (contMDiffOn_const (c := (0 : Fin 2 → ℂ))).congr fun x _ => by simp [plusCoord]
  smul_mem' c ψ hψ i :=
    (((c • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).contMDiff.comp_contMDiffOn (hψ i))).congr
      fun x _ => by simp [plusCoord, mulVec_smul]

/-- The complex vector space `Γ(S⁻)` of **smooth negative spinors**: the families of vectors
whose coordinates in every frame are smooth.

See more: standard notion (smooth sections of a vector bundle given by transition functions)
Convention: a section is given at each point in the frame chosen there, as a function to `ℂ²`. -/
def minusSections : Submodule ℂ (M → Fin 2 → ℂ) where
  carrier := {ψ | ∀ i, ContMDiffOn (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ) ∞ (S.minusCoord i ψ) (S.baseSet i)}
  add_mem' {ψ φ} hψ hφ i := ((hψ i).add (hφ i)).congr fun x _ => by
    simp [minusCoord, mulVec_add]
  zero_mem' i := (contMDiffOn_const (c := (0 : Fin 2 → ℂ))).congr fun x _ => by simp [minusCoord]
  smul_mem' c ψ hψ i :=
    (((c • ContinuousLinearMap.id ℝ (Fin 2 → ℂ)).contMDiff.comp_contMDiffOn (hψ i))).congr
      fun x _ => by simp [minusCoord, mulVec_smul]

end SpincStructureFour

end Manifold
