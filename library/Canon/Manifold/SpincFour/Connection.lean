/-
Unitary connections on the determinant line of a spin-c structure, and the spin connection they
induce with the Levi-Civita connection.
-/
import Canon.Geometry.Manifold.HermitianLineConnection
import Canon.Manifold.LeviCivita
import Canon.Manifold.SpincFour.Structure
import Mathlib.Analysis.CStarAlgebra.Basic

/-!
# Connections of a spin-c structure

The determinant line `L = det S⁺` of a spin-c structure has the transition functions
`det (coordPlus i j)`.  A unitary connection `A` on it is given by a real one-form `θ i` in each
frame, `∇ e = i θ ⊗ e`.  With the Levi-Civita connection it determines the spin connection: the
unitary connections `d + ω⁺` on `S⁺` and `d + ω⁻` on `S⁻` for which Clifford multiplication is
parallel and which induce `A` on `L`.

## Main definitions

* `Manifold.SpincStructureFour.DeterminantConnection S`: unitary connections on `L`.
* `Manifold.SpincStructureFour.DeterminantConnection.lineConnection A`: `L` with `A`, as a
  `Manifold.HermitianLineConnection`.
* `Manifold.SpincStructureFour.DeterminantConnection.IsSpinConnectionAt A i x ωp ωm`: the values
  at `x` of the matrices of the spin connection in the frame `i`.
-/

open Bundle Matrix Module Set
open scoped Manifold ContDiff Matrix

noncomputable section

namespace Manifold.SpincStructureFour

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M}

/-- A **unitary connection on the determinant line bundle** `L = det S⁺` of the spin-c structure
`S`: in each frame a smooth real one-form `θ i`, the connection form being `i θ i`, such that on
overlaps the transition function `c = det (coordPlus i j)` satisfies `dc = i (θ j - θ i) c`.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Nicolaescu, Notes on Seiberg-Witten Theory, Section 1.3.4: connections on the
determinant line bundle; Nicolaescu, Lectures on the Geometry of Manifolds)
Convention: the real form `θ` stands for the connection form `i θ`; forms count only on their open sets. -/
structure DeterminantConnection (S : SpincStructureFour g o) where
  /-- The connection forms. -/
  form : S.Index → (x : M) → TangentSpace (𝓡 4) x [⋀^Fin 1]→L[ℝ] ℝ
  /-- They are smooth. -/
  contDiffOn_form : ∀ i (x₀ : M), ContDiffOn ℝ ∞ (formInChartB (𝓡 4) x₀ (form i))
    ((extChartAt (𝓡 4) x₀).target ∩ (extChartAt (𝓡 4) x₀).symm ⁻¹' S.baseSet i)
  /-- They change by the derivative of the determinants of the transition matrices. -/
  mfderiv_det_coordPlus : ∀ i j, ∀ x ∈ S.baseSet i ∩ S.baseSet j, ∀ v : TangentSpace (𝓡 4) x,
    (mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => (S.coordPlus i j y).det) x v : ℂ) =
      Complex.I * ((form j x ![v] - form i x ![v] : ℝ) : ℂ) * (S.coordPlus i j x).det

/-- The inner product of the determinants of the transition matrices to the frames `i` and `j`
from the frame chosen at `x` is the determinant of the transition matrix from `j` to `i`. -/
theorem inner_det_coordPlus (S : SpincStructureFour g o) {i j : S.Index} {x : M}
    (hi : x ∈ S.baseSet i) (hj : x ∈ S.baseSet j) :
    inner ℂ (S.coordPlus (S.indexAt x) i x).det (S.coordPlus (S.indexAt x) j x).det =
      (S.coordPlus i j x).det := by
  have hk := S.mem_baseSet_at x
  rw [← S.coordPlus_mul (S.indexAt x) i j x ⟨⟨hk, hi⟩, hj⟩, det_mul, RCLike.inner_apply,
    mul_comm, ← mul_assoc]
  have h := det_of_mem_unitary (S.coordPlus_mem_unitaryGroup (S.indexAt x) i x ⟨hk, hi⟩)
  rw [Unitary.mem_iff_star_mul_self] at h
  change star _ * _ * _ = _
  rw [h, one_mul]

namespace DeterminantConnection

variable {S : SpincStructureFour g o} (A : DeterminantConnection S)

/-- The determinant line bundle with the connection `A`, as a Hermitian line bundle with unitary
connection: at `x` the line is `ℂ` through the frame chosen at `x`, and the frame of index `i`
is the determinant of the transition matrix to it.

See more: standard notion (determinant line bundle)
Convention: each line is `ℂ`, read in the frame chosen at its point. -/
def lineConnection : HermitianLineConnection (𝓡 4) M where
  Line _ := ℂ
  finrank_line _ := Module.finrank_self ℂ
  Index := S.Index
  domain := S.baseSet
  isOpen_domain := S.isOpen_baseSet
  exists_mem_domain x := ⟨S.indexAt x, S.mem_baseSet_at x⟩
  frame i x := (S.coordPlus (S.indexAt x) i x).det
  norm_frame i x hx := by
    have h := det_of_mem_unitary
      (S.coordPlus_mem_unitaryGroup (S.indexAt x) i x ⟨S.mem_baseSet_at x, hx⟩)
    exact CStarRing.norm_of_mem_unitary h
  contMDiffOn_transition i j := by
    have h : ContMDiffOn (𝓡 4) 𝓘(ℝ, ℂ) ∞ (fun y => (S.coordPlus i j y).det)
        (S.baseSet i ∩ S.baseSet j) := by
      simp only [det_fin_two]
      have hd : ContDiff ℝ ∞ fun p : (ℂ × ℂ) × ℂ × ℂ => p.1.1 * p.1.2 - p.2.1 * p.2.2 :=
        (contDiff_fst.fst.mul contDiff_fst.snd).sub (contDiff_snd.fst.mul contDiff_snd.snd)
      exact hd.contMDiff.comp_contMDiffOn
        (((S.contMDiffOn_coordPlus i j 0 0).prodMk_space
          (S.contMDiffOn_coordPlus i j 1 1)).prodMk_space
          ((S.contMDiffOn_coordPlus i j 0 1).prodMk_space (S.contMDiffOn_coordPlus i j 1 0)))
    exact h.congr fun x hx => inner_det_coordPlus S hx.1 hx.2
  form := A.form
  contDiffOn_form := A.contDiffOn_form
  mfderiv_transition i j x hx v := by
    rw [inner_det_coordPlus S hx.1 hx.2]
    refine (?_ : _ = _).trans (A.mfderiv_det_coordPlus i j x hx v)
    rw [Filter.EventuallyEq.mfderiv_eq
      (Filter.eventuallyEq_of_mem
        (((S.isOpen_baseSet i).inter (S.isOpen_baseSet j)).mem_nhds hx)
        fun y hy => inner_det_coordPlus S hy.1 hy.2)]

/-- The linear maps `ωp` and `ωm` on the tangent space at `x` are the values at `x` of the
matrices of the **spin connection** of `A` in the frame `i`: the connections `d + ωp` on `S⁺`
and `d + ωm` on `S⁻` are unitary, the trace of `ωp` is the form `i θ` of `A`, and Clifford
multiplication is parallel for them and the Levi-Civita connection,
`∇⁻_v (γ(Y) ψ) = γ(∇_v Y) ψ + γ(Y) ∇⁺_v ψ`.

Original citation: Morgan, The Seiberg-Witten equations.
See more: standard notion (Lin, A Morse-Bott approach to monopole Floer homology and the Triangulation
conjecture, arXiv:1404.4561, Chapter 1, Section 1: the connection on spinors induced by the
Levi-Civita connection and a connection on the determinant line bundle; Moore, Lecture Notes on
Seiberg-Witten Invariants, 2.5; Nicolaescu, Notes on Seiberg-Witten Theory)
Convention: a relation at one point and in one frame; `γ` is the map from `S⁺` to `S⁻`, so it and the two connections determine the connection on all of `S⁺ ⊕ S⁻`. -/
def IsSpinConnectionAt (i : S.Index) (x : M)
    (ωp ωm : TangentSpace (𝓡 4) x →ₗ[ℝ] Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  (∀ v, (ωp v)ᴴ = -ωp v ∧ (ωm v)ᴴ = -ωm v ∧
    (ωp v).trace = Complex.I * (A.form i x ![v] : ℂ)) ∧
  ∀ Y : (y : M) → TangentSpace (𝓡 4) y,
    ContMDiffAt (𝓡 4) (𝓡 4).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 4) M)) x →
      ∀ v a b,
        (show ℂ from mfderiv (𝓡 4) 𝓘(ℝ, ℂ) (fun y => S.clifford i y (Y y) a b) x v) +
            (ωm v * S.clifford i x (Y x) - S.clifford i x (Y x) * ωp v) a b =
          S.clifford i x (leviCivita g Y x v) a b

end DeterminantConnection

end Manifold.SpincStructureFour
