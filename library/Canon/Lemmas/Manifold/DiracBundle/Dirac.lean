/-
The Dirac operator of a Clifford bundle with a parallel connection.
-/
import Canon.Lemmas.Manifold.DiracBundle.Connection
import Canon.Lemmas.Riemannian.OrthonormalFields

/-!
# Dirac bundles

A Dirac bundle over a Riemannian manifold is a Hermitian bundle with unitary connection and a
skew Clifford multiplication with `c(v)² = -|v|²` which is parallel for the Levi-Civita
connection.  Its Dirac operator is `ψ ↦ ∑ₐ c(eₐ) ∇_{eₐ} ψ`.

## Main definitions

* `Manifold.DiracBundle g U κ`, `DiracBundle.diracAt`, `DiracBundle.dirac`.

## Main results

* `DiracBundle.diracAt_eq_sum`: any orthonormal family gives the same value.
* `DiracBundle.coordIn_dirac`: any frame gives the same value.
* `DiracBundle.dirac_mem_sections`: the operator takes sections to sections.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]

/-- A Hermitian bundle with unitary connection and parallel Clifford multiplication. -/
structure DiracBundle
    (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
      (fun x : M => TangentSpace (𝓡 n) x))
    (U : FrameCover M) (κ : Type) [Fintype κ] [DecidableEq κ]
    extends UnitaryConnection n U κ where
  /-- Clifford multiplication in each frame. -/
  clifford : U.Index → (x : M) → TangentSpace (𝓡 n) x →ₗ[ℝ] Matrix κ κ ℂ
  /-- It does not depend on the frame. -/
  clifford_coordChange : ∀ i j, ∀ x ∈ U.baseSet i ∩ U.baseSet j, ∀ v,
    clifford i x v * coord i j x = coord i j x * clifford j x v
  /-- It is skew. -/
  conjTranspose_clifford : ∀ i, ∀ x ∈ U.baseSet i, ∀ v, (clifford i x v)ᴴ = -clifford i x v
  /-- A vector has square minus its length squared. -/
  clifford_mul_self : ∀ i, ∀ x ∈ U.baseSet i, ∀ v,
    clifford i x v * clifford i x v = -((g.inner x v v : ℂ) • 1)
  /-- It is smooth. -/
  contMDiffAt_clifford : ∀ i, ∀ x ∈ U.baseSet i, ∀ Y : Π y : M, TangentSpace (𝓡 n) y,
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x →
      ∀ a b, ContMDiffAt (𝓡 n) 𝓘(ℝ, ℂ) ∞ (fun y => clifford i y (Y y) a b) x
  /-- It is parallel. -/
  parallel : ∀ i, ∀ x ∈ U.baseSet i, ∀ Y : Π y : M, TangentSpace (𝓡 n) y,
    ContMDiffAt (𝓡 n) (𝓡 n).tangent ∞ (fun y => (⟨y, Y y⟩ : TangentBundle (𝓡 n) M)) x →
      ∀ v a b, (show ℂ from mfderiv (𝓡 n) 𝓘(ℝ, ℂ) (fun y => clifford i y (Y y) a b) x v) +
          (form i x v * clifford i x (Y x) - clifford i x (Y x) * form i x v) a b =
        clifford i x (leviCivita g Y x v) a b

namespace DiracBundle

variable {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {U : FrameCover M} {κ : Type} [Fintype κ] [DecidableEq κ] (B : DiracBundle g U κ)

/-- The summand `c(v) ∇_w ψ`, bilinear in `v` and `w`. -/
def summand (i : U.Index) (ψ : M → κ → ℂ) (x : M) :
    TangentSpace (𝓡 n) x →ₗ[ℝ] TangentSpace (𝓡 n) x →ₗ[ℝ] κ → ℂ :=
  LinearMap.mk₂ ℝ (fun v w => B.clifford i x v *ᵥ B.nabla i ψ x w)
    (fun v v' w => by rw [map_add, add_mulVec])
    (fun c v w => by rw [map_smul, smul_mulVec])
    (fun v w w' => by rw [B.nabla_add, mulVec_add])
    (fun c v w => by rw [B.nabla_smul, mulVec_smul])

/-- The Dirac operator in the frame `i` at `x`, over a chosen orthonormal family. -/
def diracAt (i : U.Index) (ψ : M → κ → ℂ) (x : M) : κ → ℂ :=
  ∑ a, B.summand i ψ x ((Riemannian.exists_orthonormal_family g x).choose a)
    ((Riemannian.exists_orthonormal_family g x).choose a)

/-- The Dirac operator, in the chosen frames. -/
def dirac (ψ : M → κ → ℂ) (x : M) : κ → ℂ :=
  B.diracAt (U.indexAt x) ψ x

/-- **Any orthonormal family gives the same value.** -/
theorem diracAt_eq_sum (i : U.Index) (ψ : M → κ → ℂ) {x : M}
    {f : Fin n → TangentSpace (𝓡 n) x}
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0) :
    B.diracAt i ψ x = ∑ a, B.clifford i x (f a) *ᵥ B.nabla i ψ x (f a) :=
  Riemannian.sum_apply₂_eq_of_orthonormal (Riemannian.exists_orthonormal_family g x).choose_spec
    hf (B.summand i ψ x)

/-- The Dirac operator in two frames. -/
theorem diracAt_coordChange {i j : U.Index} {x : M} (hi : x ∈ U.baseSet i)
    (hj : x ∈ U.baseSet j) {ψ : M → κ → ℂ} (hψ : ψ ∈ B.sections) :
    B.diracAt i ψ x = B.coord i j x *ᵥ B.diracAt j ψ x := by
  simp only [diracAt, summand, LinearMap.mk₂_apply, mulVec_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [B.nabla_coordChange hi hj hψ, mulVec_mulVec, B.clifford_coordChange i j x ⟨hi, hj⟩,
    mulVec_mulVec]

/-- **The coordinates of the Dirac operator in any frame.** -/
theorem coordIn_dirac {i : U.Index} {x : M} (hi : x ∈ U.baseSet i) {ψ : M → κ → ℂ}
    (hψ : ψ ∈ B.sections) : B.coordIn i (B.dirac ψ) x = B.diracAt i ψ x :=
  (B.diracAt_coordChange hi (U.mem_baseSet_at x) hψ).symm

/-- The Dirac operator of a section is smooth in every frame. -/
theorem contMDiffAt_diracAt {i : U.Index} {x : M} (hx : x ∈ U.baseSet i) {ψ : M → κ → ℂ}
    (hψ : ψ ∈ B.sections) :
    ContMDiffAt (𝓡 n) 𝓘(ℝ, κ → ℂ) ∞ (B.diracAt i ψ) x := by
  obtain ⟨O, e, hO, hxO, he, hon⟩ := Riemannian.exists_orthonormal_fields g x
  have key : ContMDiffAt (𝓡 n) 𝓘(ℝ, κ → ℂ) ∞
      (fun y => ∑ a, B.clifford i y (e a y) *ᵥ B.nabla i ψ y (e a y)) x := by
    refine ContMDiffAt.sum fun a _ => contMDiffAt_pi_space.2 fun r => ?_
    have hea := (he a).contMDiffAt (hO.mem_nhds hxO)
    simp only [mulVec, dotProduct]
    exact ContMDiffAt.sum fun s _ =>
      ((contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.contMDiffAt).comp x
        ((B.contMDiffAt_clifford i x hx (e a) hea r s).prodMk_space
          (contMDiffAt_pi_space.1 (B.contMDiffAt_nabla hx hψ hea) s))
  refine key.congr_of_eventuallyEq ?_
  filter_upwards [hO.mem_nhds hxO] with y hy
  exact B.diracAt_eq_sum i ψ (hon y hy)

/-- **The Dirac operator takes sections to sections.** -/
theorem dirac_mem_sections {ψ : M → κ → ℂ} (hψ : ψ ∈ B.sections) : B.dirac ψ ∈ B.sections :=
  fun i _ hx => ((B.contMDiffAt_diracAt hx hψ).congr_of_eventuallyEq
    (eventually_of_mem ((U.isOpen_baseSet i).mem_nhds hx)
      fun _ hy => B.coordIn_dirac hy hψ)).contMDiffWithinAt

/-- The Dirac operator as a linear map of sections. -/
def diracOperator : B.sections →ₗ[ℂ] B.sections where
  toFun ψ := ⟨B.dirac ψ.1, B.dirac_mem_sections ψ.2⟩
  map_add' ψ φ := Subtype.ext <| funext fun x => by
    show B.dirac (ψ.1 + φ.1) x = B.dirac ψ.1 x + B.dirac φ.1 x
    simp only [dirac, diracAt, summand, LinearMap.mk₂_apply,
      B.nabla_add_section (U.mem_baseSet_at x) ψ.2 φ.2, mulVec_add, Finset.sum_add_distrib]
  map_smul' c ψ := Subtype.ext <| funext fun x => by
    show B.dirac (c • ψ.1) x = c • B.dirac ψ.1 x
    simp only [dirac, diracAt, summand, LinearMap.mk₂_apply,
      B.nabla_smul_section (U.mem_baseSet_at x) ψ.2 c, mulVec_smul, Finset.smul_sum]

end DiracBundle

end Manifold
