/-
The square of the Dirac operator of a Dirac bundle is a generalised Laplacian.
-/
import Canon.Lemmas.Manifold.DiracBundle.Dirac

/-!
# The square of a Dirac operator

The Dirac operator `D` of a Dirac bundle satisfies `D (u ψ) = u D ψ + c(du) ψ` for a smooth real
function `u`, so the double commutator of `D²` with `u` is multiplication by `-2 |du|²`: the
square is a generalised Laplacian.

## Main results

* `Manifold.DiracBundle.dirac_smul_fun`: the rule of Leibniz.
* `Manifold.DiracBundle.diracOperator_sq_mulFun`: the double commutator.
-/

open Bundle Matrix Module Set Filter
open scoped Manifold ContDiff Matrix Topology

noncomputable section

namespace Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]

/-- The derivative of the product of a real function and a vector valued function. -/
theorem mfderiv_smul_apply {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {u : M → ℝ}
    {f : M → F} {x : M} (hu : MDifferentiableAt (𝓡 n) 𝓘(ℝ, ℝ) u x)
    (hf : MDifferentiableAt (𝓡 n) 𝓘(ℝ, F) f x) (v : TangentSpace (𝓡 n) x) :
    (show F from mfderiv (𝓡 n) 𝓘(ℝ, F) (fun y => u y • f y) x v) =
      u x • (show F from mfderiv (𝓡 n) 𝓘(ℝ, F) f x v) +
        (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x v) • f x := by
  obtain ⟨d, hd⟩ : ∃ d : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ,
      HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ) u x d := ⟨_, hu.hasMFDerivAt⟩
  obtain ⟨e, he⟩ : ∃ e : EuclideanSpace ℝ (Fin n) →L[ℝ] F,
      HasMFDerivAt (𝓡 n) 𝓘(ℝ, F) f x e := ⟨_, hf.hasMFDerivAt⟩
  have hb : IsBoundedBilinearMap ℝ fun p : ℝ × F => p.1 • p.2 := isBoundedBilinearMap_smul
  obtain ⟨K, hK⟩ : ∃ K : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ × F,
      HasMFDerivAt (𝓡 n) 𝓘(ℝ, ℝ × F) (fun y => (u y, f y)) x K :=
    ⟨_, (hu.prodMk_space hf).hasMFDerivAt⟩
  have hK1 : (ContinuousLinearMap.fst ℝ ℝ F).comp K = d :=
    hasMFDerivAt_unique
      ((ContinuousLinearMap.fst ℝ ℝ F).hasFDerivAt.hasMFDerivAt.comp x hK) hd
  have hK2 : (ContinuousLinearMap.snd ℝ ℝ F).comp K = e :=
    hasMFDerivAt_unique
      ((ContinuousLinearMap.snd ℝ ℝ F).hasFDerivAt.hasMFDerivAt.comp x hK) he
  have h : HasMFDerivAt (𝓡 n) 𝓘(ℝ, F) (fun y => u y • f y) x ((hb.deriv (u x, f x)).comp K) :=
    (hb.hasFDerivAt (u x, f x)).hasMFDerivAt.comp x hK
  rw [h.mfderiv, hd.mfderiv, he.mfderiv, ← hK1, ← hK2]
  show hb.deriv (u x, f x) (K v) = u x • (K v).2 + (K v).1 • f x
  exact hb.deriv_apply (u x, f x) (K v)

namespace DiracBundle

variable [IsManifold (𝓡 n) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {U : FrameCover M} {κ : Type} [Fintype κ] [DecidableEq κ] (B : DiracBundle g U κ)

/-- The coordinates of a multiple of a section by a function. -/
theorem coordIn_smul_fun (u : M → ℝ) (i : U.Index) (ψ : M → κ → ℂ) :
    B.coordIn i (fun y => u y • ψ y) = fun y => u y • B.coordIn i ψ y :=
  funext fun y => mulVec_smul _ (u y) (ψ y)

variable {u : M → ℝ} (hu : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ u)
include hu

/-- A multiple of a section by a smooth function is a section. -/
theorem smul_fun_mem_sections {ψ : M → κ → ℂ} (hψ : ψ ∈ B.sections) :
    (fun y => u y • ψ y) ∈ B.sections := fun i => by
  rw [B.coordIn_smul_fun]
  exact hu.contMDiffOn.smul (hψ i)

/-- Multiplication of sections by a smooth function. -/
def mulFun : B.sections →ₗ[ℂ] B.sections where
  toFun ψ := ⟨fun y => u y • ψ.1 y, B.smul_fun_mem_sections hu ψ.2⟩
  map_add' ψ φ := Subtype.ext <| funext fun y => smul_add (u y) (ψ.1 y) (φ.1 y)
  map_smul' c ψ := Subtype.ext <| funext fun y => smul_comm (u y) c (ψ.1 y)

/-- **The rule of Leibniz**: `D (u ψ) = u D ψ + c(du) ψ`. -/
theorem dirac_smul_fun {ψ : M → κ → ℂ} (hψ : ψ ∈ B.sections) {x : M}
    {f : Fin n → TangentSpace (𝓡 n) x}
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0) :
    B.dirac (fun y => u y • ψ y) x = u x • B.dirac ψ x +
      B.clifford (U.indexAt x) x
        (∑ a, (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x (f a)) • f a) *ᵥ ψ x := by
  have hx := U.mem_baseSet_at x
  have hn : ∀ v, B.nabla (U.indexAt x) (fun y => u y • ψ y) x v =
      u x • B.nabla (U.indexAt x) ψ x v +
        (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x v) • ψ x := fun v => by
    have h := mfderiv_smul_apply (hu.mdifferentiableAt (by simp))
      (B.mdifferentiableAt_coordIn hψ hx) v
    rw [B.coordIn_indexAt] at h
    rw [UnitaryConnection.nabla, UnitaryConnection.nabla, B.coordIn_smul_fun]
    refine (congrArg (· + _) h).trans ?_
    rw [mulVec_smul, smul_add]
    exact add_right_comm _ _ _
  rw [dirac, dirac, B.diracAt_eq_sum _ _ hf, B.diracAt_eq_sum _ _ hf, map_sum, Finset.smul_sum,
    sum_mulVec, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [hn, mulVec_add, mulVec_smul, mulVec_smul, map_smul, smul_mulVec]

/-- The commutator of the Dirac operator with a function, a multiplication. -/
theorem diracOperator_mulFun (ψ : B.sections) {x : M} {f : Fin n → TangentSpace (𝓡 n) x}
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0) :
    (B.diracOperator (B.mulFun hu ψ) - B.mulFun hu (B.diracOperator ψ)).1 x =
      B.clifford (U.indexAt x) x
        (∑ a, (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x (f a)) • f a) *ᵥ ψ.1 x :=
  sub_eq_of_eq_add' (B.dirac_smul_fun hu ψ.2 hf)

/-- **The square of the Dirac operator is a generalised Laplacian**: its double commutator with a
function `u` is multiplication by `-2 |du|²`. -/
theorem diracOperator_sq_mulFun (ψ : B.sections) {x : M} {f : Fin n → TangentSpace (𝓡 n) x}
    (hf : ∀ a b, g.inner x (f a) (f b) = if a = b then 1 else 0) :
    ((B.diracOperator ^ 2) (B.mulFun hu (B.mulFun hu ψ)) -
        (2 : ℝ) • B.mulFun hu ((B.diracOperator ^ 2) (B.mulFun hu ψ)) +
        B.mulFun hu (B.mulFun hu ((B.diracOperator ^ 2) ψ))).1 x =
      (-2 * ∑ a, (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x (f a)) ^ 2) • ψ.1 x := by
  set D : Module.End ℂ B.sections := B.diracOperator
  set m : Module.End ℂ B.sections := B.mulFun hu
  set C : Module.End ℂ B.sections := D * m - m * D with hC
  have hCx : ∀ φ : B.sections, (C φ).1 x = B.clifford (U.indexAt x) x
      (∑ a, (show ℝ from mfderiv (𝓡 n) 𝓘(ℝ, ℝ) u x (f a)) • f a) *ᵥ φ.1 x := fun φ =>
    B.diracOperator_mulFun hu φ hf
  have hDm : D * m = m * D + C := by rw [hC]; abel
  have hCm : C * m = m * C := LinearMap.ext fun φ => Subtype.ext <| funext fun y => by
    obtain ⟨f', hf'⟩ := Riemannian.exists_orthonormal_family g y
    have h := fun φ : B.sections => B.diracOperator_mulFun hu φ hf'
    exact (h (m φ)).trans ((mulVec_smul _ (u y) (φ.1 y)).trans (congrArg (u y • ·) (h φ).symm))
  have hsq : D ^ 2 * m = m * D ^ 2 + C * D + D * C := by
    rw [pow_two, mul_assoc, hDm, mul_add, ← mul_assoc D m, hDm]
    noncomm_ring
  have key : D ^ 2 * m * m - (2 : ℝ) • (m * (D ^ 2 * m)) + m * (m * D ^ 2) =
      (2 : ℝ) • (C * C) := by
    have h1 : D ^ 2 * m * m = m * (D ^ 2 * m) + m * (C * D + D * C) + (2 : ℝ) • (C * C) := by
      conv_lhs => rw [hsq]
      rw [add_mul, add_mul, mul_assoc C D m, hDm, mul_add C, ← mul_assoc C m, hCm, mul_assoc D C m,
        hCm, ← mul_assoc D m, hDm, two_smul]
      noncomm_ring
    rw [h1, hsq, two_smul, two_smul]
    noncomm_ring
  have h := congrFun (congrArg Subtype.val (LinearMap.congr_fun key ψ)) x
  refine h.trans ?_
  show (2 : ℝ) • (C (C ψ)).1 x = _
  have hlen : ∀ d : Fin n → ℝ, g.inner x (∑ a, d a • f a) (∑ a, d a • f a) = ∑ a, d a ^ 2 :=
    fun d => by
      simp only [map_sum, map_smul, _root_.sum_apply, _root_.smul_apply, hf, smul_eq_mul, mul_ite,
        mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, pow_two]
  rw [hCx, hCx, mulVec_mulVec, B.clifford_mul_self _ x (U.mem_baseSet_at x), hlen, neg_mulVec,
    smul_mulVec, one_mulVec]
  funext a
  simp
  ring

end DiracBundle

end Manifold
