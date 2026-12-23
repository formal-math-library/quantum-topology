/-
Tests for the Dirac operator of a spin-c structure in dimension four.
-/
import Canon.Lemmas.Manifold.SpincFour.DiracFull
import Canon.Lemmas.Manifold.SpincFour.FlatTorusDirac
import Canon.Lemmas.Manifold.SpincFour.FlatTorusGaugeSpinors
import Canon.Lemmas.Manifold.SpincFour.FlatTorusTwoFrames
import Canon.Manifold.SpincFour.Dirac

/-!
# Tests for the Dirac operator

* every connection has exactly one Dirac operator;
* there is exactly one operator `c ∘ ∇` on all spinor fields, `S⁺ ⊕ S⁻`; it is symmetric, its
  square is a generalised Laplacian, and the Dirac operator is its part on the positive spinors;
* on the product structure of the flat torus that of `d + i α`, for constant `α`, is
  `ψ ↦ ∑ γ(e k) (∂ k ψ + i α(e k) ψ / 2)`;
* so on a constant spinor it is Clifford multiplication by `i α / 2`, for `α = 0` it kills the
  constant spinors and multiplies the spinor winding once in the direction `e 0` by `2π i`, and
  the zero map is no Dirac operator;
* in a frame of `S⁺` winding round the first coordinate, where the connection matrices of `S⁺` and
  `S⁻` differ, it reads the connection of `S⁺` on the coordinates in that frame.
-/

namespace Manifold.SpincStructureFour.DiracTests

open Bundle Matrix Module Set
open Complex (I)
open scoped Manifold ContDiff Matrix Real

noncomputable section

section General

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]
  [IsManifold (𝓡 4) ∞ M]
  {g : ContMDiffRiemannianMetric (𝓡 4) ∞ (EuclideanSpace ℝ (Fin 4))
    (fun x : M => TangentSpace (𝓡 4) x)}
  {o : Orientation (𝓡 4) M} {S : SpincStructureFour g o}

/-- A connection on the determinant line has exactly one Dirac operator. -/
theorem existsUnique_diracOperator (A : DeterminantConnection S) : ∃! D, A.IsDiracOperator D :=
  A.existsUnique_isDiracOperator

/-- A connection on the determinant line has exactly one operator `c ∘ ∇` on `S⁺ ⊕ S⁻`. -/
theorem existsUnique_fullDiracOperator (A : DeterminantConnection S) :
    ∃! D, A.IsFullDiracOperator D :=
  A.existsUnique_isFullDiracOperator

variable {A : DeterminantConnection S}
  {D : S.plusSections × S.minusSections →ₗ[ℂ] S.plusSections × S.minusSections}

/-- The Dirac operator is the part on the positive spinors of the operator `c ∘ ∇` on `S⁺ ⊕ S⁻`,
which takes them to negative spinors. -/
theorem isDiracOperator_iff_restriction (h : A.IsFullDiracOperator D)
    (Dp : S.plusSections →ₗ[ℂ] S.minusSections) :
    A.IsDiracOperator Dp ↔ ∀ ψ, D (ψ, 0) = (0, Dp ψ) :=
  h.isDiracOperator_iff

/-- On a closed manifold the operator `c ∘ ∇` on `S⁺ ⊕ S⁻` is symmetric for the `L²` product, so
its parts on the positive and on the negative spinors are adjoint. -/
theorem fullDiracOperator_symmetric [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
    (h : A.IsFullDiracOperator D) (s t : S.plusSections × S.minusSections) :
    ∫ x, (star ((D s).1.1 x) ⬝ᵥ t.1.1 x + star ((D s).2.1 x) ⬝ᵥ t.2.1 x).re
        ∂Riemannian.volumeMeasure g =
      ∫ x, (star (s.1.1 x) ⬝ᵥ (D t).1.1 x + star (s.2.1 x) ⬝ᵥ (D t).2.1 x).re
        ∂Riemannian.volumeMeasure g :=
  h.integral_eq s t

/-- The square of the operator `c ∘ ∇` is a generalised Laplacian, of principal symbol `|ξ|²`: the
double commutator with a function `u` is multiplication by `-2 |du|²`. Here `s' = u s` and
`s'' = u² s`. -/
theorem fullDiracOperator_sq (h : A.IsFullDiracOperator D) {u : M → ℝ}
    (hu : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ u) {s s' s'' : S.plusSections × S.minusSections}
    (hs' : ∀ x, s'.1.1 x = u x • s.1.1 x ∧ s'.2.1 x = u x • s.2.1 x)
    (hs'' : ∀ x, s''.1.1 x = u x • s'.1.1 x ∧ s''.2.1 x = u x • s'.2.1 x) {x : M}
    {f : Fin 4 → TangentSpace (𝓡 4) x}
    (hf : ∀ k l, g.inner x (f k) (f l) = if k = l then 1 else 0) :
    (D (D s'')).1.1 x - (2 * u x) • (D (D s')).1.1 x + u x ^ 2 • (D (D s)).1.1 x =
        (-2 * ∑ k, (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x (f k)) ^ 2) • s.1.1 x ∧
      (D (D s'')).2.1 x - (2 * u x) • (D (D s')).2.1 x + u x ^ 2 • (D (D s)).2.1 x =
        (-2 * ∑ k, (show ℝ from mfderiv (𝓡 4) 𝓘(ℝ, ℝ) u x (f k)) ^ 2) • s.2.1 x :=
  h.sq hu hs' hs'' hf

end General

/-- The operator `∑ γ(e k) (∂ k + i α(e k) / 2)` is the Dirac operator of `d + i α`. -/
theorem diracOperator_flatTorus (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ) :
    (flatConstConnection α).IsDiracOperator (flatDirac α) :=
  isDiracOperator_flatDirac α

/-- On constant spinors the Dirac operator of `d + i α` is Clifford multiplication by `i α / 2`. -/
theorem diracOperator_const (α : EuclideanSpace ℝ (Fin 4) [⋀^Fin 1]→L[ℝ] ℝ)
    (D : flatTorus.plusSections →ₗ[ℂ] flatTorus.minusSections)
    (hD : (flatConstConnection α).IsDiracOperator D) (c : Fin 2 → ℂ) (x : FlatTorus 4) :
    (D ⟨fun _ => c, const_mem_plusSections c⟩).1 x =
      ∑ k : Fin 4, (I / 2 * (α ![EuclideanSpace.single k (1 : ℝ)] : ℂ)) •
        (flatMatrix (EuclideanSpace.single k 1) *ᵥ c) := by
  rw [((flatConstConnection α).existsUnique_isDiracOperator).unique hD
    (isDiracOperator_flatDirac α)]
  exact flatDirac_const α c x

/-- The Dirac operator of the trivial connection kills the constant spinors. -/
theorem diracOperator_trivial_const (D : flatTorus.plusSections →ₗ[ℂ] flatTorus.minusSections)
    (hD : (flatConstConnection 0).IsDiracOperator D) (c : Fin 2 → ℂ) (x : FlatTorus 4) :
    (D ⟨fun _ => c, const_mem_plusSections c⟩).1 x = 0 := by
  rw [diracOperator_const 0 D hD c x]
  simp

/-- The Dirac operator of the trivial connection multiplies the winding spinor by `2π i`. -/
theorem diracOperator_winding (D : flatTorus.plusSections →ₗ[ℂ] flatTorus.minusSections)
    (hD : (flatConstConnection 0).IsDiracOperator D) (x : FlatTorus 4) :
    (D ⟨_, winding_mem_plusSections 0⟩).1 x = ![2 * (π : ℂ) * I * FlatTorus.winding 0 x, 0] := by
  rw [((flatConstConnection 0).existsUnique_isDiracOperator).unique hD
    (isDiracOperator_flatDirac 0)]
  exact flatDirac_winding x

/-- The zero map is not the Dirac operator of the trivial connection. -/
theorem not_diracOperator_zero : ¬ (flatConstConnection 0).IsDiracOperator 0 := fun h => by
  have hw := congrFun (diracOperator_winding 0 h (FlatTorus.proj 0)) 0
  simp [FlatTorus.winding_proj, Real.pi_ne_zero] at hw

/-- The spinor whose coordinates in the twisted frame are `(1, 0)`, in the standard frame
`(χ, 0)`. -/
theorem twistedConst_mem :
    (fun x => ![FlatTorus.winding 0 x, 0]) ∈ twoFrameTorus.plusSections := by
  intro i
  cases i
  · exact (contMDiff_of_mem_plusSections_flatTorus (winding_mem_plusSections 0)).contMDiffOn.congr
      fun x _ => by ext a; fin_cases a <;>
        simp [plusCoord, twoFrameTorus, frameTwist, mulVec_diagonal]
  · refine (contMDiffOn_const (c := ![1, 0])).congr fun x _ => ?_
    have h : (starRingEnd ℂ) (FlatTorus.winding 0 x) * FlatTorus.winding 0 x = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, FlatTorus.norm_winding]
      simp
    ext a
    fin_cases a <;> simp [plusCoord, twoFrameTorus, frameTwist, mulVec_diagonal, h]

/-- In the twisted frame, where the connection on `S⁺` is `diag (i π, -i π) dx₀` and that on
`S⁻` is `-i π dx₀`, the spinor with coordinates `(1, 0)` goes to `π i (χ, 0)`. -/
theorem diracOperator_twisted {D : twoFrameTorus.plusSections →ₗ[ℂ] twoFrameTorus.minusSections}
    (h : (twoFrameConnection 0).IsDiracOperator D) (x : FlatTorus 4) :
    (D ⟨_, twistedConst_mem⟩).1 x = ![(π : ℂ) * I * FlatTorus.winding 0 x, 0] := by
  have hb : ∀ k l, (FlatTorus.metric 4).inner x
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis k)
      ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis l) = if k = l then 1 else 0 := fun k l => by
    rw [OrthonormalBasis.coe_toBasis]
    exact orthonormal_iff_ite.1 (EuclideanSpace.basisFun (Fin 4) ℝ).orthonormal k l
  have hc : twoFrameTorus.plusCoord true (fun x => ![FlatTorus.winding 0 x, 0]) =
      fun _ => ![1, 0] := funext fun y => by
    have h : (starRingEnd ℂ) (FlatTorus.winding 0 y) * FlatTorus.winding 0 y = 1 := by
      rw [← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq, FlatTorus.norm_winding]
      simp
    ext a
    fin_cases a <;> simp [plusCoord, twoFrameTorus, frameTwist, mulVec_diagonal, h]
  have h1 := h ⟨_, twistedConst_mem⟩ true x (mem_univ x) _ _
    (isSpinConnectionAt_twoFrameTorus 0 x) (EuclideanSpace.basisFun (Fin 4) ℝ).toBasis hb
  have hd : ∀ v, (show Fin 2 → ℂ from mfderiv (𝓡 4) 𝓘(ℝ, Fin 2 → ℂ)
      (twoFrameTorus.plusCoord true fun x => ![FlatTorus.winding 0 x, 0]) x v) = 0 := fun v => by
    rw [hc, mfderiv_const]
    rfl
  refine ((one_mulVec _).symm.trans h1).trans
    ((Finset.sum_congr rfl fun k _ => congrArg (twoFrameTorus.clifford true x _ *ᵥ ·)
      (congrArg₂ (· + ·) (hd _) (congrArg (twistedSpinPlus 0 _ *ᵥ ·) (congrFun hc x)))).trans ?_)
  trans ∑ k : Fin 4, twistedClifford true x (EuclideanSpace.single k 1) *ᵥ
      (0 + twistedSpinPlus 0 (EuclideanSpace.single k 1) *ᵥ (![1, 0] : Fin 2 → ℂ))
  · refine Finset.sum_congr rfl fun k _ => ?_
    have e : ((EuclideanSpace.basisFun (Fin 4) ℝ).toBasis k : EuclideanSpace ℝ (Fin 4)) =
        EuclideanSpace.single k 1 := by simp
    exact congrArg
      (fun v => twistedClifford true x v *ᵥ (0 + twistedSpinPlus 0 v *ᵥ (![1, 0] : Fin 2 → ℂ))) e
  rw [Fin.sum_univ_four]
  simp only [zero_add, mulVec_mulVec]
  ext a
  fin_cases a <;>
    simp [twistedClifford, twistedSpinPlus, flatSpinForm_apply, coordForm_apply,
      flatMatrix_apply, frameTwist]
  all_goals simp [vecHead, vecMul, dotProduct, Fin.sum_univ_two, Matrix.mul_apply,
    Matrix.diagonal_apply, Matrix.one_apply]
  all_goals ring

/-- The two frames agree on one operator. -/
theorem existsUnique_diracOperator_twoFrameTorus :
    ∃! D, (twoFrameConnection 0).IsDiracOperator D :=
  existsUnique_diracOperator _

end

end Manifold.SpincStructureFour.DiracTests
