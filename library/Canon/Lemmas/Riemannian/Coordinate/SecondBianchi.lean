/-
The second Bianchi identity for a metric in coordinates.
-/
import Canon.Lemmas.Riemannian.CurvatureTensor

/-!
# The second Bianchi identity

* `Riemannian.covCurvature`: the covariant derivative of the curvature tensor.
* `Riemannian.IsMetricOn.curvature_first_bianchi`, `Riemannian.IsMetricOn.apply_curvature_pair`:
  the first Bianchi identity and the symmetry in the two pairs of arguments.
* `Riemannian.IsMetricOn.second_bianchi`: the second Bianchi identity.
-/

open Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- The covariant derivative of the curvature tensor. -/
noncomputable def covCurvature (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y a u v w : E) : E :=
  fderiv ℝ (fun z => curvature g z u v w) y a + christoffel g y a (curvature g y u v w)
    - curvature g y (christoffel g y a u) v w - curvature g y u (christoffel g y a v) w
    - curvature g y u v (christoffel g y a w)

/-- The curvature tensor is antisymmetric in its first two arguments. -/
theorem curvature_swap (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v w : E) :
    curvature g y u v w = -curvature g y v u w := by
  unfold curvature
  abel

namespace IsMetricOn

variable [FiniteDimensional ℝ E]

/-- The bilinear Christoffel map is symmetric. -/
theorem christoffelCLM_comm (h : IsMetricOn g U) (y u v : E) :
    christoffelCLM g y u v = christoffelCLM g y v u :=
  christoffel_comm h.symm y u v

omit [FiniteDimensional ℝ E] in
/-- The first Bianchi identity of a metric. -/
theorem curvature_first_bianchi (h : IsMetricOn g U) (y u v w : E) :
    curvature g y u v w + curvature g y v w u + curvature g y w u v = 0 := by
  have hs : ∀ a b : E, (fun z => christoffel g z a b) = fun z => christoffel g z b a :=
    fun a b => funext fun z => christoffel_comm h.symm z a b
  simp only [curvature]
  rw [hs w v, hs u w, hs v u, christoffel_comm h.symm y w v,
    christoffel_comm h.symm y u w, christoffel_comm h.symm y v u]
  abel

/-- The lowered curvature tensor is symmetric in its two pairs of arguments. -/
theorem apply_curvature_pair (h : IsMetricOn g U) (hy : y ∈ U) (a b c d : E) :
    g y (curvature g y a b c) d = g y (curvature g y c d a) b := by
  have hB : ∀ a b c d, g y (curvature g y a b c) d + g y (curvature g y b c a) d
      + g y (curvature g y c a b) d = 0 := fun a b c d => by
    have := congrArg (fun x => g y x d) (h.curvature_first_bianchi y a b c)
    simpa using this
  have h12 : ∀ a b c d, g y (curvature g y a b c) d = -g y (curvature g y b a c) d :=
    fun a b c d => by rw [curvature_swap g y a b c]; simp
  have h34 := fun a b c d => h.apply_curvature_swap hy a b c d
  linarith [hB a b c d, hB b c d a, hB c d a b, hB d a b c, h12 a b c d, h12 b c a d,
      h12 c a b d, h34 b c d a, h34 c d b a, h34 d b c a, h12 c d a b, h34 c d a b,
      h34 d a c b, h34 a c d b, h12 d a b c, h34 a b d c, h34 b d a c, h12 a c d b,
      h12 b d c a, h34 c a b d, h12 d b c a, h12 a c b d, h34 a c b d, h12 b d a c]

/-- The derivative of the curvature tensor through derivatives of the Christoffel map. -/
theorem fderiv_curvature_eq (h : IsMetricOn g U) (hy : y ∈ U) (a u v w : E) :
    fderiv ℝ (fun z => curvature g z u v w) y a =
      fderiv ℝ (fderiv ℝ (christoffelCLM g)) y a u v w
        - fderiv ℝ (fderiv ℝ (christoffelCLM g)) y a v u w
        + (fderiv ℝ (christoffelCLM g) y a u (christoffelCLM g y v w)
          + christoffelCLM g y u (fderiv ℝ (christoffelCLM g) y a v w))
        - (fderiv ℝ (christoffelCLM g) y a v (christoffelCLM g y u w)
          + christoffelCLM g y v (fderiv ℝ (christoffelCLM g) y a u w)) := by
  let C := christoffelCLM g
  have hd := (h.differentiableAt_christoffelCLM hy).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ C) (fderiv ℝ (fderiv ℝ C) y) y :=
    ((((h.contDiffOn_christoffelCLM.contDiffAt (h.isOpen.mem_nhds hy)).fderiv_right (m := ∞)
      (by simp)).differentiableAt (by simp))).hasFDerivAt
  have A := fun p : E => ((h2.clm_apply (hasFDerivAt_const p y)))
  have B := fun p q : E => (A p).clm_apply (hasFDerivAt_const q y)
  have D := fun p q r : E => (B p q).clm_apply (hasFDerivAt_const r y)
  have P := fun p : E => hd.clm_apply (hasFDerivAt_const p y)
  have Q := fun p q : E => (P p).clm_apply (hasFDerivAt_const q y)
  have tot := (((D u v w).sub (D v u w)).add ((P u).clm_apply (Q v w))).sub
    ((P v).clm_apply (Q u w))
  have := tot.congr_of_eventuallyEq
    (Filter.eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => h.curvature_eq hz u v w)
  rw [this.fderiv]
  simp [C, -christoffelCLM_apply]
  abel

/-- **The second Bianchi identity.** -/
theorem second_bianchi (h : IsMetricOn g U) (hy : y ∈ U) (a u v w : E) :
    covCurvature g y a u v w + covCurvature g y u v a w + covCurvature g y v a u w = 0 := by
  set C := christoffelCLM g with hC
  set D := fderiv ℝ C y with hD
  set D2 := fderiv ℝ (fderiv ℝ C) y with hD2
  have s2 : ∀ p q, D2 p q = D2 q p := fun p q =>
    (((h.contDiffOn_christoffelCLM.contDiffAt (h.isOpen.mem_nhds hy)).of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq p q
  have hc : ∀ p q, christoffel g y p q = C y p q := fun p q => rfl
  simp only [covCurvature, h.fderiv_curvature_eq hy, h.curvature_eq hy, hc, ← hC, ← hD, ← hD2,
    map_add, map_sub]
  rw [s2 u a, s2 v u, s2 a v, h.christoffelCLM_comm y u a, h.christoffelCLM_comm y v u,
    h.christoffelCLM_comm y a v]
  abel

end IsMetricOn

end Riemannian
