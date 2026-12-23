/-
The curvature tensor of a metric of constant curvature in coordinates.
-/
import Canon.Lemmas.Riemannian.ConstantCurvature
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# The curvature tensor of a metric of constant curvature

Let `g` be a smooth Riemannian metric on an open subset `U` of a finite-dimensional space, in
coordinates, whose sectional curvatures on `U` all equal `κ`.

* `Riemannian.eq_zero_of_curvatureLike`: a quadrilinear form with the symmetries of a curvature
  tensor that vanishes on all `(u, v, u, v)` is zero.
* `Riemannian.christoffelCLM g y`: the Christoffel symbols as a continuous bilinear map.
* `Riemannian.IsMetricOn g U`: `g` is smooth on the open set `U`, symmetric, positive definite on
  `U`.
* `Riemannian.IsMetricOn.curvature_eq_of_sectionalCurvature_eq`: the curvature tensor is
  `R(u, v) w = κ (g(v, w) u - g(u, w) v)`.
-/

open Set
open scoped ContDiff Topology

set_option maxSynthPendingDepth 3

namespace Riemannian

/-- A quadrilinear form that is antisymmetric in the first and in the second pair, satisfies the
first Bianchi identity and vanishes on all `(u, v, u, v)` is zero. -/
theorem eq_zero_of_curvatureLike {F : Type*} [AddCommGroup F] (T : F → F → F → F → ℝ)
    (hadd : ∀ u u' v w t, T (u + u') v w t = T u v w t + T u' v w t)
    (h12 : ∀ u v w t, T u v w t = -T v u w t) (h34 : ∀ u v w t, T u v w t = -T u v t w)
    (hB : ∀ u v w t, T u v w t + T v w u t + T w u v t = 0)
    (h0 : ∀ u v, T u v u v = 0) (u v w t : F) : T u v w t = 0 := by
  have hpair : ∀ a b c d, T a b c d = T c d a b := fun a b c d => by
    linarith [hB a b c d, hB b c d a, hB c d a b, hB d a b c, h12 a b c d, h12 b c a d,
      h12 c a b d, h34 b c d a, h34 c d b a, h34 d b c a, h12 c d a b, h34 c d a b,
      h34 d a c b, h34 a c d b, h12 d a b c, h34 a b d c, h34 b d a c, h12 a c d b,
      h12 b d c a, h34 c a b d, h12 d b c a, h12 a c b d, h34 a c b d, h12 b d a c]
  have hadd2 : ∀ a b b' c d, T a (b + b') c d = T a b c d + T a b' c d := fun a b b' c d => by
    rw [h12, hadd, h12 a b, h12 a b']
    ring
  have hadd3 : ∀ a b c c' d, T a b (c + c') d = T a b c d + T a b c' d := fun a b c c' d => by
    rw [hpair, hadd, hpair a b c, hpair a b c']
  have hadd4 : ∀ a b c d d', T a b c (d + d') = T a b c d + T a b c d' := fun a b c d d' => by
    rw [hpair, hadd2, hpair a b c d, hpair a b c d']
  have hdiag : ∀ a b c, T a b c b = 0 := fun a b c => by
    have := h0 (a + c) b
    rw [hadd, hadd3, hadd3, h0, h0] at this
    linarith [hpair a b c b]
  have h24 : ∀ a b c d, T a b c d = -T a d c b := fun a b c d => by
    have := hdiag a (b + d) c
    rw [hadd2, hadd4, hadd4, hdiag, hdiag] at this
    linarith
  linarith [hB u v w t, h24 v w u t, h12 v w u t, h24 w u v t, h12 w u v t, h34 w u v t,
    h34 v w u t, h24 u v w t, h12 v t u w, h34 v t u w, h12 w t v u, h34 w t v u,
    hpair v t u w, hpair w t v u, h12 u w v t, h24 u w v t, h24 w v u t, h12 u t w v,
    h34 u t w v, h34 u v w t, h34 u w t v]

section Christoffel

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {g : F → F →L[ℝ] F →L[ℝ] ℝ} {y : F}

/-- The derivative of a family of symmetric bilinear forms is symmetric. -/
theorem fderiv_bilin_symm (hg : ∀ z u v, g z u v = g z v u) (y w u v : F) :
    fderiv ℝ g y w u v = fderiv ℝ g y w v u := by
  by_cases hd : DifferentiableAt ℝ g y
  · rw [← fderiv_bilin_apply hd, ← fderiv_bilin_apply hd]
    exact congrArg (fun f : F → ℝ => fderiv ℝ f y w) (funext fun z => hg z u v)
  · rw [fderiv_zero_of_not_differentiableAt hd]
    rfl

/-- The value of the Christoffel symbols of the first kind. -/
theorem christoffelLower_eq (g : F → F →L[ℝ] F →L[ℝ] ℝ) (y u v w : F) :
    christoffelLower g y u v w =
      (fderiv ℝ g y u v w + fderiv ℝ g y v u w - fderiv ℝ g y w u v) / 2 := by
  simp [christoffelLower]
  ring

/-- The Christoffel symbols of a symmetric metric are symmetric. -/
theorem christoffel_comm (hg : ∀ z u v, g z u v = g z v u) (y u v : F) :
    christoffel g y u v = christoffel g y v u := by
  have h : christoffelLower g y u v = christoffelLower g y v u := by
    refine ContinuousLinearMap.ext fun w => ?_
    rw [christoffelLower_eq, christoffelLower_eq, fderiv_bilin_symm hg y w u v]
    ring
  rw [christoffel, christoffel, h]

/-- The Christoffel symbols are compatible with the metric. -/
theorem fderiv_eq_christoffel (hg : ∀ z u v, g z u v = g z v u) (hy : (g y).IsInvertible)
    (w u v : F) :
    fderiv ℝ g y w u v = g y (christoffel g y w u) v + g y u (christoffel g y w v) := by
  rw [hg y u, christoffel, christoffel, hy.self_apply_inverse, hy.self_apply_inverse,
    christoffelLower_eq, christoffelLower_eq, fderiv_bilin_symm hg y u w v,
    fderiv_bilin_symm hg y v w u, fderiv_bilin_symm hg y w v u]
  ring

end Christoffel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {g : E → E →L[ℝ] E →L[ℝ] ℝ} {U : Set E} {y : E}

/-- The Christoffel symbols of `g` at `y` as a continuous bilinear map. -/
noncomputable def christoffelCLM [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y : E) :
    E →L[ℝ] E →L[ℝ] E :=
  LinearMap.toContinuousLinearMap <| (LinearMap.toContinuousLinearMap.toLinearMap).comp <|
    LinearMap.mk₂ ℝ (christoffel g y)
      (fun a a' b => by
        simp only [christoffel, ← map_add]
        congr 1; ext w; simp [christoffelLower]; ring)
      (fun s a b => by
        simp only [christoffel, ← map_smul]
        congr 1; ext w; simp [christoffelLower]; ring)
      (fun a b b' => by
        simp only [christoffel, ← map_add]
        congr 1; ext w; simp [christoffelLower]; ring)
      (fun s a b => by
        simp only [christoffel, ← map_smul]
        congr 1; ext w; simp [christoffelLower]; ring)

@[simp]
theorem christoffelCLM_apply [FiniteDimensional ℝ E] (g : E → E →L[ℝ] E →L[ℝ] ℝ) (y u v : E) :
    christoffelCLM g y u v = christoffel g y u v :=
  rfl

/-- The function `g` is a Riemannian metric in coordinates on the open set `U`: it is smooth on
`U`, symmetric, and positive definite on `U`. -/
structure IsMetricOn (g : E → E →L[ℝ] E →L[ℝ] ℝ) (U : Set E) : Prop where
  isOpen : IsOpen U
  contDiffOn : ContDiffOn ℝ ∞ g U
  symm : ∀ z u v, g z u v = g z v u
  pos : ∀ z ∈ U, ∀ u, u ≠ 0 → 0 < g z u u

namespace IsMetricOn

variable [FiniteDimensional ℝ E]

theorem isInvertible (h : IsMetricOn g U) (hy : y ∈ U) : (g y).IsInvertible :=
  isInvertible_of_pos _ (h.pos y hy)

omit [FiniteDimensional ℝ E] in
theorem contDiffAt (h : IsMetricOn g U) (hy : y ∈ U) : ContDiffAt ℝ ∞ g y :=
  h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hy)

/-- The Christoffel symbols of a metric are smooth. -/
theorem contDiffOn_christoffelCLM (h : IsMetricOn g U) :
    ContDiffOn ℝ ∞ (christoffelCLM g) U := by
  refine contDiffOn_clm_apply.2 fun u => contDiffOn_clm_apply.2 fun v => ?_
  have hd : ContDiffOn ℝ ∞ (fderiv ℝ g) U :=
    h.contDiffOn.fderiv_of_isOpen h.isOpen (by simp)
  have hl : ContDiffOn ℝ ∞ (fun z => christoffelLower g z u v) U := by
    refine contDiffOn_clm_apply.2 fun w => ?_
    simp only [christoffelLower_eq]
    exact ((((hd.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const).add (((hd.clm_apply contDiffOn_const).clm_apply contDiffOn_const).clm_apply
      contDiffOn_const)).sub (((hd.clm_apply contDiffOn_const).clm_apply
      contDiffOn_const).clm_apply contDiffOn_const) |>.div_const 2
  simp only [christoffelCLM_apply, christoffel]
  exact ContDiffOn.clm_apply (fun z hz =>
    ((h.isInvertible hz).contDiffAt_map_inverse.comp z (h.contDiffAt hz)).contDiffWithinAt) hl

theorem differentiableAt_christoffelCLM (h : IsMetricOn g U) (hy : y ∈ U) :
    DifferentiableAt ℝ (christoffelCLM g) y :=
  (h.contDiffOn_christoffelCLM.contDiffAt (h.isOpen.mem_nhds hy)).differentiableAt (by simp)

/-- The curvature tensor in terms of the derivative of the bilinear map `christoffelCLM`. -/
theorem curvature_eq (h : IsMetricOn g U) (hy : y ∈ U) (u v w : E) :
    curvature g y u v w =
      fderiv ℝ (christoffelCLM g) y u v w - fderiv ℝ (christoffelCLM g) y v u w
        + christoffelCLM g y u (christoffelCLM g y v w)
        - christoffelCLM g y v (christoffelCLM g y u w) := by
  have hd := (h.differentiableAt_christoffelCLM hy).hasFDerivAt
  have he : ∀ a b, fderiv ℝ (fun z => christoffel g z a b) y =
      ((fderiv ℝ (christoffelCLM g) y).flip a).flip b := fun a b => by
    refine Eq.trans ((hd.clm_apply (hasFDerivAt_const a y)).clm_apply
      (hasFDerivAt_const b y)).fderiv ?_
    ext c
    simp
  simp only [curvature, he, ContinuousLinearMap.flip_apply, christoffelCLM_apply]

/-- The curvature operators are skew-adjoint. -/
theorem apply_curvature_swap (h : IsMetricOn g U) (hy : y ∈ U) (u v a b : E) :
    g y (curvature g y u v a) b = -g y (curvature g y u v b) a := by
  set C := christoffelCLM g with hC
  set D := fderiv ℝ C y with hD
  have hCd : HasFDerivAt C D y := (h.differentiableAt_christoffelCLM hy).hasFDerivAt
  have hgd : HasFDerivAt g (fderiv ℝ g y) y :=
    ((h.contDiffAt hy).differentiableAt (by simp)).hasFDerivAt
  have hc : ∀ z ∈ U, ∀ p q r, fderiv ℝ g z p q r = g z (C z p q) r + g z q (C z p r) :=
    fun z hz p q r => by
      simpa [hC] using fderiv_eq_christoffel h.symm (h.isInvertible hz) p q r
  have h2 : HasFDerivAt (fderiv ℝ g) (fderiv ℝ (fderiv ℝ g) y) y :=
    ((((h.contDiffAt hy).fderiv_right (m := ∞) (by simp)).differentiableAt (by simp))).hasFDerivAt
  have key : ∀ p q, fderiv ℝ (fderiv ℝ g) y q p a b =
      g y (D q p a) b + fderiv ℝ g y q (C y p a) b +
        (g y a (D q p b) + fderiv ℝ g y q a (C y p b)) := fun p q => by
    have hl := ((h2.clm_apply (hasFDerivAt_const p y)).clm_apply
      (hasFDerivAt_const a y)).clm_apply (hasFDerivAt_const b y)
    have e1 := (hgd.clm_apply ((hCd.clm_apply (hasFDerivAt_const p y)).clm_apply
      (hasFDerivAt_const a y))).clm_apply (hasFDerivAt_const b y)
    have e2 := (hgd.clm_apply (hasFDerivAt_const a y)).clm_apply
      ((hCd.clm_apply (hasFDerivAt_const p y)).clm_apply (hasFDerivAt_const b y))
    have := congrArg (fun L : E →L[ℝ] ℝ => L q) (hl.unique ((e1.add e2).congr_of_eventuallyEq
      (Filter.eventually_of_mem (h.isOpen.mem_nhds hy) fun z hz => hc z hz p a b)))
    simpa using this
  have hsym : fderiv ℝ (fderiv ℝ g) y u v = fderiv ℝ (fderiv ℝ g) y v u :=
    (((h.contDiffAt hy).of_le (m := 2)
      (WithTop.coe_le_coe.2 le_top)).isSymmSndFDerivAt (by simp)).eq u v
  have k1 := key v u
  rw [hsym, key u v] at k1
  simp only [hc y hy] at k1
  rw [h.curvature_eq hy, h.curvature_eq hy]
  simp only [map_add, map_sub, add_apply, sub_apply, ← hC, ← hD]
  linarith [h.symm y (D u v b) a, h.symm y (D v u b) a, h.symm y (C y u (C y v b)) a,
    h.symm y (C y v (C y u b)) a, h.symm y (C y u a) (C y v b), h.symm y (C y v a) (C y u b)]

/-- **The curvature tensor of a metric of constant curvature `κ`** is
`R(u, v) w = κ (g(v, w) u - g(u, w) v)`. -/
theorem curvature_eq_of_sectionalCurvature_eq (h : IsMetricOn g U) {κ : ℝ} (hy : y ∈ U)
    (hK : ∀ u v : E, LinearIndependent ℝ ![u, v] → sectionalCurvature g y u v = κ) (u v w : E) :
    curvature g y u v w = κ • (g y v w • u - g y u w • v) := by
  let R := curvature g y
  let T : E → E → E → E → ℝ := fun a b c d =>
    g y (R a b c) d - κ * (g y b c * g y a d - g y a c * g y b d)
  have hanti : ∀ a b c, R a b c = -R b a c := fun a b c => by
    simp only [R, h.curvature_eq hy]
    abel
  have hBianchi : ∀ a b c, R a b c + R b c a + R c a b = 0 := fun a b c => by
    have hs : ∀ a b : E, (fun z => christoffel g z a b) = fun z => christoffel g z b a :=
      fun a b => funext fun z => christoffel_comm h.symm z a b
    simp only [R, curvature]
    rw [hs c b, hs a c, hs b a, christoffel_comm h.symm y c b,
      christoffel_comm h.symm y a c, christoffel_comm h.symm y b a]
    abel
  have hT : ∀ a b c d, T a b c d = 0 := eq_zero_of_curvatureLike T
    (fun a a' b c d => by simp [T, R, h.curvature_eq hy, -christoffelCLM_apply]; ring)
    (fun a b c d => by simp [T, hanti a b c]; ring)
    (fun a b c d => by simp only [T, R, h.apply_curvature_swap hy a b c d]; ring)
    (fun a b c d => by
      have := congrArg (fun x => g y x d) (hBianchi a b c)
      simp at this
      simp only [T]
      rw [h.symm y c b, h.symm y a c, h.symm y b a] at *
      linarith)
    (fun a b => by
      by_cases hab : LinearIndependent ℝ ![a, b]
      · have := hK a b hab
        rw [sectionalCurvature,
          div_eq_iff (gram_pos _ (h.symm y) (h.pos y hy) hab).ne'] at this
        simp only [T, R, h.symm y b a]
        linarith
      · rcases eq_or_ne a 0 with rfl | ha
        · simp [T, R, h.curvature_eq hy, -christoffelCLM_apply]
        · obtain ⟨s, rfl⟩ : ∃ s : ℝ, b = s • a := by
            rw [LinearIndependent.pair_iff' ha, not_forall] at hab
            obtain ⟨s, hs⟩ := hab
            exact ⟨s, (not_not.1 hs).symm⟩
          simp [T, R, h.curvature_eq hy, -christoffelCLM_apply]
          exact Or.inr (by ring))
  refine sub_eq_zero.1 (by_contra fun hne => (h.pos y hy _ hne).ne' ?_)
  have := hT u v w (curvature g y u v w - κ • (g y v w • u - g y u w • v))
  simp only [T, R] at this
  simp only [map_sub, map_smul, sub_apply, smul_apply, smul_eq_mul] at this ⊢
  linarith

end IsMetricOn

end Riemannian
