/-
The Weitzenböck formula of a Dirac operator in an orthonormal frame.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Clifford
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Analysis.LocallyConvex.SeparatingDual

/-!
# The Weitzenböck formula in an orthonormal frame

An open set `U` of a normed space carries vector fields `e a`, to be thought of as an orthonormal
frame, the coefficients `ω a b c = ⟨∇_a e_b, e_c⟩` of a metric connection without torsion, Clifford
endomorphisms `γ a` of an inner product space `W` at each point, and the endomorphisms `Ω a` of a
connection on spinors for which they are parallel. No metric and no choice of dimension is
needed: the four dimensional spin-c case is one instance.

## Main definitions

* `Riemannian.Weitzenbock.DiracFrame`: the data and `IsDiracFrame` its conditions.
* `dirac`, `bochner`, `spinCurvature`, `riemann`, `scalar`, `twist`.

## Main results

* `IsDiracFrame.dirac_dirac`: `D² = ∇*∇ + ½ ∑ γ a γ b K a b`.
* `IsDiracFrame.bianchi`: the first Bianchi identity.
* `IsDiracFrame.twist_commute`: `K a b` is `¼ ∑ R a b c d γ c γ d` up to an endomorphism that
  commutes with all `γ`.
* `IsDiracFrame.weitzenbock`: `D² = ∇*∇ + s/4 + ½ ∑ γ a γ b F a b` with that endomorphism `F`.
-/

open Finset Set
open scoped Topology

namespace Riemannian

namespace Weitzenbock

variable (ι E W : Type*) [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Vector fields, connection coefficients and endomorphisms of spinors in coordinates. -/
structure DiracFrame where
  /-- The domain. -/
  domain : Set E
  /-- The vector fields of the frame. -/
  vec : ι → E → E
  /-- The coefficients `⟨∇_a e_b, e_c⟩`. -/
  coeff : ι → ι → ι → E → ℝ
  /-- Clifford multiplication by the frame. -/
  cliff : ι → E → W →L[ℝ] W
  /-- The connection on spinors along the frame. -/
  conn : ι → E → W →L[ℝ] W

variable {ι E W} (F : DiracFrame ι E W)

namespace DiracFrame

/-- The derivative of a function along the `a`-th field of the frame. -/
noncomputable def dv {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (a : ι) (f : E → G)
    (y : E) : G := fderiv ℝ f y (F.vec a y)

/-- The structure functions `ω a b c - ω b a c` of the frame. -/
def structFun (a b c : ι) (y : E) : ℝ := F.coeff a b c y - F.coeff b a c y

/-- The covariant derivative of a spinor along the frame. -/
noncomputable def nabla (a : ι) (ψ : E → W) (y : E) : W := F.dv a ψ y + F.conn a y (ψ y)

/-- The Dirac operator. -/
noncomputable def dirac (ψ : E → W) (y : E) : W := ∑ a, F.cliff a y (F.nabla a ψ y)

/-- The rough Laplacian `∇*∇`. -/
noncomputable def bochner (ψ : E → W) (y : E) : W :=
  -∑ a, (F.nabla a (F.nabla a ψ) y - ∑ c, F.coeff a a c y • F.nabla c ψ y)

/-- The curvature of the connection on spinors. -/
noncomputable def spinCurvature (a b : ι) (y : E) : W →L[ℝ] W :=
  F.dv a (F.conn b) y - F.dv b (F.conn a) y + F.conn a y * F.conn b y - F.conn b y * F.conn a y
    - ∑ c, F.structFun a b c y • F.conn c y

/-- The curvature `⟨R(e_a, e_b) e_c, e_d⟩` of the frame connection. -/
noncomputable def riemann (a b c d : ι) (y : E) : ℝ :=
  F.dv a (F.coeff b c d) y - F.dv b (F.coeff a c d) y
    + ∑ e, (F.coeff b c e y * F.coeff a e d y - F.coeff a c e y * F.coeff b e d y
      - F.structFun a b e y * F.coeff e c d y)

/-- The scalar curvature of the frame. -/
noncomputable def scalar (y : E) : ℝ := -∑ a, ∑ b, F.riemann a b a b y

/-- What is left of the curvature on spinors after the part of the frame connection. -/
noncomputable def twist (a b : ι) (y : E) : W →L[ℝ] W :=
  F.spinCurvature a b y - (1 / 4 : ℝ) • ∑ c, ∑ d, F.riemann a b c d y • (F.cliff c y * F.cliff d y)

end DiracFrame

/-- The conditions on the data: regularity, a metric connection without torsion, Clifford
relations, skew endomorphisms and the compatibility of the two connections. -/
structure IsDiracFrame : Prop where
  /-- The domain is open. -/
  isOpen : IsOpen F.domain
  /-- The fields are regular. -/
  contDiffOn_vec : ∀ a, ContDiffOn ℝ 2 (F.vec a) F.domain
  /-- The coefficients are regular. -/
  contDiffOn_coeff : ∀ a b c, ContDiffOn ℝ 1 (F.coeff a b c) F.domain
  /-- The connection on spinors is regular. -/
  contDiffOn_conn : ∀ a, ContDiffOn ℝ 1 (F.conn a) F.domain
  /-- Clifford multiplication is regular. -/
  contDiffOn_cliff : ∀ a, ContDiffOn ℝ 2 (F.cliff a) F.domain
  /-- The fields are independent. -/
  independent : ∀ y ∈ F.domain, LinearIndependent ℝ fun a => F.vec a y
  /-- The connection is metric. -/
  coeff_skew : ∀ a b c, ∀ y ∈ F.domain, F.coeff a b c y = -F.coeff a c b y
  /-- The connection has no torsion. -/
  torsion_free : ∀ a b, ∀ y ∈ F.domain,
    fderiv ℝ (F.vec b) y (F.vec a y) - fderiv ℝ (F.vec a) y (F.vec b y) =
      ∑ c, F.structFun a b c y • F.vec c y
  /-- The Clifford relations. -/
  clifford : ∀ y ∈ F.domain, IsClifford fun a => F.cliff a y
  /-- The connection on spinors preserves the inner product. -/
  conn_skew : ∀ a, ∀ y ∈ F.domain, ∀ u v,
    inner ℝ (F.conn a y u) v = -inner ℝ u (F.conn a y v)
  /-- Clifford multiplication is parallel. -/
  compatible : ∀ a b, ∀ y ∈ F.domain,
    F.dv a (F.cliff b) y + (F.conn a y * F.cliff b y - F.cliff b y * F.conn a y) =
      ∑ c, F.coeff a b c y • F.cliff c y

namespace IsDiracFrame

variable {F} (hF : IsDiracFrame F) {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G]
  {y : E} {ψ : E → W}

include hF

/-- Derivatives along the frame lose one degree of regularity, up to two. -/
theorem contDiffOn_dv {n m : WithTop ℕ∞} {f : E → G} (hnm : m + 1 ≤ n) (hm : m ≤ 2) (a : ι)
    (hf : ContDiffOn ℝ n f F.domain) : ContDiffOn ℝ m (F.dv a f) F.domain :=
  (hf.fderiv_of_isOpen hF.isOpen hnm).clm_apply ((hF.contDiffOn_vec a).of_le hm)

/-- The covariant derivative of a spinor of class two is of class one. -/
theorem contDiffOn_nabla (a : ι) (hψ : ContDiffOn ℝ 2 ψ F.domain) :
    ContDiffOn ℝ 1 (F.nabla a ψ) F.domain :=
  (hF.contDiffOn_dv (n := 2) (m := 1) le_rfl one_le_two a hψ).add
    ((hF.contDiffOn_conn a).clm_apply (hψ.of_le one_le_two))

/-- A function of class one is differentiable at the points of the domain. -/
theorem differentiableAt {f : E → G} {n : WithTop ℕ∞} (hn : n ≠ 0)
    (hf : ContDiffOn ℝ n f F.domain) (hy : y ∈ F.domain) : DifferentiableAt ℝ f y :=
  (hf.contDiffAt (hF.isOpen.mem_nhds hy)).differentiableAt hn

/-- The commutator of derivatives along the frame. -/
theorem dv_comm {f : E → G} (hf : ContDiffOn ℝ 2 f F.domain) (hy : y ∈ F.domain) (a b : ι) :
    F.dv a (F.dv b f) y - F.dv b (F.dv a f) y = ∑ c, F.structFun a b c y • F.dv c f y := by
  have h2 := hf.contDiffAt (hF.isOpen.mem_nhds hy)
  have hd : DifferentiableAt ℝ (fderiv ℝ f) y :=
    (h2.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
  have e : ∀ p q : ι, F.dv p (F.dv q f) y =
      fderiv ℝ (fderiv ℝ f) y (F.vec p y) (F.vec q y) +
        fderiv ℝ f y (fderiv ℝ (F.vec q) y (F.vec p y)) := fun p q => by
    have hv := hF.differentiableAt two_ne_zero (hF.contDiffOn_vec q) hy
    change fderiv ℝ (fun z => fderiv ℝ f z (F.vec q z)) y (F.vec p y) = _
    rw [fderiv_clm_apply hd hv]
    simp [add_comm]
  rw [e, e, (h2.isSymmSndFDerivAt (by simp)).eq (F.vec b y) (F.vec a y), add_sub_add_left_eq_sub,
    ← map_sub, hF.torsion_free a b y hy, map_sum]
  simp [DiracFrame.dv]

omit [Fintype ι] [DecidableEq ι] hF in
/-- The product rule for an endomorphism applied to a function, along the frame. -/
theorem dv_clm_apply {G' : Type*} [NormedAddCommGroup G'] [NormedSpace ℝ G'] {A : E → G →L[ℝ] G'}
    {f : E → G} (hA : DifferentiableAt ℝ A y) (hf : DifferentiableAt ℝ f y) (a : ι) :
    F.dv a (fun z => A z (f z)) y = F.dv a A y (f y) + A y (F.dv a f y) := by
  simp only [DiracFrame.dv, fderiv_clm_apply hA hf]
  simp [add_comm]

/-- The commutator of covariant derivatives of a spinor. -/
theorem nabla_comm (hψ : ContDiffOn ℝ 2 ψ F.domain) (hy : y ∈ F.domain) (a b : ι) :
    F.nabla a (F.nabla b ψ) y - F.nabla b (F.nabla a ψ) y =
      F.spinCurvature a b y (ψ y) + ∑ c, F.structFun a b c y • F.nabla c ψ y := by
  have e : ∀ p q : ι, F.dv p (F.nabla q ψ) y =
      F.dv p (F.dv q ψ) y + (F.dv p (F.conn q) y (ψ y) + F.conn q y (F.dv p ψ y)) := by
    intro p q
    rw [← dv_clm_apply (F := F) (hF.differentiableAt one_ne_zero (hF.contDiffOn_conn q) hy)
      (hF.differentiableAt two_ne_zero hψ hy) p]
    change fderiv ℝ (fun z => F.dv q ψ z + F.conn q z (ψ z)) y (F.vec p y) = _
    rw [fderiv_fun_add
      (hF.differentiableAt one_ne_zero (hF.contDiffOn_dv (n := 2) le_rfl one_le_two q hψ) hy)
      ((hF.differentiableAt one_ne_zero (hF.contDiffOn_conn q) hy).clm_apply
        (hF.differentiableAt two_ne_zero hψ hy))]
    rfl
  have hc := hF.dv_comm hψ hy a b
  have he : F.nabla a (F.nabla b ψ) y - F.nabla b (F.nabla a ψ) y =
      (F.dv a (F.dv b ψ) y - F.dv b (F.dv a ψ) y) + (F.dv a (F.conn b) y (ψ y) -
        F.dv b (F.conn a) y (ψ y) + F.conn a y (F.conn b y (ψ y)) -
          F.conn b y (F.conn a y (ψ y))) := by
    simp only [DiracFrame.nabla] at e ⊢
    rw [e, e, map_add, map_add]
    abel
  rw [he, hc]
  simp only [DiracFrame.spinCurvature, DiracFrame.nabla, smul_add, Finset.sum_add_distrib,
    sub_apply, add_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
  abel

/-- Clifford multiplication passed through a covariant derivative. -/
theorem nabla_cliff {φ : E → W} (hφ : DifferentiableAt ℝ φ y) (hy : y ∈ F.domain) (a b : ι) :
    F.nabla a (fun z => F.cliff b z (φ z)) y =
      F.cliff b y (F.nabla a φ y) + ∑ c, F.coeff a b c y • F.cliff c y (φ y) := by
  have h := congrArg (fun L : W →L[ℝ] W => L (φ y)) (hF.compatible a b y hy)
  simp only [add_apply, sub_apply, FunLike.coe_sum, Finset.sum_apply, smul_apply,
    ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply] at h
  simp only [DiracFrame.nabla,
    dv_clm_apply (F := F) (hF.differentiableAt two_ne_zero (hF.contDiffOn_cliff b) hy) hφ,
    map_add, ← h]
  abel

/-- **The square of the Dirac operator** is the rough Laplacian plus half the Clifford
contraction of the curvature on spinors. -/
theorem dirac_dirac (hψ : ContDiffOn ℝ 2 ψ F.domain) (hy : y ∈ F.domain) :
    F.dirac (F.dirac ψ) y = F.bochner ψ y +
      (1 / 2 : ℝ) • ∑ a, ∑ b, F.cliff a y (F.cliff b y (F.spinCurvature a b y (ψ y))) := by
  have hd : ∀ b, DifferentiableAt ℝ (fun z => F.cliff b z (F.nabla b ψ z)) y := fun b =>
    (hF.differentiableAt two_ne_zero (hF.contDiffOn_cliff b) hy).clm_apply
      (hF.differentiableAt one_ne_zero (hF.contDiffOn_nabla b hψ) hy)
  let X : ι → ι → W := fun a b =>
    F.nabla a (F.nabla b ψ) y - ∑ c, F.coeff a b c y • F.nabla c ψ y
  have hn : ∀ a, F.nabla a (F.dirac ψ) y = ∑ b, (F.cliff b y (F.nabla a (F.nabla b ψ) y) +
      ∑ c, F.coeff a b c y • F.cliff c y (F.nabla b ψ y)) := fun a => by
    rw [← Finset.sum_congr rfl fun b _ => hF.nabla_cliff
      (hF.differentiableAt one_ne_zero (hF.contDiffOn_nabla b hψ) hy) hy a b]
    change fderiv ℝ (fun z => ∑ b, F.cliff b z (F.nabla b ψ z)) y (F.vec a y) +
      F.conn a y (∑ b, F.cliff b y (F.nabla b ψ y)) = _
    rw [fderiv_fun_sum (fun b _ => hd b), map_sum, FunLike.coe_sum, Finset.sum_apply,
      ← Finset.sum_add_distrib]
    rfl
  have hmoved : ∀ a, ∑ b, ∑ c, F.coeff a b c y • F.cliff c y (F.nabla b ψ y) =
      -∑ b, F.cliff b y (∑ c, F.coeff a b c y • F.nabla c ψ y) := fun a => by
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, hF.coeff_skew a b c y hy, neg_smul, neg_neg]
  have hD : F.dirac (F.dirac ψ) y = ∑ a, ∑ b, (F.cliff a y * F.cliff b y) • X a b := by
    change ∑ a, F.cliff a y (F.nabla a (F.dirac ψ) y) = _
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hn, Finset.sum_add_distrib, hmoved, ← sub_eq_add_neg, ← Finset.sum_sub_distrib, map_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [← map_sub]
    rfl
  have hX : ∀ a b, X a b - X b a = F.spinCurvature a b y (ψ y) := fun a b => by
    have h := hF.nabla_comm hψ hy a b
    simp only [DiracFrame.structFun, sub_smul, Finset.sum_sub_distrib] at h
    simp only [X]
    rw [sub_sub_sub_comm, h]
    abel
  have : IsScalarTower ℝ (W →L[ℝ] W) W := ⟨fun r A v => rfl⟩
  have h2 := two_smul_sum_mul (hF.clifford y hy) X
  simp only [hX] at h2
  rw [← hD] at h2
  have h3 : F.bochner ψ y = -∑ a, X a a := rfl
  rw [h3, show F.dirac (F.dirac ψ) y = (1 / 2 : ℝ) • ((2 : ℝ) • F.dirac (F.dirac ψ) y) by module,
    h2, smul_sub]
  change (1 / 2 : ℝ) • (∑ a, ∑ b, F.cliff a y (F.cliff b y (F.spinCurvature a b y (ψ y)))) -
    (1 / 2 : ℝ) • ((2 : ℝ) • ∑ a, X a a) = _
  module

omit [DecidableEq ι] hF in
/-- The curvature coefficients are skew in the first pair. -/
theorem riemann_swap_left (a b c d : ι) (y : E) :
    F.riemann a b c d y = -F.riemann b a c d y := by
  simp only [DiracFrame.riemann, DiracFrame.structFun, neg_add, ← Finset.sum_neg_distrib, neg_sub]
  congr 1
  exact Finset.sum_congr rfl fun e _ => by ring

/-- The curvature coefficients are skew in the second pair. -/
theorem riemann_swap_right (hy : y ∈ F.domain) (a b c d : ι) :
    F.riemann a b c d y = -F.riemann a b d c y := by
  have e : ∀ p q, F.dv p (F.coeff q d c) y = -F.dv p (F.coeff q c d) y := fun p q => by
    have hev : F.coeff q d c =ᶠ[𝓝 y] fun z => -F.coeff q c d z :=
      Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun z hz => hF.coeff_skew q d c z hz
    simp [DiracFrame.dv, hev.fderiv_eq, fderiv_fun_neg]
  simp only [DiracFrame.riemann, e, neg_add, ← Finset.sum_neg_distrib]
  congr 1
  · ring
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hF.coeff_skew b d i y hy, hF.coeff_skew a i c y hy, hF.coeff_skew a d i y hy,
    hF.coeff_skew b i c y hy, hF.coeff_skew i d c y hy]
  ring

/-- The Jacobi identity for the structure functions, read on a function. -/
theorem jacobi {f : E → ℝ} (hf : ContDiff ℝ 3 f) (hy : y ∈ F.domain) (a b c : ι) :
    ∑ d, (F.dv a (F.structFun b c d) y + F.dv b (F.structFun c a d) y
        + F.dv c (F.structFun a b d) y + ∑ e, (F.structFun b c e y * F.structFun a e d y
        + F.structFun c a e y * F.structFun b e d y + F.structFun a b e y * F.structFun c e d y))
      * F.dv d f y = 0 := by
  have h1 : ∀ d, ContDiffOn ℝ 2 (F.dv d f) F.domain := fun d =>
    hF.contDiffOn_dv (n := 3) (by norm_num) le_rfl d hf.contDiffOn
  have hs : ∀ p q d, ContDiffOn ℝ 1 (F.structFun p q d) F.domain := fun p q d =>
    (hF.contDiffOn_coeff p q d).sub (hF.contDiffOn_coeff q p d)
  have hdd : ∀ p q, DifferentiableAt ℝ (F.dv p (F.dv q f)) y := fun p q =>
    hF.differentiableAt one_ne_zero (hF.contDiffOn_dv (n := 2) le_rfl one_le_two p (h1 q)) hy
  have key : ∀ p q r, F.dv p (F.dv q (F.dv r f)) y - F.dv p (F.dv r (F.dv q f)) y =
      ∑ d, (F.dv p (F.structFun q r d) y * F.dv d f y
        + F.structFun q r d y * F.dv p (F.dv d f) y) := by
    intro p q r
    have hev : (fun z => F.dv q (F.dv r f) z - F.dv r (F.dv q f) z) =ᶠ[𝓝 y]
        fun z => ∑ d, F.structFun q r d z • F.dv d f z :=
      Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun z hz =>
        hF.dv_comm (hf.contDiffOn.of_le (by norm_num)) hz q r
    have hm : ∀ d, DifferentiableAt ℝ (fun z => F.structFun q r d z • F.dv d f z) y := fun d =>
      (hF.differentiableAt one_ne_zero (hs q r d) hy).smul
        (hF.differentiableAt two_ne_zero (h1 d) hy)
    calc F.dv p (F.dv q (F.dv r f)) y - F.dv p (F.dv r (F.dv q f)) y
        = fderiv ℝ (fun z => F.dv q (F.dv r f) z - F.dv r (F.dv q f) z) y (F.vec p y) := by
          rw [fderiv_fun_sub (hdd q r) (hdd r q)]; rfl
      _ = _ := by
          rw [hev.fderiv_eq, fderiv_fun_sum fun d _ => hm d, FunLike.coe_sum, Finset.sum_apply]
          refine Finset.sum_congr rfl fun d _ => ?_
          rw [fderiv_fun_smul (hF.differentiableAt one_ne_zero (hs q r d) hy)
            (hF.differentiableAt two_ne_zero (h1 d) hy)]
          simp [DiracFrame.dv]
          ring
  have swap : ∀ p q r, F.dv p (F.dv q (F.dv r f)) y - F.dv q (F.dv p (F.dv r f)) y =
      ∑ d, F.structFun p q d y * F.dv d (F.dv r f) y := fun p q r => by
    simpa using hF.dv_comm (h1 r) hy p q
  have cyc : ∀ p q r, ∑ d, (F.structFun q r d y * F.dv p (F.dv d f) y
      - F.structFun q r d y * F.dv d (F.dv p f) y) =
      ∑ e, (∑ d, F.structFun q r d y * F.structFun p d e y) * F.dv e f y := fun p q r => by
    simp only [← mul_sub, hF.dv_comm (hf.contDiffOn.of_le (by norm_num)) hy, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun d _ => (mul_assoc _ _ _).symm
  have k1 := key a b c
  have k2 := key b c a
  have k3 := key c a b
  have w1 := swap b c a
  have w2 := swap c a b
  have w3 := swap a b c
  have c1 := cyc a b c
  have c2 := cyc b c a
  have c3 := cyc c a b
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib] at k1 k2 k3 c1 c2 c3
  simp only [add_mul, Finset.sum_add_distrib]
  linarith

/-- **The first Bianchi identity** for the curvature coefficients. -/
theorem bianchi (hy : y ∈ F.domain) (a b c d : ι) :
    F.riemann a b c d y + F.riemann b c a d y + F.riemann c a b d y = 0 := by
  let J : ι → ℝ := fun d => F.dv a (F.structFun b c d) y + F.dv b (F.structFun c a d) y
    + F.dv c (F.structFun a b d) y + ∑ e, (F.structFun b c e y * F.structFun a e d y
    + F.structFun c a e y * F.structFun b e d y + F.structFun a b e y * F.structFun c e d y)
  have hJ : J d = 0 := by
    have h0 : ∑ i, J i • F.vec i y = 0 := by
      apply SeparatingDual.eq_zero_of_forall_dual_eq_zero (R := ℝ)
      intro L
      have h := hF.jacobi (f := fun z => L z) L.contDiff hy a b c
      simp only [DiracFrame.dv, ContinuousLinearMap.fderiv] at h
      simpa [J, map_sum, DiracFrame.dv] using h
    exact Fintype.linearIndependent_iff.1 (hF.independent y hy) J h0 d
  have e : ∀ p q r, F.dv p (F.structFun q r d) y =
      F.dv p (F.coeff q r d) y - F.dv p (F.coeff r q d) y := fun p q r => by
    simp only [DiracFrame.dv]
    rw [← sub_apply, ← fderiv_fun_sub
      (hF.differentiableAt one_ne_zero (hF.contDiffOn_coeff q r d) hy)
      (hF.differentiableAt one_ne_zero (hF.contDiffOn_coeff r q d) hy)]
    rfl
  rw [← hJ]
  simp only [J, e, DiracFrame.riemann]
  rw [show ∀ A B C P Q R : ℝ, A + P + (B + Q) + (C + R) = A + B + C + (P + Q + R) from
    fun A B C P Q R => by ring, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  congr 1
  · ring
  exact Finset.sum_congr rfl fun i _ => by simp only [DiracFrame.structFun]; ring

/-- The commutator of the curvature on spinors with Clifford multiplication. -/
theorem spinCurvature_cliff (hy : y ∈ F.domain) (a b e : ι) :
    F.spinCurvature a b y * F.cliff e y - F.cliff e y * F.spinCurvature a b y =
      ∑ d, F.riemann a b e d y • F.cliff d y := by
  have hdγ : ∀ c d, DifferentiableAt ℝ (F.dv c (F.cliff d)) y := fun c d =>
    hF.differentiableAt one_ne_zero
      (hF.contDiffOn_dv (n := 2) le_rfl one_le_two c (hF.contDiffOn_cliff d)) hy
  have hγ : ∀ d, DifferentiableAt ℝ (F.cliff d) y := fun d =>
    hF.differentiableAt two_ne_zero (hF.contDiffOn_cliff d) hy
  have hder : ∀ p q, F.dv p (F.dv q (F.cliff e)) y
      + (F.dv p (F.conn q) y * F.cliff e y - F.cliff e y * F.dv p (F.conn q) y)
      + (F.conn q y * F.dv p (F.cliff e) y - F.dv p (F.cliff e) y * F.conn q y) =
      ∑ d, (F.dv p (F.coeff q e d) y • F.cliff d y
        + F.coeff q e d y • F.dv p (F.cliff d) y) := by
    intro p q
    have hA := hF.differentiableAt one_ne_zero (hF.contDiffOn_conn q) hy
    have hc : ∀ d, DifferentiableAt ℝ (F.coeff q e d) y := fun d =>
      hF.differentiableAt one_ne_zero (hF.contDiffOn_coeff q e d) hy
    have hev : (fun z => F.dv q (F.cliff e) z +
        (F.conn q z * F.cliff e z - F.cliff e z * F.conn q z)) =ᶠ[𝓝 y]
        fun z => ∑ d, F.coeff q e d z • F.cliff d z :=
      Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun z hz => hF.compatible q e z hz
    have h := congrArg (fun L : E →L[ℝ] W →L[ℝ] W => L (F.vec p y)) hev.fderiv_eq
    rw [fderiv_fun_add (f := F.dv q (F.cliff e))
        (g := fun z => F.conn q z * F.cliff e z - F.cliff e z * F.conn q z) (hdγ q e)
        ((hA.mul (hγ e)).sub ((hγ e).mul hA)),
      fderiv_fun_sub (f := fun z => F.conn q z * F.cliff e z)
        (g := fun z => F.cliff e z * F.conn q z) (hA.mul (hγ e)) ((hγ e).mul hA),
      fderiv_fun_mul' hA (hγ e), fderiv_fun_mul' (hγ e) hA,
      fderiv_fun_sum (A := fun d z => F.coeff q e d z • F.cliff d z)
        fun d _ => (hc d).smul (hγ d)] at h
    simp [fun d => fderiv_fun_smul (hc d) (hγ d), DiracFrame.dv, add_comm] at h ⊢
    rw [← h]
    abel
  have hdv : ∀ p q, F.dv p (F.cliff q) y =
      (∑ c, F.coeff p q c y • F.cliff c y) -
        (F.conn p y * F.cliff q y - F.cliff q y * F.conn p y) := fun p q => by
    rw [← hF.compatible p q y hy, add_sub_cancel_right]
  have hp : ∀ p q, F.dv p (F.conn q) y * F.cliff e y - F.cliff e y * F.dv p (F.conn q) y =
      (∑ d, (F.dv p (F.coeff q e d) y + ∑ i, F.coeff q e i y * F.coeff p i d y) • F.cliff d y)
      - F.dv p (F.dv q (F.cliff e)) y
      - (∑ i, F.coeff q e i y • (F.conn p y * F.cliff i y - F.cliff i y * F.conn p y))
      - (∑ c, F.coeff p e c y • (F.conn q y * F.cliff c y - F.cliff c y * F.conn q y))
      + (F.conn q y * (F.conn p y * F.cliff e y - F.cliff e y * F.conn p y) -
          (F.conn p y * F.cliff e y - F.cliff e y * F.conn p y) * F.conn q y) := fun p q => by
    have h := hder p q
    rw [hdv p e, Finset.sum_add_distrib] at h
    simp only [hdv p, smul_sub, Finset.sum_sub_distrib, Finset.smul_sum, smul_smul] at h
    rw [Finset.sum_comm (f := fun i d => (F.coeff q e i y * F.coeff p i d y) • F.cliff d y)] at h
    simp only [← Finset.sum_smul] at h
    simp only [mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
      smul_sub, Finset.sum_sub_distrib, add_smul, Finset.sum_add_distrib] at h ⊢
    rw [← sub_eq_zero] at h ⊢
    rw [← h]
    abel
  have hex : F.spinCurvature a b y * F.cliff e y - F.cliff e y * F.spinCurvature a b y =
      (F.dv a (F.conn b) y * F.cliff e y - F.cliff e y * F.dv a (F.conn b) y) -
      (F.dv b (F.conn a) y * F.cliff e y - F.cliff e y * F.dv b (F.conn a) y) +
      ((F.conn a y * F.conn b y - F.conn b y * F.conn a y) * F.cliff e y -
        F.cliff e y * (F.conn a y * F.conn b y - F.conn b y * F.conn a y)) -
      ∑ c, F.structFun a b c y • (F.conn c y * F.cliff e y - F.cliff e y * F.conn c y) := by
    simp only [DiracFrame.spinCurvature, sub_mul, mul_sub, add_mul, mul_add, Finset.sum_mul,
      Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_sub, Finset.sum_sub_distrib]
    abel
  have hbr : ∀ A B : W →L[ℝ] W,
      (A * B - B * A) * F.cliff e y - F.cliff e y * (A * B - B * A) =
      (A * (B * F.cliff e y - F.cliff e y * B) - (B * F.cliff e y - F.cliff e y * B) * A) -
      (B * (A * F.cliff e y - F.cliff e y * A) - (A * F.cliff e y - F.cliff e y * A) * B) :=
    fun A B => by noncomm_ring
  have hc := hF.dv_comm (hF.contDiffOn_cliff e) hy a b
  rw [hex, hp, hp, hbr]
  set Xab := F.dv a (F.dv b (F.cliff e)) y with hXab
  have hX : Xab = F.dv b (F.dv a (F.cliff e)) y + ∑ c, F.structFun a b c y •
      ((∑ d, F.coeff c e d y • F.cliff d y) -
        (F.conn c y * F.cliff e y - F.cliff e y * F.conn c y)) := by
    simp only [← hdv]
    rw [← hc]
    abel
  have hR : ∀ d, F.riemann a b e d y =
      F.dv a (F.coeff b e d) y + (∑ i, F.coeff b e i y * F.coeff a i d y)
      - (F.dv b (F.coeff a e d) y + ∑ i, F.coeff a e i y * F.coeff b i d y)
      - ∑ c, F.structFun a b c y * F.coeff c e d y := fun d => by
    simp only [DiracFrame.riemann, Finset.sum_sub_distrib]
    ring
  rw [hX]
  simp only [hR, sub_smul, Finset.sum_sub_distrib, smul_sub, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm (f := fun c d => (F.structFun a b c y * F.coeff c e d y) • F.cliff d y)]
  simp only [← Finset.sum_smul]
  abel

/-- The twisting part of the curvature commutes with Clifford multiplication. -/
theorem twist_commute (hy : y ∈ F.domain) (a b e : ι) : Commute (F.twist a b y) (F.cliff e y) := by
  have h2 := lie_quadratic (hF.clifford y hy) (fun c d => F.riemann a b c d y)
    (fun c d => hF.riemann_swap_right hy a b c d) e
  have h1 := hF.spinCurvature_cliff hy a b e
  show F.twist a b y * F.cliff e y = F.cliff e y * F.twist a b y
  rw [← sub_eq_zero, DiracFrame.twist, sub_mul, mul_sub, sub_sub_sub_comm, h1, h2, sub_self]

/-- **The Weitzenböck formula**: the square of the Dirac operator is the rough Laplacian, a
quarter of the scalar curvature and half the Clifford contraction of the twisting curvature. -/
theorem weitzenbock (hψ : ContDiffOn ℝ 2 ψ F.domain) (hy : y ∈ F.domain) :
    F.dirac (F.dirac ψ) y = F.bochner ψ y + (F.scalar y / 4) • ψ y +
      (1 / 2 : ℝ) • ∑ a, ∑ b, F.cliff a y (F.cliff b y (F.twist a b y (ψ y))) := by
  rw [hF.dirac_dirac hψ hy, add_assoc]
  congr 1
  have h := sum_curvature_contraction (hF.clifford y hy) (fun a b c d => F.riemann a b c d y)
    (fun a b c d => riemann_swap_left a b c d y) (fun a b c d => hF.riemann_swap_right hy a b c d)
    (fun a b c d => hF.bianchi hy a b c d)
  have hop : (1 / 2 : ℝ) • ∑ a, ∑ b, F.cliff a y * F.cliff b y * F.spinCurvature a b y =
      (F.scalar y / 4) • (1 : W →L[ℝ] W) +
        (1 / 2 : ℝ) • ∑ a, ∑ b, F.cliff a y * F.cliff b y * F.twist a b y := by
    simp only [DiracFrame.twist, mul_sub, Finset.sum_sub_distrib, mul_smul_comm, Finset.mul_sum,
      ← Finset.smul_sum, smul_sub, h, smul_smul, DiracFrame.scalar]
    (match_scalars <;> simp only [mul_one, ← Finset.mul_sum]); ring
  have := congrArg (fun L : W →L[ℝ] W => L (ψ y)) hop
  simpa [ContinuousLinearMap.mul_def, FunLike.coe_sum, Finset.sum_apply] using this

end IsDiracFrame

end Weitzenbock

end Riemannian
