/-
The curvatures of Dirac frame data and the index density under changes of the spinor frame.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.CentreFamily
import Canon.Lemmas.Riemannian.Weitzenbock.Transform

/-!
# Curvatures under a change of spinor frame

A change of the spinor frame alone keeps the curvature of the frame, conjugates the curvature on
spinors and the twisting curvature, and keeps the index density when it commutes with the grading.
The curvature of the frame has the symmetry in the pairs of indices.
-/

open Finset Set CliffordFour
open scoped Topology

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {F : DiracFrame ι E W} {y : E}

/-- **The symmetry of the curvature in the pairs of indices.** -/
theorem IsDiracFrame.riemann_pair (hF : IsDiracFrame F) (hy : y ∈ F.domain) (a b c d : ι) :
    F.riemann a b c d y = F.riemann c d a b y := by
  have h1 := hF.bianchi hy a b c d
  have h2 := hF.bianchi hy b c d a
  have h3 := hF.bianchi hy c d a b
  have h4 := hF.bianchi hy d a b c
  linarith [hF.riemann_swap_right hy a b c d, hF.riemann_swap_right hy c d a b,
    hF.riemann_swap_right hy b c a d, hF.riemann_swap_right hy c a b d,
    hF.riemann_swap_right hy c d b a, hF.riemann_swap_right hy d b c a,
    hF.riemann_swap_right hy d a c b, hF.riemann_swap_right hy a c d b,
    hF.riemann_swap_right hy a b d c, hF.riemann_swap_right hy b d a c,
    IsDiracFrame.riemann_swap_left (F := F) a b c d y, IsDiracFrame.riemann_swap_left (F := F) b a c d y, IsDiracFrame.riemann_swap_left (F := F) c a b d y,
    IsDiracFrame.riemann_swap_left (F := F) b d c a y, IsDiracFrame.riemann_swap_left (F := F) c d b a y, IsDiracFrame.riemann_swap_left (F := F) d a c b y,
    IsDiracFrame.riemann_swap_left (F := F) a c d b y, IsDiracFrame.riemann_swap_left (F := F) c d a b y, IsDiracFrame.riemann_swap_left (F := F) a b d c y,
    IsDiracFrame.riemann_swap_left (F := F) b d a c y]

variable {G Ginv : E → W →L[ℝ] W}

omit [DecidableEq ι] in
/-- A change of the spinor frame alone keeps the frame. -/
theorem rotate_one_vec [DecidableEq ι] (a : ι) :
    (F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv).vec a = F.vec a := by
  funext z
  simp [DiracFrame.rotate, ite_smul]

/-- A change of the spinor frame alone keeps the connection coefficients. -/
theorem rotate_one_coeff (a b c : ι) :
    (F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv).coeff a b c = F.coeff a b c := by
  funext z
  have h : ∀ i j, F.dv i (fun _ : E => if b = j then (1 : ℝ) else 0) z = 0 := fun i j => by
    simp [DiracFrame.dv]
  simp [DiracFrame.rotate, h]

/-- A change of the spinor frame alone keeps the curvature of the frame. -/
theorem riemann_rotate_one (a b c d : ι) (y : E) :
    (F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv).riemann a b c d y =
      F.riemann a b c d y := by
  simp only [DiracFrame.riemann, DiracFrame.structFun, DiracFrame.dv, rotate_one_coeff,
    rotate_one_vec]

/-- A change of the spinor frame alone conjugates Clifford multiplication. -/
theorem rotate_one_cliff (a : ι) (y : E) :
    (F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv).cliff a y =
      Ginv y * F.cliff a y * G y := by
  simp [DiracFrame.rotate, ite_smul]

variable (h : IsRotation F (fun a b _ => if a = b then 1 else 0) G Ginv) (hF : IsDiracFrame F)
include h hF

/-- The covariant derivatives in the new spinor frame. -/
theorem IsRotation.nabla_rotate_one (hy : y ∈ F.domain) (a : ι) {φ : E → W}
    (hφ : DifferentiableAt ℝ φ y) :
    G y ((F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv).nabla a φ y) =
      F.nabla a (fun z => G z (φ z)) y := by
  rw [h.nabla_rotate hF hy a hφ]
  simp [ite_smul]

/-- **A change of the spinor frame conjugates the curvature on spinors.** -/
theorem IsRotation.spinCurvature_rotate_one (hy : y ∈ F.domain) (a b : ι) :
    (F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv).spinCurvature a b y =
      Ginv y * F.spinCurvature a b y * G y := by
  have hinv := h.inv_mul y hy
  have hF' := h.isDiracFrame hF
  refine ContinuousLinearMap.ext fun v => ?_
  set φ : E → W := fun _ => v
  have hφ : ContDiffOn ℝ 2 φ F.domain := contDiffOn_const
  have hψ : ContDiffOn ℝ 2 (fun z => G z (φ z)) F.domain := h.contDiffOn_frame.clm_apply hφ
  set F' := F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv
  have key : ∀ p q, G y (F'.nabla p (F'.nabla q φ) y) =
      F.nabla p (F.nabla q fun z => G z (φ z)) y := fun p q => by
    rw [h.nabla_rotate_one hF hy p
      (hF.differentiableAt one_ne_zero (hF'.contDiffOn_nabla q hφ) hy)]
    exact F.nabla_congr (Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun z hz =>
      h.nabla_rotate_one hF hz q (differentiableAt_const v)) p
  have e := congrArg (G y) (hF'.nabla_comm hφ hy a b)
  rw [map_sub, key, key, hF.nabla_comm hψ hy a b, map_add, map_sum] at e
  have hn : ∀ c, G y (F'.nabla c φ y) = F.nabla c (fun z => G z (φ z)) y := fun c =>
    h.nabla_rotate_one hF hy c (differentiableAt_const v)
  simp only [map_smul, hn] at e
  rw [show F'.structFun = F.structFun by
    funext p q r z
    simp only [F', DiracFrame.structFun, rotate_one_coeff]] at e
  have e' := congrArg (Ginv y) (add_right_cancel e).symm
  rw [show Ginv y (G y (F'.spinCurvature a b y (φ y))) = F'.spinCurvature a b y v from
    congrArg (fun L : W →L[ℝ] W => L (F'.spinCurvature a b y v)) hinv] at e'
  exact e'

/-- **A change of the spinor frame conjugates the twisting curvature.** -/
theorem IsRotation.twist_rotate_one (hy : y ∈ F.domain) (a b : ι) :
    (F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv).twist a b y =
      Ginv y * F.twist a b y * G y := by
  have hm : ∀ X Y : W →L[ℝ] W,
      Ginv y * X * G y * (Ginv y * Y * G y) = Ginv y * (X * Y) * G y := fun X Y => by
    simp only [mul_assoc]
    rw [← mul_assoc (G y) (Ginv y), h.mul_inv y hy, one_mul]
  simp only [DiracFrame.twist, h.spinCurvature_rotate_one hF hy, riemann_rotate_one,
    rotate_one_cliff, hm, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, Finset.mul_sum,
    Finset.sum_mul]

omit h hF in
/-- The index density does not depend on the spinor frame. -/
theorem frameDensity_rotate_one {W : Type} [NormedAddCommGroup W] [InnerProductSpace ℝ W]
    [FiniteDimensional ℝ W] {F : DiracFrame (Fin 4) E W} {G Ginv : E → W →L[ℝ] W}
    (h : IsRotation F (fun a b _ => if a = b then 1 else 0) G Ginv) (hF : IsDiracFrame F)
    {ε : W →L[ℝ] W} (hy : y ∈ F.domain) (hε : Commute ε (G y)) :
    frameDensity ε (fun a => (F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv).cliff a y)
        (F.rotate (fun a b _ => if a = b then 1 else 0) G Ginv) y =
      frameDensity ε (fun a => F.cliff a y) F y := by
  have hi := h.inv_mul y hy
  have hm : ∀ X Y : W →L[ℝ] W,
      Ginv y * X * G y * (Ginv y * Y * G y) = Ginv y * (X * Y) * G y := fun X Y => by
    simp only [mul_assoc]
    rw [← mul_assoc (G y) (Ginv y), h.mul_inv y hy, one_mul]
  have hs : ∀ X : W →L[ℝ] W, opSupertrace ε (Ginv y * X * G y) = opSupertrace ε X := fun X => by
    have hε' : ε * Ginv y = Ginv y * ε := by
      calc ε * Ginv y = Ginv y * G y * ε * Ginv y := by rw [hi, one_mul]
        _ = Ginv y * ε * (G y * Ginv y) := by
          rw [mul_assoc (Ginv y), ← hε.eq, ← mul_assoc, mul_assoc]
        _ = Ginv y * ε := by rw [h.mul_inv y hy, mul_one]
    rw [opSupertrace_apply, opSupertrace_apply,
      show ε * (Ginv y * X * G y) = Ginv y * (ε * (X * G y)) by
        rw [← mul_assoc (Ginv y) ε, ← hε']
        simp only [mul_assoc]]
    have e : LinearMap.trace ℝ W (Ginv y * (ε * (X * G y))).toLinearMap =
        LinearMap.trace ℝ W (ε * (X * G y) * Ginv y).toLinearMap :=
      LinearMap.trace_mul_comm ℝ (Ginv y).toLinearMap (ε * (X * G y)).toLinearMap
    rw [e, mul_assoc, mul_assoc, h.mul_inv y hy, mul_one]
  simp only [frameDensity, h.twist_rotate_one hF hy, riemann_rotate_one, rotate_one_cliff,
    CliffordFour.wedge, volume, hm, ← mul_sub, ← mul_add, ← sub_mul, ← add_mul, hs]

end Weitzenbock

end Riemannian
