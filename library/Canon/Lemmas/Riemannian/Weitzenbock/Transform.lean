/-
Changes of coordinates and of frames of the data of a Dirac operator.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Frame
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Changes of coordinates and of frames

A change of coordinates `Φ` pulls the data of a Dirac operator back, and a rotation `R` of the
orthonormal frame with a change `G` of the spinor frame turns them into data whose Dirac operator
is the conjugate of the first one.  Both keep the conditions of `IsDiracFrame`.

## Main results

* `IsChange.dirac_pullback`, `IsChange.isDiracFrame`.
* `IsRotation.dirac_rotate`, `IsRotation.isDiracFrame`.
-/

open Finset Set
open scoped Topology

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E E' W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

namespace DiracFrame

variable (F : DiracFrame ι E W)

/-- The data in the coordinates given by `Φ` on the set `s`. -/
def pullback (Φ : E' → E) (s : Set E') : DiracFrame ι E' W where
  domain := s
  vec a z := (fderiv ℝ Φ z).inverse (F.vec a (Φ z))
  coeff a b c z := F.coeff a b c (Φ z)
  cliff a z := F.cliff a (Φ z)
  conn a z := F.conn a (Φ z)

/-- The data in the frame `∑ b, R a b • e b` and the spinor frame changed by `G`, of inverse
`Ginv`. -/
def rotate (R : ι → ι → E → ℝ) (G Ginv : E → W →L[ℝ] W) : DiracFrame ι E W where
  domain := F.domain
  vec a y := ∑ b, R a b y • F.vec b y
  coeff a b c y := ∑ j,
    (∑ i, R a i y * (F.dv i (R b j) y + ∑ k, R b k y * F.coeff i k j y)) * R c j y
  cliff a y := Ginv y * (∑ b, R a b y • F.cliff b y) * G y
  conn a y := Ginv y * ∑ b, R a b y • (F.conn b y * G y + F.dv b G y)

omit [DecidableEq ι] in
/-- The Dirac operator at a point depends only on the germ of the spinor. -/
theorem dirac_congr {ψ φ : E → W} {y : E} (h : ψ =ᶠ[𝓝 y] φ) : F.dirac ψ y = F.dirac φ y := by
  simp [dirac, nabla, dv, h.fderiv_eq, h.eq_of_nhds]

omit [Fintype ι] [DecidableEq ι] in
/-- A covariant derivative at a point depends only on the germ of the spinor. -/
theorem nabla_congr {ψ φ : E → W} {y : E} (h : ψ =ᶠ[𝓝 y] φ) (a : ι) :
    F.nabla a ψ y = F.nabla a φ y := by
  simp [nabla, dv, h.fderiv_eq, h.eq_of_nhds]

end DiracFrame

variable {F : DiracFrame ι E W}

/-- Hypotheses on a change of coordinates. -/
structure IsChange (F : DiracFrame ι E W) (Φ : E' → E) (s : Set E') : Prop where
  /-- The new domain is open. -/
  isOpen : IsOpen s
  /-- It is mapped into the old one. -/
  mapsTo : MapsTo Φ s F.domain
  /-- The change is regular. -/
  contDiffOn : ContDiffOn ℝ 3 Φ s
  /-- Its derivative is invertible. -/
  invertible : ∀ z ∈ s, (fderiv ℝ Φ z).IsInvertible

namespace IsChange

variable {Φ : E' → E} {s : Set E'} (h : IsChange F Φ s) {z : E'}
include h

omit [Fintype ι] [DecidableEq ι] in
/-- The change of coordinates is differentiable. -/
theorem differentiableAt (hz : z ∈ s) : DifferentiableAt ℝ Φ z :=
  ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz))).differentiableAt (by norm_num)

omit [Fintype ι] [DecidableEq ι] in
/-- Derivatives along the frame commute with the change. -/
theorem dv_pullback {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] (hz : z ∈ s) (a : ι)
    {f : E → G} (hf : DifferentiableAt ℝ f (Φ z)) :
    (F.pullback Φ s).dv a (fun w => f (Φ w)) z = F.dv a f (Φ z) := by
  simp only [DiracFrame.dv, DiracFrame.pullback]
  rw [(hf.hasFDerivAt.comp z (h.differentiableAt hz).hasFDerivAt).fderiv (f := fun w => f (Φ w)),
    ContinuousLinearMap.comp_apply, (h.invertible z hz).self_apply_inverse]

omit [Fintype ι] [DecidableEq ι] in
/-- Covariant derivatives of spinors commute with the change of coordinates. -/
theorem nabla_pullback (hz : z ∈ s) (a : ι) {ψ : E → W} (hψ : DifferentiableAt ℝ ψ (Φ z)) :
    (F.pullback Φ s).nabla a (fun w => ψ (Φ w)) z = F.nabla a ψ (Φ z) := by
  simp only [DiracFrame.nabla, h.dv_pullback hz _ hψ]
  rfl

omit [DecidableEq ι] in
/-- The Dirac operator commutes with the change of coordinates. -/
theorem dirac_pullback (hz : z ∈ s) {ψ : E → W} (hψ : DifferentiableAt ℝ ψ (Φ z)) :
    (F.pullback Φ s).dirac (fun w => ψ (Φ w)) z = F.dirac ψ (Φ z) := by
  simp only [DiracFrame.dirac, h.nabla_pullback hz _ hψ]
  rfl

/-- The pulled back data satisfy the conditions. -/
theorem isDiracFrame [CompleteSpace E'] (hF : IsDiracFrame F) :
    IsDiracFrame (F.pullback Φ s) := by
  have hΦ2 : ContDiffOn ℝ 2 Φ s := h.contDiffOn.of_le (by norm_num)
  have hvec : ∀ a, ContDiffOn ℝ 2 ((F.pullback Φ s).vec a) s := by
    intro a z hz
    obtain ⟨e, he⟩ := h.invertible z hz
    refine (ContDiffAt.clm_apply ?_
      (((hF.contDiffOn_vec a).contDiffAt (hF.isOpen.mem_nhds (h.mapsTo hz))).comp z
        (hΦ2.contDiffAt (h.isOpen.mem_nhds hz)))).contDiffWithinAt
    exact (show ContDiffAt ℝ 2 ContinuousLinearMap.inverse (fderiv ℝ Φ z) from
      he ▸ contDiffAt_map_inverse e).comp z
        ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz)).fderiv_right (by norm_num))
  refine
    { isOpen := h.isOpen
      contDiffOn_vec := hvec
      contDiffOn_coeff := fun a b c => (hF.contDiffOn_coeff a b c).comp
        (hΦ2.of_le one_le_two) h.mapsTo
      contDiffOn_conn := fun a => (hF.contDiffOn_conn a).comp (hΦ2.of_le one_le_two) h.mapsTo
      contDiffOn_cliff := fun a => (hF.contDiffOn_cliff a).comp hΦ2 h.mapsTo
      independent := fun z hz => ?_
      coeff_skew := fun a b c z hz => hF.coeff_skew a b c _ (h.mapsTo hz)
      torsion_free := fun a b z hz => ?_
      clifford := fun z hz => hF.clifford _ (h.mapsTo hz)
      conn_skew := fun a z hz => hF.conn_skew a _ (h.mapsTo hz)
      compatible := fun a b z hz => ?_ }
  · refine LinearIndependent.of_comp (fderiv ℝ Φ z).toLinearMap ?_
    simpa [Function.comp_def, DiracFrame.pullback, (h.invertible z hz).self_apply_inverse]
      using hF.independent _ (h.mapsTo hz)
  · have hsym := ((hΦ2.contDiffAt (h.isOpen.mem_nhds hz)).isSymmSndFDerivAt (by simp)).eq
    have hd : DifferentiableAt ℝ (fderiv ℝ Φ) z :=
      ((h.contDiffOn.contDiffAt (h.isOpen.mem_nhds hz)).fderiv_right (m := 1)
        (by norm_num)).differentiableAt (by simp)
    have key : ∀ p q : ι,
        fderiv ℝ (fderiv ℝ Φ) z ((F.pullback Φ s).vec p z) ((F.pullback Φ s).vec q z)
          + fderiv ℝ Φ z (fderiv ℝ ((F.pullback Φ s).vec q) z ((F.pullback Φ s).vec p z))
        = fderiv ℝ (F.vec q) (Φ z) (F.vec p (Φ z)) := by
      intro p q
      have hev : (fun w => fderiv ℝ Φ w ((F.pullback Φ s).vec q w)) =ᶠ[𝓝 z]
          fun w => F.vec q (Φ w) :=
        Filter.eventually_of_mem (h.isOpen.mem_nhds hz) fun w hw =>
          (h.invertible w hw).self_apply_inverse _
      have hv : DifferentiableAt ℝ ((F.pullback Φ s).vec q) z :=
        ((hvec q).contDiffAt (h.isOpen.mem_nhds hz)).differentiableAt two_ne_zero
      have hq : DifferentiableAt ℝ (F.vec q) (Φ z) :=
        hF.differentiableAt two_ne_zero (hF.contDiffOn_vec q) (h.mapsTo hz)
      have e := congrArg (fun L : E' →L[ℝ] E => L ((F.pullback Φ s).vec p z)) hev.fderiv_eq
      rw [fderiv_clm_apply hd hv] at e
      have e2 := h.dv_pullback hz p hq
      simp only [DiracFrame.dv] at e2
      rw [e2] at e
      simpa [add_comm] using e
    have hinj : Function.Injective (fderiv ℝ Φ z) :=
      Function.LeftInverse.injective (h.invertible z hz).inverse_apply_self
    refine hinj ?_
    have e1 := key a b
    have e2 := key b a
    rw [hsym] at e2
    rw [map_sub, eq_sub_of_add_eq' e1, eq_sub_of_add_eq' e2, sub_sub_sub_cancel_right,
      hF.torsion_free a b _ (h.mapsTo hz), map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul]
    simp only [DiracFrame.pullback, DiracFrame.structFun, (h.invertible z hz).self_apply_inverse]
  · have e := h.dv_pullback hz a
      (hF.differentiableAt two_ne_zero (hF.contDiffOn_cliff b) (h.mapsTo hz))
    have e' := hF.compatible a b _ (h.mapsTo hz)
    rw [← e] at e'
    exact e'

end IsChange

/-- Hypotheses on a rotation of the frame with a change of the spinor frame. -/
structure IsRotation (F : DiracFrame ι E W) (R : ι → ι → E → ℝ) (G Ginv : E → W →L[ℝ] W) :
    Prop where
  /-- The rotation is regular. -/
  contDiffOn_rot : ∀ a b, ContDiffOn ℝ 2 (R a b) F.domain
  /-- The rotation is orthogonal. -/
  orth : ∀ y ∈ F.domain, ∀ a b, ∑ c, R a c y * R b c y = if a = b then 1 else 0
  /-- The change of spinor frame is regular. -/
  contDiffOn_frame : ContDiffOn ℝ 2 G F.domain
  /-- Its inverse is regular. -/
  contDiffOn_inv : ContDiffOn ℝ 2 Ginv F.domain
  /-- It is inverse on the left. -/
  inv_mul : ∀ y ∈ F.domain, Ginv y * G y = 1
  /-- It is inverse on the right. -/
  mul_inv : ∀ y ∈ F.domain, G y * Ginv y = 1
  /-- The change of spinor frame is orthogonal. -/
  inner_map : ∀ y ∈ F.domain, ∀ u v, inner ℝ (G y u) (G y v) = inner ℝ u v

namespace IsRotation

variable {R : ι → ι → E → ℝ} {G Ginv : E → W →L[ℝ] W} (h : IsRotation F R G Ginv) {y : E}
include h

/-- The columns of the rotation are orthonormal as well. -/
theorem orth' (hy : y ∈ F.domain) (a b : ι) :
    ∑ c, R c a y * R c b y = if a = b then 1 else 0 := by
  let M : Matrix ι ι ℝ := Matrix.of fun p q => R p q y
  have h1 : M * M.transpose = 1 := by
    ext p q
    simpa [M, Matrix.mul_apply, Matrix.one_apply] using h.orth y hy p q
  have h2 := congrFun (congrFun (mul_eq_one_comm.1 h1 : M.transpose * M = 1) a) b
  simpa [M, Matrix.mul_apply, Matrix.one_apply] using h2

/-- The new frame expands the old one: contracting with the rotation twice gives back the
coefficients. -/
theorem sum_contract {X : Type*} [AddCommGroup X] [Module ℝ X] (hy : y ∈ F.domain) (m : ι → ℝ)
    (x : ι → X) :
    ∑ c, (∑ j, m j * R c j y) • ∑ l, R c l y • x l = ∑ j, m j • x j := by
  simp only [Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← Finset.sum_smul]
  congr 1
  simp only [Finset.sum_mul, mul_assoc]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, h.orth' hy]

omit [DecidableEq ι] h in
/-- The derivative along the new frame. -/
theorem dv_rotate {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] (a : ι) (f : E → X)
    (y : E) : (F.rotate R G Ginv).dv a f y = ∑ i, R a i y • F.dv i f y := by
  simp [DiracFrame.dv, DiracFrame.rotate, map_sum]

/-- Covariant derivatives of spinors along the new frame, in the new spinor frame. -/
theorem nabla_rotate (hF : IsDiracFrame F) (hy : y ∈ F.domain) (a : ι) {φ : E → W}
    (hφ : DifferentiableAt ℝ φ y) :
    G y ((F.rotate R G Ginv).nabla a φ y) = ∑ b, R a b y • F.nabla b (fun z => G z (φ z)) y := by
  have hd : DifferentiableAt ℝ G y := hF.differentiableAt two_ne_zero h.contDiffOn_frame hy
  have e : ∀ v, G y (Ginv y v) = v := fun v =>
    congrArg (fun L : W →L[ℝ] W => L v) (h.mul_inv y hy)
  simp only [DiracFrame.nabla, dv_rotate, IsDiracFrame.dv_clm_apply (F := F) hd hφ]
  simp only [DiracFrame.rotate, map_add, map_sum, map_smul, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, add_apply, _root_.sum_apply, smul_apply, e, smul_add,
    Finset.sum_add_distrib]
  abel

/-- The Dirac operator of the new data is the conjugate of the old one. -/
theorem dirac_rotate (hF : IsDiracFrame F) (hy : y ∈ F.domain) {φ : E → W}
    (hφ : DifferentiableAt ℝ φ y) :
    (F.rotate R G Ginv).dirac φ y = Ginv y (F.dirac (fun z => G z (φ z)) y) := by
  have hn := fun a => h.nabla_rotate hF hy a hφ
  simp only [DiracFrame.dirac]
  simp only [show ∀ a, (F.rotate R G Ginv).cliff a y =
    Ginv y * (∑ b, R a b y • F.cliff b y) * G y from fun a => rfl, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, hn, ← map_sum]
  congr 1
  simp only [map_sum, map_smul, _root_.sum_apply, smul_apply, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  simp only [← Finset.sum_smul, h.orth' hy, ite_smul, one_smul, zero_smul, mul_comm (R _ b y),
    Finset.sum_ite_eq', Finset.mem_univ, if_true]

/-- The new data satisfy the conditions. -/
theorem isDiracFrame (hF : IsDiracFrame F) : IsDiracFrame (F.rotate R G Ginv) := by
  have hR : ∀ a b, ContDiffOn ℝ 1 (R a b) F.domain := fun a b =>
    (h.contDiffOn_rot a b).of_le one_le_two
  have hRd : ∀ {y}, y ∈ F.domain → ∀ a b, DifferentiableAt ℝ (R a b) y := fun hy a b =>
    hF.differentiableAt two_ne_zero (h.contDiffOn_rot a b) hy
  have hGd : ∀ {y}, y ∈ F.domain → DifferentiableAt ℝ G y := fun hy =>
    hF.differentiableAt two_ne_zero h.contDiffOn_frame hy
  have hdR : ∀ {y}, y ∈ F.domain → ∀ i b c,
      ∑ j, F.dv i (R b j) y * R c j y = -∑ j, F.dv i (R c j) y * R b j y := by
    intro y hy i b c
    have hev : (fun z => ∑ j, R b j z * R c j z) =ᶠ[𝓝 y] fun _ => if b = c then (1 : ℝ) else 0 :=
      Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun z hz => h.orth z hz b c
    have e := congrArg (fun L : E →L[ℝ] ℝ => L (F.vec i y)) hev.fderiv_eq
    rw [fderiv_fun_sum (A := fun j z => R b j z * R c j z)
      fun j _ => (hRd hy b j).mul (hRd hy c j)] at e
    simp only [fun j => fderiv_fun_mul (hRd hy b j) (hRd hy c j), fderiv_fun_const, Pi.zero_apply,
      zero_apply, _root_.sum_apply, add_apply, smul_apply, smul_eq_mul,
      Finset.sum_add_distrib] at e
    simp only [DiracFrame.dv, mul_comm (fderiv ℝ (R b _) y _), mul_comm (fderiv ℝ (R c _) y _)]
    linarith
  refine
    { isOpen := hF.isOpen
      contDiffOn_vec := fun a => ContDiffOn.sum fun b _ =>
        (h.contDiffOn_rot a b).smul (hF.contDiffOn_vec b)
      contDiffOn_coeff := fun a b c => ContDiffOn.sum fun j _ =>
        (ContDiffOn.sum fun i _ => (hR a i).mul
          ((hF.contDiffOn_dv (n := 2) le_rfl one_le_two i (h.contDiffOn_rot b j)).add
            (ContDiffOn.sum fun k _ => (hR b k).mul (hF.contDiffOn_coeff i k j)))).mul (hR c j)
      contDiffOn_conn := fun a => (h.contDiffOn_inv.of_le one_le_two).mul
        (ContDiffOn.sum fun b _ => (hR a b).smul
          (((hF.contDiffOn_conn b).mul (h.contDiffOn_frame.of_le one_le_two)).add
            (hF.contDiffOn_dv (n := 2) le_rfl one_le_two b h.contDiffOn_frame)))
      contDiffOn_cliff := fun a => (h.contDiffOn_inv.mul (ContDiffOn.sum fun b _ =>
        (h.contDiffOn_rot a b).smul (hF.contDiffOn_cliff b))).mul h.contDiffOn_frame
      independent := fun y hy => ?_
      coeff_skew := fun a b c y hy => ?_
      torsion_free := fun a b y hy => ?_
      clifford := fun y hy => ?_
      conn_skew := fun a y hy u v => ?_
      compatible := fun a b y hy => ?_ }
  · refine Fintype.linearIndependent_iff.2 fun g hg => ?_
    have hg' : ∑ b, (∑ a, g a * R a b y) • F.vec b y = 0 := by
      rw [← hg]
      simp only [DiracFrame.rotate, Finset.sum_smul, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    have h0 := Fintype.linearIndependent_iff.1 (hF.independent y hy) _ hg'
    intro c
    have : ∑ b, (∑ a, g a * R a b y) * R c b y = g c := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm]
      simp [← Finset.mul_sum, h.orth y hy]
    simpa [h0] using this.symm
  · have e : ∀ i, ∑ j, (F.dv i (R b j) y + ∑ k, R b k y * F.coeff i k j y) * R c j y =
        -∑ j, (F.dv i (R c j) y + ∑ k, R c k y * F.coeff i k j y) * R b j y := by
      intro i
      simp only [add_mul, Finset.sum_add_distrib, neg_add, hdR hy i b c, Finset.sum_mul]
      congr 1
      rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [hF.coeff_skew i j k y hy]
      ring
    have e' : ∀ b' c', (F.rotate R G Ginv).coeff a b' c' y = ∑ i, R a i y *
        ∑ j, (F.dv i (R b' j) y + ∑ k, R b' k y * F.coeff i k j y) * R c' j y := by
      intro b' c'
      simp only [DiracFrame.rotate, Finset.mul_sum]
      rw [Finset.sum_comm]
      simp only [Finset.sum_mul, mul_assoc]
    simp only [e', e, mul_neg, Finset.sum_neg_distrib]
  · have hd : ∀ p q : ι,
        fderiv ℝ ((F.rotate R G Ginv).vec q) y ((F.rotate R G Ginv).vec p y) =
          ∑ i, R p i y • ∑ j, (F.dv i (R q j) y • F.vec j y +
            R q j y • fderiv ℝ (F.vec j) y (F.vec i y)) := by
      intro p q
      have hv := fun j => hF.differentiableAt two_ne_zero (hF.contDiffOn_vec j) hy
      have e : fderiv ℝ ((F.rotate R G Ginv).vec q) y = ∑ j, fderiv ℝ (fun z => R q j z • F.vec j z) y :=
        fderiv_fun_sum fun j _ => (hRd hy q j).smul (hv j)
      rw [e]
      simp only [DiracFrame.rotate, map_sum, map_smul, fun j => fderiv_fun_smul (hRd hy q j) (hv j),
        _root_.sum_apply, add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
        DiracFrame.dv, Finset.smul_sum]
      exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
        rw [add_comm]
    rw [hd, hd]
    simp only [DiracFrame.structFun, sub_smul, Finset.sum_sub_distrib]
    simp only [DiracFrame.rotate]
    rw [h.sum_contract hy (fun j => ∑ i, R a i y * (F.dv i (R b j) y + ∑ k, R b k y * F.coeff i k j y)),
      h.sum_contract hy (fun j => ∑ i, R b i y * (F.dv i (R a j) y + ∑ k, R a k y * F.coeff i k j y))]
    simp only [smul_add, Finset.smul_sum, smul_smul, mul_add, add_smul, Finset.sum_add_distrib,
      Finset.mul_sum, Finset.sum_smul]
    rw [Finset.sum_comm (f := fun i j => (R a i y * F.dv i (R b j) y) • F.vec j y),
      Finset.sum_comm (f := fun i j => (R b i y * F.dv i (R a j) y) • F.vec j y)]
    rw [add_sub_add_comm, add_sub_add_comm]
    congr 1
    have hcomm : ∑ i, ∑ j, (R b i y * R a j y) • fderiv ℝ (F.vec j) y (F.vec i y) =
        ∑ i, ∑ j, (R a i y * R b j y) • fderiv ℝ (F.vec i) y (F.vec j y) := by
      rw [Finset.sum_comm]
      simp only [mul_comm (R b _ y)]
    rw [hcomm]
    have htor : ∀ i j, fderiv ℝ (F.vec j) y (F.vec i y) - fderiv ℝ (F.vec i) y (F.vec j y) =
        ∑ c, F.structFun i j c y • F.vec c y := fun i j => hF.torsion_free i j y hy
    rw [← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← smul_sub, htor]
    simp only [DiracFrame.structFun, sub_smul, Finset.sum_sub_distrib]
    simp only [smul_sub, Finset.smul_sum, smul_smul, Finset.sum_sub_distrib]
    congr 1
    · rw [Finset.sum_comm_cycle]
      simp only [mul_assoc]
    · rw [Finset.sum_comm_cycle]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_comm]
      simp only [mul_assoc, mul_left_comm (R a _ y)]
  · intro a b
    have hG := h.mul_inv y hy
    have key : (∑ i, R a i y • F.cliff i y) * (∑ j, R b j y • F.cliff j y) +
        (∑ j, R b j y • F.cliff j y) * (∑ i, R a i y • F.cliff i y) =
        (if a = b then (-2 : ℝ) else 0) • (1 : W →L[ℝ] W) := by
      rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_comm (γ := ι)
        (f := fun j i => R b j y • F.cliff j y * R a i y • F.cliff i y), ← Finset.sum_add_distrib]
      simp only [← Finset.sum_add_distrib, smul_mul_smul_comm, mul_comm (R b _ y), ← smul_add,
        hF.clifford y hy _ _, ite_smul, zero_smul, smul_ite, smul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      rw [← Finset.sum_smul, h.orth y hy]
      split_ifs <;> simp
    have e : ∀ p q : ι, (F.rotate R G Ginv).cliff p y * (F.rotate R G Ginv).cliff q y =
        Ginv y * ((∑ i, R p i y • F.cliff i y) * (∑ i, R q i y • F.cliff i y)) * G y := by
      intro p q
      simp only [DiracFrame.rotate, mul_assoc]
      rw [← mul_assoc (G y) (Ginv y), hG, one_mul]
    rw [e, e, ← add_mul, ← mul_add, key, mul_smul_comm, smul_mul_assoc, mul_one, h.inv_mul y hy]
  · have hadj : ∀ x w, inner ℝ (Ginv y x) w = inner ℝ x (G y w) := fun x w => by
      rw [← h.inner_map y hy (Ginv y x) w,
        show G y (Ginv y x) = x from congrArg (fun L : W →L[ℝ] W => L x) (h.mul_inv y hy)]
    have hdG : ∀ i u v, inner ℝ (F.dv i G y u) (G y v) + inner ℝ (G y u) (F.dv i G y v) = 0 := by
      intro i u v
      have hu : HasFDerivAt (fun z => G z u) ((fderiv ℝ G y).flip u) y := by
        simpa using (hGd hy).hasFDerivAt.clm_apply (hasFDerivAt_const u y)
      have hv : HasFDerivAt (fun z => G z v) ((fderiv ℝ G y).flip v) y := by
        simpa using (hGd hy).hasFDerivAt.clm_apply (hasFDerivAt_const v y)
      have hev : (fun z => inner ℝ (G z u) (G z v)) =ᶠ[𝓝 y] fun _ => inner ℝ u v :=
        Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun z hz => h.inner_map z hz u v
      have e := congrArg (fun L : E →L[ℝ] ℝ => L (F.vec i y)) hev.fderiv_eq
      simp only [fderiv_inner_apply ℝ hu.differentiableAt hv.differentiableAt, hu.fderiv, hv.fderiv,
        fderiv_fun_const, Pi.zero_apply, zero_apply, ContinuousLinearMap.flip_apply] at e
      simpa [DiracFrame.dv, add_comm] using e
    simp only [DiracFrame.rotate, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [real_inner_comm _ u]
    simp only [hadj, _root_.sum_apply, sum_inner, smul_apply, add_apply, real_inner_smul_left,
      inner_add_left, ContinuousLinearMap.comp_apply, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h1 := hF.conn_skew i y hy (G y u) (G y v)
    have h2 := hdG i u v
    have h3 := real_inner_comm (G y u) (F.conn i y (G y v))
    have h4 := real_inner_comm (G y u) (F.dv i G y v)
    rw [← mul_neg]
    congr 1
    linarith
  · set Γ : E → W →L[ℝ] W := fun z => ∑ j, R b j z • F.cliff j z with hΓ
    have hΓd : DifferentiableAt ℝ Γ y := DifferentiableAt.fun_sum fun j _ =>
      (hRd hy b j).smul (hF.differentiableAt two_ne_zero (hF.contDiffOn_cliff j) hy)
    have hId : DifferentiableAt ℝ Ginv y := hF.differentiableAt two_ne_zero h.contDiffOn_inv hy
    have hinv : ∀ i, F.dv i Ginv y = -(Ginv y * F.dv i G y * Ginv y) := by
      intro i
      have hev : (fun z => Ginv z * G z) =ᶠ[𝓝 y] fun _ => (1 : W →L[ℝ] W) :=
        Filter.eventually_of_mem (hF.isOpen.mem_nhds hy) fun z hz => h.inv_mul z hz
      have e := congrArg (fun L : E →L[ℝ] W →L[ℝ] W => L (F.vec i y)) hev.fderiv_eq
      rw [fderiv_fun_mul' hId (hGd hy)] at e
      simp only [fderiv_fun_const, Pi.zero_apply, zero_apply, add_apply, smul_apply,
        MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul] at e
      calc F.dv i Ginv y = F.dv i Ginv y * G y * Ginv y := by
            rw [mul_assoc, h.mul_inv y hy, mul_one]
        _ = _ := by rw [show F.dv i Ginv y * G y = -(Ginv y * F.dv i G y) from
            eq_neg_of_add_eq_zero_right e, neg_mul]
    have hdvΓ : ∀ i, F.dv i Γ y = ∑ j, (F.dv i (R b j) y • F.cliff j y +
        R b j y • F.dv i (F.cliff j) y) := by
      intro i
      have hc := fun j => hF.differentiableAt two_ne_zero (hF.contDiffOn_cliff j) hy
      have e : fderiv ℝ Γ y = ∑ j, fderiv ℝ (fun z => R b j z • F.cliff j z) y :=
        fderiv_fun_sum fun j _ => (hRd hy b j).smul (hc j)
      simp only [DiracFrame.dv, e, _root_.sum_apply, fun j => fderiv_fun_smul (hRd hy b j) (hc j),
        add_apply, smul_apply, ContinuousLinearMap.smulRight_apply]
      exact Finset.sum_congr rfl fun j _ => add_comm _ _
    have hprod : ∀ i, F.dv i (fun z => Ginv z * Γ z * G z) y =
        F.dv i Ginv y * Γ y * G y + Ginv y * F.dv i Γ y * G y + Ginv y * Γ y * F.dv i G y := by
      intro i
      simp only [DiracFrame.dv, fderiv_fun_mul' (hId.fun_mul hΓd) (hGd hy), fderiv_fun_mul' hId hΓd,
        add_apply, smul_apply, MulOpposite.smul_eq_mul_unop, MulOpposite.unop_op, smul_eq_mul]
      noncomm_ring
    have hM : ∀ i, F.dv i Γ y + (F.conn i y * Γ y - Γ y * F.conn i y) =
        ∑ j, (F.dv i (R b j) y + ∑ k, R b k y * F.coeff i k j y) • F.cliff j y := by
      intro i
      rw [hdvΓ]
      simp only [hΓ, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        ← Finset.sum_sub_distrib, ← smul_sub, add_smul, Finset.sum_add_distrib, add_assoc,
        Finset.sum_smul]
      congr 1
      rw [← Finset.sum_add_distrib]
      simp only [← smul_add, hF.compatible i _ y hy, Finset.smul_sum, smul_smul]
      exact Finset.sum_comm
    change (F.rotate R G Ginv).dv a (fun z => Ginv z * Γ z * G z) y + _ = _
    rw [dv_rotate]
    have hconn : (F.rotate R G Ginv).conn a y * (F.rotate R G Ginv).cliff b y -
        (F.rotate R G Ginv).cliff b y * (F.rotate R G Ginv).conn a y =
        ∑ i, R a i y • (Ginv y * (F.conn i y * Γ y - Γ y * F.conn i y) * G y +
          Ginv y * F.dv i G y * Ginv y * Γ y * G y - Ginv y * Γ y * F.dv i G y) := by
      set X : ι → W →L[ℝ] W := fun i => F.conn i y * G y + F.dv i G y with hX
      have hl : (F.rotate R G Ginv).conn a y = Ginv y * ∑ i, R a i y • X i := rfl
      have hr : (F.rotate R G Ginv).cliff b y = Ginv y * Γ y * G y := rfl
      rw [hl, hr, ← mul_assoc (Ginv y * Γ y * G y), mul_assoc (Ginv y * Γ y) (G y),
        h.mul_inv y hy, mul_one]
      simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc,
        ← Finset.sum_sub_distrib, ← smul_sub]
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have hc : ∀ x : W →L[ℝ] W, G y * (Ginv y * x) = x := fun x => by
        rw [← mul_assoc, h.mul_inv y hy, one_mul]
      simp only [hX, mul_add, add_mul, mul_sub, sub_mul, mul_assoc, hc]
      abel
    rw [hconn, ← Finset.sum_add_distrib]
    have hsum : ∀ i, F.dv i (fun z => Ginv z * Γ z * G z) y +
        (Ginv y * (F.conn i y * Γ y - Γ y * F.conn i y) * G y +
          Ginv y * F.dv i G y * Ginv y * Γ y * G y - Ginv y * Γ y * F.dv i G y) =
        Ginv y * (∑ j, (F.dv i (R b j) y + ∑ k, R b k y * F.coeff i k j y) • F.cliff j y) * G y := by
      intro i
      rw [hprod, hinv, ← hM]
      noncomm_ring
    simp only [← smul_add, hsum]
    have e : ∀ c, (F.rotate R G Ginv).cliff c y =
        ∑ l, R c l y • (Ginv y * F.cliff l y * G y) := fun c => by
      simp only [DiracFrame.rotate, Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc]
    simp only [e]
    simp only [show ∀ c, (F.rotate R G Ginv).coeff a b c y = ∑ j,
      (∑ i, R a i y * (F.dv i (R b j) y + ∑ k, R b k y * F.coeff i k j y)) * R c j y from
      fun c => rfl]
    rw [h.sum_contract hy]
    simp only [Finset.mul_sum, Finset.sum_mul, mul_smul_comm, smul_mul_assoc, Finset.smul_sum,
      smul_smul]
    rw [Finset.sum_comm]
    simp only [← Finset.sum_smul]

end IsRotation

end Weitzenbock

end Riemannian
