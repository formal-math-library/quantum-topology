/-
Smooth families of Dirac frames, one about each centre.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Transform
import Canon.Lemmas.Riemannian.Weitzenbock.SpinLift

/-!
# Smooth families of Dirac frames

A family of data, one for each parameter, whose components are smooth jointly in parameter and
point on an open set.  Rotating it by a smooth family of rotations with lifts keeps this, and the
values of the new connection coefficients at the centre and of their derivatives are computed.
-/

open Finset Set
open scoped Topology ContDiff

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι P E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup P] [NormedSpace ℝ P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup W] [InnerProductSpace ℝ W]

omit [Fintype ι] [DecidableEq ι] in
/-- The partial derivative in the point of a function smooth in parameter and point is smooth. -/
theorem contDiffOn_partial {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {f : P × E → G}
    {w : P × E → E} {O : Set (P × E)} (hO : IsOpen O) (hf : ContDiffOn ℝ ∞ f O)
    (hw : ContDiffOn ℝ ∞ w O) :
    ContDiffOn ℝ ∞ (fun q => fderiv ℝ (fun z => f (q.1, z)) q.2 (w q)) O := by
  intro q hq
  refine (ContDiffAt.clm_apply ?_ (hw.contDiffAt (hO.mem_nhds hq))).contDiffWithinAt
  refine ContDiffAt.fderiv (n := ∞) ?_ contDiffAt_snd le_rfl
  exact (hf.contDiffAt (hO.mem_nhds hq)).comp (q, q.2)
    ((contDiffAt_fst.comp (q, q.2) contDiffAt_fst).prodMk contDiffAt_snd)

/-- A family of Dirac frames with components smooth in parameter and point on the open set `O`,
and Clifford multiplication by the constants `γ` there. -/
structure IsFrameFamily (γ : ι → W →L[ℝ] W) (F : P → DiracFrame ι E W) (O : Set (P × E)) :
    Prop where
  /-- The set of parameters and points is open. -/
  isOpen : IsOpen O
  /-- The domain of each member is its slice. -/
  domain_eq : ∀ x, (F x).domain = {z | (x, z) ∈ O}
  /-- With each pair the centre of its parameter lies in the set. -/
  zero_mem : ∀ q ∈ O, (q.1, (0 : E)) ∈ O
  /-- The members satisfy the conditions. -/
  isDiracFrame : ∀ x, IsDiracFrame (F x)
  /-- Clifford multiplication is constant. -/
  cliff_eq : ∀ q ∈ O, ∀ a, (F q.1).cliff a q.2 = γ a
  /-- The fields are smooth. -/
  contDiffOn_vec : ∀ a, ContDiffOn ℝ ∞ (fun q : P × E => (F q.1).vec a q.2) O
  /-- The coefficients are smooth. -/
  contDiffOn_coeff : ∀ a b c, ContDiffOn ℝ ∞ (fun q : P × E => (F q.1).coeff a b c q.2) O
  /-- The connection on spinors is smooth. -/
  contDiffOn_conn : ∀ a, ContDiffOn ℝ ∞ (fun q : P × E => (F q.1).conn a q.2) O

/-- The members of a family rotated by rotations and changes of the spinor frame. -/
def rotateFamily (F : P → DiracFrame ι E W) (R : P × E → ι → ι → ℝ) (G Ginv : P × E → W →L[ℝ] W)
    (x : P) : DiracFrame ι E W :=
  (F x).rotate (fun a b z => R (x, z) a b) (fun z => G (x, z)) fun z => Ginv (x, z)

namespace IsFrameFamily

variable {γ : ι → W →L[ℝ] W} {F : P → DiracFrame ι E W} {O : Set (P × E)}

/-- The slice of a smooth function is smooth. -/
theorem contDiffOn_slice (h : IsFrameFamily γ F O) {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {f : P × E → G} (hf : ContDiffOn ℝ ∞ f O) (x : P) {n : ℕ} :
    ContDiffOn ℝ (n : ℕ∞) (fun z => f (x, z)) (F x).domain := by
  rw [h.domain_eq]
  exact (hf.of_le (mod_cast le_top)).comp ((contDiff_const.prodMk contDiff_id).contDiffOn)
    fun z hz => hz

/-- The hypotheses for rotating one member. -/
theorem isRotation (h : IsFrameFamily γ F O) {R : P × E → ι → ι → ℝ}
    {G Ginv : P × E → W →L[ℝ] W} (hR : ContDiffOn ℝ ∞ R O) (hG : ContDiffOn ℝ ∞ G O)
    (hI : ContDiffOn ℝ ∞ Ginv O) (hlift : ∀ q ∈ O, IsLift γ (R q) (G q) (Ginv q)) (x : P) :
    IsRotation (F x) (fun a b z => R (x, z) a b) (fun z => G (x, z)) fun z => Ginv (x, z) := by
  have hmem : ∀ z ∈ (F x).domain, (x, z) ∈ O := fun z hz => by rwa [h.domain_eq] at hz
  exact
    { contDiffOn_rot := fun a b => contDiffOn_pi.1 (contDiffOn_pi.1 (h.contDiffOn_slice hR x) a) b
      orth := fun z hz => (hlift _ (hmem z hz)).orth
      contDiffOn_frame := h.contDiffOn_slice hG x
      contDiffOn_inv := h.contDiffOn_slice hI x
      inv_mul := fun z hz => (hlift _ (hmem z hz)).inv_mul
      mul_inv := fun z hz => (hlift _ (hmem z hz)).mul_inv
      inner_map := fun z hz => (hlift _ (hmem z hz)).inner_map }

/-- A rotated family is again a family, with the same Clifford constants. -/
theorem rotate (h : IsFrameFamily γ F O) {R : P × E → ι → ι → ℝ}
    {G Ginv : P × E → W →L[ℝ] W} (hR : ContDiffOn ℝ ∞ R O) (hG : ContDiffOn ℝ ∞ G O)
    (hI : ContDiffOn ℝ ∞ Ginv O) (hlift : ∀ q ∈ O, IsLift γ (R q) (G q) (Ginv q)) :
    IsFrameFamily γ (rotateFamily F R G Ginv) O := by
  have hR' : ∀ a b, ContDiffOn ℝ ∞ (fun q => R q a b) O := fun a b =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hR a) b
  refine
    { isOpen := h.isOpen
      domain_eq := h.domain_eq
      zero_mem := h.zero_mem
      isDiracFrame := fun x => (h.isRotation hR hG hI hlift x).isDiracFrame (h.isDiracFrame x)
      cliff_eq := fun q hq a => ?_
      contDiffOn_vec := fun a => ContDiffOn.sum fun b _ => (hR' a b).smul (h.contDiffOn_vec b)
      contDiffOn_coeff := fun a b c => ContDiffOn.sum fun j _ =>
        (ContDiffOn.sum fun i _ => (hR' a i).mul
          ((contDiffOn_partial h.isOpen (hR' b j) (h.contDiffOn_vec i)).add
            (ContDiffOn.sum fun k _ => (hR' b k).mul (h.contDiffOn_coeff i k j)))).mul (hR' c j)
      contDiffOn_conn := fun a => hI.mul (ContDiffOn.sum fun b _ => (hR' a b).smul
        (((h.contDiffOn_conn b).mul hG).add
          (contDiffOn_partial h.isOpen hG (h.contDiffOn_vec b)))) }
  change Ginv (q.1, q.2) * (∑ b, R (q.1, q.2) a b • (F q.1).cliff b q.2) * G (q.1, q.2) = γ a
  simp only [h.cliff_eq q hq]
  rw [← (hlift q hq).conj a, ← mul_assoc, ← mul_assoc, (hlift q hq).inv_mul, one_mul, mul_assoc,
    (hlift q hq).inv_mul, mul_one]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Where the rotation is the identity the fields are kept. -/
theorem rotateFamily_vec {R : P × E → ι → ι → ℝ} {G Ginv : P × E → W →L[ℝ] W} {q : P × E}
    (hR : R q = fun a b => if a = b then 1 else 0) (a : ι) :
    (rotateFamily F R G Ginv q.1).vec a q.2 = (F q.1).vec a q.2 := by
  simp [rotateFamily, DiracFrame.rotate, hR, ite_smul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Where the rotation is the identity the coefficients change by its derivative. -/
theorem rotateFamily_coeff {R : P × E → ι → ι → ℝ} {G Ginv : P × E → W →L[ℝ] W} {q : P × E}
    (hR : R q = fun a b => if a = b then 1 else 0) (a b c : ι) :
    (rotateFamily F R G Ginv q.1).coeff a b c q.2 =
      fderiv ℝ (fun z => R (q.1, z) b c) q.2 ((F q.1).vec a q.2) + (F q.1).coeff a b c q.2 := by
  simp [rotateFamily, DiracFrame.rotate, hR, DiracFrame.dv, ite_mul]

omit [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- Where the rotation and the change of spinor frame are the identity the connection on spinors
changes by the derivative of the latter. -/
theorem rotateFamily_conn {R : P × E → ι → ι → ℝ} {G Ginv : P × E → W →L[ℝ] W} {q : P × E}
    (hR : R q = fun a b => if a = b then 1 else 0) (hG : G q = 1) (hI : Ginv q = 1) (a : ι) :
    (rotateFamily F R G Ginv q.1).conn a q.2 =
      (F q.1).conn a q.2 + fderiv ℝ (fun z => G (q.1, z)) q.2 ((F q.1).vec a q.2) := by
  simp [rotateFamily, DiracFrame.rotate, hR, hG, hI, DiracFrame.dv, ite_smul,
    Finset.sum_add_distrib]

/-- A rotation that is the identity to first order adds its second derivative to the derivatives
of vanishing coefficients. -/
theorem fderiv_rotateFamily_coeff (h : IsFrameFamily γ F O) {R : P × E → ι → ι → ℝ}
    {G Ginv : P × E → W →L[ℝ] W} (hRs : ContDiffOn ℝ ∞ R O) {q : P × E} (hq : q ∈ O)
    (hR : R q = fun a b => if a = b then 1 else 0)
    (hdR : ∀ a b, fderiv ℝ (fun z => R (q.1, z) a b) q.2 = 0)
    (hω : ∀ a b c, (F q.1).coeff a b c q.2 = 0) (a b c : ι) (v : E) :
    fderiv ℝ ((rotateFamily F R G Ginv q.1).coeff a b c) q.2 v =
      fderiv ℝ (fderiv ℝ fun z => R (q.1, z) b c) q.2 v ((F q.1).vec a q.2)
        + fderiv ℝ ((F q.1).coeff a b c) q.2 v := by
  have hmem : q.2 ∈ (F q.1).domain := by rw [h.domain_eq]; exact hq
  have hnhds := (h.isDiracFrame q.1).isOpen.mem_nhds hmem
  have hR2 : ∀ p r, ContDiffAt ℝ (2 : ℕ) (fun z => R (q.1, z) p r) q.2 := fun p r =>
    ((contDiffOn_pi.1 (contDiffOn_pi.1 (h.contDiffOn_slice (n := 2) hRs q.1) p) r).contDiffAt hnhds)
  have hR1 : ∀ p r, HasFDerivAt (fun z => R (q.1, z) p r) (0 : E →L[ℝ] ℝ) q.2 := fun p r => by
    rw [← hdR p r]
    exact ((hR2 p r).differentiableAt (by norm_num)).hasFDerivAt
  have hd : ∀ i p r, HasFDerivAt (fun z => (F q.1).dv i (fun y => R (q.1, y) p r) z)
      ((fderiv ℝ (fderiv ℝ fun y => R (q.1, y) p r) q.2).flip ((F q.1).vec i q.2)) q.2 := by
    intro i p r
    have hA : DifferentiableAt ℝ (fderiv ℝ fun y => R (q.1, y) p r) q.2 :=
      ((hR2 p r).fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)
    have hv : DifferentiableAt ℝ ((F q.1).vec i) q.2 :=
      (h.isDiracFrame q.1).differentiableAt two_ne_zero ((h.isDiracFrame q.1).contDiffOn_vec i) hmem
    refine (hA.hasFDerivAt.clm_apply hv.hasFDerivAt).congr_fderiv ?_
    rw [hdR]
    simp
  have hc : ∀ i k j, HasFDerivAt ((F q.1).coeff i k j)
      (fderiv ℝ ((F q.1).coeff i k j) q.2) q.2 := fun i k j =>
    ((h.isDiracFrame q.1).differentiableAt one_ne_zero
      ((h.isDiracFrame q.1).contDiffOn_coeff i k j) hmem).hasFDerivAt
  have hmain := HasFDerivAt.fun_sum (u := univ) fun (j : ι) _ =>
    (HasFDerivAt.fun_sum (u := univ) fun (i : ι) _ => (hR1 a i).mul
      ((hd i b j).add (HasFDerivAt.fun_sum (u := univ) fun (k : ι) _ =>
        (hR1 b k).mul (hc i k j)))).mul (hR1 c j)
  have e := congrArg (fun L : E →L[ℝ] ℝ => L v) hmain.fderiv
  refine (show fderiv ℝ ((rotateFamily F R G Ginv q.1).coeff a b c) q.2 v = _ from e).trans ?_
  simp [hR, hω, DiracFrame.dv, hdR, ite_smul, Finset.sum_add_distrib]

end IsFrameFamily

end Weitzenbock

end Riemannian
