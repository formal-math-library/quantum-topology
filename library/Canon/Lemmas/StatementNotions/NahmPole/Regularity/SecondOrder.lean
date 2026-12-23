/-
The second order system of the Kapustin–Witten equations.
-/
import Canon.Lemmas.Gauge.NahmPole.StarFrame
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.CoordinateFrame
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Grade
import Canon.Lemmas.StatementNotions.NahmPole.Regularity.Window

/-!
# The second order equation

In the frame of a window the equations express the curvature by the first derivatives of the Higgs
field, so the commutators of covariant derivatives are graded of degree two.  With Bianchi's
identity they make the rough Laplacian of the Higgs field graded of degree three and order one.

## Main results

* `KapustinWitten.StatementNotions.IsPoleWindow.isInteriorSystem`: windows give interior systems.
-/

open Set Filter Topology
open scoped ContDiff Matrix

noncomputable section

namespace KapustinWitten.StatementNotions

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] {G : Submonoid 𝔸} {t : Fin 3 → 𝔸}
  {ε : ℝ} {Ω : Set Coord} {e : Coord → Matrix (Fin 4) (Fin 4) ℝ} {A Φ : Coord → Fin 4 → 𝔸}

/-- The curvature in the frame of a coframe. -/
def frameCurv (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A : Coord → Fin 4 → 𝔸) (a b : Fin 4)
    (z : Coord) : 𝔸 :=
  pullTwo ((e z)⁻¹)ᵀ (fun μ ν => coordCurv A μ ν z) a b

/-- The covariant exterior derivative of a one-form in the frame of a coframe. -/
def frameDiff (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (A Φ : Coord → Fin 4 → 𝔸) (a b : Fin 4)
    (z : Coord) : 𝔸 :=
  pullTwo ((e z)⁻¹)ᵀ (fun μ ν => coordDiff A Φ μ ν z) a b

theorem frameComp_eq_pullOne (e : Coord → Matrix (Fin 4) (Fin 4) ℝ) (p : Coord → Fin 4 → 𝔸) :
    frameComp e p = fun w => pullOne ((e w)⁻¹)ᵀ (p w) :=
  rfl

theorem frameDiff_swap (a b : Fin 4) (z : Coord) :
    frameDiff e A Φ b a z = -frameDiff e A Φ a b z := by
  rw [frameDiff, pullTwo_swap, frameDiff]
  simp only [pullTwo, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← smul_neg, coordDiff, coordDiff, neg_sub]

theorem frameCurv_swap (a b : Fin 4) (z : Coord) :
    frameCurv e A b a z = -frameCurv e A a b z := by
  rw [frameCurv, pullTwo_swap, frameCurv]
  simp only [pullTwo, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun κ _ => Finset.sum_congr rfl fun l _ => ?_
  rw [← smul_neg, coordCurv, coordCurv, neg_add, neg_sub, neg_sub]

variable (h : IsPoleWindow G t ε Ω e A Φ)
include h

theorem IsPoleWindow.contDiffOn_inv (μ a : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => (e z)⁻¹ μ a) Ω :=
  contDiffOn_inv_apply h.coframe (fun z hz => (h.det_pos z hz).ne') μ a

theorem IsPoleWindow.contDiffOn_frameComp_connection (a : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => frameComp e A z a) (Ω ∩ upperPart) :=
  ContDiffOn.sum fun μ _ =>
    ((h.contDiffOn_inv μ a).mono inter_subset_left).smul (h.connection μ)

theorem IsPoleWindow.contDiffOn_frameComp_higgs (a : Fin 4) :
    ContDiffOn ℝ ∞ (fun z => frameComp e Φ z a) (Ω ∩ upperPart) :=
  ContDiffOn.sum fun μ _ =>
    ((h.contDiffOn_inv μ a).mono inter_subset_left).smul (h.higgs μ)

theorem IsPoleWindow.det_inv_pos {z : Coord} (hz : z ∈ Ω) : 0 < ((e z)⁻¹).det := by
  rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  exact inv_pos.2 (h.det_pos z hz)

theorem IsPoleWindow.inv_mul {z : Coord} (hz : z ∈ Ω) : (e z)⁻¹ * e z = 1 :=
  Matrix.nonsing_inv_mul _ (isUnit_iff_ne_zero.2 (h.det_pos z hz).ne')

theorem IsPoleWindow.mul_inv {z : Coord} (hz : z ∈ Ω) : e z * (e z)⁻¹ = 1 :=
  Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 (h.det_pos z hz).ne')

/-- The equations in the frame. -/
theorem IsPoleWindow.frameCurv_add_star {z : Coord} (hz : z ∈ Ω ∩ upperPart) (a b : Fin 4) :
    frameCurv e A a b z -
        (frameComp e Φ z a * frameComp e Φ z b - frameComp e Φ z b * frameComp e Φ z a) +
      starTwo 1 (fun c d => frameDiff e A Φ c d z) a b = 0 := by
  have he : (fun μ ν => coordCurv A μ ν z - (Φ z μ * Φ z ν - Φ z ν * Φ z μ) +
      starTwo ((e z)ᵀ * e z) (fun κ l => coordDiff A Φ κ l z) μ ν) = 0 := by
    refine Eq.trans (funext₂ fun μ ν => ?_) (congrArg Prod.fst (h.equations z hz))
    have hW : (fun κ l => coordDiff A Φ κ l z) = fun κ l =>
        (jet Φ z).2 κ l - (jet Φ z).2 l κ + ((jet A z).1 κ * (jet Φ z).1 l -
          (jet Φ z).1 l * (jet A z).1 κ) - ((jet A z).1 l * (jet Φ z).1 κ -
          (jet Φ z).1 κ * (jet A z).1 l) := funext₂ fun κ l => by
      simp only [coordDiff, covDeriv, frameDeriv_coordFrame, jet]
      abel
    rw [hW]
    simp only [jetEquations, coordCurv, frameDeriv_coordFrame, jet]
  have hJ : 0 < (((e z)⁻¹)ᵀ).det := by rw [Matrix.det_transpose]; exact h.det_inv_pos hz.1
  have hg : (1 : Matrix (Fin 4) (Fin 4) ℝ) = ((e z)⁻¹)ᵀ * ((e z)ᵀ * e z) * ((e z)⁻¹)ᵀᵀ := by
    rw [Matrix.transpose_transpose, ← Matrix.mul_assoc, ← Matrix.transpose_mul,
      h.mul_inv hz.1, Matrix.transpose_one, Matrix.one_mul, h.mul_inv hz.1]
  rw [show (fun c d => frameDiff e A Φ c d z) =
      pullTwo ((e z)⁻¹)ᵀ (fun μ ν => coordDiff A Φ μ ν z) from rfl, starTwo_pull hJ hg,
    frameComp_eq_pullOne, comm_pullOne, frameCurv, ← pullTwo_sub, ← pullTwo_add, he]
  simp [pullTwo]

/-- The derivative of a frame component. -/
theorem IsPoleWindow.covDeriv_frameComp {z : Coord} (hz : z ∈ Ω ∩ upperPart) (a b : Fin 4) :
    covDeriv (fun w => (e w)⁻¹) (frameComp e A) a (fun w => frameComp e Φ w b) z =
      ∑ ν, frameDeriv (fun w => (e w)⁻¹) a (fun w => (e w)⁻¹ ν b) z • Φ z ν +
        ∑ ν, ∑ μ, ((e z)⁻¹ μ a * (e z)⁻¹ ν b) •
          covDeriv coordFrame A μ (fun w => Φ w ν) z :=
  covDeriv_sum_smul
    (fun ν => ((h.contDiffOn_inv ν b).contDiffAt (h.isOpen.mem_nhds hz.1)).differentiableAt
      (by simp))
    (fun ν => ((h.higgs ν).contDiffAt
      ((h.isOpen.inter isOpen_upperPart).mem_nhds hz)).differentiableAt (by simp)) a

theorem IsPoleWindow.grade_higgs (ν : Fin 4) :
    Grade Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) 1 0 fun z => Φ z ν := by
  refine (Grade.sum Finset.univ fun c _ =>
    (Grade.field [] c le_rfl le_rfl).smul (h.coframe c ν)).congr fun z hz => ?_
  simp only [covIter, frameComp, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm, Finset.sum_eq_single ν]
  · rw [← Finset.sum_smul, show ∑ c, e z c ν * (e z)⁻¹ ν c = ((e z)⁻¹ * e z) ν ν from by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _, h.inv_mul hz.1]
    simp
  · intro μ _ hμ
    rw [← Finset.sum_smul, show ∑ c, e z c ν * (e z)⁻¹ μ c = ((e z)⁻¹ * e z) μ ν from by
        rw [Matrix.mul_apply]; exact Finset.sum_congr rfl fun c _ => mul_comm _ _, h.inv_mul hz.1]
    simp [hμ]
  · simp

theorem IsPoleWindow.grade_frameDiff (a b : Fin 4) :
    Grade Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) 2 1 (frameDiff e A Φ a b) := by
  refine (((Grade.field [a] b le_rfl le_rfl).sub (Grade.field [b] a le_rfl le_rfl)).sub
    (Grade.sum Finset.univ fun ν _ => ((h.grade_higgs ν).mono one_le_two zero_le_one).smul
      (c := frameBracket (fun w => (e w)⁻¹) a b ν)
      ((contDiffOn_frameDeriv h.isOpen h.contDiffOn_inv (h.contDiffOn_inv ν b) a).sub
        (contDiffOn_frameDeriv h.isOpen h.contDiffOn_inv (h.contDiffOn_inv ν a) b)))).congr
    fun z hz => ?_
  simp only [covIter, h.covDeriv_frameComp hz, frameDiff, frameBracket, pullTwo,
    Matrix.transpose_apply, sub_smul, coordDiff, smul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f := fun ν μ => ((e z)⁻¹ μ a * (e z)⁻¹ ν b) • _)]
  simp only [mul_comm ((e z)⁻¹ _ b)]
  abel

theorem IsPoleWindow.grade_frameCurv (a b : Fin 4) :
    Grade Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) 2 1 (frameCurv e A a b) := by
  have hb : Grade Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) 2 1 fun z =>
      frameComp e Φ z a * frameComp e Φ z b - frameComp e Φ z b * frameComp e Φ z a :=
    (Grade.field [] a le_rfl le_rfl).bracket (Grade.field [] b le_rfl le_rfl) le_rfl zero_le_one
      zero_le_one
  refine (hb.sub ((Grade.sum Finset.univ fun γ _ => Grade.sum Finset.univ fun δ _ =>
    Grade.sum Finset.univ fun κ _ => Grade.sum Finset.univ fun l _ =>
      (h.grade_frameDiff κ l).constSmul (leviCivita ![a, b, γ, δ] *
        (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ γ κ * (1 : Matrix (Fin 4) (Fin 4) ℝ)⁻¹ δ l)).constSmul
    (Real.sqrt (1 : Matrix (Fin 4) (Fin 4) ℝ).det / 2))).congr fun z hz => ?_
  rw [eq_comm, ← sub_eq_zero]
  refine Eq.trans ?_ (h.frameCurv_add_star hz a b)
  simp only [starTwo]
  abel

/-- The cyclic sum of the derivatives of the curvature. -/
theorem IsPoleWindow.grade_cyclic (a b c : Fin 4) :
    Grade Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) 3 1 fun z =>
      covDeriv (fun w => (e w)⁻¹) (frameComp e A) a (frameCurv e A b c) z +
        covDeriv (fun w => (e w)⁻¹) (frameComp e A) b (frameCurv e A c a) z +
        covDeriv (fun w => (e w)⁻¹) (frameComp e A) c (frameCurv e A a b) z := by
  have hO := h.isOpen.inter isOpen_upperPart
  have hF : ∀ μ ν, Grade Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) 2 1
      (coordCurv A μ ν) := fun μ ν => by
    refine (Grade.sum Finset.univ fun κ _ => Grade.sum Finset.univ fun l _ =>
      (h.grade_frameCurv κ l).smul ((h.coframe κ μ).mul (h.coframe l ν))).congr fun z hz => ?_
    show pullTwo (e z)ᵀ (pullTwo ((e z)⁻¹)ᵀ fun μ ν => coordCurv A μ ν z) μ ν = _
    rw [pullTwo_eq_pairAct, pullTwo_eq_pairAct, ← pairAct_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.transpose_mul, h.inv_mul hz.1, Matrix.transpose_one, Matrix.one_kronecker_one]
    simp [pairAct, Matrix.one_apply]
  have first : ∀ a b c, Grade Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) 3 1 fun z =>
      ∑ p : Fin 4 × Fin 4,
        frameDeriv (fun w => (e w)⁻¹) a (fun w => (e w)⁻¹ p.1 b * (e w)⁻¹ p.2 c) z •
          coordCurv A p.1 p.2 z := fun a b c =>
    Grade.sum Finset.univ fun p _ => ((hF p.1 p.2).mono (Nat.le_succ 2) le_rfl).smul
      (contDiffOn_frameDeriv h.isOpen h.contDiffOn_inv
        ((h.contDiffOn_inv p.1 b).mul (h.contDiffOn_inv p.2 c)) a)
  refine (((first a b c).add (first b c a)).add (first c a b)).congr fun z hz => ?_
  have hd : ∀ μ ν, DifferentiableAt ℝ (coordCurv A μ ν) z := fun μ ν =>
    ((contDiffOn_coordCurv hO h.connection μ ν).contDiffAt (hO.mem_nhds hz)).differentiableAt
      (by simp)
  have hc : ∀ μ d, DifferentiableAt ℝ (fun w => (e w)⁻¹ μ d) z := fun μ d =>
    ((h.contDiffOn_inv μ d).contDiffAt (h.isOpen.mem_nhds hz.1)).differentiableAt (by simp)
  set T : Fin 4 → Fin 4 → Fin 4 → 𝔸 := fun a b c => ∑ p : Fin 4 × Fin 4, ∑ μ,
    ((e z)⁻¹ μ a * ((e z)⁻¹ p.1 b * (e z)⁻¹ p.2 c)) •
      covDeriv coordFrame A μ (coordCurv A p.1 p.2) z with hT
  have key : ∀ a b c, covDeriv (fun w => (e w)⁻¹) (frameComp e A) a (frameCurv e A b c) z =
      ∑ p : Fin 4 × Fin 4,
        frameDeriv (fun w => (e w)⁻¹) a (fun w => (e w)⁻¹ p.1 b * (e w)⁻¹ p.2 c) z •
          coordCurv A p.1 p.2 z + T a b c := fun a b c => by
    have e1 : frameCurv e A b c = fun w => ∑ p : Fin 4 × Fin 4,
        ((e w)⁻¹ p.1 b * (e w)⁻¹ p.2 c) • coordCurv A p.1 p.2 w := funext fun w => by
      simp only [frameCurv, pullTwo, Matrix.transpose_apply]
      exact (Fintype.sum_prod_type' _).symm
    rw [e1]
    exact covDeriv_sum_smul (E := fun w => (e w)⁻¹) (A := A)
      (c := fun p : Fin 4 × Fin 4 => fun w => (e w)⁻¹ p.1 b * (e w)⁻¹ p.2 c)
      (f := fun p : Fin 4 × Fin 4 => coordCurv A p.1 p.2)
      (fun p => (hc p.1 b).fun_mul (hc p.2 c)) (fun p => hd p.1 p.2) a
  have hzero : T a b c + T b c a + T c a b = 0 := by
    have flat : ∀ a b c, T a b c = ∑ x : Fin 4 × Fin 4 × Fin 4,
        ((e z)⁻¹ x.1 a * ((e z)⁻¹ x.2.1 b * (e z)⁻¹ x.2.2 c)) •
          covDeriv coordFrame A x.1 (coordCurv A x.2.1 x.2.2) z := fun a b c => by
      simp only [hT, Fintype.sum_prod_type]
      rw [Finset.sum_comm_cycle]
    let σ : Fin 4 × Fin 4 × Fin 4 ≃ Fin 4 × Fin 4 × Fin 4 :=
      { toFun := fun x => (x.2.1, x.2.2, x.1)
        invFun := fun x => (x.2.2, x.1, x.2.1)
        left_inv := fun x => rfl
        right_inv := fun x => rfl }
    rw [flat, flat b c a, flat c a b, ← Equiv.sum_comp σ fun x =>
        ((e z)⁻¹ x.1 b * ((e z)⁻¹ x.2.1 c * (e z)⁻¹ x.2.2 a)) • _,
      ← Equiv.sum_comp (σ.trans σ) fun x =>
        ((e z)⁻¹ x.1 c * ((e z)⁻¹ x.2.1 a * (e z)⁻¹ x.2.2 b)) • _,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun x _ => ?_
    simp only [σ, Equiv.coe_fn_mk, Equiv.trans_apply]
    rw [show (e z)⁻¹ x.2.1 b * ((e z)⁻¹ x.2.2 c * (e z)⁻¹ x.1 a) =
        (e z)⁻¹ x.1 a * ((e z)⁻¹ x.2.1 b * (e z)⁻¹ x.2.2 c) by ring,
      show (e z)⁻¹ x.2.2 c * ((e z)⁻¹ x.1 a * (e z)⁻¹ x.2.1 b) =
        (e z)⁻¹ x.1 a * ((e z)⁻¹ x.2.1 b * (e z)⁻¹ x.2.2 c) by ring,
      ← smul_add, ← smul_add, coordCurv_bianchi hO h.connection hz, smul_zero]
  rw [key, key, key]
  refine (add_zero _).symm.trans ?_
  rw [← hzero]
  abel_nf
  simp only [add_assoc]

/-- The divergence of the Higgs field. -/
theorem IsPoleWindow.grade_divergence :
    Grade Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) 1 0 fun z =>
      ∑ a, covDeriv (fun w => (e w)⁻¹) (frameComp e A) a (fun w => frameComp e Φ w a) z := by
  have hg : ∀ μ ν, ContDiffOn ℝ ∞
      (fun z => Real.sqrt ((e z)ᵀ * e z).det * ((e z)ᵀ * e z)⁻¹ μ ν) Ω := fun μ ν => by
    have hdet := contDiffOn_det h.coframe
    refine (hdet.mul (ContDiffOn.sum (s := Finset.univ) fun a _ =>
      (h.contDiffOn_inv μ a).mul (h.contDiffOn_inv ν a))).congr fun z hz => ?_
    rw [Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self (h.det_pos z hz).le,
      Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_apply]
    rfl
  have hc : ∀ ν, ContDiffOn ℝ ∞
      (fun z => divCoeff (fun w => (e w)ᵀ * e w) Ω z ν) Ω := fun ν => by
    have hs : ContDiffOn ℝ ∞ (fun z => (Real.sqrt ((e z)ᵀ * e z).det)⁻¹) Ω := by
      refine (ContDiffOn.inv ?_ fun z hz => (h.det_pos z hz).ne').congr fun z hz => ?_
      · exact contDiffOn_det h.coframe
      · rw [Matrix.det_mul, Matrix.det_transpose, Real.sqrt_mul_self (h.det_pos z hz).le]
        rfl
    exact hs.mul (ContDiffOn.sum fun μ _ =>
      ((hg μ ν).fderivWithin h.isOpen.uniqueDiffOn le_rfl).clm_apply contDiffOn_const)
  refine (Grade.sum Finset.univ fun ν _ => (h.grade_higgs ν).smul
    ((ContDiffOn.sum (s := Finset.univ) fun a _ => contDiffOn_frameDeriv h.isOpen h.contDiffOn_inv
      (h.contDiffOn_inv ν a) a).sub (hc ν))).congr fun z hz => ?_
  have hd : ∑ ν, divCoeff (fun w => (e w)ᵀ * e w) Ω z ν • Φ z ν +
      ∑ μ, ∑ ν, ((e z)ᵀ * e z)⁻¹ μ ν • covDeriv coordFrame A μ (fun w => Φ w ν) z = 0 := by
    refine Eq.trans ?_ (congrArg Prod.snd (h.equations z hz))
    simp only [jetEquations, divergence, jet, covDeriv, frameDeriv_coordFrame]
  simp only [h.covDeriv_frameComp hz, Finset.sum_add_distrib, sub_smul, Finset.sum_sub_distrib,
    Finset.sum_smul]
  rw [sub_eq_add_neg, Finset.sum_comm]
  refine congrArg (_ + ·) (neg_eq_of_add_eq_zero_right (Eq.trans (congrArg (_ + ·) ?_) hd))
  conv_rhs => rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.sum_smul, Matrix.mul_inv_rev, ← Matrix.transpose_nonsing_inv, Matrix.mul_apply]
  rfl

/-- **Windows give interior systems.** -/
theorem IsPoleWindow.isInteriorSystem :
    IsInteriorSystem Ω (fun w => (e w)⁻¹) (frameComp e A) (frameComp e Φ) := by
  have hO := h.isOpen.inter isOpen_upperPart
  set E : Coord → Matrix (Fin 4) (Fin 4) ℝ := fun w => (e w)⁻¹ with hE
  set A₀ := frameComp e A with hA₀
  set Φ₀ := frameComp e Φ with hΦ₀
  have hEs : ∀ μ a, ContDiffOn ℝ ∞ (fun z => E z μ a) Ω := h.contDiffOn_inv
  have hEd : ∀ z ∈ Ω, (E z).det ≠ 0 := fun z hz => (h.det_inv_pos hz).ne'
  have hcomm : ∀ a b, ∀ f : Coord → 𝔸, ContDiffOn ℝ ∞ f (Ω ∩ upperPart) → ∀ z ∈ Ω ∩ upperPart,
      covDeriv E A₀ a (covDeriv E A₀ b f) z = covDeriv E A₀ b (covDeriv E A₀ a f) z +
        (∑ c, structureConst E a b c z • covDeriv E A₀ c f z +
          (frameCurv e A a b z * f z - f z * frameCurv e A a b z)) := fun a b f hf z hz =>
    sub_eq_iff_eq_add'.1 (covDeriv_covDeriv_sub hO h.connection
      (fun μ a => (hEs μ a).mono inter_subset_left) (fun w hw => hEd w hw.1) hf hz a b)
  have hfd : IsFrameData Ω E A₀ Φ₀ :=
    ⟨h.isOpen, hEs, h.contDiffOn_frameComp_connection, h.contDiffOn_frameComp_higgs⟩
  refine ⟨hfd, fun a b => ⟨_, _, fun c => contDiffOn_structureConst h.isOpen hEs hEd a b c,
      h.grade_frameCurv a b, hcomm a b⟩, fun b => ?_⟩
  -- the bracket of two components and their exterior derivative
  set Q : Fin 4 → Fin 4 → Coord → 𝔸 := fun c d z =>
    Φ₀ z c * Φ₀ z d - Φ₀ z d * Φ₀ z c - frameCurv e A c d z with hQ
  have hcyc : ∀ a b c, Grade Ω E A₀ Φ₀ 3 1 fun z =>
      covDeriv E A₀ a (Q b c) z + covDeriv E A₀ b (Q c a) z + covDeriv E A₀ c (Q a b) z := by
    intro a b c
    have hbr : ∀ c d, Grade Ω E A₀ Φ₀ 2 0 fun z => Φ₀ z c * Φ₀ z d - Φ₀ z d * Φ₀ z c :=
      fun c d => (Grade.field [] c le_rfl le_rfl).bracket (Grade.field [] d le_rfl le_rfl) le_rfl
        le_rfl le_rfl
    have hdb : ∀ c d a, Grade Ω E A₀ Φ₀ 3 1
        (covDeriv E A₀ a fun z => Φ₀ z c * Φ₀ z d - Φ₀ z d * Φ₀ z c) := fun c d a => by
      have hd : ∀ b, ∀ z ∈ Ω ∩ upperPart, DifferentiableAt ℝ (fun w => Φ₀ w b) z := fun b z hz =>
        ((h.contDiffOn_frameComp_higgs b).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      refine (((Grade.field [a] c le_rfl le_rfl).bracket (Grade.field [] d le_rfl le_rfl)
        le_rfl le_rfl zero_le_one).add ((Grade.field [] c le_rfl le_rfl).bracket
          (Grade.field [a] d le_rfl le_rfl) le_rfl zero_le_one le_rfl)).congr fun z hz => ?_
      simp only [covIter]
      rw [show (fun z => Φ₀ z c * Φ₀ z d - Φ₀ z d * Φ₀ z c) =
        fun z => Φ₀ z c * Φ₀ z d + (-1 : ℝ) • (Φ₀ z d * Φ₀ z c) from
          funext fun z => by simp [sub_eq_add_neg],
        covDeriv_add ((hd c z hz).fun_mul (hd d z hz))
          ((differentiableAt_const (-1 : ℝ)).fun_smul ((hd d z hz).fun_mul (hd c z hz))),
        covDeriv_smul (differentiableAt_const (-1 : ℝ)) ((hd d z hz).fun_mul (hd c z hz)),
        covDeriv_mul (hd c z hz) (hd d z hz), covDeriv_mul (hd d z hz) (hd c z hz)]
      simp [frameDeriv]
      abel
    refine ((((hdb b c a).add (hdb c a b)).add (hdb a b c)).sub (h.grade_cyclic a b c)).congr
      fun z hz => ?_
    have hd : ∀ c d, DifferentiableAt ℝ (fun w => Φ₀ w c * Φ₀ w d - Φ₀ w d * Φ₀ w c) z ∧
        DifferentiableAt ℝ (frameCurv e A c d) z := fun c d => by
      have hd : ∀ b, DifferentiableAt ℝ (fun w => Φ₀ w b) z := fun b =>
        ((h.contDiffOn_frameComp_higgs b).contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
      refine ⟨((hd c).fun_mul (hd d)).fun_sub ((hd d).fun_mul (hd c)), ?_⟩
      unfold frameCurv
      simp only [pullTwo, Matrix.transpose_apply]
      exact DifferentiableAt.fun_sum fun κ _ => DifferentiableAt.fun_sum fun l _ =>
        DifferentiableAt.fun_smul
          ((((hEs κ c).contDiffAt (h.isOpen.mem_nhds hz.1)).differentiableAt (by simp)).fun_mul
            (((hEs l d).contDiffAt (h.isOpen.mem_nhds hz.1)).differentiableAt (by simp)))
          (((contDiffOn_coordCurv hO h.connection κ l).contDiffAt
            (hO.mem_nhds hz)).differentiableAt (by simp))
    have hsub : ∀ a c d, covDeriv E A₀ a (Q c d) z =
        covDeriv E A₀ a (fun w => Φ₀ w c * Φ₀ w d - Φ₀ w d * Φ₀ w c) z -
          covDeriv E A₀ a (frameCurv e A c d) z := fun a c d => by
      simp only [covDeriv, frameDeriv, hQ, fderiv_fun_sub (hd c d).1 (hd c d).2, sub_apply,
        mul_sub, sub_mul]
      abel
    simp only [hsub, ← hA₀, ← hE]
    abel
  have hN : ∀ a b, Grade Ω E A₀ Φ₀ 2 0 fun z => ∑ ν, frameBracket E a b ν z • Φ z ν := fun a b =>
    Grade.sum Finset.univ fun ν _ => ((h.grade_higgs ν).mono one_le_two le_rfl).smul
      ((contDiffOn_frameDeriv h.isOpen hEs (hEs ν b) a).sub
        (contDiffOn_frameDeriv h.isOpen hEs (hEs ν a) b))
  have hdiff : ∀ a b, EqOn (covDeriv E A₀ a fun w => Φ₀ w b)
      (fun z => covDeriv E A₀ b (fun w => Φ₀ w a) z +
        (frameDiff e A Φ a b z + ∑ ν, frameBracket E a b ν z • Φ z ν)) (Ω ∩ upperPart) := by
    intro a b z hz
    simp only [hE, hA₀, hΦ₀, h.covDeriv_frameComp hz, frameDiff, frameBracket, pullTwo,
      Matrix.transpose_apply, sub_smul, coordDiff, smul_sub, Finset.sum_sub_distrib]
    rw [Finset.sum_comm (f := fun ν μ => ((e z)⁻¹ μ a * (e z)⁻¹ ν b) • _)]
    simp only [mul_comm ((e z)⁻¹ _ b)]
    abel
  -- the divergence of the exterior derivative
  have hstar : ∀ z ∈ Ω ∩ upperPart, frameDiff e A Φ 1 2 z = Q 0 3 z ∧
      frameDiff e A Φ 2 0 z = Q 1 3 z ∧ frameDiff e A Φ 0 1 z = Q 2 3 z ∧
      frameDiff e A Φ 0 3 z = Q 1 2 z ∧ frameDiff e A Φ 1 3 z = Q 2 0 z ∧
      frameDiff e A Φ 2 3 z = Q 0 1 z := fun z hz => by
    have hskew : ∀ c d, (fun c d => frameDiff e A Φ c d z) d c =
        -(fun c d => frameDiff e A Φ c d z) c d := fun c d => frameDiff_swap c d z
    have hv := starTwo_one_values hskew
    have hQe : ∀ c d, starTwo 1 (fun c d => frameDiff e A Φ c d z) c d = Q c d z := fun c d => by
      have he := h.frameCurv_add_star hz c d
      rw [add_eq_zero_iff_eq_neg'] at he
      rw [he, hQ, neg_sub]
    rw [hQe, hQe, hQe, hQe, hQe, hQe] at hv
    exact ⟨hv.1.symm, hv.2.1.symm, hv.2.2.1.symm, hv.2.2.2.1.symm, hv.2.2.2.2.1.symm,
      hv.2.2.2.2.2.symm⟩
  have hW : Grade Ω E A₀ Φ₀ 3 1 fun z => ∑ a, covDeriv E A₀ a (frameDiff e A Φ a b) z := by
    have hneg : ∀ {f g : Coord → 𝔸}, EqOn f (fun z => -g z) (Ω ∩ upperPart) →
        ∀ a, ∀ z ∈ Ω ∩ upperPart, covDeriv E A₀ a f z = -covDeriv E A₀ a g z := fun hfg a z hz => by
      rw [covDeriv_congr hO hfg a hz]
      simp [covDeriv, frameDeriv, fderiv_fun_neg]
      abel
    have hzero : ∀ a c, ∀ z ∈ Ω ∩ upperPart, covDeriv E A₀ a (frameDiff e A Φ c c) z = 0 :=
      fun a c z hz => by
        have h2 : frameDiff e A Φ c c = fun _ => 0 := funext fun w => by
          have h1 := frameDiff_swap (e := e) (A := A) (Φ := Φ) c c w
          have h2 : (2 : ℝ) • frameDiff e A Φ c c w = 0 := by
            rw [two_smul]; exact eq_neg_iff_add_eq_zero.1 h1
          exact (smul_eq_zero.1 h2).resolve_left two_ne_zero
        simp [h2, covDeriv, frameDeriv]
    fin_cases b
    · refine ((hcyc 1 2 3).constSmul (-1)).congr fun z hz => ?_
      simp only [Fin.sum_univ_four, Fin.zero_eta, Fin.isValue]
      rw [hzero 0 0 z hz, hneg (f := frameDiff e A Φ 1 0) (g := Q 2 3)
          (fun w hw => by rw [frameDiff_swap 0 1 w, (hstar w hw).2.2.1]) 1 z hz,
        covDeriv_congr hO (fun w hw => (hstar w hw).2.1) 2 hz,
        hneg (f := frameDiff e A Φ 3 0) (g := Q 1 2)
          (fun w hw => by rw [frameDiff_swap 0 3 w, (hstar w hw).2.2.2.1]) 3 z hz,
        hneg (f := Q 3 1) (g := Q 1 3)
          (fun w hw => by simp only [hQ]; rw [frameCurv_swap 1 3 w]; abel) 2 z hz]
      simp
    · refine (hcyc 0 2 3).congr fun z hz => ?_
      simp only [Fin.sum_univ_four, Fin.mk_one, Fin.isValue]
      rw [hzero 1 1 z hz, covDeriv_congr hO (fun w hw => (hstar w hw).2.2.1) 0 hz,
        hneg (f := frameDiff e A Φ 2 1) (g := Q 0 3)
          (fun w hw => by rw [frameDiff_swap 1 2 w, (hstar w hw).1]) 2 z hz,
        hneg (f := frameDiff e A Φ 3 1) (g := Q 2 0)
          (fun w hw => by rw [frameDiff_swap 1 3 w, (hstar w hw).2.2.2.2.1]) 3 z hz,
        hneg (f := Q 3 0) (g := Q 0 3)
          (fun w hw => by simp only [hQ]; rw [frameCurv_swap 0 3 w]; abel) 2 z hz,
        hneg (f := Q 0 2) (g := Q 2 0)
          (fun w hw => by simp only [hQ]; rw [frameCurv_swap 2 0 w]; abel) 3 z hz]
      simp
    · refine ((hcyc 0 1 3).constSmul (-1)).congr fun z hz => ?_
      simp only [Fin.sum_univ_four, Fin.reduceFinMk, Fin.isValue]
      rw [hzero 2 2 z hz, hneg (f := frameDiff e A Φ 0 2) (g := Q 1 3)
          (fun w hw => by rw [frameDiff_swap 2 0 w, (hstar w hw).2.1]) 0 z hz,
        covDeriv_congr hO (fun w hw => (hstar w hw).1) 1 hz,
        hneg (f := frameDiff e A Φ 3 2) (g := Q 0 1)
          (fun w hw => by rw [frameDiff_swap 2 3 w, (hstar w hw).2.2.2.2.2]) 3 z hz,
        hneg (f := Q 3 0) (g := Q 0 3)
          (fun w hw => by simp only [hQ]; rw [frameCurv_swap 0 3 w]; abel) 1 z hz]
      simp
    · refine (hcyc 0 1 2).congr fun z hz => ?_
      simp only [Fin.sum_univ_four, Fin.reduceFinMk, Fin.isValue]
      rw [hzero 3 3 z hz, covDeriv_congr hO (fun w hw => (hstar w hw).2.2.2.1) 0 hz,
        covDeriv_congr hO (fun w hw => (hstar w hw).2.2.2.2.1) 1 hz,
        covDeriv_congr hO (fun w hw => (hstar w hw).2.2.2.2.2) 2 hz, add_zero]
  have hS := h.grade_divergence
  refine (((Grade.sum Finset.univ fun a _ =>
      (Grade.covDeriv hfd (hN a b) a).mono le_rfl le_rfl).add hW).add
      (((Grade.covDeriv hfd hS b).mono (Nat.le_succ 2) le_rfl).add
        (Grade.sum Finset.univ fun a _ =>
          (Grade.sum Finset.univ fun c _ =>
            ((Grade.field [c] a le_rfl le_rfl).mono (Nat.le_succ 2) le_rfl).smul
              (contDiffOn_structureConst h.isOpen hEs hEd a b c)).add
            ((h.grade_frameCurv a b).bracket (Grade.field [] a le_rfl le_rfl) le_rfl le_rfl
              zero_le_one)))).congr fun z hz => ?_
  have hd : ∀ {g : Coord → 𝔸}, ContDiffOn ℝ ∞ g (Ω ∩ upperPart) → DifferentiableAt ℝ g z :=
    fun hg => (hg.contDiffAt (hO.mem_nhds hz)).differentiableAt (by simp)
  have hD : ∀ a c, ContDiffOn ℝ ∞ (covDeriv E A₀ c fun w => Φ₀ w a) (Ω ∩ upperPart) := fun a c =>
    (Grade.field [c] a le_rfl le_rfl).contDiffOn hfd
  show _ = ∑ a, covDeriv E A₀ a (covDeriv E A₀ a fun w => Φ₀ w b) z
  have hdd : ∀ a, covDeriv E A₀ a (covDeriv E A₀ a fun w => Φ₀ w b) z =
      covDeriv E A₀ b (covDeriv E A₀ a fun w => Φ₀ w a) z +
        (∑ c, structureConst E a b c z • covDeriv E A₀ c (fun w => Φ₀ w a) z +
          (frameCurv e A a b z * Φ₀ z a - Φ₀ z a * frameCurv e A a b z)) +
        (covDeriv E A₀ a (frameDiff e A Φ a b) z +
          covDeriv E A₀ a (fun w => ∑ ν, frameBracket E a b ν w • Φ w ν) z) := fun a => by
    have h1 := hd ((h.grade_frameDiff a b).contDiffOn hfd)
    have h2 := hd ((hN a b).contDiffOn hfd)
    rw [covDeriv_congr hO (hdiff a b) a hz, covDeriv_add (hd (hD a b)) (h1.fun_add h2),
      covDeriv_add h1 h2, hcomm a b _ (h.contDiffOn_frameComp_higgs a) z hz]
  simp only [hdd, Finset.sum_add_distrib]
  rw [covDeriv_sum Finset.univ fun a _ => hd (hD a a)]
  simp only [covIter]
  abel

end KapustinWitten.StatementNotions

end
