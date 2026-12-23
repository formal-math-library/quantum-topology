/-
Smooth changes of spinor frames that make a family of Clifford frames constant.
-/
import Canon.Lemmas.Manifold.SpincFour.Existence.Quaternion
import Canon.Lemmas.Manifold.SpincFour.Weitzenbock.FrameAlgebra
import Canon.Lemmas.Clifford.DimensionFour.SpinModel
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Gauges of Clifford frames

Two Clifford frames in dimension four are intertwined by their average, whose square is a scalar.
So a smooth family of Clifford frames is, near each point, turned into any fixed one by a smooth
pair of unitary matrices.
-/

open Matrix Manifold.SpincStructureFour.Existence
open scoped ContDiff Matrix Topology

noncomputable section

namespace Matrix.IsCliffordFrameFour

variable {F G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}

/-- A Clifford frame is the multiplication by an oriented orthonormal frame. -/
theorem isSpinFrame (hG : IsCliffordFrameFour G) : CliffordFour.IsSpinFrame G :=
  ⟨hG.conjTranspose_mul, fun hab => hG.rel.conjTranspose_mul_swap hab.symm, hG.volume⟩

/-- The square of the average of two frames is a nonnegative scalar, half its trace. -/
theorem conjTranspose_intertwiner_mul (hF : IsCliffordFrameFour F) (hG : IsCliffordFrameFour G)
    (D : Matrix (Fin 2) (Fin 2) ℂ) :
    (intertwiner F G D)ᴴ * intertwiner F G D =
      ((((intertwiner F G D)ᴴ * intertwiner F G D).trace.re / 2 : ℝ) : ℂ) • 1 := by
  set M := intertwiner F G D
  set X := Mᴴ * M
  have hU := hF.isQuaternionTriple
  have hV := hG.isQuaternionTriple
  have hskew : ∀ {P : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ}, IsCliffordFrameFour P → ∀ k : Fin 3,
      ((P 0)ᴴ * P k.succ)ᴴ = -((P 0)ᴴ * P k.succ) := fun {P} hP k => by
    rw [Matrix.conjTranspose_mul, conjTranspose_conjTranspose]
    exact hP.rel.conjTranspose_mul_swap (Fin.succ_ne_zero k).symm
  have h1 : ∀ k : Fin 3, (F 0)ᴴ * F k.succ * M = M * ((G 0)ᴴ * G k.succ) := fun k => by
    have h := quaternionTriple_intertwines hU hV ((F 0)ᴴ * D * G 0) k
    rwa [← intertwiner_eq hF hG] at h
  have h2 : ∀ k : Fin 3, X * ((G 0)ᴴ * G k.succ) = (G 0)ᴴ * G k.succ * X := fun k => by
    have h := congrArg Matrix.conjTranspose (h1 k)
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul M, hskew hF, hskew hG, Matrix.mul_neg,
      Matrix.neg_mul, neg_inj] at h
    rw [show X = Mᴴ * M from rfl, Matrix.mul_assoc, ← h1 k, ← Matrix.mul_assoc, h, Matrix.mul_assoc]
  have htr : X.trace = ((X.trace.re : ℝ) : ℂ) := by
    refine (Complex.conj_eq_iff_re.1 ?_).symm
    rw [starRingEnd_apply, ← trace_conjTranspose]
    simp [X, Matrix.conjTranspose_mul]
  have h3 : X - (X.trace / 2) • 1 = 0 := hV.eq_zero_of_commute (fun k => by
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, h2 k]) (by rw [trace_sub, trace_smul, trace_one]; simp)
  rw [sub_eq_zero] at h3
  conv_lhs => rw [h3, htr]
  push_cast
  rfl

/-- The average of two frames is not identically zero. -/
theorem exists_trace_intertwiner_pos (hF : IsCliffordFrameFour F) (hG : IsCliffordFrameFour G) :
    ∃ D, 0 < ((intertwiner F G D)ᴴ * intertwiner F G D).trace.re := by
  by_contra! h
  have hz : ∀ D, intertwiner F G D = 0 := fun D => by
    set M := intertwiner F G D with hM
    have h0 : (Mᴴ * M).trace.re ≤ 0 := h D
    have e : (Mᴴ * M).trace.re = ∑ s, ∑ r, Complex.normSq (M r s) := by
      simp [Matrix.trace, Matrix.mul_apply, Complex.normSq_apply]
    rw [e] at h0
    have hn : ∀ s ∈ Finset.univ, 0 ≤ ∑ r, Complex.normSq (M r s) := fun s _ =>
      Finset.sum_nonneg fun r _ => Complex.normSq_nonneg _
    ext r s
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg hn).1 (le_antisymm h0 (Finset.sum_nonneg hn)) s
      (Finset.mem_univ s)
    exact Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
      Complex.normSq_nonneg (M j s)).1 h1 r (Finset.mem_univ r))
  have h4 := sum_intertwiner_single hF hG
  simp [hz] at h4

end Matrix.IsCliffordFrameFour

namespace Manifold.SpincFour

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Products of smooth families of matrices are smooth. -/
theorem contDiffOn_mul_entries {l m n : Type*} [Fintype l] [Fintype m] [Fintype n] {t : Set E}
    {X : E → Matrix l m ℂ} {Y : E → Matrix m n ℂ}
    (hX : ContDiffOn ℝ ∞ (fun z r s => X z r s) t) (hY : ContDiffOn ℝ ∞ (fun z r s => Y z r s) t) :
    ContDiffOn ℝ ∞ (fun z r s => (X z * Y z) r s) t :=
  contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun s => by
    simp only [Matrix.mul_apply]
    exact ContDiffOn.sum fun k _ =>
      (contDiffOn_pi.1 (contDiffOn_pi.1 hX r) k).mul (contDiffOn_pi.1 (contDiffOn_pi.1 hY k) s)

/-- Adjoints of smooth families of matrices are smooth. -/
theorem contDiffOn_conjTranspose_entries {l m : Type*} [Fintype l] [Fintype m] {t : Set E}
    {X : E → Matrix l m ℂ} (hX : ContDiffOn ℝ ∞ (fun z r s => X z r s) t) :
    ContDiffOn ℝ ∞ (fun z r s => (X z)ᴴ r s) t :=
  contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun s =>
    Complex.conjCLE.contDiff.comp_contDiffOn (contDiffOn_pi.1 (contDiffOn_pi.1 hX s) r)

/-- **A smooth gauge.**  Near each point a smooth family of Clifford frames is carried to a fixed
one by smooth unitary changes of both spinor frames. -/
theorem exists_gauge {P : E → Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} {s : Set E} (hs : IsOpen s)
    (hP : ∀ a, ContDiffOn ℝ ∞ (fun z r q => P z a r q) s)
    (hcl : ∀ z ∈ s, IsCliffordFrameFour (P z)) {z₀ : E} (hz₀ : z₀ ∈ s)
    {G : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ} (hG : IsCliffordFrameFour G) :
    ∃ (t : Set E) (U V : E → Matrix (Fin 2) (Fin 2) ℂ), IsOpen t ∧ z₀ ∈ t ∧ t ⊆ s ∧
      ContDiffOn ℝ ∞ (fun z r q => U z r q) t ∧ ContDiffOn ℝ ∞ (fun z r q => V z r q) t ∧
      ∀ z ∈ t, (U z)ᴴ * U z = 1 ∧ (V z)ᴴ * V z = 1 ∧ ∀ a, (V z)ᴴ * P z a * U z = G a := by
  obtain ⟨D, hD⟩ := (hcl z₀ hz₀).exists_trace_intertwiner_pos hG
  set N : E → Matrix (Fin 2) (Fin 2) ℂ := fun z => intertwiner (P z) G D
  set φ : E → ℝ := fun z => ((N z)ᴴ * N z).trace.re / 2
  have hN : ContDiffOn ℝ ∞ (fun z r q => N z r q) s := by
    refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun q => ?_
    simp only [N, intertwiner, Matrix.sum_apply]
    exact ContDiffOn.sum fun a _ => contDiffOn_pi.1 (contDiffOn_pi.1 (contDiffOn_mul_entries
      (contDiffOn_mul_entries (contDiffOn_conjTranspose_entries (hP a)) contDiffOn_const)
      contDiffOn_const) r) q
  have hφ : ContDiffOn ℝ ∞ φ s := by
    have h := contDiffOn_mul_entries (contDiffOn_conjTranspose_entries hN) hN
    refine ((Complex.reCLM.contDiff.comp_contDiffOn (ContDiffOn.sum (s := Finset.univ) fun r _ =>
      contDiffOn_pi.1 (contDiffOn_pi.1 h r) r)).div_const 2).congr fun z _ => ?_
    simp [φ, Matrix.trace]
  set t := s ∩ φ ⁻¹' Set.Ioi 0
  have ht : IsOpen t := hφ.continuousOn.isOpen_inter_preimage hs isOpen_Ioi
  set U : E → Matrix (Fin 2) (Fin 2) ℂ := fun z => (((√(φ z))⁻¹ : ℝ) : ℂ) • N z
  set V : E → Matrix (Fin 2) (Fin 2) ℂ := fun z => P z 0 * U z * (G 0)ᴴ
  have hU : ContDiffOn ℝ ∞ (fun z r q => U z r q) t := by
    refine contDiffOn_pi.2 fun r => contDiffOn_pi.2 fun q => ?_
    have hr : ContDiffOn ℝ ∞ (fun z => (√(φ z))⁻¹) t :=
      ((hφ.mono Set.inter_subset_left).sqrt fun z hz => (ne_of_gt hz.2)).inv
        fun z hz => (Real.sqrt_pos.2 hz.2).ne'
    exact ((Complex.ofRealCLM.contDiff.comp_contDiffOn hr).mul
      (contDiffOn_pi.1 (contDiffOn_pi.1 (hN.mono Set.inter_subset_left) r) q))
  refine ⟨t, U, V, ht, ⟨hz₀, half_pos hD⟩, Set.inter_subset_left, hU, ?_, fun z hz => ?_⟩
  · exact contDiffOn_mul_entries (contDiffOn_mul_entries
      ((hP 0).mono Set.inter_subset_left) hU) contDiffOn_const
  have hPz := hcl z hz.1
  have hφz : 0 < φ z := hz.2
  have h1 : (U z)ᴴ * U z = 1 := by
    have e := hPz.conjTranspose_intertwiner_mul hG D
    show ((((√(φ z))⁻¹ : ℝ) : ℂ) • intertwiner (P z) G D)ᴴ * ((((√(φ z))⁻¹ : ℝ) : ℂ) •
      intertwiner (P z) G D) = 1
    rw [conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul, e, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt hφz.le, show ((intertwiner (P z) G D)ᴴ * intertwiner (P z) G D).trace.re / 2
        = φ z from rfl, inv_mul_cancel₀ hφz.ne', Complex.ofReal_one, one_smul]
  have h2 : (V z)ᴴ * V z = 1 := by
    simp only [V, Matrix.conjTranspose_mul, conjTranspose_conjTranspose]
    calc G 0 * ((U z)ᴴ * (P z 0)ᴴ) * (P z 0 * U z * (G 0)ᴴ)
        = G 0 * ((U z)ᴴ * ((P z 0)ᴴ * P z 0) * U z) * (G 0)ᴴ := by noncomm_ring
      _ = 1 := by rw [hPz.conjTranspose_mul, Matrix.mul_one, h1, Matrix.mul_one, hG.mul_conjTranspose]
  refine ⟨h1, h2, fun a => ?_⟩
  have h3 : P z a * U z = V z * G a := by
    simp only [V, U, Matrix.mul_smul, Matrix.smul_mul]
    exact congrArg _ (intertwiner_intertwines hPz hG D a)
  rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, h2, Matrix.one_mul]

end Manifold.SpincFour
