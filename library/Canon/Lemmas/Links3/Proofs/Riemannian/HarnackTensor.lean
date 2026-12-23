import Canon.Lemmas.Links3.Proofs.Riemannian.RicciDerivative
import Canon.Lemmas.Links3.Riemannian.IndexNotation
import Canon.Lemmas.Riemannian.Surgery.Harnack.TensorBounds
import Canon.Published3.Riemannian.Harnack

/-!
# Hamilton's Harnack tensors

The proof of Hamilton's matrix Harnack inequality uses the tensors `P` and `M` in two forms: in
index notation, and in terms of Levi-Civita data over the functions of a Ricci flow. Both forms are
equal to the official tensors, times the power of `t` with which they stand in the tensor on
space-time.
-/

open Riemannian Riemannian.Coord TensorCalc

namespace Published3.Links.HarnackTensor

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- **The tensor `P`** of Levi-Civita data, times the function `τ`. -/
theorem harnackP_eq {A : Type*} [CommRing A] [Algebra ℝ A] {C : LeviCivita (Fin n) A}
    {φ : U → A →ₐ[ℝ] ℝ} (h : LeviCivitaData.IsRealised C g U φ) (τ : A) (y : U) (j k l : Fin n) :
    φ y (C.harnackP τ j k l) = φ y τ * Published3.Riemannian.harnackP g ![l, k, j] y := by
  rw [LeviCivita.harnackP, C.ricDeriv_symm l j k, C.ricDeriv_symm k j l, map_mul, map_sub,
    LeviCivitaData.ricDeriv_eq h, LeviCivitaData.ricDeriv_eq h]
  rfl

/-- **The tensor `P`** in index notation. -/
theorem ricciCurl_eq (hg : IsMetricOn g U) (hy : y ∈ U) (j k l : Fin n) :
    ricciCurl g j k l y = Published3.Riemannian.harnackP g ![l, k, j] y := by
  obtain ⟨C, h⟩ := LeviCivitaData.exists_isRealised hg
  have h1 := harnackP_eq h 1 ⟨y, hy⟩ j k l
  rw [map_one, one_mul, LeviCivita.harnackP, one_mul, map_sub, LeviCivitaData.ricDeriv_eq h,
    LeviCivitaData.ricDeriv_eq h] at h1
  exact h1

/-- The action of the curvature tensor on the Ricci tensor is symmetric. -/
theorem riemRic_symm (hg : IsMetricOn g U) (hy : y ∈ U) (j k : Fin n) :
    riemRic g j k y = riemRic g k j y := by
  set L : Fin n → Fin n → Matrix (Fin n) (Fin n) ℝ := fun j k => Matrix.of fun i b =>
    ∑ m, riem g i j k m y * gram g y m b with hL
  set H : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun a b => ginv g a b y with hH
  set A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun m l => ric g m l y with hA
  have h : ∀ j k, riemRic g j k y = (L j k * (H * A * H)).trace := fun j k => by
    have h1 : ∀ i m, (L j k * H) i m = riem g i j k m y := fun i m =>
      (riem_eq_sum_lowered hg hy i j k m).symm
    rw [show L j k * (H * A * H) = L j k * H * A * H by simp only [Matrix.mul_assoc], Matrix.trace]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Matrix.mul_apply, mul_comm]
    exact congrArg₂ (· * ·) (Finset.sum_congr rfl fun m _ => by rw [h1]; rfl)
      (ginv_symm hg y i l)
  have hLt : L k j = (L j k).transpose := by
    ext i b
    simp only [hL, Matrix.of_apply, Matrix.transpose_apply]
    rw [sum_riem_gram_pair hg hy, sum_riem_gram_swap hg hy, neg_eq_iff_eq_neg,
      ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun m _ => by rw [riem_swap g j b k m y, neg_mul]
  have hs : (H * A * H).transpose = H * A * H := by
    have hA' : A.transpose = A := by
      ext a b
      exact ric_symm hg hy b a
    have hH' : H.transpose = H := by
      ext a b
      exact ginv_symm hg y b a
    rw [Matrix.transpose_mul, Matrix.transpose_mul, hA', hH', Matrix.mul_assoc]
  rw [h, h, hLt, ← Matrix.trace_transpose, Matrix.transpose_mul, hs, Matrix.trace_mul_comm]

/-- **The tensor `M`** in index notation, times `t ^ 2`, on a Ricci flow. -/
theorem harnackTimeBlock_eq {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
    (hG : IsFlowOn G I U) (hI : I.OrdConnected) (hI' : I.Nontrivial) {t : ℝ} (ht : t ∈ I)
    (hy : y ∈ U) (i j : Fin n) :
    harnackTimeBlock G I t i j y = t ^ 2 * Published3.Riemannian.harnackM (G t) t ![i, j] y := by
  have hg := hG.isMetricOn t
  have hs : Published3.Riemannian.scalarCurvature (G t) =ᶠ[nhds y] scal (G t) :=
    Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz =>
      Published3.Riemannian.IndexNotation.scalarCurvature_eq_scal hg hz
  have hh : Published3.Riemannian.hessian (G t) (Published3.Riemannian.scalarCurvature (G t)) y
      (EuclideanSpace.single i 1) (EuclideanSpace.single j 1) = hess (G t) (scal (G t)) i j y := by
    rw [← Published3.Riemannian.IndexNotation.hessian_eq_hess (((contDiffOn_scal hg).contDiffAt
      (hg.isOpen.mem_nhds hy)).of_le (WithTop.coe_le_coe.2 le_top)),
      Published3.Riemannian.hessian, Published3.Riemannian.hessian, hs.fderiv_eq,
      hs.fderiv.fderiv_eq]
  have hM : Published3.Riemannian.harnackM (G t) t ![i, j] y =
      lap2 (G t) (ric (G t)) i j y - hess (G t) (scal (G t)) i j y / 2 + 2 * riemRic (G t) i j y -
        ricSq (G t) i j y + ric (G t) i j y / (2 * t) := by
    rw [Published3.Riemannian.harnackM, congrFun
      (Published3.Riemannian.IndexNotation.roughLaplacian_eq_lap2 _ i j) y]
    exact congrArg (fun x => lap2 (G t) (ric (G t)) i j y - x / 2 + _ - _ + _) hh
  rw [Riemannian.Coord.harnackTimeBlock_eq hG hI hI' ht hy, hM, riemRic_symm hg hy j i]
  rcases eq_or_ne t 0 with rfl | h0
  · simp
  · field_simp
    ring

/-- **The tensor on space-time** in index notation, on a Ricci flow. -/
theorem harnack_eq {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ}
    (hG : IsFlowOn G I U) (hI : I.OrdConnected) (hI' : I.Nontrivial) {t : ℝ} (ht : t ∈ I)
    (hy : y ∈ U) (a b c d : Option (Fin n)) :
    harnack G I t y a b c d = Published3.Riemannian.harnackTensor (G t) t y fun s =>
      (finSuccEquiv n).symm (![a, b, c, d] s) := by
  have hP := ricciCurl_eq (hG.isMetricOn t) hy
  have hM := harnackTimeBlock_eq hG hI hI' ht hy
  have hn (i j k : Fin n) : Published3.Riemannian.harnackP (G t) ![i, j, k] y =
      -Published3.Riemannian.harnackP (G t) ![j, i, k] y := by
    simp [Published3.Riemannian.harnackP]
  rcases a with _ | a <;> rcases b with _ | b <;> rcases c with _ | c <;> rcases d with _ | d <;>
    simp only [harnack, Published3.Riemannian.harnackTensor, hP, hM, Matrix.cons_val,
      Equiv.apply_symm_apply]
  · rw [hn, mul_neg]
  · rw [hn, mul_neg, neg_neg]
  · rw [hn, mul_neg]
  · rw [hn, mul_neg, neg_neg]
  · exact (apply_curvature_vec (G t) y a b c d).symm

/-- **The tensor `M`** of the Levi-Civita data of a Ricci flow, times `t ^ 2`. -/
theorem harnackM_eq (α : FlowData n) (p : α.dom) (i j : Fin n) :
    evalAt p (α.leviCivita.harnackM α.timeDeriv α.time i j) =
      p.1.1 ^ 2 * Published3.Riemannian.harnackM (α.G p.1.1) p.1.1 ![i, j] p.1.2 := by
  rw [FlowData.evalAt_harnackM,
    harnackTimeBlock_eq α.isFlowOn α.ordConnected α.nontrivial p.2.1 p.2.2]

/-- **The tensor on space-time** of the Levi-Civita data of a Ricci flow. -/
theorem harnackTensor_eq (α : FlowData n) (p : α.dom) (a b c d : Option (Fin n)) :
    evalAt p (α.leviCivita.harnackTensor α.timeDeriv α.time a b c d) =
      Published3.Riemannian.harnackTensor (α.G p.1.1) p.1.1 p.1.2 fun s =>
        (finSuccEquiv n).symm (![a, b, c, d] s) := by
  rw [FlowData.evalAt_harnackTensor,
    harnack_eq α.isFlowOn α.ordConnected α.nontrivial p.2.1 p.2.2]

end Published3.Links.HarnackTensor
