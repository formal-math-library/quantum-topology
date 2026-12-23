/-
Bochner's formula in index notation.
-/
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules

/-!
# Bochner's formula in index notation

* `Riemannian.Coord.pd_gradInner_self`: `∂ᵢ |df|² = 2 (Hess f)_ij ∇ʲ f`.
* `Riemannian.Coord.sum_ginv_cov2_hess`: the divergence of the Hessian is `d Δf + Ric(∇f, ·)`.
* `Riemannian.Coord.bochner`: `Δ |df|² = 2 |Hess f|² + 2 ⟨df, dΔf⟩ + 2 Ric(df, df)`.
-/

open scoped ContDiff Topology

namespace Riemannian.Coord

variable {n : ℕ} {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
  {f : Space n → ℝ}

/-- The covariant derivative of the contraction of the Hessian with the differential. -/
theorem cov1_hess_contract (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U)
    (i l : Fin n) :
    cov1 g (fun a z => ∑ j, ∑ k, ginv g j k z * (hess g f a j z * pd k f z)) i l y =
      ∑ j, ∑ k, ginv g j k y *
        (cov2 g (hess g f) i l j y * pd k f y + hess g f l j y * hess g f i k y) := by
  have hdH : ∀ a b, DifferentiableAt ℝ (hess g f a b) y := fun a b =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_hess hg hf a b) hy
  have hdf : ∀ a, DifferentiableAt ℝ (pd a f) y := fun a =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen hf a) hy
  have hV : pd i (fun z => ∑ j, ∑ k, ginv g j k z * (hess g f l j z * pd k f z)) y =
      ∑ j, ∑ k, ginv g j k y * cov2 g (fun a b z => hess g f l a z * pd b f z) i j k y :=
    pd_sum_ginv_mul hg hy (S := fun a b z => hess g f l a z * pd b f z)
      (fun a b => (hdH l a).mul (hdf b)) i
  rw [show ∀ W : Fin n → Space n → ℝ,
    cov1 g W i l y = pd i (W l) y - ∑ m, gamma g m i l y * W m y from fun _ => rfl, hV]
  have e : ∑ m, gamma g m i l y * ∑ j, ∑ k, ginv g j k y * (hess g f m j y * pd k f y) =
      ∑ j, ∑ k, ginv g j k y * ((∑ m, gamma g m i l y * hess g f m j y) * pd k f y) := by
    simp only [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm, Finset.sum_congr rfl fun j _ => Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun m _ => by ring
  rw [e, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [cov2, fun a b => pd_mul (hdH l a) (hdf b) i]
  rw [show hess g f i k y = pd i (pd k f) y - ∑ m, gamma g m i k y * pd m f y from rfl]
  simp only [mul_add, mul_sub, sub_mul, Finset.mul_sum, Finset.sum_mul]
  ring_nf

/-- The derivative of the squared length of a differential, through the Hessian. -/
theorem pd_gradInner_self (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U)
    (i : Fin n) :
    pd i (gradInner g f f) y =
      2 * ∑ j, ∑ k, ginv g j k y * (hess g f i j y * pd k f y) := by
  have hd : ∀ j, DifferentiableAt ℝ (pd j f) y := fun j =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen hf j) hy
  have h : pd i (gradInner g f f) y =
      ∑ j, ∑ k, ginv g j k y * cov2 g (fun a b z => pd a f z * pd b f z) i j k y :=
    pd_sum_ginv_mul hg hy (S := fun a b z => pd a f z * pd b f z)
      (fun a b => (hd a).mul (hd b)) i
  rw [h]
  have hc : ∀ j k, cov2 g (fun a b z => pd a f z * pd b f z) i j k y =
      hess g f i j y * pd k f y + pd j f y * hess g f i k y := fun j k => by
    simp only [cov2, hess, cov1, fun a b => pd_mul (hd a) (hd b) i, sub_mul, mul_sub,
      Finset.sum_mul, Finset.mul_sum]
    ring_nf
  simp only [hc, mul_add, Finset.sum_add_distrib, two_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
    rw [ginv_symm hg y k j]; ring

/-- The divergence of the Hessian: the differential of the Laplacian and a Ricci term. -/
theorem sum_ginv_cov2_hess (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U)
    (j : Fin n) :
    ∑ i, ∑ l, ginv g i l y * cov2 g (hess g f) i l j y =
      pd j (lap g f) y + ∑ d, ∑ m, ginv g d m y * (ric g d j y * pd m f y) := by
  have hS : ∀ z ∈ U, ∀ a b, hess g f a b z = hess g f b a z := fun z hz => hess_symm hg hf hz
  have hR : ∀ i l, cov2 g (hess g f) i l j y =
      cov2 g (hess g f) j i l y - ∑ m, riem g i j l m y * pd m f y := fun i l => by
    rw [cov2_symm hg hy hS i l j]
    have := cov2_commute hg hy (a := fun a => pd a f)
      (fun a => contDiffOn_pd hg.isOpen hf a) i j l
    change cov2 g (hess g f) i j l y - cov2 g (hess g f) j i l y = _ at this
    linarith
  simp only [hR, mul_sub, Finset.sum_sub_distrib]
  rw [sum_ginv_cov2 hg hy (fun a b => differentiableAt_of_contDiffOn hg.isOpen
    (contDiffOn_hess hg hf a b) hy) j]
  have e : ∑ i, ∑ l, ginv g i l y * ∑ m, riem g i j l m y * pd m f y =
      ∑ m, (∑ i, ∑ l, ginv g i l y * riem g i j l m y) * pd m f y := by
    simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
    rw [Finset.sum_congr rfl fun i _ => Finset.sum_comm, Finset.sum_comm]
  rw [e]
  simp only [sum_ginv_riem hg hy, neg_mul, Finset.sum_neg_distrib, sub_neg_eq_add,
    Finset.sum_mul]
  congr 1
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun m _ => by
    rw [ginv_symm hg y m d]; ring

/-- **Bochner's formula** for the Laplacian of the squared length of a differential. -/
theorem bochner (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) :
    lap g (gradInner g f f) y = 2 * tensorInner g (hess g f) (hess g f) y +
      2 * gradInner g f (lap g f) y +
      2 * tensorInner g (ric g) (fun a b z => pd a f z * pd b f z) y := by
  set V : Fin n → Space n → ℝ :=
    fun a z => ∑ j, ∑ k, ginv g j k z * (hess g f a j z * pd k f z) with hV
  have hVd : ∀ a, DifferentiableAt ℝ (V a) y := fun a =>
    differentiableAt_of_contDiffOn hg.isOpen (ContDiffOn.sum fun _ _ => ContDiffOn.sum fun _ _ =>
      (contDiffOn_ginv hg _ _).mul
        ((contDiffOn_hess hg hf _ _).mul (contDiffOn_pd hg.isOpen hf _))) hy
  have hhess : ∀ i l, hess g (gradInner g f f) i l y = 2 * cov1 g V i l y := fun i l => by
    simp only [hess, cov1, mul_sub, Finset.mul_sum]
    rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy)
      fun z hz => pd_gradInner_self hg hf hz l) i]
    rw [pd_const_mul (hVd l) 2 i]
    congr 1
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [pd_gradInner_self hg hf hy m]
    simp only [hV]
    ring
  have hH : tensorInner g (hess g f) (hess g f) y =
      ∑ i, ∑ l, ∑ j, ∑ k, ginv g i l y * (ginv g j k y * (hess g f l j y * hess g f i k y)) := by
    rw [tensorInner]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm, Finset.sum_congr rfl fun l _ => Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => ?_
    rw [ginv_symm hg y j k, hess_symm hg hf hy l j]
    ring
  have hB : ∑ i, ∑ l, ∑ j, ∑ k, ginv g i l y *
      (ginv g j k y * (cov2 g (hess g f) i l j y * pd k f y)) =
      gradInner g f (lap g f) y +
        tensorInner g (ric g) (fun a b z => pd a f z * pd b f z) y := by
    calc ∑ i, ∑ l, ∑ j, ∑ k, ginv g i l y *
        (ginv g j k y * (cov2 g (hess g f) i l j y * pd k f y))
        = ∑ j, ∑ k, ginv g j k y *
            ((∑ i, ∑ l, ginv g i l y * cov2 g (hess g f) i l j y) * pd k f y) := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm_cycle]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.sum_comm_cycle]
          exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
            Finset.sum_congr rfl fun l _ => by ring
      _ = _ := by
          simp only [sum_ginv_cov2_hess hg hf hy, add_mul, mul_add, Finset.sum_add_distrib]
          congr 1
          · rw [gradInner_comm hg f (lap g f) y]
            rfl
          · simp only [tensorInner, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_congr rfl fun j _ => Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun d _ => Finset.sum_congr rfl fun j _ => ?_
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun k _ => by ring
  have key : lap g (gradInner g f f) y = 2 * (∑ i, ∑ l, ∑ j, ∑ k, ginv g i l y *
      (ginv g j k y * (cov2 g (hess g f) i l j y * pd k f y)) +
      ∑ i, ∑ l, ∑ j, ∑ k, ginv g i l y *
        (ginv g j k y * (hess g f l j y * hess g f i k y))) := by
    simp only [← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun l _ => ?_
    rw [hhess, cov1_hess_contract hg hf hy]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
  rw [key, hB, ← hH]
  ring

end Riemannian.Coord
