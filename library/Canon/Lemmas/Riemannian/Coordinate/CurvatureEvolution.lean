/-
The evolution of the curvature tensor along a Ricci flow in coordinates, in divergence form.
-/
import Canon.Lemmas.Riemannian.Coordinate.CurvatureJet
import Canon.Lemmas.Riemannian.Coordinate.Evolution

/-!
# Evolution of the curvature in divergence form

Along a Ricci flow in coordinates
`∂_t R_ijk^l = ∂_p (g^pq ∂_q R_ijk^l + Φ^p(g, ∂g, R)) + Ψ(g, ∂g, R, ∂R)`
with smooth `Φ` and `Ψ` that do not depend on the flow. The second derivatives of the metric do
not occur on the right.

The proof is Hamilton's computation (variation of the Christoffel symbols, second Bianchi
identity, symmetry in the pairs), carried out modulo the class `Riemannian.Coord.IsDivJet`.

* `Riemannian.Coord.riemVariation`: the time derivative of the curvature, as an expression in the
  metric at one time.
* `Riemannian.Coord.exists_riem_divergence_form`: the divergence form.
* `Riemannian.Coord.IsFlowOn.hasDerivWithinAt_pd_gram`: `∂_t ∂_a g_ij = -2 ∂_a R_ij`.
-/

open scoped ContDiff Topology
open Set Filter

namespace Riemannian

namespace Coord

variable {n : ℕ}

/-- The derivative in time of `R_ijk^l` along a Ricci flow, from that of the Christoffel
symbols. -/
noncomputable def riemVariation (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (i j k l : Fin n)
    (y : Space n) : ℝ :=
  pd i (gammaRate g l j k) y - pd j (gammaRate g l i k) y
    + ∑ m, (gammaRate g l i m y * gamma g m j k y + gamma g l i m y * gammaRate g m j k y)
    - ∑ m, (gammaRate g l j m y * gamma g m i k y + gamma g l j m y * gammaRate g m i k y)

variable {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The first derivatives of Ricci that make up the divergence of the curvature. -/
private noncomputable def ricCurl (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (l j k : Fin n)
    (y : Space n) : ℝ :=
  ∑ b, ginv g b l y * (pd k (ric g j b) y - pd b (ric g j k) y)

/-- The derivative of a product of three functions. -/
private theorem pd_mul_mul {f h k : Space n → ℝ} (hf : DifferentiableAt ℝ f y)
    (hh : DifferentiableAt ℝ h y) (hk : DifferentiableAt ℝ k y) (i : Fin n) :
    pd i (fun z => f z * h z * k z) y =
      (pd i f y * h y + f y * pd i h y) * k y + f y * h y * pd i k y := by
  rw [pd_mul (f := fun z => f z * h z) (hf.mul hh) hk, pd_mul hf hh]

/-- A covariant derivative of Ricci is a partial derivative up to a field in `(g, ∂g, R)`. -/
theorem isJet0_cov2_ric_sub_pd (a i j : Fin n) :
    IsJet0 fun g y => cov2 g (ric g) a i j y - pd a (ric g i j) y :=
  (((IsJet0.sum Finset.univ fun m _ => (isJet0_gamma m a i).mul (isJet0_ric m j)).add
    (IsJet0.sum Finset.univ fun m _ => (isJet0_gamma m a j).mul (isJet0_ric i m))).neg).congr
    fun g U _ y _ => by simp only [cov2]; ring

/-- The cyclic sum of the derivatives of the curvature is a field in `(g, ∂g, R)`. -/
theorem isJet0_cyclic_pd_riem (p i j k l : Fin n) :
    IsJet0 fun g y =>
      pd p (riem g i j k l) y + pd i (riem g j p k l) y + pd j (riem g p i k l) y := by
  have hc : ∀ a b c : Fin n, IsJet0 fun g y => covRiem g a b c k l y - pd a (riem g b c k l) y :=
    fun a b c =>
    (((IsJet0.sum Finset.univ fun m _ => (isJet0_gamma m a b).mul (isJet0_riem m c k l)).add
      ((IsJet0.sum Finset.univ fun m _ => (isJet0_gamma m a c).mul (isJet0_riem b m k l)).add
      (IsJet0.sum Finset.univ fun m _ => (isJet0_gamma m a k).mul (isJet0_riem b c m l)))).neg.add
      (IsJet0.sum Finset.univ fun m _ => (isJet0_gamma l a m).mul (isJet0_riem b c k m))).congr
      fun g U _ y _ => by simp only [covRiem]; ring
  exact (((hc p i j).add (hc i j p)).add (hc j p i)).neg.congr fun g U hg y hy => by
    linarith [covRiem_second_bianchi hg hy p i j k l]

/-- The divergence of the curvature is minus the curl of Ricci, up to a field in
`(g, ∂g, R)`. -/
theorem isJet0_div_riem (l j k : Fin n) :
    IsJet0 fun g y => (∑ p, ∑ q, ginv g p q y * pd p (riem g q j k l) y) +
      ∑ b, ginv g b l y * (pd k (ric g j b) y - pd b (ric g j k) y) := by
  -- the two traces, as functions of the point
  have tr1 : ∀ g U, IsMetricOn g U → ∀ y ∈ U, ∀ b,
      ∑ p, ∑ q, ∑ r, ginv g p q y * gram g y r j * riem g b p q r y = ric g j b y := by
    intro g U hg y hy b
    calc ∑ p, ∑ q, ∑ r, ginv g p q y * gram g y r j * riem g b p q r y
        = ∑ r, gram g y r j * -∑ p, ∑ q, ginv g p q y * riem g p b q r y := by
          simp only [Finset.mul_sum, ← Finset.sum_neg_distrib]
          rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
          exact Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun p _ =>
            Finset.sum_congr rfl fun q _ => by rw [riem_swap g b p q r y]; ring
      _ = ∑ r, ∑ d, gram g y r j * ginv g r d y * ric g d b y := by
          simp only [sum_ginv_riem hg hy, neg_neg, Finset.mul_sum, mul_assoc]
      _ = ∑ d, (∑ r, gram g y j r * ginv g r d y) * ric g d b y := by
          rw [Finset.sum_comm]
          simp only [Finset.sum_mul, gram_symm hg y _ j]
      _ = ric g j b y := by simp only [sum_gram_mul_ginv hg hy, sum_mul_delta]
  have tr2 : ∀ g U, IsMetricOn g U → ∀ y ∈ U,
      ∑ p, ∑ q, ∑ r, ginv g p q y * gram g y r j * riem g p k q r y = -ric g j k y := by
    intro g U hg y hy
    rw [← tr1 g U hg y hy k, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun r _ => by rw [riem_swap g p k q r y]; ring
  -- a derivative of a trace, with the coefficients moved out
  have htr : ∀ (a : Fin n) (c : Fin n → Fin n → Fin n × Fin n), IsJet0 fun g y =>
      pd a (fun z => ∑ p, ∑ q, ∑ r,
          ginv g p q z * gram g z r j * riem g (c p q).1 (c p q).2 q r z) y
        - ∑ p, ∑ q, ∑ r, ginv g p q y * gram g y r j * pd a (riem g (c p q).1 (c p q).2 q r) y := by
    intro a c
    refine IsJet0.congr (IsJet0.sum Finset.univ fun p _ => IsJet0.sum Finset.univ fun q _ =>
      IsJet0.sum Finset.univ fun r _ =>
      (((isJet0_pd_ginv a p q).mul (isJet0_gram r j)).add ((isJet0_ginv p q).mul (isJet0_pd_gram a r j))).mul
        (isJet0_riem (c p q).1 (c p q).2 q r)) fun g U hg y hy => ?_
    have d1 : ∀ p q, DifferentiableAt ℝ (ginv g p q) y := fun p q =>
      (isJet0_ginv p q).differentiableAt hg hy
    have d2 : ∀ r, DifferentiableAt ℝ (fun z => gram g z r j) y := fun r =>
      (isJet0_gram r j).differentiableAt hg hy
    have d3 : ∀ a b d e, DifferentiableAt ℝ (riem g a b d e) y := fun a b d e =>
      (isJet0_riem a b d e).differentiableAt hg hy
    rw [pd_sum (F := fun p z => ∑ q, ∑ r, ginv g p q z * gram g z r j *
      riem g (c p q).1 (c p q).2 q r z) _ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
        DifferentiableAt.fun_sum fun r _ => ((d1 p q).mul (d2 r)).mul (d3 _ _ _ _)) a]
    simp only [fun p => pd_sum (F := fun q z => ∑ r, ginv g p q z * gram g z r j *
      riem g (c p q).1 (c p q).2 q r z) Finset.univ (fun q _ =>
        DifferentiableAt.fun_sum fun r _ => ((d1 p q).mul (d2 r)).mul (d3 _ _ _ _)) a,
      fun p q => pd_sum (F := fun r z => ginv g p q z * gram g z r j *
      riem g (c p q).1 (c p q).2 q r z) Finset.univ (fun r _ =>
        ((d1 p q).mul (d2 r)).mul (d3 (c p q).1 (c p q).2 q r)) a,
      fun p q r => pd_mul_mul (d1 p q) (d2 r) (d3 (c p q).1 (c p q).2 q r) a,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => by ring
  -- lowering by symmetry in the pairs
  have hlow : IsJet0 fun g y => (∑ p, ∑ q, ginv g p q y * pd p (riem g q j k l) y) -
      ∑ b, ginv g b l y *
        ∑ p, ∑ q, ∑ r, ginv g p q y * gram g y r j * pd p (riem g k b q r) y := by
    refine IsJet0.congr (IsJet0.sum Finset.univ fun p _ => IsJet0.sum Finset.univ fun q _ =>
      IsJet0.sum Finset.univ fun b _ => IsJet0.sum Finset.univ fun r _ =>
      (isJet0_ginv p q).mul ((((isJet0_pd_gram p r j).mul (isJet0_ginv b l)).add
        ((isJet0_gram r j).mul (isJet0_pd_ginv p b l))).mul (isJet0_riem k b q r))) fun g U hg y hy => ?_
    have d1 : ∀ b, DifferentiableAt ℝ (ginv g b l) y := fun b =>
      (isJet0_ginv b l).differentiableAt hg hy
    have d2 : ∀ r, DifferentiableAt ℝ (fun z => gram g z r j) y := fun r =>
      (isJet0_gram r j).differentiableAt hg hy
    have d3 : ∀ b d e, DifferentiableAt ℝ (riem g k b d e) y := fun b d e =>
      (isJet0_riem k b d e).differentiableAt hg hy
    have e : ∀ p q, pd p (riem g q j k l) y =
        ∑ b, ∑ r, ((pd p (fun z => gram g z r j) y * ginv g b l y +
          gram g y r j * pd p (ginv g b l) y) * riem g k b q r y +
          ginv g b l y * (gram g y r j * pd p (riem g k b q r) y)) := by
      intro p q
      rw [pd_congr (h := fun z => ∑ b, ∑ r, (gram g z r j * ginv g b l z) * riem g k b q r z)
        (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => by
          rw [riem_eq_sum_lowered hg hz q j k l]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [sum_riem_gram_pair hg hz q j k b, Finset.sum_mul]
          exact Finset.sum_congr rfl fun r _ => by ring) p,
        pd_sum (F := fun b z => ∑ r, (gram g z r j * ginv g b l z) * riem g k b q r z) _
          (fun b _ => DifferentiableAt.fun_sum fun r _ => ((d2 r).mul (d1 b)).mul (d3 b q r)) p]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [pd_sum (F := fun r z => (gram g z r j * ginv g b l z) * riem g k b q r z) _
          (fun r _ => ((d2 r).mul (d1 b)).mul (d3 b q r)) p]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [pd_mul_mul (d2 r) (d1 b) (d3 b q r)]
      ring
    simp only [e, Finset.mul_sum, mul_add, Finset.sum_add_distrib]
    rw [add_sub_assoc, ← sub_eq_zero, add_sub_cancel_left, sub_eq_zero]
    rw [Finset.sum_congr rfl fun p _ => Finset.sum_comm, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun p _ =>
      Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ => by ring
  -- the second Bianchi identity under the contraction
  have hb : ∀ b, IsJet0 fun g y =>
      (∑ p, ∑ q, ∑ r, ginv g p q y * gram g y r j * pd p (riem g k b q r) y) +
        (pd k (ric g j b) y - pd b (ric g j k) y) := by
    intro b
    refine IsJet0.congr ((IsJet0.sum Finset.univ fun p _ => IsJet0.sum Finset.univ fun q _ =>
      IsJet0.sum Finset.univ fun r _ => ((isJet0_ginv p q).mul (isJet0_gram r j)).mul
        (isJet0_cyclic_pd_riem p k b q r)).add
      ((htr k fun p _ => (b, p)).add (htr b fun p _ => (p, k)))) fun g U hg y hy => ?_
    rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy)
        fun z hz => tr1 g U hg z hz b) k,
      pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => tr2 g U hg z hz) b,
      pd_neg]
    simp only [mul_add, Finset.sum_add_distrib]
    ring
  refine IsJet0.congr (hlow.add (IsJet0.sum Finset.univ fun b _ => (isJet0_ginv b l).mul (hb b)))
    fun g U hg y hy => ?_
  simp only [mul_add, Finset.sum_add_distrib]
  ring

/-- The variation of the Christoffel symbols through first derivatives of Ricci, up to a field in
`(g, ∂g, R)`. -/
theorem isJet0_gammaRate_sub (l j k : Fin n) :
    IsJet0 fun g y => gammaRate g l j k y +
      ((∑ b, ginv g b l y * pd j (ric g k b) y) +
        ∑ b, ginv g b l y * (pd k (ric g j b) y - pd b (ric g j k) y)) := by
  refine IsJet0.congr (IsJet0.sum Finset.univ fun b _ => (isJet0_ginv b l).mul
    (((isJet0_cov2_ric_sub_pd j k b).add (isJet0_cov2_ric_sub_pd k j b)).sub
      (isJet0_cov2_ric_sub_pd b j k))).neg fun g U hg y _ => ?_
  simp only [gammaRate, gammaRateLower, ← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun b _ => by rw [ginv_symm hg y l b]; ring

/-- The variation of the Christoffel symbols is a field in `(g, ∂g, R, ∂R)`. -/
theorem isJet1_gammaRate (l j k : Fin n) : IsJet1 fun g y => gammaRate g l j k y := by
  refine IsJet1.congr ((isJet0_gammaRate_sub l j k).toJet1.sub
    ((IsJet1.sum Finset.univ fun b _ => (isJet0_ginv b l).toJet1.mul (isJet1_pd_ric j k b)).add
      (IsJet1.sum Finset.univ fun b _ => (isJet0_ginv b l).toJet1.mul
        ((isJet1_pd_ric k j b).sub (isJet1_pd_ric b j k))))) fun g U _ y _ => ?_
  ring

/-- The curl of Ricci is smooth. -/
private theorem differentiableAt_curl (hg : IsMetricOn g U) (hy : y ∈ U) (l j k : Fin n) :
    DifferentiableAt ℝ (ricCurl g l j k) y :=
  DifferentiableAt.fun_sum fun b _ => ((isJet0_ginv b l).differentiableAt hg hy).mul
    ((differentiableAt_of_contDiffOn hg.isOpen
      (contDiffOn_pd hg.isOpen (contDiffOn_ric hg j b) k) hy).sub
    (differentiableAt_of_contDiffOn hg.isOpen
      (contDiffOn_pd hg.isOpen (contDiffOn_ric hg j k) b) hy))

/-- The variation of the curvature is an antisymmetrised derivative of the curl of Ricci, modulo
the divergence class: the symmetric part of the second derivatives of Ricci drops out. -/
private theorem isDivJet_riemVariation_add (i j k l : Fin n) :
    IsDivJet fun g y => riemVariation g i j k l y + pd i (ricCurl g l j k) y
      - pd j (ricCurl g l i k) y := by
  have hd : ∀ a b c, IsDivJet fun g y => pd a (fun z => gammaRate g l b c z +
      ((∑ d, ginv g d l z * pd b (ric g c d) z) + ricCurl g l b c z)) y := fun a b c =>
    IsDivJet.pd_jet0 (isJet0_gammaRate_sub l b c) a
  have hq : IsJet1 fun g y => ∑ d,
      (pd i (ginv g d l) y * pd j (ric g k d) y - pd j (ginv g d l) y * pd i (ric g k d) y) :=
    IsJet1.sum Finset.univ fun d _ =>
      ((isJet0_pd_ginv i d l).toJet1.mul (isJet1_pd_ric j k d)).sub
        ((isJet0_pd_ginv j d l).toJet1.mul (isJet1_pd_ric i k d))
  have hl : IsJet1 fun g y =>
      (∑ m, (gammaRate g l i m y * gamma g m j k y + gamma g l i m y * gammaRate g m j k y))
      - ∑ m, (gammaRate g l j m y * gamma g m i k y + gamma g l j m y * gammaRate g m i k y) :=
    (IsJet1.sum Finset.univ fun m _ => ((isJet1_gammaRate l i m).mul (isJet0_gamma m j k).toJet1).add
      ((isJet0_gamma l i m).toJet1.mul (isJet1_gammaRate m j k))).sub
    (IsJet1.sum Finset.univ fun m _ => ((isJet1_gammaRate l j m).mul (isJet0_gamma m i k).toJet1).add
      ((isJet0_gamma l j m).toJet1.mul (isJet1_gammaRate m i k)))
  refine IsDivJet.congr (((hd i j k).sub (hd j i k)).add
    (IsDivJet.of_jet1 (hl.sub hq))) fun g U hg y hy => ?_
  have d1 : ∀ a b c, DifferentiableAt ℝ (gammaRate g a b c) y := fun a b c =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_gammaRate hg a b c) hy
  have d2 : ∀ b c d, DifferentiableAt ℝ (fun z => ginv g d l z * pd b (ric g c d) z) y :=
    fun b c d => ((isJet0_ginv d l).differentiableAt hg hy).mul (differentiableAt_of_contDiffOn
      hg.isOpen (contDiffOn_pd hg.isOpen (contDiffOn_ric hg c d) b) hy)
  have e : ∀ a b c, pd a (fun z => gammaRate g l b c z +
      ((∑ d, ginv g d l z * pd b (ric g c d) z) + ricCurl g l b c z)) y =
      pd a (gammaRate g l b c) y + ((∑ d, (pd a (ginv g d l) y * pd b (ric g c d) y +
        ginv g d l y * pd a (pd b (ric g c d)) y)) + pd a (ricCurl g l b c) y) := fun a b c => by
    rw [pd_add (h := fun z => (∑ d, ginv g d l z * pd b (ric g c d) z) + ricCurl g l b c z)
        (d1 l b c) ((DifferentiableAt.fun_sum fun d _ => d2 b c d).add
        (differentiableAt_curl hg hy l b c)),
      pd_add (DifferentiableAt.fun_sum fun d _ => d2 b c d) (differentiableAt_curl hg hy l b c),
      pd_sum (F := fun d z => ginv g d l z * pd b (ric g c d) z) _ (fun d _ => d2 b c d) a]
    simp only [fun d => pd_mul ((isJet0_ginv d l).differentiableAt hg hy)
      (differentiableAt_of_contDiffOn hg.isOpen
        (contDiffOn_pd hg.isOpen (contDiffOn_ric hg c d) b) hy) a]
  simp only [riemVariation, e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    fun d => pd_comm hg.isOpen (contDiffOn_ric hg k d) hy j i]
  ring

/-- One half of the principal part: a derivative of the divergence of the curvature. -/
private theorem isDivJet_half (i j k l : Fin n) :
    IsDivJet fun g y => ∑ p, pd p (fun z => ∑ q, ginv g p q z * pd i (riem g q j k l) z) y
      + pd i (ricCurl g l j k) y := by
  have hD : IsDivJet fun g y => pd i (fun z =>
      (∑ p, ∑ q, ginv g p q z * pd p (riem g q j k l) z) + ricCurl g l j k z) y :=
    IsDivJet.pd_jet0 (isJet0_div_riem l j k) i
  have hq : IsJet1 fun g y => ∑ p, ∑ q, (pd p (ginv g p q) y * pd i (riem g q j k l) y
      - pd i (ginv g p q) y * pd p (riem g q j k l) y) :=
    IsJet1.sum Finset.univ fun p _ => IsJet1.sum Finset.univ fun q _ =>
      ((isJet0_pd_ginv p p q).toJet1.mul (isJet1_pd_riem i q j k l)).sub
        ((isJet0_pd_ginv i p q).toJet1.mul (isJet1_pd_riem p q j k l))
  refine IsDivJet.congr (hD.add (IsDivJet.of_jet1 hq)) fun g U hg y hy => ?_
  have d1 : ∀ a p q, DifferentiableAt ℝ (fun z => ginv g p q z * pd a (riem g q j k l) z) y :=
    fun a p q => ((isJet0_ginv p q).differentiableAt hg hy).mul (differentiableAt_of_contDiffOn
      hg.isOpen (contDiffOn_pd hg.isOpen (contDiffOn_riem hg q j k l) a) hy)
  have e : ∀ a b p, pd a (fun z => ∑ q, ginv g p q z * pd b (riem g q j k l) z) y =
      ∑ q, (pd a (ginv g p q) y * pd b (riem g q j k l) y +
        ginv g p q y * pd a (pd b (riem g q j k l)) y) := fun a b p => by
    rw [pd_sum (F := fun q z => ginv g p q z * pd b (riem g q j k l) z) _ (fun q _ => d1 b p q) a]
    simp only [fun q => pd_mul ((isJet0_ginv p q).differentiableAt hg hy)
      (differentiableAt_of_contDiffOn hg.isOpen
        (contDiffOn_pd hg.isOpen (contDiffOn_riem hg q j k l) b) hy) a]
  rw [pd_add (DifferentiableAt.fun_sum fun p _ => DifferentiableAt.fun_sum fun q _ => d1 p p q)
      (differentiableAt_curl hg hy l j k),
    pd_sum (F := fun p z => ∑ q, ginv g p q z * pd p (riem g q j k l) z) _
      (fun p _ => DifferentiableAt.fun_sum fun q _ => d1 p p q) i]
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    fun p q => pd_comm hg.isOpen (contDiffOn_riem hg q j k l) hy p i]
  ring

/-- Hamilton's identity modulo the divergence class: the variation of the curvature is
`∂_p (g^pq ∂_q R)`. -/
theorem isDivJet_riemVariation_sub (i j k l : Fin n) :
    IsDivJet fun g y => riemVariation g i j k l y
      - ∑ p, pd p (fun z => ∑ q, ginv g p q z * pd q (riem g i j k l) z) y := by
  have hB : ∀ p, IsJet0 fun g z => ∑ q, ginv g p q z *
      (pd q (riem g i j k l) z + pd i (riem g j q k l) z + pd j (riem g q i k l) z) := fun p =>
    IsJet0.sum Finset.univ fun q _ => (isJet0_ginv p q).mul (isJet0_cyclic_pd_riem q i j k l)
  refine IsDivJet.congr (((isDivJet_riemVariation_add i j k l).sub ((isDivJet_half i j k l).sub
    (isDivJet_half j i k l))).sub (IsDivJet.sum Finset.univ fun p _ => IsDivJet.pd_jet0 (hB p) p))
    fun g U hg y hy => ?_
  have d : ∀ a b c p q, DifferentiableAt ℝ (fun z => ginv g p q z * pd a (riem g b c k l) z) y :=
    fun a b c p q => ((isJet0_ginv p q).differentiableAt hg hy).mul (differentiableAt_of_contDiffOn
      hg.isOpen (contDiffOn_pd hg.isOpen (contDiffOn_riem hg b c k l) a) hy)
  have e : ∀ p, pd p (fun z => ∑ q, ginv g p q z * pd q (riem g i j k l) z) y =
      pd p (fun z => ∑ q, ginv g p q z *
        (pd q (riem g i j k l) z + pd i (riem g j q k l) z + pd j (riem g q i k l) z)) y
      + pd p (fun z => ∑ q, ginv g p q z * pd i (riem g q j k l) z) y
      - pd p (fun z => ∑ q, ginv g p q z * pd j (riem g q i k l) z) y := fun p => by
    have f1 : DifferentiableAt ℝ (fun z => ∑ q, ginv g p q z * pd i (riem g q j k l) z) y :=
      DifferentiableAt.fun_sum fun q _ => d i q j p q
    have f2 : DifferentiableAt ℝ (fun z => ∑ q, ginv g p q z * pd j (riem g q i k l) z) y :=
      DifferentiableAt.fun_sum fun q _ => d j q i p q
    have f3 : DifferentiableAt ℝ (fun z => (∑ q, ginv g p q z *
        (pd q (riem g i j k l) z + pd i (riem g j q k l) z + pd j (riem g q i k l) z)) +
        ∑ q, ginv g p q z * pd i (riem g q j k l) z) y :=
      ((hB p).differentiableAt hg hy).add f1
    rw [← pd_add ((hB p).differentiableAt hg hy) f1, ← pd_sub f3 f2]
    refine pd_congr (Filter.Eventually.of_forall fun z => ?_) p
    simp only [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [show riem g j q k l = fun w => -riem g q j k l w from
      funext fun w => riem_swap g j q k l w, pd_neg]
    ring
  simp only [e, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  ring

variable {G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {I : Set ℝ} {t : ℝ}

/-- The derivatives of the metric evolve by `∂_t ∂_a g_ij = -2 ∂_a R_ij` along a Ricci flow. -/
theorem IsFlowOn.hasDerivWithinAt_pd_gram (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) (a i j : Fin n) :
    HasDerivWithinAt (fun s => pd a (fun z => gram (G s) z i j) y)
      (-2 * pd a (ric (G t) i j) y) I t := by
  have hm := hG.isMetricOn t
  have hF := hG.isMetricFamilyOn hI hI'
  rw [← pd_const_mul (differentiableAt_of_contDiffOn hm.isOpen (contDiffOn_ric hm i j) hy)]
  exact hasDerivWithinAt_pd (F := fun s z => gram (G s) z i j) hI hI'
    hF.isOpen (hF.contDiffOn_gram i j) ht hy
    (fun z hz => hG.hasDerivWithinAt t ht z hz i j) a

/-- The curvature of a flow in coordinates changes at the rate `riemVariation`. -/
theorem IsFlowOn.hasDerivWithinAt_riem_variation (hG : IsFlowOn G I U) (hI : I.OrdConnected)
    (hI' : I.Nontrivial) (ht : t ∈ I) (hy : y ∈ U) (i j k l : Fin n) :
    HasDerivWithinAt (fun s => riem (G s) i j k l y) (riemVariation (G t) i j k l y) I t := by
  have hF := hG.isMetricFamilyOn hI hI'
  have hd : ∀ a l p q : Fin n, HasDerivWithinAt (fun s => pd a (gamma (G s) l p q) y)
      (pd a (gammaRate (G t) l p q) y) I t := fun a l p q =>
    hasDerivWithinAt_pd (F := fun s z => gamma (G s) l p q z) hI hI' hF.isOpen
      (hF.contDiffOn_gamma l p q) ht hy
      (fun z hz => hG.hasDerivWithinAt_gamma hI hI' ht hz l p q) a
  have hg := fun l p q : Fin n => hG.hasDerivWithinAt_gamma hI hI' ht hy l p q
  refine HasDerivWithinAt.congr ?_ (fun s _ => riem_eq (hG.isMetricOn s) hy i j k l)
    (riem_eq (hG.isMetricOn t) hy i j k l)
  exact (((hd i l j k).sub (hd j l i k)).add
    (HasDerivWithinAt.fun_sum fun m _ => (hg l i m).mul (hg m j k))).sub
    (HasDerivWithinAt.fun_sum fun m _ => (hg l j m).mul (hg m i k))

/-- **Evolution of the curvature in divergence form.** There are smooth functions `Φ` of
`(g, ∂g, R)` and `Ψ` of `(g, ∂g, R, ∂R)`, depending on the dimension alone, with
`∂_t R_ijk^l = ∂_p (g^pq ∂_q R_ijk^l + Φ^p_ijkl) + Ψ_ijkl` along every Ricci flow in
coordinates. -/
theorem exists_riem_divergence_form (n : ℕ) :
    ∃ (Φ : Fin n → Fin n → Fin n → Fin n → Fin n → Jet0 n → ℝ)
      (Ψ : Fin n → Fin n → Fin n → Fin n → Jet1 n → ℝ),
      (∀ p i j k l, ContDiffOn ℝ ∞ (Φ p i j k l) (jet0Domain n)) ∧
      (∀ i j k l, ContDiffOn ℝ ∞ (Ψ i j k l) (jet1Domain n)) ∧
      ∀ (G : ℝ → Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (I : Set ℝ) (U : Set (Space n)),
        IsFlowOn G I U → I.OrdConnected → I.Nontrivial → ∀ t ∈ I, ∀ y ∈ U, ∀ i j k l,
          HasDerivWithinAt (fun s => riem (G s) i j k l y)
          (∑ p, pd p (fun z => ∑ q, ginv (G t) p q z * pd q (riem (G t) i j k l) z +
            Φ p i j k l (jet0 (G t) z)) y + Ψ i j k l (jet1 (G t) y)) I t := by
  choose Φ Ψ hΦ hΨ h using fun a : Fin n × Fin n × Fin n × Fin n =>
    isDivJet_riemVariation_sub a.1 a.2.1 a.2.2.1 a.2.2.2
  refine ⟨fun p i j k l => Φ (i, j, k, l) p, fun i j k l => Ψ (i, j, k, l),
    fun p i j k l => hΦ _ p, fun i j k l => hΨ _, fun G I U hG hI hI' t ht y hy i j k l => ?_⟩
  refine (hG.hasDerivWithinAt_riem_variation hI hI' ht hy i j k l).congr_deriv ?_
  have hm := hG.isMetricOn t
  have hp : ∀ p, DifferentiableAt ℝ
      (fun z => ∑ q, ginv (G t) p q z * pd q (riem (G t) i j k l) z) y := fun p =>
    DifferentiableAt.fun_sum fun q _ => ((isJet0_ginv p q).differentiableAt hm hy).mul
      (differentiableAt_of_contDiffOn hm.isOpen
        (contDiffOn_pd hm.isOpen (contDiffOn_riem hm i j k l) q) hy)
  rw [Finset.sum_congr rfl fun p _ =>
    pd_add (hp p) (differentiableAt_comp_jet0 hm hy (hΦ (i, j, k, l) p)) p]
  have e := h (i, j, k, l) (G t) U hm y hy
  simp only [riemVariation, Finset.sum_add_distrib] at e ⊢
  linarith

end Coord

end Riemannian
