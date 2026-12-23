/-
The DeTurck operator in coordinates and its principal part.
-/
import Canon.Lemmas.Riemannian.Coordinate.PartialDeriv
import Canon.Riemannian.Ricci

/-!
# The DeTurck operator in coordinates

For two metrics `G`, `B` in coordinates the DeTurck vector field is
`W = ∑ g^pq (Γ(G)_pq - Γ(B)_pq)` and the DeTurck operator is `-2 Ric(G) + L_W G`.

* `Riemannian.DeTurck.lieDeriv`, `Riemannian.DeTurck.field`, `Riemannian.DeTurck.operator`.
* `Riemannian.DeTurck.operator_sub_eq`: at a point where two metrics have the same value and the
  same first derivatives, the operators differ by `g^pq` times the difference of the second
  derivatives. Thus the operator is `g^pq ∂_p ∂_q g_ij` plus terms of first order.
-/

open scoped ContDiff Topology

namespace Riemannian.DeTurck

open Coord

variable {n : ℕ}

/-- The Lie derivative `L_W G (u, v)` at `y` of a field of bilinear forms along a vector field. -/
noncomputable def lieDeriv (W : Space n → Space n)
    (G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y u v : Space n) : ℝ :=
  fderiv ℝ G y (W y) u v + G y (fderiv ℝ W y u) v + G y u (fderiv ℝ W y v)

/-- The DeTurck vector field of the metric `G` with respect to the metric `B`: the trace by `G` of
the difference of their Christoffel symbols. -/
noncomputable def field (G B : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n) : Space n :=
  ∑ p, ∑ q, ginv G p q y • (christoffel G y (vec p) (vec q) - christoffel B y (vec p) (vec q))

/-- The DeTurck operator `-2 Ric(G) + L_W G`, with `W` the DeTurck field. -/
noncomputable def operator (G B : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y u v : Space n) :
    ℝ :=
  -2 * ricci G y u v + lieDeriv (field G B) G y u v

variable {G G₁ G₂ B : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}

/-- The components of the DeTurck field. -/
theorem field_apply (G B : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (z : Space n) (k : Fin n) :
    field G B z k = ∑ p, ∑ q, ginv G p q z * (gamma G k p q z - gamma B k p q z) := by
  simp [field, gamma]

/-- The DeTurck field is smooth. -/
theorem contDiffOn_field (hG : IsMetricOn G U) (hB : IsMetricOn B U) :
    ContDiffOn ℝ ∞ (field G B) U := by
  refine contDiffOn_euclidean.2 fun k => ?_
  simp only [field_apply]
  exact ContDiffOn.sum fun p _ => ContDiffOn.sum fun q _ =>
    (contDiffOn_ginv hG p q).mul ((contDiffOn_gamma hG k p q).sub (contDiffOn_gamma hB k p q))

/-- The Lie derivative in components. -/
theorem lieDeriv_vec (hG : DifferentiableAt ℝ G y) {W : Space n → Space n}
    (hW : DifferentiableAt ℝ W y) (i j : Fin n) :
    lieDeriv W G y (vec i) (vec j) = ∑ k, W y k * pd k (fun z => gram G z i j) y
      + ∑ k, pd i (fun z => W z k) y * gram G y k j
      + ∑ k, pd j (fun z => W z k) y * gram G y i k := by
  have e1 : fderiv ℝ G y (W y) (vec i) (vec j) = ∑ k, W y k * pd k (fun z => gram G z i j) y := by
    rw [← fderiv_apply_eq_sum (fun z => gram G z i j) y (W y)]
    simp only [gram, Matrix.of_apply]
    exact (fderiv_bilin_apply hG (W y) (vec i) (vec j)).symm
  have e2 : ∀ (a k : Fin n), pd a (fun z => W z k) y = fderiv ℝ W y (vec a) k := fun a k => by
    have h := ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin n => ℝ) k).hasFDerivAt.comp y
      hW.hasFDerivAt).fderiv
    exact congrArg (fun L : Space n →L[ℝ] ℝ => L (vec a)) h
  have e3 : ∀ w x : Space n, G y w x = ∑ k, w k * G y (vec k) x := fun w x =>
    bilin_eq_sum (G y) w x
  have e4 : ∀ w : Space n, ∀ a, G y (vec a) w = ∑ k, w k * G y (vec a) (vec k) := fun w a => by
    conv_lhs => rw [← sum_smul_vec w]
    simp [map_sum]
  rw [lieDeriv, e1, e3, e4 (fderiv ℝ W y (vec j))]
  simp [e2, gram]

/-- The components of two metrics with the same one-jet at `y` have the same one-jet. -/
theorem gram_jet_eq (h₁ : IsMetricOn G₁ U) (h₂ : IsMetricOn G₂ U) (hy : y ∈ U)
    (h0 : G₁ y = G₂ y) (hd : fderiv ℝ G₁ y = fderiv ℝ G₂ y) :
    gram G₁ y = gram G₂ y ∧
      ∀ a i j, pd a (fun z => gram G₁ z i j) y = pd a (fun z => gram G₂ z i j) y := by
  refine ⟨by simp [gram, h0], fun a i j => ?_⟩
  simp only [pd, gram, Matrix.of_apply]
  rw [fderiv_bilin_apply ((h₁.contDiffAt hy).differentiableAt (by simp)),
    fderiv_bilin_apply ((h₂.contDiffAt hy).differentiableAt (by simp)), hd]

/-- The derivative of the inverse metric. -/
theorem pd_ginv_eq (hG : IsMetricOn G U) (hy : y ∈ U) (a i l : Fin n) :
    pd a (ginv G i l) y =
      -∑ j, (∑ k, ginv G i k y * pd a (fun z => gram G z k j) y) * ginv G j l y := by
  have hdg : ∀ p q, DifferentiableAt ℝ (ginv G p q) y := fun p q =>
    differentiableAt_of_contDiffOn hG.isOpen (contDiffOn_ginv hG p q) hy
  have hdm : ∀ p q, DifferentiableAt ℝ (fun z => gram G z p q) y := fun p q =>
    differentiableAt_of_contDiffOn hG.isOpen (contDiffOn_gram hG p q) hy
  have key : ∀ j, ∑ k, pd a (ginv G i k) y * gram G y k j =
      -∑ k, ginv G i k y * pd a (fun z => gram G z k j) y := fun j => by
    have e : pd a (fun z => ∑ k, ginv G i k z * gram G z k j) y = 0 := by
      rw [pd_congr (h := fun _ => if i = j then (1 : ℝ) else 0)
        ((hG.isOpen.eventually_mem hy).mono fun z hz => sum_ginv_mul_gram hG hz i j), pd_const]
    rw [pd_sum _ (fun k _ => (hdg i k).fun_mul (hdm k j))] at e
    simp only [pd_mul (hdg i _) (hdm _ j), Finset.sum_add_distrib] at e
    linarith
  calc pd a (ginv G i l) y
      = ∑ k, pd a (ginv G i k) y * ∑ j, gram G y k j * ginv G j l y := by
        simp only [sum_gram_mul_ginv hG hy, sum_delta_mul]
    _ = ∑ j, (∑ k, pd a (ginv G i k) y * gram G y k j) * ginv G j l y := by
        simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
        exact Finset.sum_comm
    _ = _ := by simp only [key, neg_mul, Finset.sum_neg_distrib]

/-- The second partial derivative of a component of the metric. -/
noncomputable def hessGram (G : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ) (y : Space n)
    (a b i j : Fin n) : ℝ :=
  pd a (pd b (fun z => gram G z i j)) y

/-- The first derivatives of the Christoffel symbols of two metrics with the same one-jet differ
by the second derivatives of the metrics. -/
theorem pd_gamma_sub_eq (h₁ : IsMetricOn G₁ U) (h₂ : IsMetricOn G₂ U) (hy : y ∈ U)
    (h0 : G₁ y = G₂ y) (hd : fderiv ℝ G₁ y = fderiv ℝ G₂ y) (a k i j : Fin n) :
    pd a (gamma G₁ k i j) y - pd a (gamma G₂ k i j) y = ∑ l, ginv G₁ l k y *
      (((hessGram G₁ y a i j l - hessGram G₂ y a i j l) +
        (hessGram G₁ y a j i l - hessGram G₂ y a j i l) -
        (hessGram G₁ y a l i j - hessGram G₂ y a l i j)) / 2) := by
  obtain ⟨hg, hp⟩ := gram_jet_eq h₁ h₂ hy h0 hd
  have hi : ∀ p q, ginv G₁ p q y = ginv G₂ p q y := fun p q => by simp [ginv, hg]
  have hdi : ∀ p q, pd a (ginv G₁ p q) y = pd a (ginv G₂ p q) y := fun p q => by
    simp only [pd_ginv_eq h₁ hy, pd_ginv_eq h₂ hy, hi, hp]
  have key : ∀ G, IsMetricOn G U → pd a (gamma G k i j) y = ∑ l, (pd a (ginv G l k) y *
      ((pd i (fun z => gram G z j l) y + pd j (fun z => gram G z i l) y -
        pd l (fun z => gram G z i j) y) / 2) + ginv G l k y *
      ((hessGram G y a i j l + hessGram G y a j i l - hessGram G y a l i j) / 2)) := fun G hG => by
    have hdp : ∀ b p q, DifferentiableAt ℝ (pd b (fun z => gram G z p q)) y := fun b p q =>
      differentiableAt_of_contDiffOn hG.isOpen
        (contDiffOn_pd hG.isOpen (contDiffOn_gram hG p q) b) hy
    have hdg : ∀ p q, DifferentiableAt ℝ (ginv G p q) y := fun p q =>
      differentiableAt_of_contDiffOn hG.isOpen (contDiffOn_ginv hG p q) hy
    have d0 : ∀ l, DifferentiableAt ℝ (fun z => pd i (fun w => gram G w j l) z +
        pd j (fun w => gram G w i l) z - pd l (fun w => gram G w i j) z) y := fun l =>
      ((hdp i j l).fun_add (hdp j i l)).fun_sub (hdp l i j)
    have d1 : ∀ l, DifferentiableAt ℝ (fun z => (2⁻¹ : ℝ) * (pd i (fun w => gram G w j l) z +
        pd j (fun w => gram G w i l) z - pd l (fun w => gram G w i j) z)) y := fun l =>
      (d0 l).const_mul _
    rw [pd_congr (h := fun z => ∑ l, ginv G l k z * ((2⁻¹ : ℝ) * (pd i (fun w => gram G w j l) z +
        pd j (fun w => gram G w i l) z - pd l (fun w => gram G w i j) z)))
      ((hG.isOpen.eventually_mem hy).mono fun z hz => by
        rw [gamma_eq hG hz k i j]
        exact Finset.sum_congr rfl fun l _ => by ring),
      pd_sum _ (fun l _ => (hdg l k).fun_mul (d1 l))]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [pd_mul (hdg l k) (d1 l), pd_const_mul (d0 l),
      pd_sub ((hdp i j l).fun_add (hdp j i l)) (hdp l i j), pd_add (hdp i j l) (hdp j i l)]
    simp only [hessGram]
    ring
  rw [key G₁ h₁, key G₂ h₂, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [hdi, hi, hp i j l, hp j i l, hp l i j]
  ring

/-- The DeTurck operator in components. -/
theorem operator_vec (hG : IsMetricOn G U) (hB : IsMetricOn B U) (hy : y ∈ U) (i j : Fin n) :
    operator G B y (vec i) (vec j) = -2 * ric G i j y
      + (∑ k, field G B y k * pd k (fun z => gram G z i j) y
      + ∑ k, pd i (fun z => field G B z k) y * gram G y k j
      + ∑ k, pd j (fun z => field G B z k) y * gram G y i k) := by
  rw [operator, lieDeriv_vec ((hG.contDiffAt hy).differentiableAt (by simp))
    (((contDiffOn_field hG hB).contDiffAt (hG.isOpen.mem_nhds hy)).differentiableAt (by simp))]
  rfl

/-- **The principal part of the DeTurck operator** is `g^pq ∂_p ∂_q g_ij`: two metrics with the
same one-jet at `y` have operators that differ by that of their second derivatives. -/
theorem operator_sub_eq (h₁ : IsMetricOn G₁ U) (h₂ : IsMetricOn G₂ U) (hB : IsMetricOn B U)
    (hy : y ∈ U) (h0 : G₁ y = G₂ y) (hd : fderiv ℝ G₁ y = fderiv ℝ G₂ y) (i j : Fin n) :
    operator G₁ B y (vec i) (vec j) - operator G₂ B y (vec i) (vec j) =
      ∑ p, ∑ q, ginv G₁ p q y * (hessGram G₁ y p q i j - hessGram G₂ y p q i j) := by
  obtain ⟨hg, hp⟩ := gram_jet_eq h₁ h₂ hy h0 hd
  have hi : ∀ p q, ginv G₁ p q y = ginv G₂ p q y := fun p q => by simp [ginv, hg]
  have hdi : ∀ a p q, pd a (ginv G₁ p q) y = pd a (ginv G₂ p q) y := fun a p q => by
    simp only [pd_ginv_eq h₁ hy, pd_ginv_eq h₂ hy, hi, hp]
  have hgam : ∀ k p q, gamma G₁ k p q y = gamma G₂ k p q y := fun k p q => by
    simp only [gamma_eq h₁ hy, gamma_eq h₂ hy, hi, hp]
  set S := fun a b c d => hessGram G₁ y a b c d - hessGram G₂ y a b c d with hS
  set Q := fun a c p q => (S a p q c + S a q p c - S a c p q) / 2 with hQ
  have hdG : ∀ a k p q, pd a (gamma G₁ k p q) y =
      pd a (gamma G₂ k p q) y + ∑ l, ginv G₁ l k y * Q a l p q := fun a k p q => by
    rw [← pd_gamma_sub_eq h₁ h₂ hy h0 hd a k p q]
    ring
  have hW : ∀ k, field G₁ B y k = field G₂ B y k := fun k => by
    simp only [field_apply, hi, hgam]
  have hdW : ∀ a k, pd a (fun z => field G₁ B z k) y = pd a (fun z => field G₂ B z k) y +
      ∑ p, ∑ q, ginv G₁ p q y * ∑ l, ginv G₁ l k y * Q a l p q := by
    intro a k
    have key : ∀ G, IsMetricOn G U → pd a (fun z => field G B z k) y =
        ∑ p, ∑ q, (pd a (ginv G p q) y * (gamma G k p q y - gamma B k p q y) +
          ginv G p q y * (pd a (gamma G k p q) y - pd a (gamma B k p q) y)) := fun G hG => by
      have d1 : ∀ p q, DifferentiableAt ℝ (ginv G p q) y := fun p q =>
        differentiableAt_of_contDiffOn hG.isOpen (contDiffOn_ginv hG p q) hy
      have d2 : ∀ p q, DifferentiableAt ℝ (gamma G k p q) y := fun p q =>
        differentiableAt_of_contDiffOn hG.isOpen (contDiffOn_gamma hG k p q) hy
      have d3 : ∀ p q, DifferentiableAt ℝ (gamma B k p q) y := fun p q =>
        differentiableAt_of_contDiffOn hG.isOpen (contDiffOn_gamma hB k p q) hy
      simp only [field_apply]
      rw [pd_sum _ (fun p _ => DifferentiableAt.fun_sum fun q _ =>
        (d1 p q).fun_mul ((d2 p q).fun_sub (d3 p q)))]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [pd_sum _ (fun q _ => (d1 p q).fun_mul ((d2 p q).fun_sub (d3 p q)))]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [pd_mul (d1 p q) ((d2 p q).fun_sub (d3 p q)), pd_sub (d2 p q) (d3 p q)]
    simp only [key G₁ h₁, key G₂ h₂, hdi, hgam, hdG, ← hi, add_sub_right_comm, mul_add,
      Finset.sum_add_distrib]
    ring
  have hric : ric G₁ i j y = ric G₂ i j y +
      ∑ p, ∑ q, ginv G₁ p q y * (Q q p i j - Q i p q j) := by
    simp only [ric, riem_eq h₁ hy, riem_eq h₂ hy, hgam, hdG, mul_sub, Finset.sum_sub_distrib,
      Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun p q => ginv G₁ p q y * Q q p i j),
      Finset.sum_comm (f := fun p q => ginv G₁ p q y * Q i p q j)]
    ring
  have hcon : ∀ a c, ∑ k, (∑ p, ∑ q, ginv G₁ p q y * ∑ l, ginv G₁ l k y * Q a l p q) *
      gram G₁ y k c = ∑ p, ∑ q, ginv G₁ p q y * Q a c p q := by
    intro a c
    have e : ∀ p q, ∑ k, (∑ l, ginv G₁ l k y * Q a l p q) * gram G₁ y k c = Q a c p q :=
      fun p q => by
      simp only [Finset.sum_mul]
      rw [Finset.sum_comm]
      have : ∀ l k, ginv G₁ l k y * Q a l p q * gram G₁ y k c =
          Q a l p q * (ginv G₁ l k y * gram G₁ y k c) := fun l k => by ring
      simp only [this, ← Finset.mul_sum, sum_ginv_mul_gram h₁ hy, sum_delta_mul]
    calc _ = ∑ p, ∑ q, ginv G₁ p q y * ∑ k, (∑ l, ginv G₁ l k y * Q a l p q) *
          gram G₁ y k c := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun p _ => Finset.sum_comm
      _ = _ := by simp only [e]
  have hsymm : ∀ k, gram G₁ y i k = gram G₁ y k i := fun k => gram_symm h₁ y i k
  rw [operator_vec h₁ hB hy, operator_vec h₂ hB hy, hric]
  simp only [hW, hp, hdW, ← hg, add_mul, Finset.sum_add_distrib, hsymm, hcon]
  have hab : ∀ a b c d, S a b c d = S b a c d := fun a b c d => by
    simp only [hS, hessGram, pd_comm h₁.isOpen (contDiffOn_gram h₁ c d) hy a b,
      pd_comm h₁.isOpen (contDiffOn_gram h₂ c d) hy a b]
  have hcd : ∀ a b c d, S a b c d = S a b d c := fun a b c d => by
    simp only [hS, hessGram, funext fun z => gram_symm h₁ z c d,
      funext fun z => gram_symm h₂ z c d]
  set E := fun p q => -2 * (Q q p i j - Q i p q j) + Q i j p q + Q j i p q - S p q i j with hE
  have hzero : ∀ p q, E p q + E q p = 0 := fun p q => by
    simp only [hE, hQ]
    linarith [hab p q i j, hab q i j p, hab p i j q, hab q j i p, hab p j i q, hcd i p q j,
      hcd i q p j, hcd j p q i, hcd j q p i, hcd i j p q, hcd j i p q, hab i j p q, hab i j q p,
      hcd p i q j, hcd q i p j, hcd q j i p, hcd p j i q, hcd q i j p, hcd p i j q]
  have hsum : ∑ p, ∑ q, ginv G₁ p q y * E p q = 0 := by
    have h2 : ∑ p, ∑ q, ginv G₁ p q y * E p q = ∑ p, ∑ q, ginv G₁ p q y * E q p := by
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by
        rw [ginv_symm h₁ y q p]
    have h3 : (∑ p, ∑ q, ginv G₁ p q y * E p q) + ∑ p, ∑ q, ginv G₁ p q y * E q p = 0 := by
      simp only [← Finset.sum_add_distrib, ← mul_add, hzero, mul_zero, Finset.sum_const_zero]
    linarith
  simp only [hE, mul_sub, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    mul_left_comm _ (-2 : ℝ), ← Finset.mul_sum] at hsum
  simp only [hS, mul_sub, Finset.sum_sub_distrib] at hsum ⊢
  linarith

end Riemannian.DeTurck
