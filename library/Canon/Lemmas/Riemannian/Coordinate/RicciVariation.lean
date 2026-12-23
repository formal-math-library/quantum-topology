/-
The variation of the Ricci tensor in the direction `-2 Ric`, in index notation.
-/
import Canon.Lemmas.Riemannian.Coordinate.Bianchi
import Canon.Lemmas.Riemannian.Coordinate.CovariantThree

/-!
# The variation of the Ricci tensor under Ricci flow

* `Riemannian.Coord.gammaRate`: the rate `-g^kl (∇_i R_jl + ∇_j R_il - ∇_l R_ij)` of the
  Christoffel symbols.
* `Riemannian.Coord.lap2`: the Laplacian of a two-tensor.
* `Riemannian.Coord.ricRate`: the right side `Δ R_jk + reaction` of the evolution of the Ricci
  tensor.
* `Riemannian.Coord.variation_ric`: the first variation of the Ricci tensor is `ricRate`.
-/

open scoped ContDiff Topology
open Finset

namespace Riemannian

namespace Coord

variable {n : ℕ} (g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ)

/-- The covariant components `-(∇_a R_bc + ∇_b R_ac - ∇_c R_ab)` of the rate of the connection. -/
noncomputable def gammaRateLower (a b c : Fin n) (y : Space n) : ℝ :=
  -(cov2 g (ric g) a b c y + cov2 g (ric g) b a c y - cov2 g (ric g) c a b y)

/-- The rate of change of `Γ^k_ij` under Ricci flow. -/
noncomputable def gammaRate (k i j : Fin n) (y : Space n) : ℝ :=
  ∑ l, ginv g k l y * gammaRateLower g i j l y

/-- The Laplacian `g^il ∇_i ∇_l S_jk` of a two-tensor. -/
noncomputable def lap2 (S : Fin n → Fin n → Space n → ℝ) (j k : Fin n) (y : Space n) : ℝ :=
  ∑ i, ∑ l, ginv g i l y * cov3 g (cov2 g S) i l j k y

/-- The contraction `g^il R_ijk^m R_ml` of the curvature with the Ricci tensor. -/
noncomputable def riemRic (j k : Fin n) (y : Space n) : ℝ :=
  ∑ i, ∑ l, ginv g i l y * ∑ m, riem g i j k m y * ric g m l y

/-- The contraction `g^pq R_jp R_qk` of the Ricci tensor with itself. -/
noncomputable def ricSq (j k : Fin n) (y : Space n) : ℝ :=
  ∑ p, ∑ q, ginv g p q y * (ric g j p y * ric g q k y)

/-- The right side of the evolution equation of the Ricci tensor under Ricci flow. -/
noncomputable def ricRate (j k : Fin n) (y : Space n) : ℝ :=
  lap2 g (ric g) j k y + riemRic g j k y + riemRic g k j y - 2 * ricSq g j k y

variable {g} {U : Set (Space n)} {y : Space n}

/-- Raising the last index of a three-tensor commutes with covariant differentiation. -/
theorem sum_ginv_cov3_raise (hg : IsMetricOn g U) (hy : y ∈ U)
    {F : Fin n → Fin n → Fin n → Space n → ℝ} (hF : ∀ a b c, DifferentiableAt ℝ (F a b c) y)
    (i j k l : Fin n) :
    pd i (fun z => ∑ p, ginv g l p z * F j k p z) y
        + ∑ m, gamma g l i m y * (∑ p, ginv g m p y * F j k p y)
        - ∑ m, gamma g m i j y * (∑ p, ginv g l p y * F m k p y)
        - ∑ m, gamma g m i k y * (∑ p, ginv g l p y * F j m p y) =
      ∑ p, ginv g l p y * cov3 g F i j k p y := by
  have hd : ∀ p, DifferentiableAt ℝ (ginv g l p) y := fun p =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ginv hg l p) hy
  have e1 : ∑ p, (∑ m, gamma g l i m y * ginv g m p y) * F j k p y =
      ∑ m, gamma g l i m y * (∑ p, ginv g m p y * F j k p y) := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
  have e2 : ∑ p, (∑ m, gamma g p i m y * ginv g l m y) * F j k p y =
      ∑ p, ginv g l p y * ∑ m, gamma g m i p y * F j k m y := by
    simp only [sum_mul, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
  have e3 : ∑ p, ginv g l p y * ∑ m, gamma g m i j y * F m k p y =
      ∑ m, gamma g m i j y * (∑ p, ginv g l p y * F m k p y) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
  have e4 : ∑ p, ginv g l p y * ∑ m, gamma g m i k y * F j m p y =
      ∑ m, gamma g m i k y * (∑ p, ginv g l p y * F j m p y) := by
    simp only [mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun m _ => sum_congr rfl fun p _ => by ring
  rw [pd_sum (F := fun p z => ginv g l p z * F j k p z) _ fun p _ => (hd p).mul (hF j k p)]
  simp only [fun p => pd_mul (hd p) (hF j k p) i, pd_ginv hg hy, cov3, sub_mul, neg_mul, mul_sub,
    sum_add_distrib, sum_sub_distrib, sum_neg_distrib, e1, e2, e3, e4]
  ring

/-- The first variation of `R_jk = ∂_i Γ^i_jk - ∂_j Γ^i_ik + ΓΓ - ΓΓ` in a direction obtained by
raising the last index of a three-tensor. -/
theorem variation_eq_sum_cov3 (hg : IsMetricOn g U) (hy : y ∈ U)
    {F : Fin n → Fin n → Fin n → Space n → ℝ} (hF : ∀ a b c, DifferentiableAt ℝ (F a b c) y)
    (D : Fin n → Fin n → Fin n → Space n → ℝ)
    (hD : ∀ l a b, D l a b = fun z => ∑ p, ginv g l p z * F a b p z) (j k : Fin n) :
    ∑ i, (pd i (D i j k) y - pd j (D i i k) y
        + ∑ m, (D i i m y * gamma g m j k y + gamma g i i m y * D m j k y)
        - ∑ m, (D i j m y * gamma g m i k y + gamma g i j m y * D m i k y)) =
      ∑ i, ∑ p, ginv g i p y * (cov3 g F i j k p y - cov3 g F j i k p y) := by
  refine sum_congr rfl fun i _ => ?_
  have h1 := sum_ginv_cov3_raise hg hy hF i j k i
  have h2 := sum_ginv_cov3_raise hg hy hF j i k i
  have e : ∀ l a b z, (∑ p, ginv g l p z * F a b p z) = D l a b z := fun l a b z => by rw [hD]
  simp only [e] at h1 h2
  have h4 : ∑ m, gamma g m j i y * D i m k y = ∑ m, gamma g m i j y * D i m k y :=
    sum_congr rfl fun m _ => by rw [gamma_symm hg y m j i]
  have h3 : ∀ a b, ∑ m, D i a m y * gamma g m b k y = ∑ m, gamma g m b k y * D i a m y :=
    fun a b => sum_congr rfl fun m _ => mul_comm _ _
  rw [h4] at h2
  simp only [mul_sub, sum_sub_distrib, sum_add_distrib, h3]
  rw [← h1, ← h2]
  ring

/-- The covariant derivative of the rate of the connection through second covariant derivatives
of the Ricci tensor. -/
theorem cov3_gammaRateLower (hg : IsMetricOn g U) (hy : y ∈ U) (i a b c : Fin n) :
    cov3 g (gammaRateLower g) i a b c y =
      -(cov3 g (cov2 g (ric g)) i a b c y + cov3 g (cov2 g (ric g)) i b a c y
        - cov3 g (cov2 g (ric g)) i c a b y) := by
  have hC : ∀ p q r, DifferentiableAt ℝ (cov2 g (ric g) p q r) y := fun p q r =>
    differentiableAt_of_contDiffOn hg.isOpen
      (contDiffOn_cov2 hg (contDiffOn_ric hg) p q r) hy
  have hp : pd i (gammaRateLower g a b c) y = -(pd i (cov2 g (ric g) a b c) y
      + pd i (cov2 g (ric g) b a c) y - pd i (cov2 g (ric g) c a b) y) := by
    show pd i (fun z => -(cov2 g (ric g) a b c z + cov2 g (ric g) b a c z
      - cov2 g (ric g) c a b z)) y = _
    rw [pd_neg, pd_sub ((hC a b c).fun_add (hC b a c)) (hC c a b), pd_add (hC a b c) (hC b a c)]
  simp only [cov3, hp, gammaRateLower, mul_neg, mul_add, mul_sub, sum_neg_distrib, sum_add_distrib,
    sum_sub_distrib]
  ring

/-- The first variation of the Ricci tensor along the rate of the connection of a Ricci flow. -/
theorem variation_ric (hg : IsMetricOn g U) (hy : y ∈ U) (j k : Fin n) :
    ∑ i, (pd i (gammaRate g i j k) y - pd j (gammaRate g i i k) y
        + ∑ m, (gammaRate g i i m y * gamma g m j k y + gamma g i i m y * gammaRate g m j k y)
        - ∑ m, (gammaRate g i j m y * gamma g m i k y + gamma g i j m y * gammaRate g m i k y)) =
      ricRate g j k y := by
  have hs : ∀ z ∈ U, ∀ a b, ric g a b z = ric g b a z := fun z hz a b => ric_symm hg hz a b
  have hb : ∀ z ∈ U, ∀ j,
      ∑ i, ∑ l, ginv g i l z * cov2 g (ric g) i l j z = pd j (scal g) z / 2 :=
    fun z hz j => contracted_bianchi hg hz j
  have hF : ∀ a b c, DifferentiableAt ℝ (gammaRateLower g a b c) y := fun a b c =>
    (((differentiableAt_of_contDiffOn hg.isOpen
      (contDiffOn_cov2 hg (contDiffOn_ric hg) a b c) hy).fun_add
        (differentiableAt_of_contDiffOn hg.isOpen
          (contDiffOn_cov2 hg (contDiffOn_ric hg) b a c) hy)).fun_sub
      (differentiableAt_of_contDiffOn hg.isOpen
        (contDiffOn_cov2 hg (contDiffOn_ric hg) c a b) hy)).fun_neg
  rw [variation_eq_sum_cov3 hg hy hF (gammaRate g) fun _ _ _ => rfl]
  set T := cov3 g (cov2 g (ric g)) with hT
  have hC : ∀ a b c, DifferentiableAt ℝ (cov2 g (ric g) a b c) y := fun a b c =>
    differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_cov2 hg (contDiffOn_ric hg) a b c) hy
  have hsym : ∀ z ∈ U, ∀ a b c, cov2 g (ric g) a b c z = cov2 g (ric g) a c b z :=
    fun z hz a b c => cov2_symm hg hz hs a b c
  -- the second derivatives are symmetric in the last two slots
  have hT2 : ∀ a b c d, T a b c d y = T a b d c y := fun a b c d => by
    simp only [hT, cov3, hsym y hy]
    rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) fun z hz => hsym z hz b c d)]
    ring
  -- the trace in the last two slots is the Hessian of the scalar curvature
  have hA : ∀ a b, ∑ i, ∑ p, ginv g i p y * T a b i p y = hess g (scal g) a b y := fun a b => by
    rw [hT, sum_ginv_cov3 hg hy hC a b]
    have e : ∀ c, ∀ z ∈ U,
        (∑ p, ∑ q, ginv g p q z * cov2 g (ric g) c p q z) = pd c (scal g) z := fun c z hz =>
      sum_ginv_cov2 hg hz (fun p q =>
        differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_ric hg p q) hz) c
    simp only [hess, cov1]
    rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) (e b))]
    simp only [e _ y hy]
  -- the divergence is half of it
  have hB : ∀ a b, ∑ i, ∑ p, ginv g i p y * T a i b p y = hess g (scal g) a b y / 2 := by
    intro a b
    have e1 : ∀ i p, T a i b p y =
        cov3 g (fun q r s => cov2 g (ric g) r q s) a b i p y := fun i p => by
      simp only [hT, cov3]
      ring
    simp only [e1]
    rw [sum_ginv_cov3 hg hy (fun q r s => hC r q s) a b]
    have e : ∀ c, ∀ z ∈ U,
        (∑ p, ∑ q, ginv g p q z * cov2 g (ric g) p c q z) = 1 / 2 * pd c (scal g) z :=
      fun c z hz => by
        rw [show 1 / 2 * pd c (scal g) z = pd c (scal g) z / 2 by ring, ← hb z hz c]
        exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by rw [hsym z hz p c q]
    simp only [hess, cov1]
    rw [pd_congr (Filter.eventually_of_mem (hg.isOpen.mem_nhds hy) (e b)), pd_const_mul
      (differentiableAt_of_contDiffOn hg.isOpen (contDiffOn_pd hg.isOpen (contDiffOn_scal hg) b)
        hy)]
    simp only [e _ y hy, sub_div, sum_div]
    congr 1
    · ring
    · exact sum_congr rfl fun m _ => by ring
  -- commuting the two derivatives
  have hR : ∀ i a b c, T i a b c y = T a i b c y
      + (-∑ m, riem g i a b m y * ric g m c y - ∑ m, riem g i a c m y * ric g b m y) :=
    fun i a b c => by rw [← cov3_cov2_sub hg hy (contDiffOn_ric hg) i a b c, hT]; ring
  -- the trace of the curvature in its first and third slots is minus the Ricci tensor
  have hX : ∀ a b, ∑ i, ∑ p, ginv g i p y * (∑ m, riem g i a p m y * ric g b m y) =
      -ricSq g a b y := fun a b => by
    have hr : ∀ i p m, riem g i a p m y =
        -∑ s, ∑ q, ginv g m s y * riem g i a s q y * gram g y q p := by
      intro i p m
      have hlow : ∀ c d, g y (curvature g y (vec i) (vec a) (vec c)) (vec d) =
          ∑ q, riem g i a c q y * gram g y q d := fun c d => bilin_eq_sum (g y) _ _
      have e : ∀ s, ∑ q, riem g i a s q y * gram g y q p =
          -∑ q, riem g i a p q y * gram g y q s := fun s => by
        rw [← hlow, ← hlow]
        exact hg.apply_curvature_swap hy _ _ _ _
      rw [show ∑ s, ∑ q, ginv g m s y * riem g i a s q y * gram g y q p =
          -∑ s, ginv g m s y * ∑ q, riem g i a p q y * gram g y q s from by
        rw [← sum_neg_distrib]
        exact sum_congr rfl fun s _ => by rw [← mul_neg, ← e, mul_sum]; simp only [mul_assoc],
        neg_neg]
      have : ∀ q, ∑ s, ginv g m s y * gram g y q s = if m = q then 1 else 0 := fun q => by
        rw [← sum_ginv_mul_gram hg hy m q]
        exact sum_congr rfl fun s _ => by rw [gram_symm hg y q s]
      calc riem g i a p m y
          = ∑ q, riem g i a p q y * ∑ s, ginv g m s y * gram g y q s := by simp [this]
        _ = _ := by
          simp only [mul_sum]
          rw [sum_comm]
          exact sum_congr rfl fun s _ => sum_congr rfl fun q _ => by ring
    have key : ∀ i m, ∑ p, ginv g i p y * riem g i a p m y =
        -∑ s, ginv g m s y * riem g i a s i y := fun i m => by
      rw [show ∑ p, ginv g i p y * riem g i a p m y = ∑ p, ginv g i p y *
          (-∑ s, ∑ q, ginv g m s y * riem g i a s q y * gram g y q p) from
        sum_congr rfl fun p _ => by rw [← hr i p m]]
      simp only [mul_neg, sum_neg_distrib, neg_inj, mul_sum]
      rw [sum_comm]
      refine sum_congr rfl fun s _ => ?_
      rw [sum_comm]
      have : ∀ q, ∑ p, ginv g i p y * gram g y q p = if i = q then 1 else 0 := fun q => by
        rw [← sum_ginv_mul_gram hg hy i q]
        exact sum_congr rfl fun p _ => by rw [gram_symm hg y q p]
      calc ∑ q, ∑ p, ginv g i p y * (ginv g m s y * riem g i a s q y * gram g y q p)
          = ∑ q, ginv g m s y * riem g i a s q y * ∑ p, ginv g i p y * gram g y q p :=
            sum_congr rfl fun q _ => by
              rw [mul_sum]; exact sum_congr rfl fun p _ => by ring
        _ = _ := by simp [this]
    calc ∑ i, ∑ p, ginv g i p y * (∑ m, riem g i a p m y * ric g b m y)
        = ∑ m, (∑ i, ∑ p, ginv g i p y * riem g i a p m y) * ric g b m y := by
          simp only [mul_sum, sum_mul]
          rw [sum_congr rfl fun i _ => sum_comm, sum_comm]
          exact sum_congr rfl fun m _ => sum_congr rfl fun i _ => sum_congr rfl fun p _ => by ring
      _ = -∑ m, ∑ s, ginv g m s y * (ric g a s y * ric g b m y) := by
          have e : ∀ m, ∑ i, ∑ p, ginv g i p y * riem g i a p m y =
              -∑ s, ginv g m s y * ric g a s y := fun m => by
            simp only [key, sum_neg_distrib, neg_inj]
            rw [sum_comm]
            exact sum_congr rfl fun s _ => by rw [ric, mul_sum]
          simp only [e, neg_mul, sum_neg_distrib, sum_mul, mul_assoc]
      _ = -ricSq g a b y := by
          rw [neg_inj, ricSq, sum_comm]
          exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
            rw [ginv_symm hg, hs y hy b q]
  have hswap : ∑ i, ∑ p, ginv g i p y * T i p j k y = lap2 g (ric g) j k y := rfl
  have h6 : ∑ i, ∑ p, ginv g i p y * T j p i k y = ∑ i, ∑ p, ginv g i p y * T j i k p y := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_congr rfl fun p _ => by rw [ginv_symm hg, hT2]
  have hsq : ricSq g k j y = ricSq g j k y := by
    rw [ricSq, ricSq, sum_comm]
    exact sum_congr rfl fun p _ => sum_congr rfl fun q _ => by
      rw [ginv_symm hg, hs y hy k q, hs y hy p j]; ring
  have hsplit : ∀ a b, ∑ i, ∑ p, ginv g i p y * T i a b p y =
      hess g (scal g) a b y / 2 - riemRic g a b y + ricSq g a b y := fun a b => by
    simp only [hR _ a b, mul_add, mul_sub, mul_neg, sum_add_distrib, sum_sub_distrib,
      sum_neg_distrib, hB, hX, riemRic]
    ring
  simp only [cov3_gammaRateLower hg hy, ← hT, mul_sub, mul_neg, mul_add, sum_sub_distrib,
    sum_neg_distrib, sum_add_distrib, hswap, h6, hsplit, hA, hB]
  rw [hess_symm hg (contDiffOn_scal hg) hy k j, hsq, ricRate]
  ring

end Coord

end Riemannian
