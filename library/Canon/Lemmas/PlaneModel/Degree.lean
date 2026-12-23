/-
Two meromorphic functions on a compact Riemann surface satisfy an equation of bounded degree.
-/
import Canon.Lemmas.StatementNotions.EynardOrantin.Polynomial
import Mathlib.Algebra.MvPolynomial.NoZeroDivisors

/-!
# The degree of the equation of two functions

Two meromorphic functions `l` and `x` on a compact connected Riemann surface satisfy a polynomial
equation.  Its degree in `l` can be taken to be at most the number of poles of `x`, which is the
number of points of a fibre of `x`.

## Main definition

* `PlaneModel.poleNumber`: the number of poles, with multiplicities.

## Main result

* `PlaneModel.exists_irreducible_degreeOf_le`: an irreducible equation of this degree.
-/

noncomputable section

namespace PlaneModel

open Filter Set StableMappingClass.Moduli EynardOrantin MvPolynomial
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {l x : X → ℂ}

/-- The order of the pole of a function at a point, zero if there is none. -/
def poleOrder (x : X → ℂ) (p : X) : ℤ :=
  max 0 (-(RiemannSurface.order x p).untop₀)

/-- The number of poles of a function, with multiplicities. -/
def poleNumber (x : X → ℂ) : ℕ :=
  (∑ᶠ p, poleOrder x p).toNat

theorem poleOrder_nonneg (p : X) : 0 ≤ poleOrder x p :=
  le_max_left _ _

theorem coe_poleNumber : (poleNumber x : ℤ) = ∑ᶠ p, poleOrder x p :=
  Int.toNat_of_nonneg (finsum_nonneg poleOrder_nonneg)

/-- The monomials of degree at most `N` in the first variable and `n` in the second. -/
def exponent (N n : ℕ) : Fin (N + 1) × Fin (n + 1) ↪ (Fin 2 →₀ ℕ) where
  toFun k := Finsupp.equivFunOnFinite.symm ![k.1, k.2]
  inj' k m hkm := by
    have h1 := congrArg (fun v : Fin 2 →₀ ℕ => (v 0, v 1)) hkm
    simpa [Prod.ext_iff, Fin.ext_iff] using h1

/-- The polynomial with given coefficients at these monomials. -/
def polynomial {N n : ℕ} (c : Fin (N + 1) × Fin (n + 1) → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ k, monomial (exponent N n k) (c k)

theorem polynomial_ne_zero {N n : ℕ} {c : Fin (N + 1) × Fin (n + 1) → ℂ} (hc : c ≠ 0) :
    polynomial c ≠ 0 := fun h => hc <| funext fun k => by
  have h1 := congrArg (coeff (exponent N n k)) h
  simpa [polynomial, coeff_sum, coeff_monomial] using h1

theorem degreeOf_polynomial_le {N n : ℕ} (c : Fin (N + 1) × Fin (n + 1) → ℂ) :
    degreeOf 0 (polynomial c) ≤ N := by
  classical
  refine (degreeOf_sum_le 0 _ _).trans (Finset.sup_le fun k _ => ?_)
  by_cases hk : c k = 0
  · simp [hk]
  · rw [degreeOf_monomial_eq _ _ hk]
    exact Nat.lt_succ_iff.1 k.1.2

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] in
theorem evalPolynomial_polynomial {N n : ℕ} (c : Fin (N + 1) × Fin (n + 1) → ℂ) (p : X) :
    evalPolynomial l x (polynomial c) p = ∑ k, c k * (l p ^ (k.1 : ℕ) * x p ^ (k.2 : ℕ)) := by
  rw [evalPolynomial, polynomial, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
  rfl

/-- The order of a monomial in two functions. -/
theorem neg_le_meromorphicOrderAt {F H : ℂ → ℂ} {a : ℂ} {r s : ℤ} (hF : MeromorphicAt F a)
    (hH : MeromorphicAt H a) (hr : meromorphicOrderAt F a = r) (hs : meromorphicOrderAt H a = s)
    {N n i j : ℕ} (hi : i ≤ N) (hj : j ≤ n) (c : ℂ) :
    ((-(N * max 0 (-r) + n * max 0 (-s)) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z => c * (F z ^ i * H z ^ j)) a := by
  classical
  have h1 : (fun z => c * (F z ^ i * H z ^ j)) = (fun _ => c) * (F ^ i * H ^ j) := rfl
  have h2 : meromorphicOrderAt (F ^ i * H ^ j) a = ((i * r + j * s : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_mul (hF.pow i) (hH.pow j), meromorphicOrderAt_pow hF,
      meromorphicOrderAt_pow hH, hr, hs]
    push_cast
    rfl
  have h3 : ∀ (k m : ℕ) (t : ℤ), k ≤ m → -(m * max 0 (-t)) ≤ k * t := fun k m t hk => by
    have h5 := mul_le_mul_of_nonneg_right (Int.ofNat_le.2 hk) (le_max_left 0 (-t))
    have h6 := mul_le_mul_of_nonneg_left (le_max_right 0 (-t)) (Int.natCast_nonneg k)
    linarith
  have h4 := add_le_add (h3 i N r hi) (h3 j n s hj)
  rw [h1, meromorphicOrderAt_mul (.const c a) ((hF.pow i).mul (hH.pow j)), h2,
    meromorphicOrderAt_const]
  split_ifs
  · rw [top_add]
    exact le_top
  · rw [zero_add]
    exact_mod_cast (by linarith : -((N : ℤ) * max 0 (-r) + n * max 0 (-s)) ≤ i * r + j * s)

/-- If a polynomial other than zero vanishes on the image of two functions, so does an irreducible
factor. -/
theorem exists_irreducible_dvd (hl : RiemannSurface.MeromorphicOn l univ)
    (hx : RiemannSurface.MeromorphicOn x univ) {p : X} {P : MvPolynomial (Fin 2) ℂ} (hP : P ≠ 0)
    (hPp : RiemannSurface.order (evalPolynomial l x P) p = ⊤) :
    ∃ E, Irreducible E ∧ E ∣ P ∧ RiemannSurface.order (evalPolynomial l x E) p = ⊤ := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hP
  | unit u hu =>
    obtain ⟨a, ha, rfl⟩ := isUnit_iff_eq_C_of_isReduced.1 hu
    rw [order_C ha.ne_zero] at hPp
    exact absurd hPp WithTop.zero_ne_top
  | mul P E h0 hE ih =>
    rw [order_mul hl hx, WithTop.add_eq_top] at hPp
    rcases hPp with h1 | h1
    · exact ⟨E, hE, dvd_mul_right E P, h1⟩
    · obtain ⟨F, hF, hFP, hFp⟩ := ih h0 h1
      exact ⟨F, hF, hFP.mul_left E, hFp⟩

/-- At a pole a function less a constant has the order of the function. -/
theorem order_sub_const_of_neg {p : X} (w : ℂ) (h : RiemannSurface.order x p < 0) :
    RiemannSurface.order (fun q => x q - w) p = RiemannSurface.order x p := by
  show meromorphicOrderAt ((x ∘ (chartAt ℂ p).symm) + fun _ => -w) _ = _
  exact meromorphicOrderAt_add_eq_left_of_lt (MeromorphicAt.const _ _)
    (lt_of_lt_of_le h analyticAt_const.meromorphicOrderAt_nonneg)

/-- A function less a constant has the poles of the function. -/
theorem poleOrder_sub_const (hx : RiemannSurface.MeromorphicOn x univ) (w : ℂ) (p : X) :
    poleOrder (fun q => x q - w) p = poleOrder x p := by
  by_cases h : RiemannSurface.order x p < 0
  · rw [poleOrder, order_sub_const_of_neg w h, poleOrder]
  · have h1 : 0 ≤ RiemannSurface.order (fun q => x q - w) p := by
      show _ ≤ meromorphicOrderAt ((x ∘ (chartAt ℂ p).symm) + fun _ => -w) _
      exact (le_min (not_lt.1 h) analyticAt_const.meromorphicOrderAt_nonneg).trans
        (meromorphicOrderAt_add (hx p trivial) (MeromorphicAt.const _ _))
    have h2 : ∀ u : X → ℂ, 0 ≤ RiemannSurface.order u p → poleOrder u p = 0 := fun u hu =>
      max_eq_left (neg_nonpos.2 (WithTop.untop₀_nonneg.2 hu))
    rw [h2 _ h1, h2 _ (not_lt.1 h)]

variable [CompactSpace X] [ConnectedSpace X]

omit [ConnectedSpace X] in
/-- A function takes each value as often as it has poles. -/
theorem finsum_max_order (hx : RiemannSurface.MeromorphicOn x univ) {w : ℂ}
    (hne : ∀ p, RiemannSurface.order (fun q => x q - w) p ≠ ⊤) :
    ∑ᶠ p, max 0 (RiemannSurface.order (fun q => x q - w) p).untop₀ = poleNumber x := by
  have hm : RiemannSurface.MeromorphicOn (fun q => x q - w) univ := fun p hp =>
    (hx p hp).sub (MeromorphicAt.const w _)
  have hfin := finite_setOf_order_ne_zero hm hne
  have h1 := finsum_order_eq_zero hm hne
  have h2 : ∀ p, (RiemannSurface.order (fun q => x q - w) p).untop₀ =
      max 0 (RiemannSurface.order (fun q => x q - w) p).untop₀ +
        -poleOrder (fun q => x q - w) p := fun p => by
    rw [poleOrder]
    omega
  rw [finsum_congr h2, finsum_add_distrib (hfin.subset fun p hp h => hp (by simp [h]))
    (hfin.subset fun p hp h => hp (by simp [poleOrder, h])), finsum_neg_distrib,
    finsum_congr (poleOrder_sub_const hx w), ← coe_poleNumber] at h1
  linarith

/-- Two functions other than zero satisfy an equation of degree in the first at most the number of
poles of the second. -/
theorem exists_degreeOf_le (hl : RiemannSurface.MeromorphicOn l univ)
    (hx : RiemannSurface.MeromorphicOn x univ) (hl0 : ∀ p, RiemannSurface.order l p ≠ ⊤)
    (hx0 : ∀ p, RiemannSurface.order x p ≠ ⊤) :
    ∃ P ≠ 0, degreeOf 0 P ≤ poleNumber x ∧
      ∃ p, RiemannSurface.order (evalPolynomial l x P) p = ⊤ := by
  have hfinl := finite_setOf_order_ne_zero hl hl0
  have hfinx := finite_setOf_order_ne_zero hx hx0
  set N := poleNumber x with hN
  set L := poleNumber l with hL
  set n : ℕ := N * L + 1 with hn
  set D : ℕ := N * L + n * N with hD
  set α : X → ℤ := fun p => N * poleOrder l p + n * poleOrder x p with hα
  have hsl : (Function.support (poleOrder l)).Finite := hfinl.subset fun p hp h0 =>
    hp (by simp [poleOrder, h0])
  have hsx : (Function.support (poleOrder x)).Finite := hfinx.subset fun p hp h0 =>
    hp (by simp [poleOrder, h0])
  have hsupp : (Function.support α).Finite := (hsl.union hsx).subset fun p hp => by
    by_contra hp'
    simp only [mem_union, Function.mem_support, not_or, not_not] at hp'
    exact hp (by simp [hα, hp'.1, hp'.2])
  have hD' : (D : ℤ) = ∑ᶠ p, α p := by
    rw [hα, finsum_add_distrib (hsl.subset fun p hp h => hp (by simp [h]))
      (hsx.subset fun p hp h => hp (by simp [h])), ← mul_finsum, ← mul_finsum, ← coe_poleNumber,
      ← coe_poleNumber, hD]
    push_cast
    ring
  obtain ⟨p₀⟩ := (inferInstance : Nonempty X)
  set φ := chartAt ℂ p₀ with hφ
  obtain ⟨z, hzφ, hzl, hzx⟩ : ∃ z ∈ φ.target, AnalyticAt ℂ (l ∘ φ.symm) z ∧
      AnalyticAt ℂ (x ∘ φ.symm) z := by
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (((hl p₀ trivial).eventually_analyticAt.and
      (hx p₀ trivial).eventually_analyticAt).and (mem_nhdsWithin_of_mem_nhds
        (φ.open_target.mem_nhds (mem_chart_target ℂ p₀)))).exists
    exact ⟨z, h3, h1, h2⟩
  set q := φ.symm z with hq
  have hord (u : X → ℂ) : RiemannSurface.order u q = meromorphicOrderAt (u ∘ φ.symm) z := by
    rw [order_eq_meromorphicOrderAt u (φ.map_target hzφ), φ.right_inv hzφ]
  have hαq : α q = 0 := by
    have h1 : ∀ u : X → ℂ, AnalyticAt ℂ (u ∘ φ.symm) z → poleOrder u q = 0 :=
      fun u hu => max_eq_left (neg_nonpos.2 (WithTop.untop₀_nonneg.2 (by
        rw [hord]
        exact hu.meromorphicOrderAt_nonneg)))
    simp [hα, h1 l hzl, h1 x hzx]
  let M : Matrix (Fin (D + 1)) (Fin (N + 1) × Fin (n + 1)) ℂ := fun m k =>
    iteratedDeriv m (fun w => (l ∘ φ.symm) w ^ (k.1 : ℕ) * (x ∘ φ.symm) w ^ (k.2 : ℕ)) z
  obtain ⟨c, hcM, hc⟩ := (LinearMap.ker M.mulVecLin).ne_bot_iff.1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hn, hD]
      nlinarith))
  refine ⟨polynomial c, polynomial_ne_zero hc, degreeOf_polynomial_le c, ?_⟩
  by_contra! hne
  set G := evalPolynomial l x (polynomial c) with hG
  have hGm : RiemannSurface.MeromorphicOn G univ := meromorphicOn_evalPolynomial hl hx _
  have hGe : ∀ p, G ∘ (chartAt ℂ p).symm = fun w => ∑ k, c k *
      ((l ∘ (chartAt ℂ p).symm) w ^ (k.1 : ℕ) *
        (x ∘ (chartAt ℂ p).symm) w ^ (k.2 : ℕ)) := fun p => funext fun w =>
    evalPolynomial_polynomial c _
  have h1 : ∀ p, -α p ≤ (RiemannSurface.order G p).untop₀ := fun p => by
    have h2 : ((-α p : ℤ) : WithTop ℤ) ≤ RiemannSurface.order G p := by
      rw [RiemannSurface.order, hGe]
      refine le_meromorphicOrderAt_sum _ (fun k _ => ?_) fun k _ => ?_
      · exact (MeromorphicAt.const _ _).mul (((hl p trivial).pow _).mul ((hx p trivial).pow _))
      · exact neg_le_meromorphicOrderAt (hl p trivial) (hx p trivial)
          (WithTop.coe_untop₀_of_ne_top (hl0 p)).symm (WithTop.coe_untop₀_of_ne_top (hx0 p)).symm
          (Nat.lt_succ_iff.1 k.1.2) (Nat.lt_succ_iff.1 k.2.2) _
    rw [← WithTop.coe_untop₀_of_ne_top (hne p)] at h2
    exact_mod_cast h2
  have h2 : (D + 1 : ℤ) ≤ (RiemannSurface.order G q).untop₀ := by
    have h3 : ∀ k : Fin (N + 1) × Fin (n + 1), AnalyticAt ℂ (fun w => (l ∘ φ.symm) w ^ (k.1 : ℕ) *
        (x ∘ φ.symm) w ^ (k.2 : ℕ)) z := fun k => (hzl.pow _).mul (hzx.pow _)
    have h4 : AnalyticAt ℂ (G ∘ φ.symm) z := by
      rw [hGe p₀]
      exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (h3 k)
    have h5 : ((D + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (G ∘ φ.symm) z := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h4]
      intro m hm
      have h6 : ∑ k, M ⟨m, hm⟩ k * c k = 0 := congrFun (LinearMap.mem_ker.1 hcM) ⟨m, hm⟩
      rw [hGe p₀, ← h6]
      refine (iteratedDeriv_fun_sum fun k _ => (analyticAt_const.mul (h3 k)).contDiffAt).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      rw [mul_comm (M _ _)]
      exact iteratedDeriv_const_mul_field _ _
    have h6 : ((D + 1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order G q := by
      rw [hord, h4.meromorphicOrderAt_eq]
      generalize analyticOrderAt (G ∘ φ.symm) z = k at h5
      cases k with
      | top => exact le_top
      | coe k =>
        rw [ENat.map_natCast]
        exact_mod_cast h5
    rw [← WithTop.coe_untop₀_of_ne_top (hne q)] at h6
    exact_mod_cast h6
  classical
  have hs1 : (fun p => -α p).HasFiniteSupport := hsupp.subset fun p hp h => hp (by simp [h])
  have hs2 : (fun p => if p = q then (D + 1 : ℤ) else 0).HasFiniteSupport :=
    (finite_singleton q).subset fun p hp => by_contra fun h => hp (if_neg h)
  have h3 : ∑ᶠ p, (-α p + if p = q then (D + 1 : ℤ) else 0) ≤
      ∑ᶠ p, (RiemannSurface.order G p).untop₀ := by
    refine finsum_le_finsum' ((hs1.union hs2).subset (Function.support_add _ _))
      ((finite_setOf_order_ne_zero hGm hne).subset fun p hp h => hp (by simp [h])) fun p => ?_
    show _ + ite _ _ _ ≤ _
    split_ifs with hp
    · rw [hp, hαq, neg_zero, zero_add]
      exact h2
    · rw [add_zero]
      exact h1 p
  rw [finsum_order_eq_zero hGm hne, finsum_add_distrib hs1 hs2, finsum_neg_distrib, ← hD',
    finsum_eq_single _ q fun p hp => if_neg hp, if_pos rfl] at h3
  omega

/-- Two functions, the second of them not constant, satisfy an irreducible equation of degree in the
first at most the number of poles of the second. -/
theorem exists_irreducible_degreeOf_le (hl : RiemannSurface.MeromorphicOn l univ)
    (hx : RiemannSurface.MeromorphicOn x univ)
    (hne : ∀ w p, RiemannSurface.order (fun q => x q - w) p ≠ ⊤) (hN : 0 < poleNumber x) :
    ∃ E, Irreducible E ∧ degreeOf 0 E ≤ poleNumber x ∧
      ∀ p, RiemannSurface.order (evalPolynomial l x E) p = ⊤ := by
  obtain ⟨P, hP, hPd, p, hPp⟩ : ∃ P ≠ 0, degreeOf 0 P ≤ poleNumber x ∧
      ∃ p, RiemannSurface.order (evalPolynomial l x P) p = ⊤ := by
    by_cases hl0 : ∃ p, RiemannSurface.order l p = ⊤
    · obtain ⟨p, hp⟩ := hl0
      refine ⟨MvPolynomial.X 0, X_ne_zero 0, ?_, p, ?_⟩
      · rw [degreeOf_X, if_pos rfl]
        exact hN
      · convert hp using 2
        funext q
        simp [evalPolynomial]
    · push Not at hl0
      exact exists_degreeOf_le hl hx hl0 fun p => by simpa using hne 0 p
  obtain ⟨E, hE, ⟨Q, rfl⟩, hEp⟩ := exists_irreducible_dvd hl hx hP hPp
  refine ⟨E, hE, le_trans ?_ hPd, fun q => ?_⟩
  · rw [degreeOf_mul_eq (left_ne_zero_of_mul hP) (right_ne_zero_of_mul hP)]
    exact Nat.le_add_right _ _
  · exact order_eq_top_of_mem_connectedComponent (meromorphicOn_evalPolynomial hl hx E) hEp
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)

end PlaneModel
