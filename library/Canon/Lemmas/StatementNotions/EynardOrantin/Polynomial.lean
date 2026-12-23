/-
Two meromorphic functions on a compact Riemann surface satisfy a polynomial equation.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Covers.OrderFiniteness
import Mathlib.Algebra.MvPolynomial.Nilpotent
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.Topology.Algebra.MvPolynomial

/-!
# The equation of a compact Riemann surface

## Main result

* `EynardOrantin.exists_irreducible`: two meromorphic functions on a compact connected Riemann
  surface satisfy an irreducible polynomial equation.
-/

noncomputable section

namespace EynardOrantin

open Filter Set StableMappingClass.Moduli
open scoped Topology Manifold

variable {X : Type*} [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] {f h : X → ℂ}

/-- A polynomial in two functions. -/
def evalPolynomial (f h : X → ℂ) (P : MvPolynomial (Fin 2) ℂ) (p : X) : ℂ :=
  MvPolynomial.eval ![f p, h p] P

/-- It is meromorphic if they are. -/
theorem meromorphicOn_evalPolynomial (hf : RiemannSurface.MeromorphicOn f univ)
    (hh : RiemannSurface.MeromorphicOn h univ) (P : MvPolynomial (Fin 2) ℂ) :
    RiemannSurface.MeromorphicOn (evalPolynomial f h P) univ := fun p _ => by
  induction P using MvPolynomial.induction_on with
  | C a =>
    exact (MeromorphicAt.const a _).congr (Eventually.of_forall fun z => by simp [evalPolynomial])
  | add P Q hP hQ =>
    exact (hP.add hQ).congr (Eventually.of_forall fun z => by simp [evalPolynomial])
  | mul_X P i hP =>
    have h1 : MeromorphicAt (fun z => (![f ((chartAt ℂ p).symm z), h ((chartAt ℂ p).symm z)] :
        Fin 2 → ℂ) i) (chartAt ℂ p p) := by
      fin_cases i
      exacts [hf p trivial, hh p trivial]
    exact (hP.mul h1).congr (Eventually.of_forall fun z => by simp [evalPolynomial])

/-- The order of a product. -/
theorem order_mul (hf : RiemannSurface.MeromorphicOn f univ)
    (hh : RiemannSurface.MeromorphicOn h univ) (P Q : MvPolynomial (Fin 2) ℂ) (p : X) :
    RiemannSurface.order (evalPolynomial f h (P * Q)) p =
      RiemannSurface.order (evalPolynomial f h P) p +
        RiemannSurface.order (evalPolynomial f h Q) p := by
  have h1 : evalPolynomial f h (P * Q) ∘ (chartAt ℂ p).symm =
      evalPolynomial f h P ∘ (chartAt ℂ p).symm * evalPolynomial f h Q ∘ (chartAt ℂ p).symm :=
    funext fun z => by simp [evalPolynomial]
  rw [RiemannSurface.order, h1, meromorphicOrderAt_mul
    (meromorphicOn_evalPolynomial hf hh P p trivial)
    (meromorphicOn_evalPolynomial hf hh Q p trivial)]
  rfl

/-- The order of a constant. -/
theorem order_C {a : ℂ} (ha : a ≠ 0) (p : X) :
    RiemannSurface.order (evalPolynomial f h (MvPolynomial.C a)) p = 0 := by
  have h1 : evalPolynomial f h (MvPolynomial.C a) ∘ (chartAt ℂ p).symm = fun _ => a :=
    funext fun z => by simp [evalPolynomial]
  classical
  rw [RiemannSurface.order, h1, meromorphicOrderAt_const, if_neg ha]

/-- If a polynomial other than zero vanishes on the image, so does an irreducible one. -/
theorem exists_irreducible_of_order_eq_top (hf : RiemannSurface.MeromorphicOn f univ)
    (hh : RiemannSurface.MeromorphicOn h univ) (p : X) (P : MvPolynomial (Fin 2) ℂ) (hP : P ≠ 0)
    (hPp : RiemannSurface.order (evalPolynomial f h P) p = ⊤) :
    ∃ E, Irreducible E ∧ RiemannSurface.order (evalPolynomial f h E) p = ⊤ := by
  induction P using WfDvdMonoid.induction_on_irreducible with
  | zero => exact absurd rfl hP
  | unit u hu =>
    obtain ⟨a, ha, rfl⟩ := MvPolynomial.isUnit_iff_eq_C_of_isReduced.1 hu
    rw [order_C ha.ne_zero] at hPp
    exact absurd hPp WithTop.zero_ne_top
  | mul P E h0 hE ih =>
    rw [order_mul hf hh, WithTop.add_eq_top] at hPp
    rcases hPp with h1 | h1
    · exact ⟨E, hE, h1⟩
    · exact ih h0 h1

/-- The exponents of the monomials of degree at most `n` in each variable. -/
def exponent (n : ℕ) : Fin (n + 1) × Fin (n + 1) ↪ (Fin 2 →₀ ℕ) where
  toFun k := Finsupp.equivFunOnFinite.symm ![k.1, k.2]
  inj' k l hkl := by
    have h1 := congrArg (fun v : Fin 2 →₀ ℕ => (v 0, v 1)) hkl
    simpa [Prod.ext_iff, Fin.ext_iff] using h1

/-- The polynomial with given coefficients at these monomials. -/
def polynomial (n : ℕ) (c : Fin (n + 1) × Fin (n + 1) → ℂ) : MvPolynomial (Fin 2) ℂ :=
  ∑ k, MvPolynomial.monomial (exponent n k) (c k)

/-- It is zero only if the coefficients are. -/
theorem polynomial_ne_zero {n : ℕ} {c : Fin (n + 1) × Fin (n + 1) → ℂ} (hc : c ≠ 0) :
    polynomial n c ≠ 0 := fun h => hc <| funext fun k => by
  have h1 := congrArg (MvPolynomial.coeff (exponent n k)) h
  simpa [polynomial, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] using h1

omit [TopologicalSpace X] [ChartedSpace ℂ X] [RiemannSurface X] in
/-- Its value in two functions. -/
theorem evalPolynomial_polynomial {n : ℕ} (c : Fin (n + 1) × Fin (n + 1) → ℂ) (p : X) :
    evalPolynomial f h (polynomial n c) p = ∑ k, c k * (f p ^ (k.1 : ℕ) * h p ^ (k.2 : ℕ)) := by
  rw [evalPolynomial, polynomial, map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ fun _ => pow_zero _, Fin.prod_univ_two]
  rfl

/-- A lower bound on the orders of the terms is one on that of the sum. -/
theorem le_meromorphicOrderAt_sum {ι : Type*} (s : Finset ι) {F : ι → ℂ → ℂ} {a : ℂ} {m : WithTop ℤ}
    (hF : ∀ i ∈ s, MeromorphicAt (F i) a) (h : ∀ i ∈ s, m ≤ meromorphicOrderAt (F i) a) :
    m ≤ meromorphicOrderAt (fun z => ∑ i ∈ s, F i z) a := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have h1 : meromorphicOrderAt (fun z => ∑ i ∈ (∅ : Finset ι), F i z) a = ⊤ :=
      meromorphicOrderAt_eq_top_iff.2 (Eventually.of_forall fun z => by simp)
    rw [h1]
    exact le_top
  | insert i s hi ih =>
    have h1 : (fun z => ∑ j ∈ insert i s, F j z) = F i + fun z => ∑ j ∈ s, F j z :=
      funext fun z => Finset.sum_insert hi
    have h2 : MeromorphicAt (fun z => ∑ j ∈ s, F j z) a :=
      (MeromorphicAt.sum fun j hj => hF j (Finset.mem_insert_of_mem hj)).congr
        (Eventually.of_forall fun z => by simp)
    rw [h1]
    exact (le_min (h i (Finset.mem_insert_self i s))
      (ih (fun j hj => hF j (Finset.mem_insert_of_mem hj))
        fun j hj => h j (Finset.mem_insert_of_mem hj))).trans
        (meromorphicOrderAt_add (hF i (Finset.mem_insert_self i s)) h2)

/-- The order of a monomial in two functions. -/
theorem neg_mul_le_meromorphicOrderAt {F H : ℂ → ℂ} {a : ℂ} {r s : ℤ} (hF : MeromorphicAt F a)
    (hH : MeromorphicAt H a) (hr : meromorphicOrderAt F a = r) (hs : meromorphicOrderAt H a = s)
    {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (c : ℂ) :
    ((-(n * (max 0 (-r) + max 0 (-s))) : ℤ) : WithTop ℤ) ≤
      meromorphicOrderAt (fun z => c * (F z ^ i * H z ^ j)) a := by
  classical
  have h1 : (fun z => c * (F z ^ i * H z ^ j)) = (fun _ => c) * (F ^ i * H ^ j) := rfl
  have h2 : meromorphicOrderAt (F ^ i * H ^ j) a = ((i * r + j * s : ℤ) : WithTop ℤ) := by
    rw [meromorphicOrderAt_mul (hF.pow i) (hH.pow j), meromorphicOrderAt_pow hF,
      meromorphicOrderAt_pow hH, hr, hs]
    push_cast
    rfl
  have hi' : (i : ℤ) ≤ n := by exact_mod_cast hi
  have hj' : (j : ℤ) ≤ n := by exact_mod_cast hj
  have h3 : -(n * (max 0 (-r) + max 0 (-s))) ≤ i * r + j * s := by
    have h4 : ∀ (k t : ℤ), 0 ≤ k → k ≤ n → -(n * max 0 (-t)) ≤ k * t := fun k t hk hk' => by
      have h5 := mul_le_mul_of_nonneg_right hk' (le_max_left 0 (-t))
      have h6 := mul_le_mul_of_nonneg_left (le_max_right 0 (-t)) hk
      linarith
    have := h4 i r (by positivity) hi'
    have := h4 j s (by positivity) hj'
    linarith
  rw [h1, meromorphicOrderAt_mul (.const c a) ((hF.pow i).mul (hH.pow j)), h2,
    meromorphicOrderAt_const]
  split_ifs
  · rw [top_add]
    exact le_top
  · rw [zero_add]
    exact_mod_cast h3

variable [CompactSpace X] [ConnectedSpace X]

/-- Some polynomial vanishes on the image of two functions. -/
theorem exists_order_eq_top (hf : RiemannSurface.MeromorphicOn f univ)
    (hh : RiemannSurface.MeromorphicOn h univ) :
    ∃ P ≠ 0, ∃ p, RiemannSurface.order (evalPolynomial f h P) p = ⊤ := by
  by_cases hf0 : ∃ p, RiemannSurface.order f p = ⊤
  · obtain ⟨p, hp⟩ := hf0
    refine ⟨MvPolynomial.X 0, MvPolynomial.X_ne_zero 0, p, ?_⟩
    convert hp using 2
    funext q
    simp [evalPolynomial]
  by_cases hh0 : ∃ p, RiemannSurface.order h p = ⊤
  · obtain ⟨p, hp⟩ := hh0
    refine ⟨MvPolynomial.X 1, MvPolynomial.X_ne_zero 1, p, ?_⟩
    convert hp using 2
    funext q
    simp [evalPolynomial]
  push Not at hf0 hh0
  have hfinf := finite_setOf_order_ne_zero hf hf0
  have hfinh := finite_setOf_order_ne_zero hh hh0
  set α : X → ℤ := fun p => max 0 (-(RiemannSurface.order f p).untop₀) +
    max 0 (-(RiemannSurface.order h p).untop₀) with hα
  have hsupp : (Function.support α).Finite := (hfinf.union hfinh).subset fun p hp => by
    by_contra hp'
    simp only [mem_union, mem_ofPred_eq, not_or, not_not] at hp'
    exact hp (by simp [hα, hp'.1, hp'.2])
  obtain ⟨p₀⟩ := (inferInstance : Nonempty X)
  set φ := chartAt ℂ p₀ with hφ
  obtain ⟨z, hzφ, hzf, hzh⟩ : ∃ z ∈ φ.target, AnalyticAt ℂ (f ∘ φ.symm) z ∧
      AnalyticAt ℂ (h ∘ φ.symm) z := by
    obtain ⟨z, ⟨h1, h2⟩, h3⟩ := (((hf p₀ trivial).eventually_analyticAt.and
      (hh p₀ trivial).eventually_analyticAt).and (mem_nhdsWithin_of_mem_nhds
        (φ.open_target.mem_nhds (mem_chart_target ℂ p₀)))).exists
    exact ⟨z, h3, h1, h2⟩
  set q := φ.symm z with hq
  have hord (u : X → ℂ) : RiemannSurface.order u q = meromorphicOrderAt (u ∘ φ.symm) z := by
    rw [order_eq_meromorphicOrderAt u (φ.map_target hzφ), φ.right_inv hzφ]
  have hαq : α q = 0 := by
    have h1 : ∀ u : X → ℂ, AnalyticAt ℂ (u ∘ φ.symm) z →
        max 0 (-(RiemannSurface.order u q).untop₀) = 0 :=
      fun u hu => max_eq_left (neg_nonpos.2 (WithTop.untop₀_nonneg.2 (by
        rw [hord]
        exact hu.meromorphicOrderAt_nonneg)))
    simp [hα, h1 f hzf, h1 h hzh]
  set D : ℕ := (∑ᶠ p, α p).toNat with hD
  have hD' : (D : ℤ) = ∑ᶠ p, α p := Int.toNat_of_nonneg (finsum_nonneg fun p =>
    add_nonneg (le_max_left _ _) (le_max_left _ _))
  set n : ℕ := D + 1 with hn
  let M : Matrix (Fin (n * D + 1)) (Fin (n + 1) × Fin (n + 1)) ℂ := fun m k =>
    iteratedDeriv m (fun w => (f ∘ φ.symm) w ^ (k.1 : ℕ) * (h ∘ φ.symm) w ^ (k.2 : ℕ)) z
  obtain ⟨c, hcM, hc⟩ := (LinearMap.ker M.mulVecLin).ne_bot_iff.1
    (LinearMap.ker_ne_bot_of_finrank_lt (f := M.mulVecLin) (by
      simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_prod, Fintype.card_fin, hn]
      nlinarith))
  refine ⟨polynomial n c, polynomial_ne_zero hc, ?_⟩
  by_contra! hne
  set G := evalPolynomial f h (polynomial n c) with hG
  have hGm : RiemannSurface.MeromorphicOn G univ := meromorphicOn_evalPolynomial hf hh _
  have hGe : ∀ p, G ∘ (chartAt ℂ p).symm = fun w => ∑ k, c k *
      ((f ∘ (chartAt ℂ p).symm) w ^ (k.1 : ℕ) *
        (h ∘ (chartAt ℂ p).symm) w ^ (k.2 : ℕ)) := fun p => funext fun w =>
    evalPolynomial_polynomial c _
  have h1 : ∀ p, -(n * α p) ≤ (RiemannSurface.order G p).untop₀ := fun p => by
    have h2 : ((-(n * α p) : ℤ) : WithTop ℤ) ≤ RiemannSurface.order G p := by
      rw [RiemannSurface.order, hGe]
      refine le_meromorphicOrderAt_sum _ (fun k _ => ?_) fun k _ => ?_
      · exact (MeromorphicAt.const _ _).mul (((hf p trivial).pow _).mul ((hh p trivial).pow _))
      · exact neg_mul_le_meromorphicOrderAt (hf p trivial) (hh p trivial)
          (WithTop.coe_untop₀_of_ne_top (hf0 p)).symm (WithTop.coe_untop₀_of_ne_top (hh0 p)).symm
          (Nat.lt_succ_iff.1 k.1.2) (Nat.lt_succ_iff.1 k.2.2) _
    rw [← WithTop.coe_untop₀_of_ne_top (hne p)] at h2
    exact_mod_cast h2
  have h2 : (n * D + 1 : ℤ) ≤ (RiemannSurface.order G q).untop₀ := by
    have h3 : ∀ k : Fin (n + 1) × Fin (n + 1), AnalyticAt ℂ (fun w => (f ∘ φ.symm) w ^ (k.1 : ℕ) *
        (h ∘ φ.symm) w ^ (k.2 : ℕ)) z := fun k => (hzf.pow _).mul (hzh.pow _)
    have h4 : AnalyticAt ℂ (G ∘ φ.symm) z := by
      rw [hGe p₀]
      exact Finset.analyticAt_fun_sum _ fun k _ => analyticAt_const.mul (h3 k)
    have h5 : ((n * D + 1 : ℕ) : ℕ∞) ≤ analyticOrderAt (G ∘ φ.symm) z := by
      rw [natCast_le_analyticOrderAt_iff_iteratedDeriv_eq_zero h4]
      intro m hm
      have h6 : ∑ k, M ⟨m, hm⟩ k * c k = 0 := congrFun (LinearMap.mem_ker.1 hcM) ⟨m, hm⟩
      rw [hGe p₀, ← h6]
      refine (iteratedDeriv_fun_sum fun k _ => (analyticAt_const.mul (h3 k)).contDiffAt).trans
        (Finset.sum_congr rfl fun k _ => ?_)
      rw [mul_comm (M _ _)]
      exact iteratedDeriv_const_mul_field _ _
    have h6 : ((n * D + 1 : ℤ) : WithTop ℤ) ≤ RiemannSurface.order G q := by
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
  have hs1 : (fun p => -(n * α p)).HasFiniteSupport := hsupp.subset fun p hp h => hp (by simp [h])
  have hs2 : (fun p => if p = q then (n * D + 1 : ℤ) else 0).HasFiniteSupport :=
    (finite_singleton q).subset fun p hp => by_contra fun h => hp (if_neg h)
  have h3 : ∑ᶠ p, (-(n * α p) + if p = q then (n * D + 1 : ℤ) else 0) ≤
      ∑ᶠ p, (RiemannSurface.order G p).untop₀ := by
    refine finsum_le_finsum' ((hs1.union hs2).subset (Function.support_add _ _))
      ((finite_setOf_order_ne_zero hGm hne).subset fun p hp h => hp (by simp [h])) fun p => ?_
    show _ + ite _ _ _ ≤ _
    split_ifs with hp
    · rw [hp, hαq, mul_zero, neg_zero, zero_add]
      exact h2
    · rw [add_zero]
      exact h1 p
  rw [finsum_order_eq_zero hGm hne, finsum_add_distrib hs1 hs2, finsum_neg_distrib, ← mul_finsum,
    ← hD', finsum_eq_single _ q fun p hp => if_neg hp, if_pos rfl] at h3
  omega

/-- Two meromorphic functions on a compact connected Riemann surface satisfy an irreducible
polynomial equation. -/
theorem exists_irreducible
    (hf : ∀ p, MeromorphicAt (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p))
    (hh : ∀ p, MeromorphicAt (h ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p)) :
    ∃ E : MvPolynomial (Fin 2) ℂ, Irreducible E ∧
      ∀ p, AnalyticAt ℂ (f ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
        AnalyticAt ℂ (h ∘ (extChartAt 𝓘(ℂ) p).symm) (extChartAt 𝓘(ℂ) p p) →
          MvPolynomial.eval ![f p, h p] E = 0 := by
  have hf' : RiemannSurface.MeromorphicOn f univ := fun p _ => hf p
  have hh' : RiemannSurface.MeromorphicOn h univ := fun p _ => hh p
  obtain ⟨P, hP, p, hp⟩ := exists_order_eq_top hf' hh'
  obtain ⟨E, hE, hEp⟩ := exists_irreducible_of_order_eq_top hf' hh' p P hP hp
  refine ⟨E, hE, fun q hqf hqh => ?_⟩
  have h1 : RiemannSurface.order (evalPolynomial f h E) q = ⊤ :=
    order_eq_top_of_mem_connectedComponent (meromorphicOn_evalPolynomial hf' hh' E) hEp
      (by rw [PreconnectedSpace.connectedComponent_eq_univ]; trivial)
  have h2 : ContinuousAt (evalPolynomial f h E ∘ (extChartAt 𝓘(ℂ) q).symm)
      (extChartAt 𝓘(ℂ) q q) := by
    refine (MvPolynomial.continuous_eval E).continuousAt.comp (continuousAt_pi.2 fun i => ?_)
    fin_cases i
    exacts [hqf.continuousAt, hqh.continuousAt]
  have h3 := tendsto_nhds_unique
    (h2.tendsto.mono_left (nhdsWithin_le_nhds (s := {extChartAt 𝓘(ℂ) q q}ᶜ)))
    (tendsto_const_nhds.congr' ((meromorphicOrderAt_eq_top_iff.1 h1).mono fun w hw => hw.symm))
  rwa [Function.comp_apply, extChartAt_to_inv] at h3

end EynardOrantin
