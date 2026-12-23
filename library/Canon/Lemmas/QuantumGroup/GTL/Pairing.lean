/-
Products of two current functionals.
-/
import Canon.Lemmas.QuantumGroup.GTL.Exchange

/-!
# Products of two functionals

`GTL.pairJet κ F H p p' l m` is the coefficient of `(u - p)^l (w - p')^m` in `κ(u - w) F(u) H(w)`.
It turns a product of two functionals, once the regularised products have been moved to the
left, into a combination of the products of two parts.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

open Yangian

section Basic

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]

/-- The coefficients of a translated function. -/
theorem jet_comp_add_const {f : ℂ → V} {p c : ℂ} (hf : AnalyticAt ℂ f (p + c)) (l : ℕ) :
    jet (fun u => f (u + c)) p l = jet f (p + c) l := by
  have h : AnalyticAt ℂ (fun u => f (u + c)) p :=
    hf.comp_of_eq (f := fun u => u + c) (by fun_prop) rfl
  rw [jet_eq_iteratedDeriv h, jet_eq_iteratedDeriv hf, iteratedDeriv_comp_add_const]

/-- The coefficients depend analytically on the point. -/
theorem analyticAt_jet {f : ℂ → V} {p : ℂ} (hf : AnalyticAt ℂ f p) (l : ℕ) :
    AnalyticAt ℂ (fun q => jet f q l) p := by
  refine AnalyticAt.congr ((iteratedDeriv_eq_iterate (f := f) (n := l) ▸
    hf.iterated_deriv l).fun_const_smul (c := (l.factorial : ℂ)⁻¹)) ?_
  filter_upwards [hf.eventually_analyticAt] with q hq using (jet_eq_iteratedDeriv hq l).symm

end Basic

/-- Near any point, the other points are congruent to no element of a finite set. -/
theorem eventually_mem_perSet (S : Finset ℂ) (p : ℂ) : ∀ᶠ w in 𝓝[≠] p, w ∈ perSet S := by
  simp only [perSet, Set.mem_ofPred_eq, Filter.eventually_all_finset]
  intro c _
  by_cases h : ∃ n : ℤ, p = c + n
  · obtain ⟨n, rfl⟩ := h
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (c + n) one_pos)] with w (hw : w ≠ c + n) hb m e
    rw [Metric.mem_ball, e, dist_add_left, Complex.dist_eq, ← Int.cast_sub, Complex.norm_intCast,
      ← Int.cast_abs] at hb
    have : |m - n| < 1 := by exact_mod_cast hb
    exact hw (by rw [e, show m = n by rw [abs_lt] at this; omega])
  · push Not at h
    have hmem : p ∈ perSet {c} := fun q hq => by rw [Finset.mem_singleton.1 hq]; exact h
    filter_upwards [nhdsWithin_le_nhds ((isOpen_perSet {c}).mem_nhds hmem)] with w hw n
    exact hw c (Finset.mem_singleton_self c) n

section PairJet

variable {E : Type*} [NormedCommRing E] [NormedAlgebra ℂ E]

/-- The coefficient of `(u - p)^l (w - p')^m` in `κ(u - w) F(u) H(w)`. -/
def pairJet (κ : ℂ → ℂ) (F H : ℂ → E) (p p' : ℂ) (l m : ℕ) : E :=
  jet (fun w => jet (fun u => κ (u - w) • F u) p l * H w) p' m

variable {κ : ℂ → ℂ} {F H : ℂ → E} {p p' : ℂ}

/-- The inner coefficient, near `p'`. -/
theorem eventually_jet_comp_sub_smul (hκ : AnalyticAt ℂ κ (p - p')) (hF : AnalyticAt ℂ F p)
    (l : ℕ) :
    (fun w => jet (fun u => κ (u - w) • F u) p l) =ᶠ[𝓝 p']
      fun w => ∑ a ∈ range (l + 1), jet κ (p - w) a • jet F p (l - a) := by
  filter_upwards [(show ContinuousAt (fun w : ℂ => p - w) p' by fun_prop).eventually
    hκ.eventually_analyticAt] with w hw
  have hw' : AnalyticAt ℂ κ (p + -w) := by rwa [← sub_eq_add_neg]
  have h : AnalyticAt ℂ (fun u => κ (u - w)) p :=
    hw.comp_of_eq (f := fun u => u - w) (by fun_prop) rfl
  rw [jet_fun_smul h hF]
  refine sum_congr rfl fun a _ => ?_
  simp only [sub_eq_add_neg]
  rw [jet_comp_add_const hw']

/-- The inner coefficient is analytic. -/
theorem analyticAt_jet_comp_sub_smul (hκ : AnalyticAt ℂ κ (p - p')) (hF : AnalyticAt ℂ F p)
    (l : ℕ) :
    AnalyticAt ℂ (fun w => jet (fun u => κ (u - w) • F u) p l) p' := by
  refine AnalyticAt.congr ?_ (eventually_jet_comp_sub_smul hκ hF l).symm
  exact Finset.analyticAt_fun_sum _ fun a _ => ((analyticAt_jet hκ a).comp_of_eq
    (f := fun w => p - w) (by fun_prop) rfl).smul analyticAt_const

/-- The coefficient in terms of the derivatives of the kernel. -/
theorem pairJet_eq (hκ : AnalyticAt ℂ κ (p - p')) (hF : AnalyticAt ℂ F p)
    (hH : AnalyticAt ℂ H p') (l m : ℕ) :
    pairJet κ F H p p' l m = ∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1),
      ((-1 : ℂ) ^ b * ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) *
        iteratedDeriv (a + b) κ (p - p')) • (jet F p (l - a) * jet H p' (m - b)) := by
  have han : ∀ a, AnalyticAt ℂ (fun w => jet κ (p - w) a) p' := fun a =>
    (analyticAt_jet hκ a).comp_of_eq (f := fun w => p - w) (by fun_prop) rfl
  have hev : (fun w => jet (fun u => κ (u - w) • F u) p l * H w) =ᶠ[𝓝 p']
      fun w => ∑ a ∈ range (l + 1), jet κ (p - w) a • (jet F p (l - a) * H w) := by
    filter_upwards [eventually_jet_comp_sub_smul hκ hF l] with w hw
    rw [hw, sum_mul]
    simp only [smul_mul_assoc]
  have hc : ∀ a, AnalyticAt ℂ (fun w => jet F p (l - a) * H w) p' := fun a =>
    analyticAt_const.mul hH
  rw [pairJet, jet_congr hev, jet_sum _ fun a _ => (han a).fun_smul (hc a)]
  refine sum_congr rfl fun a _ => ?_
  rw [jet_fun_smul (han a) (hc a)]
  refine sum_congr rfl fun b _ => ?_
  rw [show jet (fun w => jet F p (l - a) * H w) p' (m - b) = jet F p (l - a) * jet H p' (m - b)
    from jet_clm (ContinuousLinearMap.mul ℂ E (jet F p (l - a))) hH _]
  congr 1
  have hd : AnalyticAt ℂ (iteratedDeriv a κ) (p - p') := by
    rw [iteratedDeriv_eq_iterate]
    exact hκ.iterated_deriv a
  have hd' : AnalyticAt ℂ (fun w => iteratedDeriv a κ (p - w)) p' :=
    hd.comp_of_eq (f := fun w => p - w) (by fun_prop) rfl
  have he : (fun w => jet κ (p - w) a) =ᶠ[𝓝 p']
      fun w => (a.factorial : ℂ)⁻¹ • iteratedDeriv a κ (p - w) := by
    filter_upwards [(show ContinuousAt (fun w : ℂ => p - w) p' by fun_prop).eventually
      hκ.eventually_analyticAt] with w hw using jet_eq_iteratedDeriv hw a
  rw [jet_congr he, jet_smul hd', jet_comp_const_sub hd, jet_eq_iteratedDeriv hd]
  simp only [iteratedDeriv_eq_iterate, ← Function.iterate_add_apply, smul_eq_mul, add_comm b a]
  ring

/-- Exchanging the two variables. -/
theorem pairJet_comm (hκ : AnalyticAt ℂ κ (p - p')) (hF : AnalyticAt ℂ F p)
    (hH : AnalyticAt ℂ H p') (l m : ℕ) :
    pairJet κ F H p p' l m = pairJet (fun x => κ (-x)) H F p' p m l := by
  have hκ' : AnalyticAt ℂ (fun x => κ (-x)) (p' - p) :=
    hκ.comp_of_eq (f := fun x => -x) (by fun_prop) (by ring)
  rw [pairJet_eq hκ hF hH, pairJet_eq hκ' hH hF, sum_comm]
  refine sum_congr rfl fun b _ => sum_congr rfl fun a _ => ?_
  rw [iteratedDeriv_comp_neg, neg_sub, smul_eq_mul, mul_comm (jet H p' _)]
  congr 1
  rw [pow_add, add_comm a b]
  linear_combination (-((b.factorial : ℂ)⁻¹ * (a.factorial : ℂ)⁻¹ * (-1 : ℂ) ^ b *
    iteratedDeriv (b + a) κ (p - p'))) * (pow_mul_pow_eq_one a (show (-1 : ℂ) * -1 = 1 by ring))

/-- A linear factor in the kernel shifts the indices. -/
theorem pairJet_add_const_mul (hκ : AnalyticAt ℂ κ (p - p')) (hF : AnalyticAt ℂ F p)
    (hH : AnalyticAt ℂ H p') (c : ℂ) (l m : ℕ) :
    pairJet (fun x => (x + c) * κ x) F H p p' l m = (p - p' + c) • pairJet κ F H p p' l m +
      (if l = 0 then 0 else pairJet κ F H p p' (l - 1) m) -
      (if m = 0 then 0 else pairJet κ F H p p' l (m - 1)) := by
  set J := fun (l : ℕ) (w : ℂ) => jet (fun u => κ (u - w) • F u) p l * H w
  have hJ : ∀ l, AnalyticAt ℂ (J l) p' := fun l =>
    (analyticAt_jet_comp_sub_smul hκ hF l).mul hH
  have hev : (fun w => jet (fun u => ((u - w + c) * κ (u - w)) • F u) p l * H w) =ᶠ[𝓝 p']
      fun w => (-1 : ℂ) • ((w - (p + c)) • J l w) + if l = 0 then 0 else J (l - 1) w := by
    filter_upwards [(show ContinuousAt (fun w : ℂ => p - w) p' by fun_prop).eventually
      hκ.eventually_analyticAt] with w hw
    have h : AnalyticAt ℂ (fun u => κ (u - w) • F u) p :=
      (hw.comp_of_eq (f := fun u => u - w) (by fun_prop) rfl).smul hF
    have e : (fun u => ((u - w + c) * κ (u - w)) • F u) =
        fun u => (u - (w - c)) • (κ (u - w) • F u) := by
      funext u
      rw [← mul_smul, show u - (w - c) = u - w + c by ring]
    rw [e, jet_sub_smul h, add_mul, smul_mul_assoc, smul_smul,
      show (-1 : ℂ) * (w - (p + c)) = p - (w - c) by ring]
    rcases eq_or_ne l 0 with rfl | hl
    · simp [J]
    · simp [J, hl]
  have hlin : AnalyticAt ℂ (fun w => (w - (p + c)) • J l w) p' :=
    (show AnalyticAt ℂ (fun w : ℂ => w - (p + c)) p' by fun_prop).smul (hJ l)
  rw [pairJet, jet_congr hev]
  rcases eq_or_ne l 0 with rfl | hl
  · simp only [if_true, add_zero]
    rw [jet_smul hlin, jet_sub_smul (hJ 0)]
    simp only [pairJet, J]
    module
  · simp only [if_neg hl]
    rw [jet_add (f := fun w => (-1 : ℂ) • ((w - (p + c)) • J l w)) hlin.fun_const_smul (hJ _),
      jet_smul hlin, jet_sub_smul (hJ l)]
    simp only [pairJet, J]
    module

/-- Moving a linear factor of the kernel onto the coefficients it is paired with. -/
theorem sum_pairJet_add_const_mul {A : Type*} [Ring A] [Algebra ℂ A] (φ : E →ₗ[ℂ] A)
    (hκ : AnalyticAt ℂ κ (p - p')) (hF : AnalyticAt ℂ F p) (hH : AnalyticAt ℂ H p') (c : ℂ)
    {K : ℕ} (M : ℕ → ℕ → A) (hl : ∀ m, M K m = 0) (hm : ∀ l, M l K = 0) :
    ∑ l ∈ range K, ∑ m ∈ range K,
        φ (pairJet (fun x => (x + c) * κ x) F H p p' l m) * M l m =
      ∑ l ∈ range K, ∑ m ∈ range K, φ (pairJet κ F H p p' l m) *
        ((p - p' + c) • M l m + M (l + 1) m - M l (m + 1)) := by
  have hshift : ∀ (f g : ℕ → A), g K = 0 →
      ∑ l ∈ range K, (if l = 0 then 0 else f (l - 1)) * g l =
        ∑ l ∈ range K, f l * g (l + 1) := by
    intro f g hg
    rcases K with _ | K
    · simp
    · rw [sum_range_succ', sum_range_succ (fun l => f l * g (l + 1)) K, hg]
      simp
  simp only [pairJet_add_const_mul hκ hF hH c]
  simp only [map_add, map_sub, map_smul, apply_ite φ, map_zero,
    sub_mul, add_mul, mul_sub, mul_add, sum_add_distrib, sum_sub_distrib, smul_mul_assoc,
    mul_smul_comm]
  congr 1
  · congr 1
    exact sum_comm.trans ((sum_congr rfl fun m _ =>
      hshift (fun l => φ (pairJet κ F H p p' l m)) (fun l => M l m) (hl m)).trans sum_comm)
  · exact sum_congr rfl fun l _ =>
      hshift (fun m => φ (pairJet κ F H p p' l m)) (M l) (hm l)

end PairJet

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] [CompleteSpace A] {ρ : Yangian C ħ →ₐ[ℂ] A}
  {P : I → Finset ℂ} {K : ℕ}

omit [CompleteSpace A] in
/-- A functional applied to a functional with kernel `κ(u - w)`. -/
theorem applyFun_applyFun (s t : Bool) (i j : I) {κ : ℂ → ℂ} {F H : ℂ → cartan ρ}
    (hκ : ∀ p ∈ P i, ∀ p' ∈ P j, AnalyticAt ℂ κ (p - p'))
    (hF : ∀ p ∈ P i, AnalyticAt ℂ F p) (hH : ∀ p' ∈ P j, AnalyticAt ℂ H p') :
    applyFun ρ P K t j (fun w => (H w : A) *
        applyFun ρ P K s i (fun u => ((κ (u - w) • F u : cartan ρ) : A))) =
      ∑ p ∈ P i, ∑ p' ∈ P j, ∑ l ∈ range K, ∑ m ∈ range K,
        ((pairJet κ F H p p' l m : cartan ρ) : A) *
          (xPart ρ P K s i p l * xPart ρ P K t j p' m) := by
  have hterm : ∀ p ∈ P i, ∀ p' ∈ P j, ∀ l, AnalyticAt ℂ
      (fun w => ((jet (fun u => κ (u - w) • F u) p l * H w : cartan ρ) : A) *
        xPart ρ P K s i p l) p' := fun p hp p' hp' l =>
    (analyticAt_incl ((analyticAt_jet_comp_sub_smul (hκ p hp p' hp') (hF p hp) l).mul
      (hH p' hp'))).mul analyticAt_const
  rw [applyFun]
  refine Eq.trans (sum_congr rfl fun p' hp' => ?_) sum_comm
  have hev : (fun w => (H w : A) *
      applyFun ρ P K s i (fun u => ((κ (u - w) • F u : cartan ρ) : A))) =ᶠ[𝓝 p']
      fun w => ∑ p ∈ P i, ∑ l ∈ range K,
        ((jet (fun u => κ (u - w) • F u) p l * H w : cartan ρ) : A) * xPart ρ P K s i p l := by
    have : ∀ᶠ w in 𝓝 p', ∀ p ∈ P i, AnalyticAt ℂ κ (p - w) := by
      rw [Filter.eventually_all_finset]
      exact fun p hp => (show ContinuousAt (fun w : ℂ => p - w) p' by fun_prop).eventually
        (hκ p hp p' hp').eventually_analyticAt
    filter_upwards [this] with w hw
    simp only [applyFun, mul_sum]
    refine sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_
    have h : AnalyticAt ℂ (fun u => κ (u - w)) p :=
      (hw p hp).comp_of_eq (f := fun u => u - w) (by fun_prop) rfl
    rw [jet_incl (h.fun_smul (hF p hp)), ← mul_assoc, ← MulMemClass.coe_mul, mul_comm (H w)]
  have hsum : ∀ p ∈ P i, AnalyticAt ℂ (fun w => ∑ l ∈ range K,
      ((jet (fun u => κ (u - w) • F u) p l * H w : cartan ρ) : A) * xPart ρ P K s i p l) p' :=
    fun p hp => Finset.analyticAt_fun_sum _ fun l _ => hterm p hp p' hp' l
  simp only [jet_congr hev, jet_sum (P i) hsum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun p hp => ?_
  simp only [jet_sum (range K) fun l _ => hterm p hp p' hp' l, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun m _ => ?_
  have hc := (analyticAt_jet_comp_sub_smul (hκ p hp p' hp') (hF p hp) l).fun_mul (hH p' hp')
  rw [show jet (fun w => ((jet (fun u => κ (u - w) • F u) p l * H w : cartan ρ) : A) *
      xPart ρ P K s i p l) p' m = jet (fun w => ((jet (fun u => κ (u - w) • F u) p l * H w :
      cartan ρ) : A)) p' m * xPart ρ P K s i p l from
    jet_clm ((ContinuousLinearMap.mul ℂ A).flip (xPart ρ P K s i p l)) (analyticAt_incl hc) m,
    jet_incl hc, mul_assoc]
  rfl

/-- **A functional moved past a regularised product.** -/
theorem IsPoleBound.applyFun_mul_gCartan (h : IsPoleBound ρ P K) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (ε : Bool) (i j : I) {w : ℂ} (hw : w ∈ regSet η (P j))
    (h1 : ∀ p ∈ P i, w - p ∈ regSet η {sgn ε * shift C ħ i j})
    (h2 : ∀ p ∈ P i, w - p ∈ regSet η {-(sgn ε * shift C ħ i j)}) {F : ℂ → cartan ρ}
    (hF : ∀ p ∈ P i, AnalyticAt ℂ F p) :
    applyFun ρ P K ε i (fun u => (F u : A)) * (gCartan ρ P K η j w : A) =
      (gCartan ρ P K η j w : A) * applyFun ρ P K ε i (fun u =>
        (((Complex.Gamma (1 + η * (w - u + sgn ε * shift C ħ i j)) *
          (Complex.Gamma (1 + η * (w - u - sgn ε * shift C ħ i j)))⁻¹) • F u : cartan ρ) : A)) := by
  set b := sgn ε * shift C ħ i j with hb
  have harg : ∀ c t : ℂ, t ∈ regSet η {c} → ∀ m : ℕ, 1 + η * (t - c) ≠ -m := by
    intro c t ht m e
    refine ht m (Finset.mem_singleton.2 ?_)
    rcases hη with rfl | rfl
    · linear_combination e
    · linear_combination (-1 : ℂ) * e
  have hnum : ∀ p ∈ P i, AnalyticAt ℂ (fun u => Complex.Gamma (1 + η * (w - u + b))) p := by
    intro p hp
    refine (analyticAt_Gamma (s := 1 + η * (w - p + b)) ?_).comp_of_eq
      (f := fun u => 1 + η * (w - u + b)) (by fun_prop) rfl
    simpa [sub_neg_eq_add] using harg (-b) _ (h2 p hp)
  have hden : ∀ p ∈ P i,
      AnalyticAt ℂ (fun u => (Complex.Gamma (1 + η * (w - u - b)))⁻¹) p := fun p _ =>
    (Complex.differentiable_one_div_Gamma.analyticAt _).comp_of_eq
      (f := fun u => 1 + η * (w - u - b)) (by fun_prop) rfl
  have hG := h.gCartan_mul_applyFun hη ε j i hw
    (by rwa [shift_comm, ← hb])
    (F := fun u => (Complex.Gamma (1 + η * (w - u + b)) *
      (Complex.Gamma (1 + η * (w - u - b)))⁻¹) • F u)
    (fun p hp => ((hnum p hp).mul (hden p hp)).smul (hF p hp))
  rw [shift_comm, ← hb] at hG
  rw [hG]
  congr 1
  refine applyFun_congr fun p hp => ?_
  have hev : ∀ᶠ u in 𝓝 p, w - u ∈ regSet η {b} ∧ w - u ∈ regSet η {-b} :=
    (show ContinuousAt (fun u : ℂ => w - u) p by fun_prop).eventually_mem
      (((isOpen_regSet hη {b}).inter (isOpen_regSet hη {-b})).mem_nhds ⟨h1 p hp, h2 p hp⟩)
  filter_upwards [hev] with u hu
  rw [regProd_mobius hη b hu.1, smul_smul]
  have g1 := Complex.Gamma_ne_zero (harg b _ hu.1)
  have g2 : Complex.Gamma (1 + η * (w - u + b)) ≠ 0 :=
    Complex.Gamma_ne_zero (by simpa [sub_neg_eq_add] using harg (-b) _ hu.2)
  rw [show Complex.Gamma (1 + η * (w - u - b)) * (Complex.Gamma (1 + η * (w - u + b)))⁻¹ *
      (Complex.Gamma (1 + η * (w - u + b)) * (Complex.Gamma (1 + η * (w - u - b)))⁻¹) = 1 by
    field_simp, one_smul]

end QuantumGroup.GTL
