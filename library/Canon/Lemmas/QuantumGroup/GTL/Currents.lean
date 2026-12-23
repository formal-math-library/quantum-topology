/-
The loop currents of a representation and their quadratic relations.
-/
import Canon.Lemmas.QuantumGroup.GTL.Pairing
import Canon.QuantumGroup.Yangian.Poles

/-!
# Loop currents

`GTL.loopX ρ P K c ε i k` is `c^ε_i` times `∑_p res_p exp (2πiku) g^ε_i(u) x^ε_i(u)`.  These
elements satisfy the exchange relations of the quantum loop algebra, and the commutator of two
of opposite sign is a residue sum of `exp (2πimu) g^+_i(u) g^-_i(u) ξ_i(u)`.
-/

noncomputable section

open Filter Topology Finset
open scoped Real

namespace QuantumGroup.GTL

open Yangian

/-- The sign of a current is `1` or `-1`. -/
theorem sgn_eq_one_or (ε : Bool) : sgn ε = 1 ∨ sgn ε = -1 := by
  cases ε <;> simp [sgn]

/-- Negation of points congruent to no element of a singleton. -/
theorem neg_mem_perSet {c x : ℂ} (hx : x ∈ perSet {c}) : -x ∈ perSet {-c} := by
  intro p hp n e
  rw [Finset.mem_singleton] at hp
  exact hx c (Finset.mem_singleton_self c) (-n) (by subst hp; push_cast; linear_combination -e)

/-- An element of a set without congruent elements is regular for the products over the set. -/
theorem mem_regSet_of_mem {P : Finset ℂ} (hP : Complex.IsNonCongruent (P : Set ℂ)) {η p : ℂ}
    (hη : η = 1 ∨ η = -1) (hp : p ∈ P) : p ∈ regSet η P := by
  intro n hn
  rcases hη with rfl | rfl
  · exact absurd (hP _ hp _ hn (-((n : ℤ) + 1)) (by push_cast; ring)) (by omega)
  · exact absurd (hP _ hp _ hn ((n : ℤ) + 1) (by push_cast; ring)) (by omega)

/-- `Γ (1 + x - a) / Γ (1 + x + a)`. -/
def gammaRatio (a x : ℂ) : ℂ :=
  Complex.Gamma (1 + x - a) * (Complex.Gamma (1 + x + a))⁻¹

/-- The quotient of Gamma values is analytic at points not congruent to `a`. -/
theorem analyticAt_gammaRatio {a x : ℂ} (hx : x ∈ perSet {a}) :
    AnalyticAt ℂ (gammaRatio a) x := by
  refine AnalyticAt.mul ?_ ?_
  · refine (analyticAt_Gamma (s := 1 + x - a) fun m e => ?_).comp_of_eq
      (f := fun x => 1 + x - a) (by fun_prop) rfl
    exact hx a (Finset.mem_singleton_self a) (-(m : ℤ) - 1)
      (by push_cast; linear_combination e)
  · exact (Complex.differentiable_one_div_Gamma.analyticAt _).comp_of_eq
      (f := fun x => 1 + x + a) (by fun_prop) rfl

section PairJet

variable {E : Type*} [NormedCommRing E] [NormedAlgebra ℂ E] {κ : ℂ → ℂ} {F H : ℂ → E} {p p' : ℂ}

/-- A constant added to the kernel. -/
theorem pairJet_add_const (hκ : AnalyticAt ℂ κ (p - p')) (hF : AnalyticAt ℂ F p)
    (hH : AnalyticAt ℂ H p') (c : ℂ) (l m : ℕ) :
    pairJet (fun x => κ x + c) F H p p' l m =
      pairJet κ F H p p' l m + c • (jet F p l * jet H p' m) := by
  have hJ : AnalyticAt ℂ (fun w => jet (fun u => κ (u - w) • F u) p l * H w) p' :=
    (analyticAt_jet_comp_sub_smul hκ hF l).fun_mul hH
  have hc : AnalyticAt ℂ (fun w => jet F p l * H w) p' := analyticAt_const.mul hH
  have hev : (fun w => jet (fun u => (κ (u - w) + c) • F u) p l * H w) =ᶠ[𝓝 p']
      fun w => jet (fun u => κ (u - w) • F u) p l * H w + c • (jet F p l * H w) := by
    filter_upwards [(show ContinuousAt (fun w : ℂ => p - w) p' by fun_prop).eventually
      hκ.eventually_analyticAt] with w hw
    have h : AnalyticAt ℂ (fun u => κ (u - w)) p :=
      hw.comp_of_eq (f := fun u => u - w) (by fun_prop) rfl
    simp only [add_smul]
    rw [jet_add (h.fun_smul hF) hF.fun_const_smul, jet_smul hF, add_mul, smul_mul_assoc]
  rw [pairJet, jet_congr hev, jet_add hJ hc.fun_const_smul, jet_smul hc]
  rw [show jet (fun w => jet F p l * H w) p' m = jet F p l * jet H p' m from
    jet_clm (ContinuousLinearMap.mul ℂ E (jet F p l)) hH m]
  rfl

variable [CompleteSpace E]

/-- Coefficients of a translate times a fixed function depend continuously on the translation. -/
theorem continuousAt_jet_translate {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ p) (hF : AnalyticAt ℂ F p)
    (c : ℂ) (n : ℕ) : ContinuousAt (fun δ => jet (fun u => φ u • F (u + c * δ)) p n) 0 := by
  have hcont : ContinuousAt (fun δ : ℂ => p + c * δ) 0 := by fun_prop
  have hev : (fun δ => jet (fun u => φ u • F (u + c * δ)) p n) =ᶠ[𝓝 0]
      fun δ => ∑ a ∈ range (n + 1), jet φ p a • jet F (p + c * δ) (n - a) := by
    have : ∀ᶠ δ : ℂ in 𝓝 0, AnalyticAt ℂ F (p + c * δ) :=
      hcont.eventually (by simpa using hF.eventually_analyticAt)
    filter_upwards [this] with δ hδ
    have h : AnalyticAt ℂ (fun u => F (u + c * δ)) p :=
      hδ.comp_of_eq (f := fun u => u + c * δ) (by fun_prop) rfl
    rw [jet_fun_smul hφ h]
    exact sum_congr rfl fun a _ => by rw [jet_comp_add_const hδ]
  refine (continuousAt_congr hev).2 (tendsto_finsetSum _ fun a _ => ?_)
  exact Filter.Tendsto.const_smul
    ((analyticAt_jet hF (n - a)).continuousAt.comp_of_eq hcont (by simp)) _

/-- The coefficients with translated kernel and functions depend continuously on the
translation. -/
theorem continuousAt_pairJet {φ ψ : ℂ → ℂ} (hκ : AnalyticAt ℂ κ 0) (hφ : AnalyticAt ℂ φ p)
    (hψ : AnalyticAt ℂ ψ p) (hF : AnalyticAt ℂ F p) (hH : AnalyticAt ℂ H p) (l m : ℕ) :
    ContinuousAt (fun δ => pairJet (fun x => κ (x - δ)) (fun u => φ u • F (u - δ))
      (fun w => ψ w • H (w + δ)) p p l m) 0 := by
  have hf : ∀ n, ContinuousAt (fun δ => jet (fun u => φ u • F (u - δ)) p n) 0 := fun n => by
    simpa [← sub_eq_add_neg] using continuousAt_jet_translate hφ hF (-1) n
  have hh : ∀ n, ContinuousAt (fun δ => jet (fun w => ψ w • H (w + δ)) p n) 0 := fun n => by
    simpa using continuousAt_jet_translate hψ hH 1 n
  have hd : ∀ n, ContinuousAt (fun δ => iteratedDeriv n κ (p - p - δ)) 0 := fun n => by
    rw [iteratedDeriv_eq_iterate]
    exact (hκ.iterated_deriv n).continuousAt.comp_of_eq (by fun_prop) (by simp)
  have hev : (fun δ => pairJet (fun x => κ (x - δ)) (fun u => φ u • F (u - δ))
      (fun w => ψ w • H (w + δ)) p p l m) =ᶠ[𝓝 0]
      fun δ => ∑ a ∈ range (l + 1), ∑ b ∈ range (m + 1),
        ((-1 : ℂ) ^ b * ((a.factorial : ℂ)⁻¹ * (b.factorial : ℂ)⁻¹) *
          iteratedDeriv (a + b) κ (p - p - δ)) •
        (jet (fun u => φ u • F (u - δ)) p (l - a) *
          jet (fun w => ψ w • H (w + δ)) p (m - b)) := by
    have h1 : ∀ᶠ δ : ℂ in 𝓝 0, AnalyticAt ℂ κ (p - p - δ) :=
      (show ContinuousAt (fun δ : ℂ => p - p - δ) 0 by fun_prop).eventually
        (by simpa using hκ.eventually_analyticAt)
    have h2 : ∀ᶠ δ : ℂ in 𝓝 0, AnalyticAt ℂ F (p - δ) :=
      (show ContinuousAt (fun δ : ℂ => p - δ) 0 by fun_prop).eventually
        (by simpa using hF.eventually_analyticAt)
    have h3 : ∀ᶠ δ : ℂ in 𝓝 0, AnalyticAt ℂ H (p + δ) :=
      (show ContinuousAt (fun δ : ℂ => p + δ) 0 by fun_prop).eventually
        (by simpa using hH.eventually_analyticAt)
    filter_upwards [h1, h2, h3] with δ k1 k2 k3
    have l1 : AnalyticAt ℂ (fun x => κ (x - δ)) (p - p) :=
      k1.comp_of_eq (f := fun x => x - δ) (by fun_prop) rfl
    have l2 : AnalyticAt ℂ (fun u => F (u - δ)) p :=
      k2.comp_of_eq (f := fun u => u - δ) (by fun_prop) rfl
    have l3 : AnalyticAt ℂ (fun w => H (w + δ)) p :=
      k3.comp_of_eq (f := fun w => w + δ) (by fun_prop) rfl
    rw [pairJet_eq l1 (hφ.fun_smul l2) (hψ.fun_smul l3)]
    simp only [iteratedDeriv_comp_sub_const]
  refine (continuousAt_congr hev).2 (tendsto_finsetSum _ fun a _ => tendsto_finsetSum _ fun b _ =>
    ?_)
  exact Filter.Tendsto.smul ((hd (a + b)).const_mul _) ((hf _).mul (hh _))

end PairJet

universe u

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] (ρ : Yangian C ħ →ₐ[ℂ] A) (P : I → Finset ℂ) (K : ℕ)

/-- `exp (2πixu) g^ε_i(u)`. -/
def current (ε : Bool) (i : I) (x : ℂ) (u : ℂ) : cartan ρ :=
  cycExp (x * u) • gCartan ρ P K (sgn ε) i u

/-- The element `X^ε_{i,k}`. -/
def loopX (c : Bool → I → ℂ) (ε : Bool) (i : I) (k : ℤ) : A :=
  (c ε i * ħ) • applyFun ρ P K ε i (fun u => (current ρ P K ε i k u : A))

/-- The residue sum of `exp (2πimu) g^+_i(u) g^-_i(u) ξ_i(u)`, up to the factor `2πiħ`. -/
def residueSum (i : I) (m : ℤ) : cartan ρ :=
  ∑ p ∈ P i, ∑ n ∈ range K,
    jet (fun u => cycExp (m * u) • (gCartan ρ P K 1 i u * gCartan ρ P K (-1) i u)) p n *
      part (xiElt ρ i) (P i) K p n

variable {ρ P K} [CompleteSpace A]

omit [CompleteSpace A] in
/-- The currents are analytic at the poles. -/
theorem IsPoleBound.analyticAt_current (h : IsPoleBound ρ P K) {i : I}
    (hP : Complex.IsNonCongruent (P i : Set ℂ)) (ε : Bool) (x : ℂ) {p : ℂ} (hp : p ∈ P i) :
    AnalyticAt ℂ (current ρ P K ε i x) p :=
  ((analyticAt_cycExp _).comp_of_eq (f := fun u => x * u) (by fun_prop) rfl).fun_smul
    ((h.isRegular_xiCartan i).analyticAt_regProd (sgn_eq_one_or ε)
      (mem_regSet_of_mem hP (sgn_eq_one_or ε) hp))

omit [CompleteSpace A] in
/-- A functional with kernel `κ(u - w)` is analytic in `w`. -/
theorem analyticAt_applyFun_comp_sub (s : Bool) (i : I) {κ : ℂ → ℂ} {F : ℂ → cartan ρ} {w₀ : ℂ}
    (hκ : ∀ p ∈ P i, AnalyticAt ℂ κ (p - w₀)) (hF : ∀ p ∈ P i, AnalyticAt ℂ F p) :
    AnalyticAt ℂ
      (fun w => applyFun ρ P K s i (fun u => ((κ (u - w) • F u : cartan ρ) : A))) w₀ := by
  refine Finset.analyticAt_fun_sum _ fun p hp => Finset.analyticAt_fun_sum _ fun l _ =>
    AnalyticAt.fun_mul ?_ analyticAt_const
  refine (analyticAt_incl (analyticAt_jet_comp_sub_smul (hκ p hp) (hF p hp) l)).congr ?_
  filter_upwards [(show ContinuousAt (fun w : ℂ => p - w) w₀ by fun_prop).eventually
    (hκ p hp).eventually_analyticAt] with w hw
  have h : AnalyticAt ℂ (fun u => κ (u - w)) p :=
    hw.comp_of_eq (f := fun u => u - w) (by fun_prop) rfl
  exact (jet_incl (h.fun_smul (hF p hp)) l).symm

/-- The two sides of the exchange relation as sums over pairs of poles. -/
theorem IsPoleBound.applyFun_exchange_eq (h : IsPoleBound ρ P K) (ε : Bool) {i j : I}
    (hi : Complex.IsNonCongruent (P i : Set ℂ)) (hj : Complex.IsNonCongruent (P j : Set ℂ))
    (k l : ℂ) :
    applyFun ρ P K ε i (fun u => (current ρ P K ε i (k + 1) u : A)) *
        applyFun ρ P K ε j (fun u => (current ρ P K ε j l u : A)) -
      cycExp (sgn ε * shift C ħ i j) •
        (applyFun ρ P K ε i (fun u => (current ρ P K ε i k u : A)) *
          applyFun ρ P K ε j (fun u => (current ρ P K ε j (l + 1) u : A))) =
    ∑ p ∈ P i, ∑ p' ∈ P j, ∑ a ∈ range K, ∑ b ∈ range K,
      ((pairJet (exchangeKernel (sgn ε * shift C ħ i j) (shift C ħ i j))
          (current ρ P K ε i (k + 1 / 2)) (current ρ P K ε j (l + 1 / 2)) p p' a b : cartan ρ) : A) *
        ((p - p' - sgn ε * shift C ħ i j) • (xPart ρ P K ε i p a * xPart ρ P K ε j p' b) +
          xPart ρ P K ε i p (a + 1) * xPart ρ P K ε j p' b -
          xPart ρ P K ε i p a * xPart ρ P K ε j p' (b + 1)) := by
  set sh := shift C ħ i j with hsh
  set κ := exchangeKernel (sgn ε * sh) sh
  have hη := sgn_eq_one_or ε
  have hκ : ∀ x, AnalyticAt ℂ κ x := analyticAt_exchangeKernel _ _
  have hK : ∀ x, AnalyticAt ℂ (fun x => (x + -(sgn ε * sh)) * κ x) x := fun x =>
    AnalyticAt.fun_mul (by fun_prop) (hκ x)
  have hci : ∀ x, ∀ p ∈ P i, AnalyticAt ℂ (current ρ P K ε i x) p := fun x p hp =>
    h.analyticAt_current hi ε x hp
  have hcj : ∀ x, ∀ p ∈ P j, AnalyticAt ℂ (current ρ P K ε j x) p := fun x p hp =>
    h.analyticAt_current hj ε x hp
  set Φ := fun w =>
    applyFun ρ P K ε i (fun u => (current ρ P K ε i (k + 1) u : A)) *
        (current ρ P K ε j l w : A) -
      cycExp (sgn ε * sh) • (applyFun ρ P K ε i (fun u => (current ρ P K ε i k u : A)) *
        (current ρ P K ε j (l + 1) w : A))
  have hΦan : ∀ p' ∈ P j, AnalyticAt ℂ Φ p' := fun p' hp' =>
    (analyticAt_const.fun_mul (analyticAt_incl (hcj l p' hp'))).fun_sub
      ((analyticAt_const.fun_mul (analyticAt_incl (hcj (l + 1) p' hp'))).fun_const_smul)
  have hΦ : ∀ p' ∈ P j, Φ =ᶠ[𝓝 p'] fun w => (current ρ P K ε j (l + 1 / 2) w : A) *
      applyFun ρ P K ε i (fun u => ((((u - w + -(sgn ε * sh)) * κ (u - w)) •
        current ρ P K ε i (k + 1 / 2) u : cartan ρ) : A)) := by
    intro p' hp'
    refine ((hΦan p' hp').frequently_eq_iff_eventually_eq
      ((analyticAt_incl (hcj _ p' hp')).fun_mul (analyticAt_applyFun_comp_sub ε i
        (κ := fun x => (x + -(sgn ε * sh)) * κ x) (fun p _ => hK _) (hci _)))).1
      (Eventually.frequently ?_)
    have hreg : ∀ᶠ w in 𝓝[≠] p', w ∈ regSet (sgn ε) (P j) :=
      nhdsWithin_le_nhds ((isOpen_regSet hη _).mem_nhds (mem_regSet_of_mem hj hη hp'))
    have hgen : ∀ c, ∀ᶠ w in 𝓝[≠] p', ∀ p ∈ P i, w - p ∈ perSet {c} := fun c => by
      rw [Filter.eventually_all_finset]
      intro p _
      filter_upwards [eventually_mem_perSet {c + p} p'] with w hw q hq n e
      rw [Finset.mem_singleton] at hq
      subst hq
      exact hw _ (Finset.mem_singleton_self _) n (by linear_combination e)
    filter_upwards [hreg, hgen (sgn ε * sh), hgen (-(sgn ε * sh))] with w hw h1 h2
    have hsq : sgn ε * (sgn ε * sh) = sh := by rcases hη with e | e <;> rw [e] <;> ring
    set F : ℂ → cartan ρ := fun u => (cycExp u - cycExp (w + sgn ε * sh)) •
      current ρ P K ε i k u
    have hF : ∀ p ∈ P i, AnalyticAt ℂ F p := fun p hp =>
      ((analyticAt_cycExp p).sub analyticAt_const).fun_smul (hci k p hp)
    have hFΛ : applyFun ρ P K ε i (fun u => (F u : A)) =
        applyFun ρ P K ε i (fun u => (current ρ P K ε i (k + 1) u : A)) -
          (cycExp (sgn ε * sh) * cycExp w) •
            applyFun ρ P K ε i (fun u => (current ρ P K ε i k u : A)) := by
      rw [← applyFun_smul (fun p hp => analyticAt_incl (hci k p hp)),
        ← applyFun_sub (fun p hp => analyticAt_incl (hci (k + 1) p hp))
          (fun p hp => (analyticAt_incl (hci k p hp)).fun_const_smul)]
      refine congrArg _ (funext fun u => ?_)
      simp only [F, current, smul_smul, sub_mul, add_mul, one_mul, sub_smul, cycExp_add,
        AddSubgroupClass.coe_sub, SetLike.val_smul]
      congr 2 <;> ring
    have hsplit : Φ w = cycExp (l * w) •
        (applyFun ρ P K ε i (fun u => (F u : A)) * (gCartan ρ P K (sgn ε) j w : A)) := by
      simp only [Φ, hFΛ, current, sub_mul, smul_sub, smul_smul, SetLike.val_smul, mul_smul_comm,
        smul_mul_assoc, add_mul, one_mul, cycExp_add]
      congr 2
      ring
    rw [hsplit, h.applyFun_mul_gCartan hη ε i j hw
      (fun p hp => perSet_subset_regSet hη _ (h1 p hp))
      (fun p hp => perSet_subset_regSet hη _ (h2 p hp)) hF]
    simp only [← hsh]
    rw [← smul_mul_assoc]
    have hcw : (current ρ P K ε j (l + 1 / 2) w : A) =
        cycExp ((1 / 2 : ℂ) * w) • cycExp (l * w) • (gCartan ρ P K (sgn ε) j w : A) := by
      simp only [current, SetLike.val_smul]
      rw [show (l + 1 / 2) * w = 1 / 2 * w + l * w by ring, cycExp_add, mul_smul]
    have hKw : ∀ p, AnalyticAt ℂ (fun u => (u - w + -(sgn ε * sh)) * κ (u - w)) p := fun p =>
      (hK _).comp_of_eq (f := fun u => u - w) (by fun_prop) rfl
    rw [hcw, smul_mul_assoc (cycExp ((1 / 2 : ℂ) * w)), ← mul_smul_comm,
      ← applyFun_smul (fun p hp => analyticAt_incl ((hKw p).fun_smul (hci _ p hp)))]
    congr 1
    refine applyFun_congr fun p hp => ?_
    have hev : ∀ᶠ u in 𝓝 p, w - u ∈ perSet {-(sgn ε * sh)} :=
      (show ContinuousAt (fun u : ℂ => w - u) p by fun_prop).eventually_mem
        ((isOpen_perSet _).mem_nhds (h2 p hp))
    filter_upwards [hev] with u hu
    have hspec := exchangeKernel_spec hη sh u w fun m e => by
      refine hu _ (Finset.mem_singleton_self _) (
        (if ε then -(m : ℤ) - 1 else (m : ℤ) + 1)) ?_
      cases ε <;> simp [sgn] at e ⊢
      · linear_combination -e
      · linear_combination e
    simp only [F, current, smul_smul, ← SetLike.val_smul]
    congr 2
    have e1 : Complex.exp (π * Complex.I * (u + w)) =
        cycExp ((1 / 2 : ℂ) * u) * cycExp ((1 / 2 : ℂ) * w) := by
      rw [cycExp, cycExp, ← Complex.exp_add]
      ring_nf
    rw [show 1 + sgn ε * (w - u + sgn ε * sh) = 1 + (sgn ε * (w - u) + sh) by
        linear_combination hsq,
      show 1 + sgn ε * (w - u - sgn ε * sh) = 1 + (sgn ε * (w - u) - sh) by
        linear_combination -hsq,
      show (k + 1 / 2) * u = k * u + 1 / 2 * u by ring]
    rw [e1] at hspec
    simp only [cycExp_add] at hspec ⊢
    linear_combination cycExp (k * u) * hspec
  have hlhs : applyFun ρ P K ε i (fun u => (current ρ P K ε i (k + 1) u : A)) *
        applyFun ρ P K ε j (fun u => (current ρ P K ε j l u : A)) -
      cycExp (sgn ε * sh) •
        (applyFun ρ P K ε i (fun u => (current ρ P K ε i k u : A)) *
          applyFun ρ P K ε j (fun u => (current ρ P K ε j (l + 1) u : A))) =
      applyFun ρ P K ε j Φ := by
    have han : ∀ (a : A) x, ∀ p' ∈ P j,
        AnalyticAt ℂ (fun w => a * (current ρ P K ε j x w : A)) p' := fun a x p' hp' =>
      analyticAt_const.fun_mul (analyticAt_incl (hcj x p' hp'))
    rw [mul_applyFun (fun p' hp' => analyticAt_incl (hcj l p' hp')),
      mul_applyFun (fun p' hp' => analyticAt_incl (hcj (l + 1) p' hp')),
      ← applyFun_smul (han _ (l + 1)),
      ← applyFun_sub (han _ l) (fun p' hp' => (han _ (l + 1) p' hp').fun_const_smul)]
  rw [hlhs, applyFun_congr hΦ, applyFun_applyFun ε ε i j
    (κ := fun x => (x + -(sgn ε * sh)) * κ x) (fun p _ p' _ => hK _) (hci _) (hcj _)]
  refine sum_congr rfl fun p hp => sum_congr rfl fun p' hp' => ?_
  exact (sum_pairJet_add_const_mul (cartan ρ).val.toLinearMap (hκ _) (hci _ p hp) (hcj _ p' hp')
    (-(sgn ε * sh)) (fun a b => xPart ρ P K ε i p a * xPart ρ P K ε j p' b)
    (fun b => by simp [xPart, part_eq_zero fun _ => le_refl K])
    (fun a => by simp [xPart, part_eq_zero fun _ => le_refl K]))

/-- **The exchange relation of the loop currents.** -/
theorem IsPoleBound.loopX_exchange (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ)) (c : Bool → I → ℂ) (ε : Bool) (i j : I)
    (k l : ℤ) :
    loopX ρ P K c ε i (k + 1) * loopX ρ P K c ε j l -
        cycExp (sgn ε * shift C ħ i j) •
          (loopX ρ P K c ε j l * loopX ρ P K c ε i (k + 1)) =
      cycExp (sgn ε * shift C ħ i j) •
          (loopX ρ P K c ε i k * loopX ρ P K c ε j (l + 1)) -
        loopX ρ P K c ε j (l + 1) * loopX ρ P K c ε i k := by
  have hij := h.applyFun_exchange_eq ε (hP i) (hP j) (k : ℂ) l
  have hji := h.applyFun_exchange_eq ε (hP j) (hP i) (l : ℂ) k
  rw [shift_comm j i] at hji
  have hκ := analyticAt_exchangeKernel (sgn ε * shift C ħ i j) (shift C ħ i j)
  have key : ∀ x ∈ P i, ∀ y ∈ P j, ∀ a b : ℕ,
      pairJet (exchangeKernel (sgn ε * shift C ħ i j) (shift C ħ i j))
          (current ρ P K ε j ((l : ℂ) + 1 / 2)) (current ρ P K ε i ((k : ℂ) + 1 / 2)) y x b a =
        pairJet (exchangeKernel (sgn ε * shift C ħ i j) (shift C ħ i j))
          (current ρ P K ε i ((k : ℂ) + 1 / 2)) (current ρ P K ε j ((l : ℂ) + 1 / 2)) x y a b := by
    intro x hx y hy a b
    rw [pairJet_comm (hκ _) (h.analyticAt_current (hP i) ε _ hx)
      (h.analyticAt_current (hP j) ε _ hy)]
    simp only [exchangeKernel_neg]
  set Λ := fun (i : I) (x : ℂ) => applyFun ρ P K ε i (fun u => (current ρ P K ε i x u : A))
  have hneg : Λ i ((k : ℂ) + 1) * Λ j l -
        cycExp (sgn ε * shift C ħ i j) • (Λ i k * Λ j ((l : ℂ) + 1)) +
      (Λ j ((l : ℂ) + 1) * Λ i k -
        cycExp (sgn ε * shift C ħ i j) • (Λ j l * Λ i ((k : ℂ) + 1))) = 0 := by
    rw [hij, hji, sum_comm (s := P j), ← sum_add_distrib]
    refine sum_eq_zero fun x hx => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun y hy => ?_
    rw [sum_comm (f := fun a b => ((pairJet _ _ _ y x a b : cartan ρ) : A) * _),
      ← sum_add_distrib]
    refine sum_eq_zero fun a _ => ?_
    rw [← sum_add_distrib]
    refine sum_eq_zero fun b _ => ?_
    rw [key x hx y hy, ← mul_add]
    convert mul_zero _
    linear_combination (norm := module) h.xPart_exchange ε i j hx hy a b
  simp only [loopX, smul_mul_assoc, mul_smul_comm, smul_smul, Int.cast_add, Int.cast_one]
  linear_combination (norm := skip) (c ε i * ħ * (c ε j * ħ)) • hneg
  match_scalars <;> ring

/-- The commutator of two functionals of opposite signs, as a sum over poles. -/
theorem IsPoleBound.applyFun_commutator (h : IsPoleBound ρ P K) {i j : I}
    (hi : Complex.IsNonCongruent (P i : Set ℂ)) (hj : Complex.IsNonCongruent (P j : Set ℂ))
    (ha : i = j → (0 : ℂ) ∈ perSet {shift C ħ i i}) (k l : ℂ) [Decidable (i = j)] :
    applyFun ρ P K true i (fun u => (current ρ P K true i k u : A)) *
        applyFun ρ P K false j (fun u => (current ρ P K false j l u : A)) -
      applyFun ρ P K false j (fun u => (current ρ P K false j l u : A)) *
        applyFun ρ P K true i (fun u => (current ρ P K true i k u : A)) =
    if i = j then ∑ p ∈ P i, ∑ a ∈ range K, ∑ b ∈ range K,
        ((pairJet (gammaRatio (shift C ħ i i)) (current ρ P K true i k) (current ρ P K false i l)
          p p a b : cartan ρ) : A) * xiPart ρ P K i p (a + b)
      else 0 := by
  set sh := shift C ħ i j with hsh
  have e1 : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := .inl rfl
  have e2 : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1 := .inr rfl
  have hcyc : ∀ (x p : ℂ), AnalyticAt ℂ (fun u => cycExp (x * u)) p := fun x p =>
    (analyticAt_cycExp _).comp_of_eq (f := fun u => x * u) (by fun_prop) rfl
  have hGi : ∀ p ∈ P i, AnalyticAt ℂ (gCartan ρ P K 1 i) p := fun p hp =>
    (h.isRegular_xiCartan i).analyticAt_regProd e1 (mem_regSet_of_mem hi e1 hp)
  have hGj : ∀ p ∈ P j, AnalyticAt ℂ (gCartan ρ P K (-1) j) p := fun p hp =>
    (h.isRegular_xiCartan j).analyticAt_regProd e2 (mem_regSet_of_mem hj e2 hp)
  set F := fun (δ : ℂ) (u : ℂ) => cycExp (k * u) • gCartan ρ P K 1 i (u - δ)
  set H := fun (δ : ℂ) (w : ℂ) => cycExp (l * w) • gCartan ρ P K (-1) j (w + δ)
  set D := fun δ => applyFun ρ P K true i (fun u => (F δ u : A)) *
      applyFun ρ P K false j (fun w => (H δ w : A)) -
    applyFun ρ P K false j (fun w => (H δ w : A)) *
      applyFun ρ P K true i (fun u => (F δ u : A))
  set R := fun δ => if i = j then ∑ p ∈ P i, ∑ a ∈ range K, ∑ b ∈ range K,
      ((pairJet (fun x => gammaRatio sh (x - δ)) (F δ) (H δ) p p a b : cartan ρ) : A) *
        xiPart ρ P K i p (a + b) else 0
  have hev : ∀ᶠ δ in 𝓝[≠] (0 : ℂ), D δ = R δ := by
    have hgen : ∀ c, ∀ᶠ δ in 𝓝[≠] (0 : ℂ), ∀ p ∈ P i, ∀ p' ∈ P j,
        p - p' - δ ∈ perSet {c} := fun c => by
      simp only [Filter.eventually_all_finset]
      intro p _ p' _
      filter_upwards [eventually_mem_perSet {p - p' - c} 0] with δ hδ q hq n e
      rw [Finset.mem_singleton] at hq
      subst hq
      exact hδ _ (Finset.mem_singleton_self _) (-n) (by push_cast; linear_combination -e)
    have hri : ∀ᶠ δ in 𝓝[≠] (0 : ℂ), ∀ p ∈ P i, p - δ ∈ regSet 1 (P i) := by
      rw [Filter.eventually_all_finset]
      exact fun p hp => nhdsWithin_le_nhds ((show ContinuousAt (fun δ : ℂ => p - δ) 0 by
        fun_prop).eventually_mem ((isOpen_regSet e1 _).mem_nhds
          (by simpa using mem_regSet_of_mem hi e1 hp)))
    have hrj : ∀ᶠ δ in 𝓝[≠] (0 : ℂ), ∀ p' ∈ P j, p' + δ ∈ regSet (-1) (P j) := by
      rw [Filter.eventually_all_finset]
      exact fun p hp => nhdsWithin_le_nhds ((show ContinuousAt (fun δ : ℂ => p + δ) 0 by
        fun_prop).eventually_mem ((isOpen_regSet e2 _).mem_nhds
          (by simpa using mem_regSet_of_mem hj e2 hp)))
    filter_upwards [hgen sh, hgen (-sh), hri, hrj] with δ hs hs' hδi hδj
    have hF : ∀ p ∈ P i, AnalyticAt ℂ (F δ) p := fun p hp => (hcyc k p).fun_smul
      (((h.isRegular_xiCartan i).analyticAt_regProd e1 (hδi p hp)).comp_of_eq
        (f := fun u => u - δ) (by fun_prop) rfl)
    have hH : ∀ p ∈ P j, AnalyticAt ℂ (H δ) p := fun p hp => (hcyc l p).fun_smul
      (((h.isRegular_xiCartan j).analyticAt_regProd e2 (hδj p hp)).comp_of_eq
        (f := fun u => u + δ) (by fun_prop) rfl)
    set κ := fun x => gammaRatio sh (x - δ)
    have hκ : ∀ p ∈ P i, ∀ p' ∈ P j, AnalyticAt ℂ κ (p - p') := fun p hp p' hp' =>
      (analyticAt_gammaRatio (hs p hp p' hp')).comp_of_eq (f := fun x => x - δ) (by fun_prop) rfl
    have hfirst : applyFun ρ P K true i (fun u => (F δ u : A)) *
        applyFun ρ P K false j (fun w => (H δ w : A)) =
        ∑ p ∈ P i, ∑ p' ∈ P j, ∑ a ∈ range K, ∑ b ∈ range K,
          ((pairJet κ (F δ) (H δ) p p' a b : cartan ρ) : A) *
            (xPart ρ P K true i p a * xPart ρ P K false j p' b) := by
      rw [mul_applyFun (fun p hp => analyticAt_incl (hH p hp)),
        ← applyFun_applyFun true false i j hκ hF hH]
      refine applyFun_congr fun p' hp' => ?_
      have hc : ContinuousAt (fun w : ℂ => w + δ) p' := by fun_prop
      have hw1 : ∀ᶠ w in 𝓝 p', w + δ ∈ regSet (-1) (P j) :=
        hc.eventually_mem ((isOpen_regSet e2 _).mem_nhds (hδj p' hp'))
      have hw2 : ∀ᶠ w in 𝓝 p', ∀ p ∈ P i,
          w + δ - p ∈ perSet {sh} ∧ w + δ - p ∈ perSet {-sh} := by
        rw [Filter.eventually_all_finset]
        intro p hp
        refine (show ContinuousAt (fun w : ℂ => w + δ - p) p' by fun_prop).eventually_mem
          (((isOpen_perSet _).inter (isOpen_perSet _)).mem_nhds ⟨?_, ?_⟩)
        · have := neg_mem_perSet (hs' p hp p' hp')
          rwa [neg_neg, show -(p - p' - δ) = p' + δ - p by ring] at this
        · have := neg_mem_perSet (hs p hp p' hp')
          rwa [show -(p - p' - δ) = p' + δ - p by ring] at this
      filter_upwards [hw1, hw2] with w hw1 hw2
      have hb : sgn true * shift C ħ i j = sh := by simp [sgn, sh]
      have := h.applyFun_mul_gCartan e2 true i j hw1
        (fun p hp => by rw [hb]; exact perSet_subset_regSet e2 _ (hw2 p hp).1)
        (fun p hp => by rw [hb]; exact perSet_subset_regSet e2 _ (hw2 p hp).2) hF
      rw [hb] at this
      simp only [H, SetLike.val_smul, mul_smul_comm, this, smul_mul_assoc]
      congr 2
      refine congrArg _ (funext fun u => ?_)
      simp only [κ, gammaRatio]
      congr 4 <;> ring
    have hsecond : applyFun ρ P K false j (fun w => (H δ w : A)) *
        applyFun ρ P K true i (fun u => (F δ u : A)) =
        ∑ p ∈ P i, ∑ p' ∈ P j, ∑ a ∈ range K, ∑ b ∈ range K,
          ((pairJet κ (F δ) (H δ) p p' a b : cartan ρ) : A) *
            (xPart ρ P K false j p' b * xPart ρ P K true i p a) := by
      have hκ' : ∀ p' ∈ P j, ∀ p ∈ P i, AnalyticAt ℂ (fun x => κ (-x)) (p' - p) :=
        fun p' hp' p hp => (hκ p hp p' hp').comp_of_eq (f := fun x => -x) (by fun_prop) (by ring)
      rw [mul_applyFun (fun p hp => analyticAt_incl (hF p hp))]
      refine Eq.trans (Eq.trans (applyFun_congr fun p hp => ?_)
        (applyFun_applyFun false true j i hκ' hH hF)) ?_
      · have hc : ContinuousAt (fun u : ℂ => u - δ) p := by fun_prop
        have hw1 : ∀ᶠ u in 𝓝 p, u - δ ∈ regSet 1 (P i) :=
          hc.eventually_mem ((isOpen_regSet e1 _).mem_nhds (hδi p hp))
        have hw2 : ∀ᶠ u in 𝓝 p, ∀ p' ∈ P j,
            u - δ - p' ∈ perSet {-sh} ∧ u - δ - p' ∈ perSet {sh} := by
          rw [Filter.eventually_all_finset]
          intro p' hp'
          refine (show ContinuousAt (fun u : ℂ => u - δ - p') p by fun_prop).eventually_mem
            (((isOpen_perSet _).inter (isOpen_perSet _)).mem_nhds ⟨?_, ?_⟩)
          · rw [sub_right_comm]; exact hs' p hp p' hp'
          · rw [sub_right_comm]; exact hs p hp p' hp'
        filter_upwards [hw1, hw2] with u hw1 hw2
        have hb : sgn false * shift C ħ j i = -sh := by simp [sgn, sh, shift_comm j i]
        have := h.applyFun_mul_gCartan e1 false j i hw1
          (fun p hp => by rw [hb]; exact perSet_subset_regSet e1 _ (hw2 p hp).1)
          (fun p hp => by rw [hb, neg_neg]; exact perSet_subset_regSet e1 _ (hw2 p hp).2) hH
        rw [hb] at this
        simp only [F, SetLike.val_smul, mul_smul_comm, this, smul_mul_assoc]
        congr 2
        refine congrArg _ (funext fun w => ?_)
        simp only [κ, gammaRatio]
        congr 4 <;> ring
      · rw [sum_comm]
        refine sum_congr rfl fun p hp => sum_congr rfl fun p' hp' => ?_
        rw [sum_comm]
        refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
        rw [pairJet_comm (hκ p hp p' hp') (hF p hp) (hH p' hp') a b]
    simp only [D, R, hfirst, hsecond, ← sum_sub_distrib, ← mul_sub, h.xPart_commutator]
    by_cases hij : i = j
    · subst hij
      rw [if_pos rfl]
      refine sum_congr rfl fun p hp => ?_
      rw [sum_eq_single_of_mem p hp]
      · exact sum_congr rfl fun a _ => sum_congr rfl fun b _ => by simp [κ]
      · intro p' _ hne
        simp [hne.symm]
    · simp [hij]
  have hcont : ∀ (s : Bool) (i : I) (x : ℂ) (G : ℂ → cartan ρ) (c : ℂ),
      (∀ p ∈ P i, AnalyticAt ℂ G p) → ContinuousAt
        (fun δ => applyFun ρ P K s i (fun u => ((cycExp (x * u) • G (u + c * δ) : cartan ρ) : A)))
        0 := by
    intro s i x G c hG
    refine tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun n _ =>
      Tendsto.mul_const _ ?_
    refine Tendsto.congr' ?_ (((incl ρ).continuous.tendsto _).comp
      (continuousAt_jet_translate (hcyc x p) (hG p hp) c n)) |>.trans_eq ?_
    · filter_upwards [(show ContinuousAt (fun δ : ℂ => p + c * δ) 0 by fun_prop).eventually
        (by simpa using (hG p hp).eventually_analyticAt)] with δ hδ
      have h : AnalyticAt ℂ (fun u => G (u + c * δ)) p :=
        hδ.comp_of_eq (f := fun u => u + c * δ) (by fun_prop) rfl
      exact (jet_incl ((hcyc x p).fun_smul h) n).symm
    · congr 1
      simp only [mul_zero, add_zero]
      exact (jet_incl ((hcyc x p).fun_smul (hG p hp)) n).symm
  have hD : ContinuousAt D 0 := by
    have h1 := hcont true i k (gCartan ρ P K 1 i) (-1) hGi
    have h2 := hcont false j l (gCartan ρ P K (-1) j) 1 hGj
    simp only [neg_one_mul, ← sub_eq_add_neg, one_mul] at h1 h2
    exact (h1.mul h2).sub (h2.mul h1)
  have hR : ContinuousAt R 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [R, if_pos]
      refine tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun a _ =>
        tendsto_finsetSum _ fun b _ => Tendsto.mul_const _ ?_
      exact ((incl ρ).continuous.tendsto _).comp (continuousAt_pairJet
        (analyticAt_gammaRatio (ha rfl)) (hcyc k p) (hcyc l p) (hGi p hp) (hGj p hp) a b)
    · simp only [R, if_neg hij]
      exact continuousAt_const
  have heq := tendsto_nhds_unique_of_eventuallyEq (hD.tendsto.mono_left nhdsWithin_le_nhds)
    (hR.tendsto.mono_left nhdsWithin_le_nhds) hev
  simp only [D, R, F, H, sub_zero, add_zero] at heq
  refine Eq.trans ?_ (heq.trans ?_)
  · simp [current, sgn]
  · split_ifs with hij
    · subst hij
      rw [show current ρ P K true i k = fun u => cycExp (k * u) • gCartan ρ P K 1 i u from
          funext fun u => by simp [current, sgn],
        show current ρ P K false i l = fun w => cycExp (l * w) • gCartan ρ P K (-1) i w from
          funext fun w => by simp [current, sgn]]
    · rfl

/-- **The commutator of loop currents of opposite signs.** -/
theorem IsPoleBound.loopX_commutator (h : IsPoleBound ρ P K)
    (hP : ∀ i, Complex.IsNonCongruent (P i : Set ℂ))
    (ha : ∀ i, (0 : ℂ) ∈ perSet {shift C ħ i i}) (c : Bool → I → ℂ) (i j : I) (k l : ℤ)
    [Decidable (i = j)] :
    loopX ρ P K c true i k * loopX ρ P K c false j l -
        loopX ρ P K c false j l * loopX ρ P K c true i k =
      if i = j then (c true i * c false i * ħ ^ 2 * gammaRatio (shift C ħ i i) 0) •
        (residueSum ρ P K i (k + l) : A) else 0 := by
  simp only [loopX, smul_mul_assoc, mul_smul_comm, smul_smul]
  rw [mul_comm (c false j * ħ), ← smul_sub,
    h.applyFun_commutator (hP i) (hP j) (fun _ => ha i) (k : ℂ) l]
  split_ifs with hij
  · subst hij
    rw [mul_smul (c true i * c false i * ħ ^ 2),
      show c true i * ħ * (c false i * ħ) = c true i * c false i * ħ ^ 2 by ring]
    congr 1
    simp only [residueSum, AddSubmonoidClass.coe_finsetSum, MulMemClass.coe_mul, coe_part_xiElt,
      smul_sum]
    refine sum_congr rfl fun p hp => ?_
    set L₀ := gammaRatio (shift C ħ i i) 0
    set L₁ := dslope (gammaRatio (shift C ħ i i)) 0
    have hL₁ : AnalyticAt ℂ L₁ (p - p) := by
      rw [sub_self]
      exact analyticAt_dslope (analyticAt_gammaRatio (ha i))
    have hL : gammaRatio (shift C ħ i i) = fun x => (x + 0) * L₁ x + L₀ := by
      funext x
      have := sub_smul_dslope (gammaRatio (shift C ħ i i)) 0 x
      simp only [sub_zero, smul_eq_mul] at this
      simp only [L₁, L₀, add_zero, this, sub_add_cancel]
    have hF := h.analyticAt_current (hP i) true (k : ℂ) hp
    have hH := h.analyticAt_current (hP i) false (l : ℂ) hp
    have hXi : ∀ n, K ≤ n → xiPart ρ P K i p n = 0 := fun n hn => part_eq_zero fun _ => hn
    have hlin : AnalyticAt ℂ (fun x => (x + 0) * L₁ x) (p - p) :=
      AnalyticAt.fun_mul (by fun_prop) hL₁
    rw [hL]
    simp only [pairJet_add_const hlin hF hH, AddMemClass.coe_add, SetLike.val_smul,
      MulMemClass.coe_mul]
    simp only [add_mul (((pairJet _ _ _ _ _ _ _ : cartan ρ)) : A), smul_mul_assoc,
      sum_add_distrib]
    rw [show ∑ a ∈ range K, ∑ b ∈ range K,
        ((pairJet (fun x => (x + 0) * L₁ x) (current ρ P K true i k) (current ρ P K false i l)
          p p a b : cartan ρ) : A) * xiPart ρ P K i p (a + b) = 0 from
      (sum_pairJet_add_const_mul (cartan ρ).val.toLinearMap hL₁ hF hH 0
        (fun a b => xiPart ρ P K i p (a + b)) (fun b => hXi _ (Nat.le_add_right K b))
        (fun a => hXi _ (Nat.le_add_left K a))).trans
      (sum_eq_zero fun a _ => sum_eq_zero fun b _ => by simp [add_assoc, add_comm 1 b]),
      zero_add]
    simp only [← smul_sum]
    congr 1
    rw [show ∑ a ∈ range K, ∑ b ∈ range K,
        ((jet (current ρ P K true i k) p a : cartan ρ) : A) * ((jet (current ρ P K false i l) p b : cartan ρ) : A) *
          xiPart ρ P K i p (a + b) =
      ∑ a ∈ range K, ∑ b ∈ range (K - a),
        ((jet (current ρ P K true i k) p a : cartan ρ) : A) * ((jet (current ρ P K false i l) p b : cartan ρ) : A) *
          xiPart ρ P K i p (a + b) from sum_congr rfl fun a _ =>
      (sum_subset (range_mono (Nat.sub_le K a)) fun b _ hb => by
        rw [hXi _ (by simp only [mem_range, not_lt] at hb; omega), mul_zero]).symm,
      ← sum_range_diag_flip]
    refine sum_congr rfl fun n _ => ?_
    rw [show (fun u => cycExp (((k + l : ℤ) : ℂ) * u) •
        (gCartan ρ P K 1 i u * gCartan ρ P K (-1) i u)) =
      fun u => current ρ P K true i (k : ℂ) u * current ρ P K false i (l : ℂ) u from funext
        fun u => by simp [current, sgn, smul_smul, mul_comm, mul_add, cycExp_add],
      jet_mul hF hH, AddSubmonoidClass.coe_finsetSum, sum_mul]
    refine sum_congr rfl fun a ha' => ?_
    rw [MulMemClass.coe_mul, Nat.add_sub_cancel' (Nat.lt_succ_iff.1 (mem_range.1 ha'))]
  · rw [smul_zero]

end QuantumGroup.GTL
