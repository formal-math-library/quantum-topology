/-
Moving regularised products past the current functionals.
-/
import Canon.Lemmas.QuantumGroup.GTL.Operators
import Mathlib.Analysis.Complex.LocallyUniformLimit

/-!
# Exchange of regularised products and currents

`g_i^η(w) Λ^ε_j(F) = Λ^ε_j(K(w - ·) F) g_i^η(w)`, where `Λ^ε_j` is the functional of `x^ε_j` and
`K` the regularised product of `(t + εa) / (t - εa)`, `a = ħ d_i a_ij / 2`; the same for the
monodromy.
-/

noncomputable section

open Filter Topology Finset

namespace QuantumGroup.GTL

open Yangian

universe u

/-- The Taylor coefficients of a locally uniform limit are the limits of the coefficients. -/
theorem tendsto_jet {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    {f : ℕ → ℂ → E} {g : ℂ → E} {U : Set ℂ} (hU : IsOpen U)
    (h : TendstoLocallyUniformlyOn f g atTop U) (hf : ∀ N, ∀ z ∈ U, AnalyticAt ℂ (f N) z)
    {p : ℂ} (hp : p ∈ U) (l : ℕ) :
    Tendsto (fun N => jet (f N) p l) atTop (𝓝 (jet g p l)) := by
  have hd : ∀ l, TendstoLocallyUniformlyOn (fun N => iteratedDeriv l (f N))
      (iteratedDeriv l g) atTop U := by
    intro l
    induction l with
    | zero => simpa using h
    | succ l ih =>
      simp only [iteratedDeriv_succ]
      exact ih.deriv (Eventually.of_forall fun N z hz =>
        ((hf N z hz).iterated_deriv l |>.differentiableAt.differentiableWithinAt.congr
          (fun _ _ => by rw [iteratedDeriv_eq_iterate]) (by rw [iteratedDeriv_eq_iterate]))) hU
  have hg : AnalyticAt ℂ g p :=
    DifferentiableOn.analyticAt (h.differentiableOn (Eventually.of_forall fun N z hz =>
      (hf N z hz).differentiableAt.differentiableWithinAt) hU) (hU.mem_nhds hp)
  rw [jet_eq_iteratedDeriv hg]
  simp only [fun N => jet_eq_iteratedDeriv (hf N p hp) l]
  exact ((hd l).tendsto_at hp).const_smul _

/-- The coefficients of `u ↦ f (w - u)`. -/
theorem jet_comp_const_sub {f : ℂ → ℂ} {w p : ℂ} (hf : AnalyticAt ℂ f (w - p)) (l : ℕ) :
    jet (fun u => f (w - u)) p l = (-1 : ℂ) ^ l * jet f (w - p) l := by
  have h : AnalyticAt ℂ (fun u => f (w - u)) p :=
    hf.comp_of_eq (f := fun u => w - u) (by fun_prop) rfl
  rw [jet_eq_iteratedDeriv h, jet_eq_iteratedDeriv hf, iteratedDeriv_comp_const_sub]
  simp only [smul_eq_mul]
  ring

/-- A semiconjugation passes to exponentials. -/
theorem exp_mul_of_mul_eq {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    {x y M : A} (h : x * M = M * y) :
    NormedSpace.exp x * M = M * NormedSpace.exp y := by
  have hp : ∀ n : ℕ, x ^ n * M = M * y ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, mul_assoc, h, ← mul_assoc, ih, mul_assoc, pow_succ]
  rw [NormedSpace.exp_eq_tsum (𝕂 := ℂ)]
  simp only
  rw [← (NormedSpace.expSeries_summable' (𝕂 := ℂ) x).tsum_mul_right,
    ← (NormedSpace.expSeries_summable' (𝕂 := ℂ) y).tsum_mul_left]
  exact tsum_congr fun n => by rw [smul_mul_assoc, hp, mul_smul_comm]

/-- The exponential of a translate by a scalar. -/
theorem exp_add_algebraMap {A : Type*} [NormedRing A] [NormedAlgebra ℂ A] [CompleteSpace A]
    (x : A) (c : ℂ) :
    NormedSpace.exp (x + c • 1) = Complex.exp c • NormedSpace.exp x := by
  let := NormedAlgebra.restrictScalars ℚ ℂ A
  rw [← Algebra.algebraMap_eq_smul_one,
    NormedSpace.exp_add_of_commute (Algebra.commutes c x).symm,
    ← NormedSpace.algebraMap_exp_comm (𝔸 := A) c, ← Complex.exp_eq_exp_ℂ,
    ← Algebra.commutes, ← Algebra.smul_def]

variable {I : Type u} {C : CartanDatum I} {ħ : ℂ} {A : Type*} [NormedRing A] [NormedAlgebra ℂ A]
  [FiniteDimensional ℂ A] [CompleteSpace A] {ρ : Yangian C ħ →ₐ[ℂ] A}
  {P : I → Finset ℂ} {K : ℕ}

omit [CompleteSpace A] in
/-- `ξ_i(w)` moves past the functional of `x^ε_j`. -/
theorem IsPoleBound.xiVal_mul_applyFun (h : IsPoleBound ρ P K) (ε : Bool) (i j : I) {w : ℂ}
    (hw : w ∉ P i) (hne : ∀ p ∈ P j, w - p - sgn ε * shift C ħ i j ≠ 0) {F : ℂ → cartan ρ}
    (hF : ∀ p ∈ P j, AnalyticAt ℂ F p) :
    xiVal ρ P K i w * applyFun ρ P K ε j (fun u => (F u : A)) =
      applyFun ρ P K ε j
        (fun u => ((mobius (sgn ε * shift C ħ i j) (w - u) • F u : cartan ρ) : A)) *
        xiVal ρ P K i w := by
  set a := sgn ε * shift C ħ i j
  set G : ℂ → cartan ρ := fun u => (w - u - a)⁻¹ • F u with hG
  have hGan : ∀ p ∈ P j, AnalyticAt ℂ G p := fun p hp =>
    ((show AnalyticAt ℂ (fun u : ℂ => w - u - a) p by fun_prop).inv (hne p hp)).smul (hF p hp)
  have lin : ∀ c : ℂ, ∀ p ∈ P j,
      ∑ l ∈ range K, jet (fun u => (((w - u - c) • G u : cartan ρ) : A)) p l *
          xPart ρ P K ε j p l =
        ∑ l ∈ range K, ((jet G p l : cartan ρ) : A) *
          ((w - p - c) • xPart ρ P K ε j p l - xPart ρ P K ε j p (l + 1)) := by
    intro c p hp
    have hlin : AnalyticAt ℂ (fun u => (w - u - c) • G u) p :=
      (show AnalyticAt ℂ (fun u : ℂ => w - u - c) p by fun_prop).smul (hGan p hp)
    have hjet : ∀ l, jet (fun u => (w - u - c) • G u) p l =
        (w - p - c) • jet G p l - if l = 0 then 0 else jet G p (l - 1) := by
      intro l
      have e : (fun u => (w - u - c) • G u) = fun u => (-1 : ℂ) • ((u - (w - c)) • G u) := by
        funext u
        rw [show w - u - c = (-1 : ℂ) * (u - (w - c)) by ring, mul_smul]
      have ha : AnalyticAt ℂ (fun u => (u - (w - c)) • G u) p :=
        (show AnalyticAt ℂ (fun u : ℂ => u - (w - c)) p by fun_prop).smul (hGan p hp)
      rw [e, jet_smul ha, jet_sub_smul (hGan p hp)]
      module
    rcases Nat.eq_zero_or_pos K with hK | hK
    · subst hK
      simp
    obtain ⟨K', hK'⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
    have hlast : xPart ρ P K ε j p (K' + 1) = 0 := part_eq_zero fun _ => hK'.le
    simp only [jet_incl hlin, hjet]
    simp only [hK'] at hlast ⊢
    simp only [AddSubgroupClass.coe_sub, SetLike.val_smul, apply_ite (Subtype.val (α := A)),
      ZeroMemClass.coe_zero, sub_mul, mul_sub, sum_sub_distrib, smul_mul_assoc, mul_smul_comm]
    congr 1
    rw [sum_range_succ', sum_range_succ (fun l => ((jet G p l : cartan ρ) : A) * _)]
    simp [hlast]
  have hF' : ∀ p ∈ P j, (fun u => (F u : A)) =ᶠ[𝓝 p]
      fun u => (((w - u - a) • G u : cartan ρ) : A) := by
    intro p hp
    have hev := (show ContinuousAt (fun u => w - u - a) p by fun_prop).eventually_ne (hne p hp)
    filter_upwards [hev] with u hu
    simp only [hG, smul_inv_smul₀ hu]
  have hr : (fun u => ((mobius a (w - u) • F u : cartan ρ) : A)) =
      fun u => (((w - u - -a) • G u : cartan ρ) : A) := by
    funext u
    simp only [hG, smul_smul, mobius, div_eq_mul_inv, sub_neg_eq_add]
  rw [applyFun_congr hF', hr, applyFun, applyFun, mul_sum, sum_mul]
  refine sum_congr rfl fun p hp => ?_
  rw [lin a p hp, lin (-a) p hp, mul_sum, sum_mul]
  refine sum_congr rfl fun l _ => ?_
  rw [sub_neg_eq_add, ← coe_xiCartan, ← mul_assoc,
    (cartan_commute ρ (xiCartan ρ P K i w) (jet G p l)).eq, mul_assoc, mul_assoc, coe_xiCartan,
    h.xiVal_mul_xPart ε i j hw hp l]

omit [CompleteSpace A] in
/-- Products of values of `ξ_i` move past the functional of `x^ε_j`. -/
theorem IsPoleBound.prod_mul_applyFun (h : IsPoleBound ρ P K) (ε : Bool) (i j : I) {ι : Type*}
    (S : Finset ι) (z : ι → ℂ) (hz : ∀ n ∈ S, z n ∉ P i) (w : ℂ) (c : ι → ℂ)
    (hzw : ∀ n, z n = w + c n)
    (hne : ∀ n ∈ S, ∀ p ∈ P j, z n - p - sgn ε * shift C ħ i j ≠ 0) {F : ℂ → cartan ρ}
    (hF : ∀ p ∈ P j, AnalyticAt ℂ F p) :
    ((∏ n ∈ S, xiCartan ρ P K i (z n) : cartan ρ) : A) *
        applyFun ρ P K ε j (fun u => (F u : A)) =
      applyFun ρ P K ε j (fun u =>
          (((∏ n ∈ S, mobius (sgn ε * shift C ħ i j) (w - u + c n)) • F u : cartan ρ) : A)) *
        ((∏ n ∈ S, xiCartan ρ P K i (z n) : cartan ρ) : A) := by
  classical
  induction S using Finset.induction_on generalizing F with
  | empty => simp
  | insert n S hn ih =>
    rw [prod_insert hn, MulMemClass.coe_mul, mul_assoc,
      ih (fun m hm => hz m (mem_insert_of_mem hm)) (fun m hm => hne m (mem_insert_of_mem hm)) hF,
      ← mul_assoc, coe_xiCartan]
    rw [h.xiVal_mul_applyFun ε i j (hz n (mem_insert_self n S)) (hne n (mem_insert_self n S))
      (F := fun u => (∏ m ∈ S, mobius (sgn ε * shift C ħ i j) (w - u + c m)) • F u)]
    · rw [mul_assoc]
      congr 2
      funext u
      rw [prod_insert hn, smul_smul, hzw n, show w + c n - u = w - u + c n by ring]
    · intro p hp
      refine (Finset.analyticAt_fun_prod (A := ℂ) _ fun m hm => ?_).smul (hF p hp)
      refine ((isRegular_mobius _).analytic _ ?_).comp_of_eq (f := fun u => w - u + c m)
        (by fun_prop) rfl
      rw [Finset.mem_singleton, show w - p + c m = z m - p by rw [hzw m]; ring, ← sub_eq_zero]
      exact hne m (mem_insert_of_mem hm) p hp

/-- The exponential of a multiple of `ħ ξ_{i,0}` moves past a functional, gaining a scalar. -/
theorem exp_mul_applyFun (ε : Bool) (i j : I) (c : ℂ) {F : ℂ → cartan ρ}
    (hF : ∀ p ∈ P j, AnalyticAt ℂ F p) :
    ((NormedSpace.exp (c • xiResidue ρ i) : cartan ρ) : A) *
        applyFun ρ P K ε j (fun u => (F u : A)) =
      Complex.exp (c * (2 * (sgn ε * shift C ħ i j))) •
        (applyFun ρ P K ε j (fun u => (F u : A)) *
          ((NormedSpace.exp (c • xiResidue ρ i) : cartan ρ) : A)) := by
  set x : A := c • ħ • xiSeq ρ i 0 with hx
  have hval : ((NormedSpace.exp (c • xiResidue ρ i) : cartan ρ) : A) = NormedSpace.exp x := by
    let := NormedAlgebra.restrictScalars ℚ ℂ (cartan ρ)
    let := NormedAlgebra.restrictScalars ℚ ℂ A
    exact NormedSpace.map_exp (cartan ρ).val continuous_subtype_val (c • xiResidue ρ i)
  rw [hval, ← mul_smul_comm, ← exp_add_algebraMap (A := A)]
  refine exp_mul_of_mul_eq ?_
  have hM : ∀ f : Polynomial ℂ, xiSeq ρ i 0 * evalSeq (xSeq ρ ε j) f =
      evalSeq (xSeq ρ ε j) f * xiSeq ρ i 0 +
        (sgn ε * C.pairing i j) • evalSeq (xSeq ρ ε j) f := by
    intro f
    induction f using Polynomial.induction_on' with
    | add a b ha hb =>
      simp only [map_add, mul_add, add_mul, smul_add, ha, hb]
      abel
    | monomial n b =>
      rw [← Polynomial.C_mul_X_pow_eq_monomial, ← Polynomial.smul_eq_C_mul, map_smul,
        evalSeq_X_pow, mul_smul_comm, smul_mul_assoc, smul_comm _ b, ← smul_add,
        xiSeq_zero_mul_xSeq]
  simp only [applyFun, mul_sum, sum_mul]
  refine sum_congr rfl fun p hp => sum_congr rfl fun l _ => ?_
  have hcom : Commute x (jet (fun u => (F u : A)) p l) := by
    rw [jet_incl (hF p hp)]
    exact cartan_commute ρ (c • ħ • xiElt ρ i 0) (jet F p l)
  rw [← mul_assoc, hcom.eq, mul_assoc, mul_assoc]
  congr 1
  rw [hx, smul_mul_assoc, smul_mul_assoc, xPart, part, hM]
  simp only [mul_add, mul_smul_comm, mul_one, smul_smul, shift, smul_add]
  congr 2
  ring

/-- **`g_i^η` moves past the functional of `x^ε_j`.** -/
theorem IsPoleBound.gCartan_mul_applyFun (h : IsPoleBound ρ P K) {η : ℂ} (hη : η = 1 ∨ η = -1)
    (ε : Bool) (i j : I) {w : ℂ} (hw : w ∈ regSet η (P i))
    (hwp : ∀ p ∈ P j, w - p ∈ regSet η {sgn ε * shift C ħ i j}) {F : ℂ → cartan ρ}
    (hF : ∀ p ∈ P j, AnalyticAt ℂ F p) :
    (gCartan ρ P K η i w : A) * applyFun ρ P K ε j (fun u => (F u : A)) =
      applyFun ρ P K ε j (fun u => ((regProd η (mobius (sgn ε * shift C ħ i j))
          (2 * (sgn ε * shift C ħ i j)) (w - u) • F u : cartan ρ) : A)) *
        (gCartan ρ P K η i w : A) := by
  set b := sgn ε * shift C ħ i j with hb
  have hne : ∀ n : ℕ, ∀ p ∈ P j, w + η * (n + 1) - p - b ≠ 0 := fun n p hp e => hwp p hp n
    (Finset.mem_singleton.2 (sub_eq_zero.1 (by rw [← e]; ring)))
  have hκ : ∀ N, ∀ p ∈ P j,
      AnalyticAt ℂ (fun u => regPartial η (mobius b) (2 * b) N (w - u)) p := fun N p hp =>
    ((isRegular_mobius b).analyticAt_regPartial (hwp p hp) N).comp_of_eq
      (f := fun u => w - u) (by fun_prop) rfl
  have hκlim : ∀ p ∈ P j,
      AnalyticAt ℂ (fun u => regProd η (mobius b) (2 * b) (w - u)) p := fun p hp =>
    ((isRegular_mobius b).analyticAt_regProd hη (hwp p hp)).comp_of_eq
      (f := fun u => w - u) (by fun_prop) rfl
  have hN : ∀ N, ((regPartial η (xiCartan ρ P K i) (xiResidue ρ i) N w : cartan ρ) : A) *
      applyFun ρ P K ε j (fun u => (F u : A)) =
      applyFun ρ P K ε j
        (fun u => ((regPartial η (mobius b) (2 * b) N (w - u) • F u : cartan ρ) : A)) *
        ((regPartial η (xiCartan ρ P K i) (xiResidue ρ i) N w : cartan ρ) : A) := by
    intro N
    simp only [regPartial_of_sign hη]
    set Pr : cartan ρ := ∏ n ∈ range N, xiCartan ρ P K i (w + η * (n + 1))
    set c : ℂ := η * ((Real.eulerMascheroniConstant : ℂ) - (harmonic N : ℂ))
    have hprod := h.prod_mul_applyFun ε i j (range N) (fun n => w + η * (n + 1))
      (fun n _ => hw n) w (fun n => η * (n + 1)) (fun n => rfl) (fun n _ => hne n) hF
    have hF' : ∀ p ∈ P j, AnalyticAt ℂ
        (fun u => (∏ n ∈ range N, mobius b (w - u + η * (n + 1))) • F u) p := fun p hp => by
      refine (Finset.analyticAt_fun_prod (A := ℂ) _ fun n _ => ?_).smul (hF p hp)
      exact ((isRegular_mobius b).analytic _ (hwp p hp n)).comp_of_eq
        (f := fun u => w - u + η * (n + 1)) (by fun_prop) rfl
    rw [MulMemClass.coe_mul, mul_assoc, hprod, ← mul_assoc, exp_mul_applyFun ε i j c hF',
      ← smul_mul_assoc, ← applyFun_smul (fun p hp => analyticAt_incl (hF' p hp)),
      ← mul_assoc (applyFun _ _ _ _ _ _)]
    congr 3
    funext u
    rw [← SetLike.val_smul, smul_smul, ← Complex.exp_eq_exp_ℂ, smul_eq_mul]
  have hR := h.isRegular_xiCartan i
  have hL : Tendsto (fun N =>
      ((regPartial η (xiCartan ρ P K i) (xiResidue ρ i) N w : cartan ρ) : A)) atTop
      (𝓝 ((gCartan ρ P K η i w : cartan ρ) : A)) :=
    ((incl ρ).continuous.tendsto _).comp (hR.tendsto_regProd hη hw)
  have hΛ : Tendsto (fun N => applyFun ρ P K ε j
      (fun u => ((regPartial η (mobius b) (2 * b) N (w - u) • F u : cartan ρ) : A))) atTop
      (𝓝 (applyFun ρ P K ε j
        (fun u => ((regProd η (mobius b) (2 * b) (w - u) • F u : cartan ρ) : A)))) := by
    refine tendsto_finsetSum _ fun p hp => tendsto_finsetSum _ fun l _ => ?_
    refine Tendsto.mul_const _ ?_
    rw [jet_incl ((hκlim p hp).fun_smul (hF p hp))]
    simp only [fun N => jet_incl ((hκ N p hp).fun_smul (hF p hp)) l]
    refine ((incl ρ).continuous.tendsto _).comp ?_
    rw [jet_fun_smul (hκlim p hp) (hF p hp)]
    simp only [fun N => jet_fun_smul (hκ N p hp) (hF p hp) l]
    refine tendsto_finsetSum _ fun m _ => Tendsto.smul_const ?_ _
    rw [jet_comp_const_sub ((isRegular_mobius b).analyticAt_regProd hη (hwp p hp))]
    simp only [fun N => jet_comp_const_sub
      ((isRegular_mobius b).analyticAt_regPartial (hwp p hp) N) m]
    exact (tendsto_jet (isOpen_regSet hη {b})
      ((isRegular_mobius b).tendstoLocallyUniformlyOn hη)
      (fun N z hz => (isRegular_mobius b).analyticAt_regPartial hz N) (hwp p hp) m).const_mul _
  exact tendsto_nhds_unique (hL.mul_const _) ((hΛ.mul hL).congr fun N => (hN N).symm)

/-- **The monodromy moves past the functional of `x^ε_j`.** -/
theorem IsPoleBound.sCartan_mul_applyFun (h : IsPoleBound ρ P K) (ε : Bool) (i j : I) {w : ℂ}
    (hw : w ∈ perSet (P i)) (hwp : ∀ p ∈ P j, w - p ∈ perSet {sgn ε * shift C ħ i j})
    {F : ℂ → cartan ρ} (hF : ∀ p ∈ P j, AnalyticAt ℂ F p) :
    (sCartan ρ P K i w : A) * applyFun ρ P K ε j (fun u => (F u : A)) =
      applyFun ρ P K ε j (fun u =>
          ((monodromy (mobius (sgn ε * shift C ħ i j)) (w - u) • F u : cartan ρ) : A)) *
        (sCartan ρ P K i w : A) := by
  set b := sgn ε * shift C ħ i j with hb
  have hR := h.isRegular_xiCartan i
  have hM := isRegular_mobius b
  have e1 : (1 : ℂ) = 1 ∨ (1 : ℂ) = -1 := .inl rfl
  have e2 : (-1 : ℂ) = 1 ∨ (-1 : ℂ) = -1 := .inr rfl
  have w1 := perSet_subset_regSet e1 _ hw
  have w2 := perSet_subset_regSet e2 _ hw
  have hmem : w ∉ P i := by simpa using add_intCast_notMem_of_mem_perSet hw 0
  have p1 : ∀ p ∈ P j, w - p ∈ regSet 1 {b} := fun p hp => perSet_subset_regSet e1 _ (hwp p hp)
  have p2 : ∀ p ∈ P j, w - p ∈ regSet (-1) {b} := fun p hp => perSet_subset_regSet e2 _ (hwp p hp)
  have hmemp : ∀ p ∈ P j, w - p ∉ ({b} : Finset ℂ) := fun p hp => by
    simpa using add_intCast_notMem_of_mem_perSet (hwp p hp) 0
  have hne : ∀ p ∈ P j, w - p - b ≠ 0 := fun p hp =>
    sub_ne_zero.2 (by simpa using hmemp p hp)
  have ha : ∀ η : ℂ, η = 1 ∨ η = -1 → (∀ p ∈ P j, w - p ∈ regSet η {b}) → ∀ p ∈ P j,
      AnalyticAt ℂ (fun u => regProd η (mobius b) (2 * b) (w - u)) p := fun η hη hh p hp =>
    (hM.analyticAt_regProd hη (hh p hp)).comp_of_eq (f := fun u => w - u) (by fun_prop) rfl
  have hx : ∀ p ∈ P j, AnalyticAt ℂ (fun u => mobius b (w - u)) p := fun p hp =>
    (hM.analytic _ (hmemp p hp)).comp_of_eq (f := fun u => w - u) (by fun_prop) rfl
  rw [sCartan, hR.monodromy_eq w1 w2, MulMemClass.coe_mul, MulMemClass.coe_mul, coe_xiCartan,
    mul_assoc, mul_assoc]
  change (gCartan ρ P K 1 i w : A) * (xiVal ρ P K i w *
    ((gCartan ρ P K (-1) i w : A) * _)) = _
  rw [h.gCartan_mul_applyFun e2 ε i j w2 p2 hF, ← hb, ← mul_assoc (xiVal ρ P K i w),
    h.xiVal_mul_applyFun ε i j hmem hne
      (F := fun u => regProd (-1) (mobius b) (2 * b) (w - u) • F u)
      (fun p hp => (ha _ e2 p2 p hp).smul (hF p hp)), ← hb,
    mul_assoc, ← mul_assoc (gCartan ρ P K 1 i w : A),
    h.gCartan_mul_applyFun e1 ε i j w1 p1
      (F := fun u => mobius b (w - u) • regProd (-1) (mobius b) (2 * b) (w - u) • F u)
      (fun p hp => (hx p hp).smul ((ha _ e2 p2 p hp).smul (hF p hp))), ← hb, mul_assoc]
  refine congrArg₂ (· * ·) ?_ (mul_assoc _ _ _).symm
  refine applyFun_congr fun p hp => ?_
  have hev : ∀ᶠ u in 𝓝 p, w - u ∈ perSet {b} :=
    (show ContinuousAt (fun u : ℂ => w - u) p by fun_prop).eventually_mem
      ((isOpen_perSet {b}).mem_nhds (hwp p hp))
  filter_upwards [hev] with u hu
  rw [hM.monodromy_eq (perSet_subset_regSet e1 _ hu) (perSet_subset_regSet e2 _ hu), smul_smul,
    smul_smul]

end QuantumGroup.GTL
