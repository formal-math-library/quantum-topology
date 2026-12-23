/-
Galerkin approximations of a quasilinear system, bounded in every Sobolev sum.
-/
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Energy
import Canon.Lemmas.Parabolic.Torus.Quasilinear.Galerkin
import Canon.Lemmas.Parabolic.Torus.Quasilinear.JetExpression
import Canon.Lemmas.Parabolic.Torus.TrigSpace

/-!
# Approximate solutions

* `Parabolic.QuasilinearSystem.exists_sob_pdl_rhs_le`: the right hand side is bounded in a Sobolev sum when
  the unknown is bounded in a higher one.
* `Parabolic.QuasilinearSystem.exists_approximation`: on an interval whose length depends only on the energy
  of order `2 d + 10` of the initial value, there are Galerkin solutions at every level, and each
  Sobolev sum is bounded uniformly in the level.
-/

open scoped ContDiff Topology
open MeasureTheory Set

noncomputable section

namespace Parabolic

variable {d m L : ℕ}

/-- The waves up to a level, as a finite family. -/
def waves (d n : ℕ) : {q // q ∈ freq d n} → (Fin d → ℝ) → ℝ :=
  fun q => trigFun q.1

/-- The waves are smooth. -/
theorem contDiff_waves {n : ℕ} (q : {q // q ∈ freq d n}) : ContDiff ℝ ∞ (waves d n q) :=
  contDiff_trigFun q.1

/-- The waves are periodic. -/
theorem isPeriodic_waves {n : ℕ} (q : {q // q ∈ freq d n}) : IsPeriodic (waves d n q) :=
  isPeriodic_trigFun q.1

/-- The combination of the waves up to a level with the coefficients of a function is its
projection. -/
theorem synth_coef_trigFun (n : ℕ) (f : (Fin d → ℝ) → ℝ) :
    synth (waves d n) (coef (waves d n) f) =
      trigProj n f := by
  rw [synth_eq_sum, trigProj]
  exact Finset.sum_coe_sort (freq d n) fun q => trigCoef f q • trigFun q

/-- A combination of waves up to a level is in the trigonometric space. -/
theorem synth_trigFun_mem (n : ℕ) (c : {q // q ∈ freq d n} → ℝ) :
    synth (waves d n) c ∈ trigSpace d n := by
  rw [synth_eq_sum]
  exact Submodule.sum_mem _ fun q _ => Submodule.smul_mem _ _ (trigFun_mem_trigSpace q.2)

/-- The square integral of a combination of waves is the sum of the squares of the
coefficients. -/
theorem sob_zero_synth_trigFun (n : ℕ) (c : {q // q ∈ freq d n} → ℝ) :
    sob 0 (synth (waves d n) c) = ∑ q, c q ^ 2 := by
  rw [sob_synth contDiff_waves]
  simp only [ip, waves, integral_trigFun_mul_trigFun, Subtype.coe_inj, mul_ite, mul_one, mul_zero]
  simp [sq]

/-- One term of the energy of a tuple. -/
theorem sob_le_sobTuple (k : ℕ) (U : Fin m → (Fin d → ℝ) → ℝ) (i : Fin m) :
    sob k (U i) ≤ sobTuple k U :=
  Finset.single_le_sum (f := fun j => sob k (U j)) (fun _ _ => sob_nonneg _ _) (Finset.mem_univ i)

/-- The energies of a tuple increase with the order. -/
theorem sobTuple_mono {j k : ℕ} (h : j ≤ k) (U : Fin m → (Fin d → ℝ) → ℝ) :
    sobTuple j U ≤ sobTuple k U :=
  Finset.sum_le_sum fun i _ => sob_mono h (U i)

/-- An energy with `d` more derivatives bounds the jets of a tuple. -/
theorem exists_jetTuple_le (d m j : ℕ) (B : ℝ) : ∃ R, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
    (∀ i, IsPeriodic (U i) ∧ ContDiff ℝ ∞ (U i)) → sobTuple (j + d) U ≤ B →
      ∀ x, jetTuple j U x ≤ R := by
  obtain ⟨C, hC, h⟩ := exists_sq_jet_le d j
  refine ⟨∑ _i : Fin m, √(C * B), fun U hU hB x => Finset.sum_le_sum fun i _ => ?_⟩
  exact Real.le_sqrt_of_sq_le ((h (U i) (hU i).2 (hU i).1 x).trans
    (mul_le_mul_of_nonneg_left ((sob_le_sobTuple _ U i).trans hB) hC))

namespace QuasilinearSystem

variable {S : QuasilinearSystem d m L}

/-- The selected derivatives are bounded by the energy of a sufficient order. -/
theorem norm_jetValue_le {κ : Type*} [Fintype κ] {σ : κ → Fin m × List (Fin d)} {k : ℕ}
    (hσ : ∀ b, d + (σ b).2.length ≤ k) {U : Fin m → (Fin d → ℝ) → ℝ}
    (hU : ∀ i, IsPeriodic (U i) ∧ ContDiff ℝ ∞ (U i)) {B : ℝ} (hB : sobTuple k U ≤ B)
    (x : Fin d → ℝ) : ‖jetValue σ U x‖ ≤ √(3 ^ d * B) := by
  refine (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun b => ?_
  exact (abs_pdl_le_sqrt_sob (hU _).2 (hU _).1 (σ b).2 (hσ b) x).trans
    (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left ((sob_le_sobTuple k U _).trans hB)
      (by positivity)))

/-- The derivatives of the right hand side are bounded when the unknown is bounded in a higher
energy. -/
theorem exists_abs_pdl_rhs_le (hS : S.IsAdmissible) (a b : ℝ) (B : ℝ) (i : Fin m)
    (l : List (Fin d)) : ∃ C, ∀ t ∈ Icc a b, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
      (∀ j, IsPeriodic (U j) ∧ ContDiff ℝ ∞ (U j)) → sobTuple (d + 2 + l.length) U ≤ B →
      ∀ x, |pdl l (S.rhs t U i) x| ≤ C := by
  obtain ⟨κ, _, σ, G, hN, hG, e⟩ := exists_pdl_rhs_eq hS i l
  obtain ⟨C, hC⟩ := ((isCompact_Icc (a := a) (b := b)).prod (isCompact_cube.prod
    (isCompact_closedBall (0 : κ → ℝ) (√(3 ^ d * B))))).exists_bound_of_continuousOn
      hG.continuous.continuousOn
  refine ⟨C, fun t ht U hU hB x => ?_⟩
  obtain ⟨y, hy, hxy⟩ := ((S.isPeriodic_rhs hS t (fun j => (hU j).1) i).pdl l).exists_mem_cube x
  rw [hxy, e t U (fun j => (hU j).2) y]
  exact hC (t, y, jetValue σ U y) ⟨ht, hy, mem_closedBall_zero_iff.2
    (norm_jetValue_le (fun q => by have := hN q; omega) hU hB y)⟩

/-- A Sobolev sum of a derivative of the right hand side is bounded by a higher energy of the
unknown. -/
theorem exists_sob_pdl_rhs_le (hS : S.IsAdmissible) (a b : ℝ) (B : ℝ) (k : ℕ) :
    ∀ l : List (Fin d), ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc a b, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
      (∀ j, IsPeriodic (U j) ∧ ContDiff ℝ ∞ (U j)) → sobTuple (d + 2 + (k + l.length)) U ≤ B →
      ∀ i, sob k (pdl l (S.rhs t U i)) ≤ C := by
  have base : ∀ l : List (Fin d), ∃ C, 0 ≤ C ∧ ∀ t ∈ Icc a b,
      ∀ U : Fin m → (Fin d → ℝ) → ℝ, (∀ j, IsPeriodic (U j) ∧ ContDiff ℝ ∞ (U j)) →
      sobTuple (d + 2 + l.length) U ≤ B → ∀ i, sob 0 (pdl l (S.rhs t U i)) ≤ C := by
    intro l
    choose C hC using fun i => exists_abs_pdl_rhs_le hS a b B i l
    refine ⟨∑ i, C i ^ 2, Finset.sum_nonneg fun i _ => sq_nonneg _, fun t ht U hU hB i => ?_⟩
    refine le_trans ?_ (Finset.single_le_sum (f := fun j => C j ^ 2) (fun j _ => sq_nonneg _)
      (Finset.mem_univ i))
    refine (sob_le_of_abs_pdl_le 0 (M := C i)
      (contDiff_pdl (S.contDiff_rhs hS t (fun j => (hU j).2) i) l) fun l' hl' x _ => ?_).trans
        (by simp)
    rw [List.length_eq_zero_iff.1 (Nat.le_zero.1 hl')]
    exact hC i t ht U hU hB x
  induction k with
  | zero => intro l; simpa using base l
  | succ k ih =>
    intro l
    obtain ⟨C₀, hC₀, h₀⟩ := base l
    choose C hC h using fun p => ih (p :: l)
    refine ⟨C₀ + ∑ p, C p, add_nonneg hC₀ (Finset.sum_nonneg fun p _ => hC p),
      fun t ht U hU hB i => ?_⟩
    exact add_le_add (h₀ t ht U hU ((sobTuple_mono (by omega) U).trans hB) i)
      (Finset.sum_le_sum fun p _ => h p t ht U hU
        ((sobTuple_mono (by simp; omega) U).trans hB) i)

/-- A Galerkin solution of level `n` with the initial value `U₀`. -/
structure IsApproximation (S : QuasilinearSystem d m L) (a b : ℝ) (U₀ : Fin m → (Fin d → ℝ) → ℝ) (n : ℕ)
    (V : ℝ → Fin m → (Fin d → ℝ) → ℝ) : Prop where
  smooth : ∀ t i, IsPeriodic (V t i) ∧ ContDiff ℝ ∞ (V t i)
  initial : ∀ i, V a i = trigProj n (U₀ i)
  continuous : ∀ i (l : List (Fin d)),
    ContinuousOn (fun q : ℝ × (Fin d → ℝ) => pdl l (V q.1 i) q.2) (Icc a b ×ˢ univ)
  continuous_deriv : ∀ i (l : List (Fin d)) (x : Fin d → ℝ),
    ContinuousOn (fun t => pdl l (trigProj n (S.rhs t (V t) i)) x) (Icc a b)
  equation : ∀ i (l : List (Fin d)), ∀ t ∈ Icc a b, ∀ x,
    HasDerivWithinAt (fun s => pdl l (V s i) x) (pdl l (trigProj n (S.rhs t (V t) i)) x)
      (Icc a b) t

/-- The projection is orthogonal for every inner product, in the coefficient form used by the
Galerkin scheme. -/
theorem ip_synth_coef_trigFun (n k : ℕ) (c : {q // q ∈ freq d n} → ℝ) (h : (Fin d → ℝ) → ℝ)
    (hp : IsPeriodic h) (hs : ContDiff ℝ ∞ h) :
    ip k (synth (waves d n) c) (synth (waves d n) (coef (waves d n) h)) =
      ip k (synth (waves d n) c) h := by
  rw [synth_coef_trigFun]
  exact ip_trigProj _ (synth_trigFun_mem n c) hp hs

/-- A solution of the coefficient equation of level `n` is an approximation. -/
theorem isApproximation_of_galerkin (hS : S.IsAdmissible) {a b : ℝ} (n : ℕ)
    {U₀ : Fin m → (Fin d → ℝ) → ℝ} {c : ℝ → Fin m → {q // q ∈ freq d n} → ℝ}
    (hinit : c a = fun i => coef (waves d n) (U₀ i))
    (hode : ∀ t ∈ Icc a b, HasDerivWithinAt c
      (S.galerkinField (waves d n) t (c t)) (Icc a b) t) :
    S.IsApproximation a b U₀ n (fun t i => synth (waves d n) (c t i)) := by
  have hsm : ∀ q, ContDiff ℝ ∞ (waves d n q) := contDiff_waves
  have hpdl : ∀ (t : ℝ) (i : Fin m) (l : List (Fin d)) (x : Fin d → ℝ),
      pdl l (synth (waves d n) (c t i)) x =
        ∑ q, c t i q * pdl l (waves d n q) x :=
    fun t i l x => congrFun (pdl_synth hsm _ l) x
  have hF : ∀ (t : ℝ) (i : Fin m) (l : List (Fin d)) (x : Fin d → ℝ),
      pdl l (trigProj n (S.rhs t (fun j => synth (waves d n) (c t j)) i)) x = ∑ q,
      S.galerkinField (waves d n) t (c t) i q *
        pdl l (waves d n q) x := fun t i l x => by
    rw [← synth_coef_trigFun]
    exact congrFun (pdl_synth hsm _ l) x
  have hcc : ContinuousOn c (Icc a b) := fun t ht => (hode t ht).continuousWithinAt
  constructor
  · exact fun t i => ⟨isPeriodic_synth isPeriodic_waves _, contDiff_synth hsm _⟩
  · intro i
    simp only [hinit]
    exact synth_coef_trigFun n (U₀ i)
  · intro i l
    simp only [hpdl]
    refine continuousOn_finsetSum _ fun q _ => ContinuousOn.mul ?_
      ((contDiff_pdl (hsm q) l).continuous.comp continuous_snd).continuousOn
    exact ((continuous_apply q).comp (continuous_apply i)).comp_continuousOn
      (hcc.comp continuousOn_fst
        fun p (hp : p ∈ Icc a b ×ˢ (univ : Set (Fin d → ℝ))) => hp.1)
  · intro i l x
    simp only [hF]
    refine continuousOn_finsetSum _ fun q _ => ContinuousOn.mul ?_ continuousOn_const
    exact ((continuous_apply q).comp (continuous_apply i)).comp_continuousOn
      ((S.continuous_galerkinField hS hsm).comp_continuousOn (continuousOn_id.prodMk hcc))
  · intro i l t ht x
    simp only [hpdl, hF]
    exact HasDerivWithinAt.fun_sum fun q _ =>
      (hasDerivWithinAt_pi.1 (hasDerivWithinAt_pi.1 (hode t ht) i) q).mul_const _

/-- One level of the scheme: a solution whose energy of order `2 d + 10` stays below `B`, with
the evolution of every energy. -/
theorem exists_approximation_level (hS : S.IsAdmissible) {a b B C : ℝ} (hab : a ≤ b) (hC : 0 ≤ C)
    (hbound : ∀ t ∈ Icc a b, ∀ U : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, IsPeriodic (U i) ∧ ContDiff ℝ ∞ (U i)) → sobTuple (2 * d + 10) U ≤ B + 1 →
      2 * ∑ i, ip (2 * d + 10) (U i) (S.rhs t U i) ≤ C)
    {U₀ : Fin m → (Fin d → ℝ) → ℝ} (hU₀ : ∀ i, IsPeriodic (U₀ i) ∧ ContDiff ℝ ∞ (U₀ i))
    (h₀ : sobTuple (2 * d + 10) U₀ + C * (b - a) ≤ B) (n : ℕ) :
    ∃ V, S.IsApproximation a b U₀ n V ∧
      (∀ t ∈ Icc a b, sobTuple (2 * d + 10) (V t) ≤ B) ∧
      ∀ k, ∀ t ∈ Icc a b, HasDerivWithinAt (fun s => sobTuple k (V s))
        (2 * ∑ i, ip k (V t i) (S.rhs t (V t) i)) (Icc a b) t := by
  set e := waves d n with he
  have he' : ∀ q, ContDiff ℝ ∞ (e q) ∧ IsPeriodic (e q) :=
    fun q => ⟨contDiff_waves q, isPeriodic_waves q⟩
  obtain ⟨c, hinit, hode, hB⟩ := S.exists_galerkin_solution hS he'
    (sob_zero_synth_trigFun n) (ip_synth_coef_trigFun n _) hab hC
    (fun t ht c hc => hbound t ht (fun j => synth e (c j))
      (fun i => ⟨isPeriodic_synth (fun q => (he' q).2) _, contDiff_synth (fun q => (he' q).1) _⟩) hc)
    (fun i => coef e (U₀ i)) (by
      simp only [he, synth_coef_trigFun]
      have : sobTuple (2 * d + 10) (fun j => trigProj n (U₀ j)) ≤ sobTuple (2 * d + 10) U₀ :=
        Finset.sum_le_sum fun j _ => sob_trigProj_le n _ (hU₀ j).1 (hU₀ j).2
      linarith)
  exact ⟨fun t i => synth e (c t i), isApproximation_of_galerkin hS n hinit hode, hB,
    fun k t ht => S.hasDerivWithinAt_sobTuple_galerkin hS he' (ip_synth_coef_trigFun n k)
      (hode t ht)⟩

/-- On an interval whose length depends on the energy of order `2 d + 10` of the initial value
alone there are Galerkin solutions at every level, bounded in every energy uniformly in the
level, and in that of order `2 d + 10` uniformly in the initial value too. -/
theorem exists_approximation (hS : S.IsAdmissible) (R τ : ℝ) :
    ∃ T > 0, T ≤ 1 ∧ ∃ B, ∀ t₀ ∈ Icc 0 τ, ∀ U₀ : Fin m → (Fin d → ℝ) → ℝ,
      (∀ i, IsPeriodic (U₀ i) ∧ ContDiff ℝ ∞ (U₀ i)) → sobTuple (2 * d + 10) U₀ ≤ R →
      ∃ V : ℕ → ℝ → Fin m → (Fin d → ℝ) → ℝ,
        (∀ n, S.IsApproximation t₀ (t₀ + T) U₀ n (V n)) ∧
        (∀ n, ∀ t ∈ Icc t₀ (t₀ + T), sobTuple (2 * d + 10) (V n t) ≤ B) ∧
        ∀ k, ∃ Bk, ∀ n, ∀ t ∈ Icc t₀ (t₀ + T), sobTuple k (V n t) ≤ Bk := by
  obtain ⟨R', hR'⟩ := exists_jetTuple_le d m ((2 * d + 10) / 2 + 3) (R + 2)
  obtain ⟨C₀, -, hC₀⟩ := hS.energy_le (2 * d + 10) R' (τ + 1)
  set C := |C₀| * (|R| + 3) with hC
  have hC0 : 0 ≤ C := by positivity
  set T := 1 / (C + 1) with hT
  have hT0 : 0 < T := by positivity
  have hT1 : T ≤ 1 := (div_le_one (by linarith)).2 (by linarith)
  have h2 : C * T ≤ 1 := by
    rw [hT, ← mul_div_assoc, mul_one, div_le_one (by linarith)]; linarith
  refine ⟨T, hT0, hT1, R + 1, fun t₀ ht₀ U₀ hU₀ hR => ?_⟩
  have hτ : ∀ t ∈ Icc t₀ (t₀ + T), t ∈ Icc 0 (τ + 1) := fun t ht =>
    ⟨ht₀.1.trans ht.1, ht.2.trans (by linarith [ht₀.2])⟩
  choose V hV hVB hVd using exists_approximation_level hS (a := t₀) (b := t₀ + T) (B := R + 1)
    (le_add_of_nonneg_right hT0.le) hC0 (fun t ht U hU hB => by
      refine (hC₀ t (hτ t ht) U (fun i => (hU i).2) (fun i => (hU i).1) fun x _ => hR' _ hU
        ((sobTuple_mono (by omega) _).trans (hB.trans_eq (by ring))) x).trans ?_
      have h0 : 0 ≤ sobTuple (2 * d + 10) U := Finset.sum_nonneg fun j _ => sob_nonneg _ _
      refine (mul_le_mul_of_nonneg_right (le_abs_self C₀) (by linarith)).trans ?_
      exact mul_le_mul_of_nonneg_left (by linarith [le_abs_self R]) (abs_nonneg _))
    hU₀ (by rw [add_sub_cancel_left]; linarith)
  refine ⟨V, hV, hVB, fun k => ?_⟩
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    by_cases hk : k ≤ 2 * d + 10
    · exact ⟨R + 1, fun n t ht => (sobTuple_mono hk _).trans (hVB n t ht)⟩
    obtain ⟨B, hBk⟩ := ih (k / 2 + 3 + d) (by omega)
    obtain ⟨R₁, hR₁⟩ := exists_jetTuple_le d m (k / 2 + 3) B
    obtain ⟨C₁, -, hC₁⟩ := hS.energy_le k R₁ (τ + 1)
    refine ⟨(1 + sobTuple k U₀) * Real.exp |C₁|, fun n t ht => ?_⟩
    have hy : ∀ s, 0 ≤ sobTuple k (V n s) := fun s => Finset.sum_nonneg fun j _ => sob_nonneg _ _
    have hgr := add_one_le_mul_exp (C := |C₁|) (hVd n k) (fun s hs =>
      (hC₁ s (hτ s hs) (V n s) (fun i => ((hV n).smooth s i).2) (fun i => ((hV n).smooth s i).1)
        fun x _ => hR₁ _ ((hV n).smooth s) (hBk n s hs) x).trans
          (mul_le_mul_of_nonneg_right (le_abs_self C₁) (by linarith [hy s]))) t ht
    have h1 : sobTuple k (V n t₀) ≤ sobTuple k U₀ := by
      simp only [sobTuple, (hV n).initial]
      exact Finset.sum_le_sum fun j _ => sob_trigProj_le n _ (hU₀ j).1 (hU₀ j).2
    have h2 : Real.exp (|C₁| * (t - t₀)) ≤ Real.exp |C₁| :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right (abs_nonneg _) (by linarith [ht.2]))
    have h3 := mul_le_mul (add_le_add le_rfl h1 : (1:ℝ) + _ ≤ _) h2 (Real.exp_pos _).le
      (by linarith [hy t₀, h1])
    linarith

end QuasilinearSystem

end Parabolic
