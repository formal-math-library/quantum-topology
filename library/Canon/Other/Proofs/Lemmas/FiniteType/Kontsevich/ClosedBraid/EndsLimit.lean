import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.CupBirth
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.CupKill
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Section
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.Deformation.ReadOffProjection
import Canon.Other.Proofs.Lemmas.FiniteType.KZMonodromy.CollapseProperties

/-!
# The limit of the cut transports below and above the band

The levels below the band pass the cups one after another, from the outermost on. Between two of
them the transport carries the collapsed solution of the cups passed, and across the window of
width `2δ` round a cup the error is smaller than the inverse of the growth of the cut transport.
So on the right factor that does not see the new cups the transport up to the band tends to the
collapsed solution of all cups, and likewise above the band to its inverse on the left factor.

## Main results

* `Canon.Kontsevich.ClosedBraid.tendsto_picardSum_bottom`: the limit below the band.
* `Canon.Kontsevich.ClosedBraid.tendsto_picardSum_top`: the limit above the band.
-/

noncomputable section

open Set Filter Topology MeasureTheory Asymptotics

namespace Canon.NilpotentODE

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] {I : Submodule ℂ 𝔸}
  {K : ℕ}

/-- Collapsed solutions are invertible. -/
theorem IsCollapseChain.isUnit (hN : IsNilpotentSpace I K) {N : ℕ} {T : Fin N → Fin N → 𝔸}
    {G : (Fin N → ℝ) → 𝔸} {l : List ℕ} (h : IsCollapseChain T G l)
    (hT : IsInfinitesimalBraidFamily T) (hI : ∀ a b, T a b ∈ I) {x : Fin N → ℝ}
    (hx : x ∈ orderedConfigs N) : IsUnit (G x) := by
  induction h with
  | base T G _ h => exact (h x hx).symm ▸ isUnit_one
  | @collapse N i T G G' l hG hc _ ih =>
    exact hc.isUnit hN hT hI hG
      (ih (IsInfinitesimalBraidFamily.merge_isInfinitesimalBraidFamily hT _)
        (IsInfinitesimalBraidFamily.merge_mem hI _) (halfTurnCentre_mem i)) hx

omit [CompleteSpace 𝔸] in
/-- Renumbering the points keeps collapsed solutions. -/
theorem IsCollapseChain.comp_cast {N N' : ℕ} (e : N' = N) {T : Fin N → Fin N → 𝔸}
    {G : (Fin N → ℝ) → 𝔸} {l : List ℕ} (h : IsCollapseChain T G l) :
    IsCollapseChain (fun a b => T (Fin.cast e a) (Fin.cast e b))
      (fun x => G fun b => x (Fin.cast e.symm b)) l := by
  subst e
  exact h

/-- Where the coefficients agree with continuous ones, the sum carries the solutions of these. -/
theorem picardSum_mul_apply (hI : I ^ (K + 1) = ⊥) {ω Ω G : ℝ → 𝔸} {p q c d : ℝ}
    (hω : IntervalIntegrable ω volume p q) (hmem : ∀ t, ω t ∈ I) (hpq : p ≤ q)
    (hp : p ∈ Ioo c d) (hq : q ∈ Ioo c d) (hΩ : ContinuousOn Ω (Ioo c d))
    (hΩI : ∀ t ∈ Ioo c d, Ω t ∈ I) (heq : ∀ t ∈ Ioo p q, ω t = Ω t)
    (hG : IsSolutionOn Ω G (Ioo c d)) : picardSum (K + 1) ω p q * G p = G q := by
  obtain ⟨Y, hY, hYp⟩ := exists_solution_eq_one hI hΩ hΩI hp
  have key : ∀ Z, IsSolutionOn Ω Z (Ioo c d) → Z q = Y q * Z p := fun Z hZ =>
    hZ.eqOn hI (hY.mul_const (Z p)) hΩI isOpen_Ioo isPreconnected_Ioo (l := pure p)
      (mem_pure.2 hp) (tendsto_pure_nhds Z p)
      (by simpa [hYp] using tendsto_pure_nhds (fun x => Y x * Z p) p) hq
  rw [picardSum_eq_transport_mul hI hω hmem le_rfl hpq hp hq hΩ hΩI heq key, picardSum_self,
    mul_one, ← key G hG]

end Canon.NilpotentODE

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree

variable {n k K : ℕ} {ε : ℝ} {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {U : Fin (n + n) → Fin (n + n) → 𝔸} {ω : ℝ → ℝ → 𝔸} {E : 𝔸}

/-- Between two critical levels the sum carries the collapsed solution of the cups crossed. -/
theorem picardSum_mul_collapse (hk : k ≤ n) (hε : 0 < ε) (hN : IsNilpotentSpace I (K + 1))
    (hU : ∀ a b, U a b ∈ I) {f : ℝ → 𝔸} {p q : ℝ} (hf : IntervalIntegrable f volume p q)
    (hmem : ∀ t, f t ∈ I) (hpq : p ≤ q)
    (hin : ∀ t ∈ Icc p q, ∀ i : Fin n, (i : ℕ) < k → |t| < radius ε i)
    (hform : ∀ t ∈ Ioo p q, f t = configForm (fun a b => U (stagePlace hk a) (stagePlace hk b))
      (stageConfig hk ε t) (deriv (stageConfig hk ε) t))
    {G : (Fin (2 * k) → ℝ) → 𝔸} {l : List ℕ}
    (hG : IsCollapseChain (fun a b => U (stagePlace hk a) (stagePlace hk b)) G l) :
    picardSum (K + 1) f p q * G (stageConfig hk ε p) = G (stageConfig hk ε q) := by
  obtain ⟨d, hd, hd'⟩ := exists_Ioo_of_forall_eventually (p := p) (q := q)
    (P := fun t => ∀ i : Fin n, (i : ℕ) < k → |t| < radius ε i)
    fun t ht => eventually_all.2 fun i => eventually_imp_distrib_left.2 fun hi =>
      continuous_abs.continuousAt.eventually_lt continuousAt_const (hin t ht i hi)
  have hcd : ContDiffOn ℝ 1 (stageConfig hk ε) (Ioo (p - d) (q + d)) := by
    refine contDiffOn_pi.2 fun a => ?_
    have hsq : ∀ i : Fin n, (i : ℕ) < k →
        ContDiffOn ℝ 1 (fun u => √(radius ε i ^ 2 - u ^ 2)) (Ioo (p - d) (q + d)) := fun i hi =>
      fun u hu => (ContDiffAt.sqrt (contDiffAt_const.sub (contDiffAt_id.pow 2))
        (sq_lt_stage (hd' u hu) i hi).ne').contDiffWithinAt
    simp only [stageConfig, stagePlace]
    split_ifs with ha
    · simp only [levelConfig, leftStrand, Fin.addCases_left]
      exact (hsq _ ha).neg
    · simp only [levelConfig, rightStrand, Fin.addCases_right]
      exact hsq _ (show 2 * k - 1 - (a : ℕ) < k by omega)
  refine picardSum_mul_apply hN.pow_eq_bot (c := p - d) (d := q + d)
      (G := fun t => G (stageConfig hk ε t))
    (Ω := fun t => configForm (fun a b => U (stagePlace hk a) (stagePlace hk b))
      (stageConfig hk ε t) (deriv (stageConfig hk ε) t))
    hf hmem hpq ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩ ?_
    (fun t _ => configForm_mem (fun a b => hU _ _) _ _) hform fun t ht => ?_
  · simp only [configForm_apply, dlogSub]
    refine ContinuousOn.const_smul (continuousOn_finsetSum _ fun a _ =>
      continuousOn_finsetSum _ fun b _ => ?_) ((2 : ℝ)⁻¹)
    rcases eq_or_ne a b with rfl | hab
    · simpa using continuousOn_const
    have hder := hcd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl
    have hco : ∀ c, ContinuousOn (fun t => stageConfig hk ε t c) (Ioo (p - d) (q + d)) := fun c =>
      (continuous_apply c).comp_continuousOn hcd.continuousOn
    have hdo : ∀ c, ContinuousOn (fun t => deriv (stageConfig hk ε) t c) (Ioo (p - d) (q + d)) :=
      fun c => (continuous_apply c).comp_continuousOn hder
    exact (((hdo a).sub (hdo b)).div ((hco a).sub (hco b)) fun t ht => sub_ne_zero.2
      ((stageConfig_mem hε hk (hd' t ht)).injective.ne hab)).smul continuousOn_const
  · exact ((hG.isJointSolutionOn _ (stageConfig_mem hε hk (hd' t ht))).comp_hasDerivAt t
      (hasDerivAt_stageConfig hk (hd' t ht))).congr_deriv rfl

omit [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸] in
/-- Against a factor growing at most like `δ ^ (-1 / 5)` what is smaller than `δ ^ (1 / 5)`
vanishes. -/
theorem isLittleO_one_mul {f g : ℝ → 𝔸}
    (hf : f =O[𝓝[>] 0] fun δ : ℝ => δ ^ (-(1 / 5 : ℝ)))
    (hg : g =o[𝓝[>] 0] fun δ : ℝ => δ ^ (1 / 5 : ℝ)) :
    Tendsto (fun δ => f δ * g δ) (𝓝[>] 0) (𝓝 0) ∧
      Tendsto (fun δ => g δ * f δ) (𝓝[>] 0) (𝓝 0) := by
  have h1 : ∀ᶠ δ : ℝ in 𝓝[>] 0, δ ^ (-(1 / 5 : ℝ)) * δ ^ (1 / 5 : ℝ) = 1 := by
    filter_upwards [self_mem_nhdsWithin] with δ hδ
    rw [← Real.rpow_add hδ, neg_add_cancel, Real.rpow_zero]
  exact ⟨(isLittleO_one_iff ℝ).1 ((hf.mul_isLittleO hg).congr' EventuallyEq.rfl h1),
    (isLittleO_one_iff ℝ).1 ((hg.mul_isBigO hf).congr' EventuallyEq.rfl
      (h1.mono fun δ h => (mul_comm _ _).trans h))⟩

omit [CompleteSpace 𝔸] in
/-- The cut windows are disjoint and lie in `[3 / 4, 1]`. -/
theorem eventually_windows (hε : 0 < ε) (hlow : ∀ i : Fin n, 3 / 4 < radius ε i) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ ∧ δ ≤ 1 ∧
      (∀ i : Fin n, 3 / 4 + δ ≤ radius ε i ∧ radius ε i + δ ≤ 1) ∧
      ∀ i j : Fin n, i < j → radius ε j + δ ≤ radius ε i - δ := by
  have hlt : ∀ i : Fin n, radius ε i < 1 := fun i =>
    Real.exp_lt_one_iff.2 (neg_neg_of_pos (mul_pos hε (by positivity)))
  have hev : ∀ {f : ℝ → ℝ}, Continuous f → ∀ {a : ℝ}, f 0 < a → ∀ᶠ δ in 𝓝[>] 0, f δ < a :=
    fun hf _ ha => (hf.continuousAt.eventually_lt continuousAt_const ha).filter_mono
      nhdsWithin_le_nhds
  filter_upwards [self_mem_nhdsWithin, hev continuous_id (show (0 : ℝ) < 1 by norm_num),
    eventually_all.2 fun i => (hev (f := fun δ => 3 / 4 + δ) (by fun_prop)
      (a := radius ε i) (by simpa using hlow i)).and
        (hev (f := fun δ => radius ε i + δ) (by fun_prop) (a := 1) (by simpa using hlt i)),
    eventually_all.2 fun i : Fin n => eventually_all.2 fun j : Fin n =>
      eventually_imp_distrib_left.2 fun hij : i < j => hev (f := fun δ => radius ε j + 2 * δ)
        (by fun_prop) (a := radius ε i) (by simpa using radius_strictAnti hε hij)]
    with δ h0 h1 h2 h3
  exact ⟨h0, h1.le, fun i => ⟨(h2 i).1.le, (h2 i).2.le⟩, fun i j hij => by
    linarith [h3 i j hij]⟩

variable [FiniteDimensional ℂ 𝔸]

omit [FiniteDimensional ℂ 𝔸] in
/-- With all cups crossed the collapsed solution of the stage is the cup solution. -/
theorem stage_eq_cupSolution (hε : 0 < ε) (hN : IsNilpotentSpace I (K + 1))
    (hT : IsInfinitesimalBraidFamily U) (hU : ∀ a b, U a b ∈ I)
    {G : (Fin (2 * n) → ℝ) → 𝔸}
    (hG : IsCollapseChain (fun a b => U (stagePlace le_rfl a) (stagePlace le_rfl b)) G
      (cupTreeChain n))
    {H : (Fin (n + n) → ℝ) → 𝔸}
    (hH : IsCollapseChain (permFamily Fin.revPerm U) H (cupTreeChain n)) {t : ℝ}
    (ht : ∀ i : Fin n, |t| < radius ε i) :
    G (stageConfig le_rfl ε t) = cupSolution H (levelConfig n ε t) := by
  have hcast : n + n = 2 * n := (two_mul n).symm
  have hplace : ∀ a, stagePlace le_rfl a =
      rightPerm Fin.revPerm (Fin.cast hcast.symm a : Fin (n + n)) := fun a => by
    unfold stagePlace
    split_ifs with ha
    · rw [show Fin.cast hcast.symm a = leftStrand ⟨a, ha⟩ from Fin.ext (by simp [leftStrand]),
        rightPerm_leftStrand]
    · rw [show Fin.cast hcast.symm a = rightStrand ⟨(a : ℕ) - n, by omega⟩ from
          Fin.ext (by simp [rightStrand]; omega), rightPerm_rightStrand, Fin.revPerm_apply]
      exact congrArg _ (Fin.ext (by simp [Fin.val_rev]; omega))
  have hGn : IsCollapseChain (fun a b => U (stagePlace le_rfl a) (stagePlace le_rfl b))
      (fun x => H fun b => x (Fin.cast hcast b)) (cupTreeChain n) := by
    convert hH.comp_cast hcast.symm using 1
    funext a b
    simp only [permFamily, hplace]
  refine (hG.eqOn hN (isInfinitesimalBraidFamily_comp hT (stagePlace_injective le_rfl))
    (fun a b => hU _ _) hGn (stageConfig_mem hε le_rfl fun i _ => ht i)).trans ?_
  refine congrArg H (funext fun b => ?_)
  rw [stageConfig, hplace]
  rfl

/-- Below the band the cut transports tend, on a right factor that does not see the cups where
they are born, to the collapsed solution of all cups. -/
theorem tendsto_picardSum_bottom (hε : 0 < ε) (hlow : ∀ i : Fin n, 3 / 4 < radius ε i)
    (hN : IsNilpotentSpace I (K + 1)) (hT : IsInfinitesimalBraidFamily U)
    (hU : ∀ a b, U a b ∈ I) (hint : ∀ δ > 0, ∀ p q, IntervalIntegrable (ω δ) volume p q)
    (hmem : ∀ δ t, ω δ t ∈ I)
    (hform : ∀ δ > 0, ∀ t, ∀ k (hk : k ≤ n), t ≤ -(3 / 4) →
      (∀ i : Fin n, (i : ℕ) < k → -radius ε i + δ ≤ t) →
      (∀ i : Fin n, k ≤ (i : ℕ) → t ≤ -radius ε i - δ) →
      ω δ t = configForm (fun a b => U (stagePlace hk a) (stagePlace hk b))
        (stageConfig hk ε t) (deriv (stageConfig hk ε) t))
    (hzero : ∀ δ, ∀ i : Fin n, ∀ t ∈ Ioo (-radius ε i - δ) (-radius ε i + δ), ω δ t = 0)
    {C : ℝ} (hbound : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-1 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1, p ≤ q →
      ‖picardSum (K + 1) (ω δ) p q‖ ≤ C * δ ^ (-(1 / 5 : ℝ)))
    (hkill : ∀ k (hk : k < n), ∀ u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
        U (stagePlace hk.le p.1) (stagePlace hk.le p.2)),
      U (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) * u * E = 0 ∧
        ∀ a, (U (leftStrand ⟨k, hk⟩) (stagePlace hk.le a) +
          U (rightStrand ⟨k, hk⟩) (stagePlace hk.le a)) * u * E = 0)
    {H : (Fin (n + n) → ℝ) → 𝔸}
    (hH : IsCollapseChain (permFamily Fin.revPerm U) H (cupTreeChain n)) :
    Tendsto (fun δ => picardSum (K + 1) (ω δ) (-1) (-(3 / 4)) * E) (𝓝[>] 0)
      (𝓝 (cupSolution H (levelConfig n ε (-(3 / 4))) * E)) := by
  have hex : ∀ k (hk : k ≤ n), ∃ G, IsCollapseChain
      (fun a b => U (stagePlace hk a) (stagePlace hk b)) G (cupTreeChain k) := fun k hk =>
    exists_isCollapseChain hN (two_mul k ▸ isFullChain_cupTreeChain k)
      (isInfinitesimalBraidFamily_comp hT (stagePlace_injective hk)) fun a b => hU _ _
  choose G hG using hex
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = -(3 / 4) := ⟨_, rfl⟩
  rw [← he] at hform ⊢
  set u : ℕ → ℝ → ℝ := fun k δ => if h : k < n then -radius ε ⟨k, h⟩ - δ else e
  have hu : ∀ {k δ} (h : k < n), u k δ = -radius ε ⟨k, h⟩ - δ := fun h => dif_pos h
  have hev := eventually_windows hε hlow
  have key : ∀ k (hk : k ≤ n), Tendsto (fun δ => picardSum (K + 1) (ω δ) (-1) e * E -
      picardSum (K + 1) (ω δ) (u k δ) e * (G k hk (stageConfig hk ε (u k δ)) * E))
      (𝓝[>] 0) (𝓝 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine tendsto_const_nhds.congr' (hev.mono fun δ ⟨h0, _, h2, h3⟩ => ?_)
      have hG1 : ∀ x, G 0 hk x = 1 := fun x => by
        have h := hG 0 hk
        rw [show cupTreeChain 0 = [] from rfl] at h
        cases h with
        | base _ _ _ h => exact h x fun a => a.elim0
      have hu0 : -1 ≤ u 0 δ ∧ u 0 δ ≤ e ∧ ∀ i : Fin n, u 0 δ ≤ -radius ε i - δ := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact ⟨by simp [u, he]; norm_num, by simp [u], fun i => i.elim0⟩
        · rw [hu hn]
          refine ⟨by linarith [(h2 ⟨0, hn⟩).2], by linarith [(h2 ⟨0, hn⟩).1], fun i => ?_⟩
          have : radius ε i ≤ radius ε ⟨0, hn⟩ :=
            (radius_strictAnti hε).antitone (Fin.le_def.2 (Nat.zero_le _))
          linarith
      have h1 := picardSum_mul_collapse hk hε hN hU (hint δ h0 (-1) (u 0 δ)) (hmem δ) hu0.1
        (fun _ _ i hi => absurd hi (Nat.not_lt_zero _))
        (fun t ht => hform δ h0 t 0 hk (by linarith [ht.2])
            (fun i hi => absurd hi (Nat.not_lt_zero _))
          fun i _ => by linarith [ht.2, hu0.2.2 i]) (hG 0 hk)
      rw [hG1, hG1, mul_one] at h1
      beta_reduce
      rw [hG1, one_mul, picardSum_mul hN.pow_eq_bot (hint δ h0 _ _) (hmem δ) hu0.1 hu0.2.1, h1,
        mul_one, sub_self]
    | succ k ih =>
      intro hk
      set r := radius ε ⟨k, hk⟩
      have hb : (fun δ => G (k + 1) hk (stageConfig hk ε (-r + δ)) * E -
          G k (Nat.le_of_lt hk) (stageConfig (Nat.le_of_lt hk) ε (-r - δ)) * E) =o[𝓝[>] 0]
          fun δ : ℝ => δ ^ (1 / 5 : ℝ) := by
        refine (isLittleO_birth hε hk hN hT hU (hG _ hk) (hG _ (Nat.le_of_lt hk))
          (hkill k hk)).congr_left fun δ => ?_
        rw [← stageConfig_neg hk, ← stageConfig_neg (Nat.le_of_lt hk), neg_sub, neg_add,
          ← sub_eq_add_neg, sub_eq_neg_add δ r]
      have hP : (fun δ => picardSum (K + 1) (ω δ) (-r + δ) e) =O[𝓝[>] 0]
          fun δ : ℝ => δ ^ (-(1 / 5 : ℝ)) := by
        refine IsBigO.of_bound C (hev.mono fun δ ⟨h0, h1, h2, _⟩ => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
        have h2' := h2 ⟨k, hk⟩
        exact hbound δ ⟨h0, h1⟩ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩
          (by linarith)
      have hlim := (ih (Nat.le_of_lt hk)).sub (isLittleO_one_mul hP hb).1
      rw [sub_zero] at hlim
      refine hlim.congr' (hev.mono fun δ ⟨h0, _, h2, h3⟩ => ?_)
      have hk2 := h2 ⟨k, hk⟩
      have hlow' : u k δ ≤ -r + δ ∧ -r + δ ≤ e := by
        rw [hu hk]
        exact ⟨by linarith, by linarith⟩
      have hu' : -r + δ ≤ u (k + 1) δ ∧ u (k + 1) δ ≤ e ∧
          ∀ i : Fin n, k + 1 ≤ (i : ℕ) → u (k + 1) δ ≤ -radius ε i - δ := by
        rcases lt_or_eq_of_le hk with h | h
        · rw [hu h]
          refine ⟨by linarith [h3 ⟨k, hk⟩ ⟨k + 1, h⟩ (Fin.lt_def.2 (Nat.lt_succ_self k))],
            by linarith [(h2 ⟨k + 1, h⟩).1], fun i hi => ?_⟩
          have : radius ε i ≤ radius ε ⟨k + 1, h⟩ :=
            (radius_strictAnti hε).antitone (Fin.le_def.2 hi)
          linarith
        · rw [show u (k + 1) δ = e from dif_neg (by omega)]
          exact ⟨hlow'.2, le_rfl, fun i hi => absurd i.isLt (by omega)⟩
      have hin : ∀ t ∈ Icc (-r + δ) (u (k + 1) δ), ∀ i : Fin n, (i : ℕ) < k + 1 →
          -radius ε i + δ ≤ t ∧ |t| < radius ε i := fun t ht i hi => by
        have hir : r ≤ radius ε i :=
          (radius_strictAnti hε).antitone (Fin.le_def.2 (Nat.le_of_lt_succ hi))
        exact ⟨by linarith [ht.1], abs_lt.2 ⟨by linarith [ht.1], by
          linarith [ht.2, hu'.2.1, radius_pos ε i]⟩⟩
      have hstage := picardSum_mul_collapse hk hε hN hU (hint δ h0 (-r + δ) (u (k + 1) δ)) (hmem δ)
        hu'.1 (fun t ht i hi => (hin t ht i hi).2)
        (fun t ht => hform δ h0 t (k + 1) hk (by linarith [ht.2, hu'.2.1])
          (fun i hi => (hin t (Ioo_subset_Icc_self ht) i hi).1)
          fun i hi => le_trans ht.2.le (hu'.2.2 i hi)) (hG _ hk)
      have hwin : picardSum (K + 1) (ω δ) (u k δ) (-r + δ) = 1 := by
        rw [picardSum_eq_of_eqOn_zero le_rfl hlow'.1 (hint δ h0 _ _) fun t ht => hzero δ ⟨k, hk⟩ t
          ⟨by rw [← hu hk]; exact ht.1, ht.2⟩, picardSum_self]
      beta_reduce
      rw [picardSum_mul hN.pow_eq_bot (hint δ h0 (u k δ) e) (hmem δ) hlow'.1 hlow'.2, hwin, mul_one,
        ← hu hk]
      have hsplit := picardSum_mul hN.pow_eq_bot (hint δ h0 (-r + δ) e) (hmem δ) hu'.1 hu'.2.1
      rw [← hstage]
      simp only [mul_sub, ← mul_assoc, ← hsplit]
      abel
  have hend := key n le_rfl
  have hun : ∀ δ, u n δ = e := fun δ => dif_neg (lt_irrefl n)
  have hval : G n le_rfl (stageConfig le_rfl ε e) = cupSolution H (levelConfig n ε e) :=
    stage_eq_cupSolution hε hN hT hU (hG n le_rfl) hH fun i => by
      rw [he, abs_neg, abs_of_pos (by norm_num)]
      exact hlow i
  simp only [hun, hval, picardSum_self, one_mul] at hend
  exact tendsto_sub_nhds_zero_iff.1 hend

/-- Above the band the cut transports tend, on a left factor that does not see the caps where they
close, to the inverse of the collapsed solution of all caps. -/
theorem tendsto_picardSum_top (hε : 0 < ε) (hlow : ∀ i : Fin n, 3 / 4 < radius ε i)
    (hN : IsNilpotentSpace I (K + 1)) (hT : IsInfinitesimalBraidFamily U)
    (hU : ∀ a b, U a b ∈ I) (hint : ∀ δ > 0, ∀ p q, IntervalIntegrable (ω δ) volume p q)
    (hmem : ∀ δ t, ω δ t ∈ I)
    (hform : ∀ δ > 0, ∀ t, ∀ k (hk : k ≤ n), 3 / 4 ≤ t →
      (∀ i : Fin n, (i : ℕ) < k → t ≤ radius ε i - δ) →
      (∀ i : Fin n, k ≤ (i : ℕ) → radius ε i + δ ≤ t) →
      ω δ t = configForm (fun a b => U (stagePlace hk a) (stagePlace hk b))
        (stageConfig hk ε t) (deriv (stageConfig hk ε) t))
    (hzero : ∀ δ, ∀ i : Fin n, ∀ t ∈ Ioo (radius ε i - δ) (radius ε i + δ), ω δ t = 0)
    {C : ℝ} (hbound : ∀ δ ∈ Ioc (0 : ℝ) 1, ∀ p ∈ Icc (-1 : ℝ) 1, ∀ q ∈ Icc (-1 : ℝ) 1, p ≤ q →
      ‖picardSum (K + 1) (ω δ) p q‖ ≤ C * δ ^ (-(1 / 5 : ℝ)))
    (hkill : ∀ k (hk : k < n), ∀ u ∈ Algebra.adjoin ℂ (range fun p : Fin (2 * k) × Fin (2 * k) =>
        U (stagePlace hk.le p.1) (stagePlace hk.le p.2)),
      E * u * U (leftStrand ⟨k, hk⟩) (rightStrand ⟨k, hk⟩) = 0 ∧
        ∀ a, E * u * (U (leftStrand ⟨k, hk⟩) (stagePlace hk.le a) +
          U (rightStrand ⟨k, hk⟩) (stagePlace hk.le a)) = 0)
    {H : (Fin (n + n) → ℝ) → 𝔸}
    (hH : IsCollapseChain (permFamily Fin.revPerm U) H (cupTreeChain n)) :
    Tendsto (fun δ => E * picardSum (K + 1) (ω δ) (3 / 4) 1) (𝓝[>] 0)
      (𝓝 (E * Ring.inverse (cupSolution H (levelConfig n ε (3 / 4))))) := by
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 3 / 4 := ⟨_, rfl⟩
  rw [← he] at hform ⊢
  have hex : ∀ k (hk : k ≤ n), ∃ G, IsCollapseChain
      (fun a b => U (stagePlace hk a) (stagePlace hk b)) G (cupTreeChain k) := fun k hk =>
    exists_isCollapseChain hN (two_mul k ▸ isFullChain_cupTreeChain k)
      (isInfinitesimalBraidFamily_comp hT (stagePlace_injective hk)) fun a b => hU _ _
  choose G hG using hex
  set s : ℕ → ℝ → ℝ := fun k δ => if h : k < n then radius ε ⟨k, h⟩ + δ else e
  have hs : ∀ {k δ} (h : k < n), s k δ = radius ε ⟨k, h⟩ + δ := fun h => dif_pos h
  have hev := eventually_windows hε hlow
  have key : ∀ k (hk : k ≤ n), Tendsto (fun δ => E * picardSum (K + 1) (ω δ) e 1 -
      E * Ring.inverse (G k hk (stageConfig hk ε (s k δ))) * picardSum (K + 1) (ω δ) e (s k δ))
      (𝓝[>] 0) (𝓝 0) := by
    intro k
    induction k with
    | zero =>
      intro hk
      refine tendsto_const_nhds.congr' (hev.mono fun δ ⟨h0, _, h2, h3⟩ => ?_)
      have hG1 : ∀ x, G 0 hk x = 1 := fun x => by
        have h := hG 0 hk
        rw [show cupTreeChain 0 = [] from rfl] at h
        cases h with
        | base _ _ _ h => exact h x fun a => a.elim0
      have hs0 : e ≤ s 0 δ ∧ s 0 δ ≤ 1 ∧ ∀ i : Fin n, radius ε i + δ ≤ s 0 δ := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact ⟨by simp [s], by simp [s, he]; norm_num, fun i => i.elim0⟩
        · rw [hs hn]
          refine ⟨by linarith [(h2 ⟨0, hn⟩).1], (h2 ⟨0, hn⟩).2, fun i => ?_⟩
          have : radius ε i ≤ radius ε ⟨0, hn⟩ :=
            (radius_strictAnti hε).antitone (Fin.le_def.2 (Nat.zero_le _))
          linarith
      have h1 := picardSum_mul_collapse hk hε hN hU (hint δ h0 (s 0 δ) 1) (hmem δ) hs0.2.1
        (fun _ _ i hi => absurd hi (Nat.not_lt_zero _))
        (fun t ht => hform δ h0 t 0 hk (by linarith [ht.1])
          (fun i hi => absurd hi (Nat.not_lt_zero _))
          fun i _ => by linarith [ht.1, hs0.2.2 i]) (hG 0 hk)
      rw [hG1, hG1, mul_one] at h1
      beta_reduce
      rw [hG1, Ring.inverse_one, mul_one,
        picardSum_mul hN.pow_eq_bot (hint δ h0 _ _) (hmem δ) hs0.1 hs0.2.1, h1, one_mul, sub_self]
    | succ k ih =>
      intro hk
      set r := radius ε ⟨k, hk⟩
      have hb : (fun δ => E * Ring.inverse (G (k + 1) hk (stageConfig hk ε (r - δ))) -
          E * Ring.inverse (G k (Nat.le_of_lt hk) (stageConfig (Nat.le_of_lt hk) ε (r + δ))))
          =o[𝓝[>] 0] fun δ : ℝ => δ ^ (1 / 5 : ℝ) :=
        isLittleO_birth_inverse hε hk hN hT hU (hG _ hk) (hG _ (Nat.le_of_lt hk)) (hkill k hk)
      have hP : (fun δ => picardSum (K + 1) (ω δ) e (r - δ)) =O[𝓝[>] 0]
          fun δ : ℝ => δ ^ (-(1 / 5 : ℝ)) := by
        refine IsBigO.of_bound C (hev.mono fun δ ⟨h0, h1, h2, _⟩ => ?_)
        rw [Real.norm_of_nonneg (Real.rpow_nonneg h0.le _)]
        have h2' := h2 ⟨k, hk⟩
        exact hbound δ ⟨h0, h1⟩ _ ⟨by linarith, by linarith⟩ _ ⟨by linarith, by linarith⟩
          (by linarith)
      have hlim := (ih (Nat.le_of_lt hk)).sub (isLittleO_one_mul hP hb).2
      rw [sub_zero] at hlim
      refine hlim.congr' (hev.mono fun δ ⟨h0, _, h2, h3⟩ => ?_)
      have hk2 := h2 ⟨k, hk⟩
      have hhigh : r - δ ≤ s k δ ∧ e ≤ r - δ := by
        rw [hs hk]
        exact ⟨by linarith, by linarith⟩
      have hs' : s (k + 1) δ ≤ r - δ ∧ e ≤ s (k + 1) δ ∧
          ∀ i : Fin n, k + 1 ≤ (i : ℕ) → radius ε i + δ ≤ s (k + 1) δ := by
        rcases lt_or_eq_of_le hk with h | h
        · rw [hs h]
          refine ⟨h3 ⟨k, hk⟩ ⟨k + 1, h⟩ (Fin.lt_def.2 (Nat.lt_succ_self k)),
            by linarith [(h2 ⟨k + 1, h⟩).1], fun i hi => ?_⟩
          have : radius ε i ≤ radius ε ⟨k + 1, h⟩ :=
            (radius_strictAnti hε).antitone (Fin.le_def.2 hi)
          linarith
        · rw [show s (k + 1) δ = e from dif_neg (by omega)]
          exact ⟨hhigh.2, le_rfl, fun i hi => absurd i.isLt (by omega)⟩
      have hin : ∀ t ∈ Icc (s (k + 1) δ) (r - δ), ∀ i : Fin n, (i : ℕ) < k + 1 →
          t ≤ radius ε i - δ ∧ |t| < radius ε i := fun t ht i hi => by
        have hir : r ≤ radius ε i :=
          (radius_strictAnti hε).antitone (Fin.le_def.2 (Nat.le_of_lt_succ hi))
        exact ⟨by linarith [ht.2], abs_lt.2 ⟨by
          linarith [ht.1, hs'.2.1, radius_pos ε i], by linarith [ht.2]⟩⟩
      have hstage := picardSum_mul_collapse hk hε hN hU (hint δ h0 (s (k + 1) δ) (r - δ)) (hmem δ)
        hs'.1 (fun t ht i hi => (hin t ht i hi).2)
        (fun t ht => hform δ h0 t (k + 1) hk (by linarith [ht.1, hs'.2.1])
          (fun i hi => (hin t (Ioo_subset_Icc_self ht) i hi).1)
          fun i hi => le_trans (hs'.2.2 i hi) ht.1.le) (hG _ hk)
      have hunit : ∀ t ∈ Icc (s (k + 1) δ) (r - δ), IsUnit (G (k + 1) hk (stageConfig hk ε t)) :=
        fun t ht => (hG _ hk).isUnit hN
          (isInfinitesimalBraidFamily_comp hT (stagePlace_injective hk)) (fun a b => hU _ _)
          (stageConfig_mem hε hk fun i hi => (hin t ht i hi).2)
      have hinv : Ring.inverse (G (k + 1) hk (stageConfig hk ε (r - δ))) *
          picardSum (K + 1) (ω δ) (s (k + 1) δ) (r - δ) =
            Ring.inverse (G (k + 1) hk (stageConfig hk ε (s (k + 1) δ))) := by
        rw [← mul_one (_ * picardSum (K + 1) _ _ _),
          ← Ring.mul_inverse_cancel _ (hunit _ (left_mem_Icc.2 hs'.1)), ← mul_assoc, mul_assoc _
              (picardSum _ _ _ _),
          hstage, Ring.inverse_mul_cancel _ (hunit _ (right_mem_Icc.2 hs'.1)), one_mul]
      have hwin : picardSum (K + 1) (ω δ) (r - δ) (s k δ) = 1 := by
        rw [picardSum_eq_of_eqOn_zero le_rfl hhigh.1 (hint δ h0 _ _) fun t ht => hzero δ ⟨k, hk⟩ t
          ⟨ht.1, by rw [← hs hk]; exact ht.2⟩, picardSum_self]
      beta_reduce
      rw [picardSum_mul hN.pow_eq_bot (hint δ h0 e (s k δ)) (hmem δ) hhigh.2 hhigh.1, hwin, one_mul,
        ← hs hk, picardSum_mul hN.pow_eq_bot (hint δ h0 e (r - δ)) (hmem δ) hs'.2.1 hs'.1, ← hinv]
      simp only [sub_mul, ← mul_assoc]
      abel
  have hend := key n le_rfl
  have hsn : ∀ δ, s n δ = e := fun δ => dif_neg (lt_irrefl n)
  have hval : G n le_rfl (stageConfig le_rfl ε e) = cupSolution H (levelConfig n ε e) :=
    stage_eq_cupSolution hε hN hT hU (hG n le_rfl) hH fun i => by
      rw [he, abs_of_pos (by norm_num)]
      exact hlow i
  simp only [hsn, hval, picardSum_self, mul_one] at hend
  exact tendsto_sub_nhds_zero_iff.1 hend

end Canon.Kontsevich.ClosedBraid
