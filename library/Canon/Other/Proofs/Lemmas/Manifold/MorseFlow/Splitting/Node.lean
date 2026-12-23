import Canon.Other.Proofs.Lemmas.Manifold.MorseDynamics.BranchPush
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.MiddleExistence
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.CutCancellation
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Splitting.Endpoint

/-!
# Every splitting set is moved by flows to the side below a middle surface

A splitting of a Morse function is, after changing the function and the field away from the level
of the cut, a cut of the flow of a gradient-like field with branches to extrema. Cancelling below
and above the level leaves one source and one sink, and the cut then divides the zeros as the
middle surface does.

## Main definitions

* `splittingGenus f`: the critical points of index one less those of index zero, plus one.

## Main results

* `IsSplittingSet.exists_isCutBy`: a splitting set as a cut of a flow with branches to extrema;
* `IsSplittingSet.exists_middleSurface`: it is moved to the side below a middle surface.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

variable {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]

/-- The number of low critical points less twice the number of those with positive second
derivative, plus one: for a Morse function, the number of critical points of index one less the
number of those of index zero, plus one. -/
def splittingGenus [IsManifold (𝓡 3) ∞ N] (f : N → ℝ) : ℤ :=
  ({p | IsLowCritical f p}.ncard : ℤ) - 2 * ({p | IsCriticalPoint (𝓡 3) f p ∧
    ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f p v v}.ncard : ℤ) + 1

/-- The second derivative at the centre of a Morse chart is positive exactly for index zero. -/
theorem IsMorseChart.forall_pos_iff [IsManifold (𝓡 3) ∞ N] {f : N → ℝ} {p : N} {i : ℕ}
    {φ : OpenPartialHomeomorph N (EuclideanSpace ℝ (Fin 3))} (h : IsMorseChart f p i φ) :
    (∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f p v v) ↔ i = 0 := by
  obtain ⟨A, hA⟩ := h.exists_chartHessian_eq
  refine ⟨fun hpos => ?_, fun hi v hv => ?_⟩
  · by_contra hi
    have hv : A.symm (EuclideanSpace.single 0 1) ≠ 0 := fun e => by
      have := congrArg (fun z : EuclideanSpace ℝ (Fin 3) => A z 0) e
      simp at this
    have := hpos _ hv
    rw [hA, Fin.sum_univ_three] at this
    simp [morseSign, Nat.pos_of_ne_zero hi] at this
    linarith
  · rw [hA]
    obtain ⟨l, hl⟩ : ∃ l, A v l ≠ 0 := by
      by_contra! e
      exact hv (A.injective ((PiLp.ext fun l => by simpa using e l).trans (map_zero A).symm))
    refine Finset.sum_pos' (fun j _ => ?_) ⟨l, Finset.mem_univ l, ?_⟩
    · simp only [morseSign, hi, Nat.not_lt_zero, if_false]
      nlinarith [mul_self_nonneg (A v j)]
    · simp only [morseSign, hi, Nat.not_lt_zero, if_false]
      nlinarith [mul_self_pos.2 hl]

variable {M : ClosedOrientedManifold 3} {f : M.carrier → ℝ} {U : Set M.carrier}

/-- A zero of a flow is a low critical point exactly for index at most one, when each critical
point is a zero of an index saying whether it is low. -/
theorem LinearZeroFlow.isLowCritical_iff_of_mem_zeros {H : LinearZeroFlow M}
    (hcrit : ∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p)
    (hindex : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ j, p ∈ H.zeros j ∧
      (IsLowCritical f p ↔ j ≤ 1) ∧
      ((∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f p v v) ↔ j = 0))
    {i : ℕ} {p : M.carrier} (hp : p ∈ H.zeros i) : IsLowCritical f p ↔ i ≤ 1 := by
  obtain ⟨j, hj, hj1, -⟩ := hindex p (hcrit i p hp)
  have hle : ∀ {a b}, p ∈ H.zeros a → p ∈ H.zeros b → a ≤ 1 → b ≤ 1 := fun {a b} ha hb h1 =>
    not_lt.1 fun h2 => LinearZeroFlow.notMem_zeros_of_le_one h1 h2 ha hb
  exact hj1.trans ⟨hle hj hp, hle hp hj⟩

/-- If each critical point is a zero of the index read from its second derivative and each zero is
critical, the genus of the flow is that of the function. -/
theorem LinearZeroFlow.genus_eq_splittingGenus {H : LinearZeroFlow M}
    (hcrit : ∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p)
    (hindex : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ j, p ∈ H.zeros j ∧
      (IsLowCritical f p ↔ j ≤ 1) ∧
      ((∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f p v v) ↔ j = 0)) :
    H.genus = splittingGenus f := by
  classical
  have hz0 : {p | IsCriticalPoint (𝓡 3) f p ∧ ∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f p v v} =
      ↑(H.zeros 0) := by
    ext p
    refine ⟨fun hp => ?_, fun hp => ?_⟩
    · obtain ⟨j, hj, -, hj0⟩ := hindex p hp.1
      obtain rfl := hj0.1 hp.2
      exact hj
    · obtain ⟨j, hj, hj1, hj0⟩ := hindex p (hcrit 0 p hp)
      refine ⟨hcrit 0 p hp, hj0.2 ?_⟩
      have := hj1.1 ((isLowCritical_iff_of_mem_zeros hcrit hindex hp).2 zero_le_one)
      by_contra h0
      exact LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one hp
        (show p ∈ H.zeros 1 from (show j = 1 by omega) ▸ hj) rfl
  have hz1 : {p | IsLowCritical f p} = ↑(H.zeros 0 ∪ H.zeros 1) := by
    ext p
    rw [Finset.mem_coe, Finset.mem_union, mem_ofPred_eq]
    refine ⟨fun hp => ?_,
      fun hp => hp.elim (fun h0 => (isLowCritical_iff_of_mem_zeros hcrit hindex h0).2 zero_le_one)
        fun h1 => (isLowCritical_iff_of_mem_zeros hcrit hindex h1).2 le_rfl⟩
    obtain ⟨j, hj, hj1, -⟩ := hindex p hp.1
    have := hj1.1 hp
    interval_cases j
    exacts [.inl hj, .inr hj]
  rw [splittingGenus, hz0, hz1, ncard_coe_finset, ncard_coe_finset,
    Finset.card_union_of_disjoint (Finset.disjoint_left.2 fun p h0 h1 =>
      LinearZeroFlow.ne_of_mem_zeros_zero_of_mem_zeros_one h0 h1 rfl), LinearZeroFlow.genus]
  push_cast
  ring

/-- The side below a middle surface is a splitting set of a Morse function of the genus of its
flow. -/
theorem HeegaardFlow.MiddleSurface.exists_isMorseFunction_isSplittingSet {H : HeegaardFlow M}
    (m : H.MiddleSurface) :
    ∃ g, IsMorseFunction (𝓡 3) g ∧ IsSplittingSet g m.lowSide ∧
      splittingGenus g = H.toLinearZeroFlow.genus := by
  obtain ⟨g, k, hg, -, hk, -, hset, hmorse⟩ := m.exists_isSplittingSet
  refine ⟨g, hg, hset, (LinearZeroFlow.genus_eq_splittingGenus
    (fun i p hp => hk.pseudoGradient.eq_zero_iff.1 (LinearZeroFlow.field_eq_zero hp))
    fun p hp => ?_).symm⟩
  obtain ⟨i, ψ, hi, hψ⟩ := hmorse p hp
  exact ⟨i, hi, hψ.isLowCritical_iff (hg.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top)),
    hψ.forall_pos_iff⟩

/-- A splitting set of a Morse function is the lower side of a cut of a flow with branches to
extrema which has the index-one zeros less the sources as the function has. -/
theorem IsSplittingSet.exists_isCutBy (hf : IsMorseFunction (𝓡 3) f) (hU : IsSplittingSet f U) :
    ∃ (H : LinearZeroFlow M) (h : M.carrier → ℝ), H.IsCutBy h ∧ H.HasBranchesToExtrema ∧
      {x | h x < 0} = U ∧ H.genus = splittingGenus f := by
  classical
  obtain ⟨X, h, hs, rfl⟩ := hU
  have hhc := hs.cut.contMDiff.continuous
  have hne : ∀ p, IsCriticalPoint (𝓡 3) f p → h p ≠ 0 := fun p hp =>
    hs.cut.ne_zero_of_field_eq_zero (hs.pseudoGradient.eq_zero p hp)
  obtain ⟨ε, hε, hεc⟩ : ∃ ε > 0, ∀ p, IsCriticalPoint (𝓡 3) f p → ε < |h p| := by
    obtain ⟨ε, h₁, h₂⟩ := ((eventually_mem_nhdsWithin (s := Ioi (0 : ℝ))).and
      ((eventually_all_finite hf.finite_setOf_isCriticalPoint).2 fun p hp =>
        (eventually_lt_nhds (abs_pos.2 (hne p hp))).filter_mono nhdsWithin_le_nhds)).exists
    exact ⟨ε, h₁, h₂⟩
  obtain ⟨f', hf', hfe, hH, hiff, hcharts⟩ := exists_isMorseFunction_forall_isMorseChart hf
    (C := {x | |h x| ≤ ε}) (isClosed_le hhc.abs continuous_const)
  obtain ⟨X₀, hX₀⟩ := exists_isGradientLike_of_forall_isMorseChart hf'
    fun p hp => hcharts p ((hiff p).1 hp) (hεc p ((hiff p).1 hp)).not_ge
  set ρ : M.carrier → ℝ := fun x => smoothTransition (2 * (h x / ε) ^ 2 - 1)
  have hρ : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ ρ :=
    ContMDiff.comp (g := fun t : ℝ => smoothTransition (2 * (t / ε) ^ 2 - 1))
      (smoothTransition.contDiff.comp (by fun_prop)).contMDiff hs.cut.contMDiff
  have hρ0 : ∀ x, h x = 0 → ρ x = 0 := fun x hx => by
    simp [ρ, hx, smoothTransition.zero_of_nonpos]
  have hρ1 : ∀ x, ε ≤ |h x| → ρ x = 1 := fun x hx => by
    refine smoothTransition.one_of_one_le ?_
    have : ε ^ 2 ≤ h x ^ 2 := by nlinarith [sq_abs (h x), abs_nonneg (h x)]
    have h1 : 1 ≤ (h x / ε) ^ 2 := by rw [div_pow, le_div_iff₀ (by positivity)]; linarith
    linarith
  set X' : M.carrier → EuclideanSpace ℝ (Fin 3) := fun x => (1 - ρ x) • X x + ρ x • X₀ x
  have hX'0 : ∀ x, ε ≤ |h x| → X' x = X₀ x := fun x hx => by simp [X', hρ1 x hx]
  have hX' : IsGradientLike f' X' := by
    refine ⟨((contMDiff_const.sub hρ).smul_section hs.pseudoGradient.contMDiff_field).add_section
      (hρ.smul_section hX₀.1), fun x hx => ?_, fun p hp => ?_⟩
    · rcases le_or_gt ε |h x| with hle | hlt
      · rw [hX'0 x hle]
        exact hX₀.2.1 x hx
      · have hev : f' =ᶠ[𝓝 x] f := eventually_of_mem
          ((isOpen_lt hhc.abs continuous_const).mem_nhds hlt) fun z (hz : |h z| < ε) => hfe hz.le
        have hd : differential (𝓡 3) 𝓘(ℝ, ℝ) f' x = differential (𝓡 3) 𝓘(ℝ, ℝ) f x :=
          hev.mfderiv_eq
        change 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) f' x (_ + _)
        rw [map_add, map_smul, map_smul]
        exact convex_Ioi (0 : ℝ) (hd ▸ hs.pseudoGradient.pos x fun hc => hx ((hiff x).2 hc))
          (hX₀.2.1 x hx) (sub_nonneg.2 (smoothTransition.le_one _)) (smoothTransition.nonneg _)
          (sub_add_cancel 1 _)
    · obtain ⟨i, φ, hφ, hlin⟩ := hX₀.2.2 p hp
      have hO : IsOpen {x | ε < |h x|} := isOpen_lt continuous_const hhc.abs
      refine ⟨i, φ.restr {x | ε < |h x|},
        hφ.restr hO (hεc p ((hiff p).1 hp)) fun _ _ => rfl, fun x hx l => ?_⟩
      rw [φ.restr_source' _ hO] at hx
      change differential (𝓡 3) (𝓡 3) φ x (X' x) l = _
      rw [hX'0 x hx.2.le]
      exact hlin x hx.1 l
  obtain ⟨X'', φ, h'', hφ, hK, -, hB⟩ := hX'.exists_branches_to_extrema hf'
    (K₀ := {x | h x = 0}) (isClosed_eq hhc continuous_const)
    fun x hx =>
      have key : ∀ i, ¬IsLinearZero X' x i := fun i hc =>
        hne x ((hiff x).1 (hX'.isCriticalPoint_of_field_eq_zero hc.field_eq_zero)) hx
      ⟨key 1, key 2⟩
  set H := h''.linearZeroFlow hf' hφ
  -- each critical point is a zero of the index of a Morse chart
  have hindex : ∀ p, IsCriticalPoint (𝓡 3) f p → ∃ j, p ∈ H.zeros j ∧
      (IsLowCritical f p ↔ j ≤ 1) ∧
      ((∀ v, v ≠ 0 → 0 < chartHessian (𝓡 3) f p v v) ↔ j = 0) := by
    intro p hp
    obtain ⟨i, ψ, hψ, hlin⟩ := h''.2.2 p ((hiff p).2 hp)
    have hzero : IsLinearZero X'' p (min i 3) :=
      ⟨min_le_right _ _, ψ, hψ.1, hψ.2.1, hψ.2.2.1, fun x hx l => by
        rw [morseSign_min]; exact hlin x hx l⟩
    refine ⟨_, (h''.mem_linearZeroFlow_zeros hf' hφ).2 hzero, ?_, ?_⟩
    · rw [show min i 3 ≤ 1 ↔ i ≤ 1 by omega,
        ← hψ.isLowCritical_iff (hf'.1.contMDiffAt.of_le (WithTop.coe_le_coe.2 le_top))]
      simp only [IsLowCritical, hiff, hH p hp]
    · rw [show min i 3 = 0 ↔ i = 0 by omega, ← hψ.forall_pos_iff, hH p hp]
  have hcrit : ∀ i, ∀ p ∈ H.zeros i, IsCriticalPoint (𝓡 3) f p := fun i p hp => (hiff p).1
    (h''.isCriticalPoint_of_field_eq_zero (LinearZeroFlow.field_eq_zero hp))
  have hlow : ∀ i, ∀ p ∈ H.zeros i, (IsLowCritical f p ↔ i ≤ 1) := fun i p hp =>
    LinearZeroFlow.isLowCritical_iff_of_mem_zeros hcrit hindex hp
  refine ⟨H, h, ⟨⟨hs.cut.contMDiff, fun x hx => ?_⟩,
    fun i p hp => (hs.neg_iff p (hcrit i p hp)).trans (hlow i p hp)⟩, hB, rfl,
    LinearZeroFlow.genus_eq_splittingGenus hcrit hindex⟩
  have e : X'' x = X x := by rw [hK hx]; simp [X', hρ0 x hx]
  change 0 < differential (𝓡 3) 𝓘(ℝ, ℝ) h x (X'' x)
  rw [e]
  exact hs.cut.pos x hx

/-- A splitting set of a Morse function on a connected manifold is moved by flows to the side
below a middle surface of genus one more than the critical points of index one less those of
index zero. -/
theorem IsSplittingSet.exists_middleSurface [ConnectedSpace M.carrier]
    (hf : IsMorseFunction (𝓡 3) f) (hU : IsSplittingSet f U) :
    ∃ (H : HeegaardFlow M) (m : H.MiddleSurface), IsFlowMovable 3 U m.lowSide ∧
      H.toLinearZeroFlow.genus = splittingGenus f := by
  obtain ⟨H₀, h, hc, hB, rfl, hg⟩ := hU.exists_isCutBy hf
  obtain ⟨H, hH, hg'⟩ := hc.exists_heegaardFlow hB
  obtain ⟨m⟩ := H.nonempty_middleSurface
  obtain ⟨g, k, -, -, hk, hset, -⟩ := m.exists_isSplittingSet
  refine ⟨H, m, ?_, hg'.trans hg⟩
  rw [← hset]
  refine hH.cut.isFlowMovable H.contMDiff_field H.isFlow H.exists_tendsto_atBot
    H.exists_tendsto_atTop hk.cut fun p hp => ?_
  obtain ⟨i, hi⟩ := H.exists_mem_zeros p hp
  have hiff : k p < 0 ↔ p ∈ m.lowSide := Set.ext_iff.1 hset p
  rw [hH.neg_iff i p hi, hiff]
  refine ⟨fun h1 => .inl ?_, fun hmem => ?_⟩
  · interval_cases i
    exacts [.inl hi, .inr ⟨p, hi, LinearZeroFlow.tendsto_atTop_self hi⟩]
  · by_contra h2
    have h3 := H.le_three_of_mem_zeros hi
    have hhigh : p ∈ H.highGraph := by
      obtain rfl | rfl : i = 2 ∨ i = 3 := by omega
      · exact .inr ⟨p, hi, LinearZeroFlow.tendsto_atBot_self hi⟩
      · exact .inl hi
    rcases hmem with hl | ⟨z, -, hz⟩
    · exact disjoint_left.1 (LinearZeroFlow.disjoint_lowGraph_highGraph H.hasBranchesToExtrema)
        hl hhigh
    · exact m.mem_lowGraph_union_highGraph_iff.1 (.inr hhigh) ⟨z, hz⟩

end Canon

end
