import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Cut
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Discs
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# The sheet of some discs of a frame

A closed open set of the discs of a frame that reach no core is a sheet: near it the map runs once
round the circle as a function of `Im disc`, and elsewhere it is `-1`.

## Main definitions

* `Canon.Sutured.turnStep`

## Main results

* `Canon.Sutured.Frame.exists_discSheet`
-/

noncomputable section

open Set Filter Topology Function Complex
open scoped Manifold ContDiff Real

namespace Canon.Sutured

/-- A smooth step from `-1` to `1` with its one zero at zero and regular there. -/
def turnStep (t : ℝ) : ℝ :=
  Real.smoothTransition t - Real.smoothTransition (-t) + t * (1 - Real.smoothTransition (t * t))

theorem contDiff_turnStep : ContDiff ℝ ∞ turnStep :=
  (Real.smoothTransition.contDiff.sub (Real.smoothTransition.contDiff.comp contDiff_neg)).add
    (contDiff_id.mul (contDiff_const.sub
      (Real.smoothTransition.contDiff.comp (contDiff_id.mul contDiff_id))))

theorem turnStep_zero : turnStep 0 = 0 := by simp [turnStep]

theorem abs_turnStep_eq_one {t : ℝ} (ht : 1 ≤ |t|) : turnStep t = 1 ∨ turnStep t = -1 := by
  have h2 : 1 ≤ t * t := by nlinarith [abs_mul_abs_self t]
  rcases le_abs'.1 ht with h | h
  · refine .inr ?_
    simp [turnStep, Real.smoothTransition.zero_of_nonpos (show t ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le (show 1 ≤ -t by linarith),
      Real.smoothTransition.one_of_one_le h2]
  · refine .inl ?_
    simp [turnStep, Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith),
      Real.smoothTransition.one_of_one_le h,
      Real.smoothTransition.one_of_one_le h2]

theorem turnStep_pos {t : ℝ} (ht : 0 < t) : 0 < turnStep t ∧ turnStep t < 2 := by
  have h0 := Real.smoothTransition.zero_of_nonpos (show -t ≤ 0 by linarith)
  have h1 := Real.smoothTransition.pos_of_pos ht
  have h2 := Real.smoothTransition.le_one t
  have h3 := Real.smoothTransition.le_one (t * t)
  have h4 := Real.smoothTransition.nonneg (t * t)
  rw [turnStep, h0]
  refine ⟨by nlinarith, ?_⟩
  rcases lt_or_ge t 1 with h | h
  · nlinarith
  · rw [Real.smoothTransition.one_of_one_le (show 1 ≤ t * t by nlinarith)]
    linarith

theorem turnStep_neg (t : ℝ) : turnStep (-t) = -turnStep t := by
  simp only [turnStep, neg_neg, neg_mul_neg]
  ring

/-- The step takes an even value only at zero. -/
theorem exp_turnStep_eq_one_iff {t : ℝ} :
    Complex.exp ((π * turnStep t : ℝ) * I) = 1 ↔ t = 0 := by
  refine ⟨fun h => ?_, fun h => by simp [h, turnStep_zero]⟩
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.1 h
  have him := congrArg Complex.im hn
  simp at him
  have hv : turnStep t = 2 * n := mul_left_cancel₀ Real.pi_ne_zero (by linarith)
  have habs : |turnStep t| < 2 := by
    rcases lt_trichotomy t 0 with h | h | h
    · have := turnStep_pos (neg_pos.2 h)
      rw [turnStep_neg] at this
      rw [abs_lt]; constructor <;> linarith
    · simp [h, turnStep_zero]
    · have := turnStep_pos h
      rw [abs_lt]; constructor <;> linarith
  have hn0 : n = 0 := by
    rw [hv, abs_mul, abs_two] at habs
    have : |(n : ℝ)| < 1 := by linarith
    have h1 : (n : ℝ) < 1 ∧ (-1 : ℝ) < n := ⟨(abs_lt.1 this).2, (abs_lt.1 this).1⟩
    have h2 : n < 1 ∧ -1 < n := ⟨by exact_mod_cast h1.1, by exact_mod_cast h1.2⟩
    omega
  rw [hn0, Int.cast_zero, mul_zero] at hv
  rcases lt_trichotomy t 0 with h | h | h
  · have := turnStep_pos (neg_pos.2 h)
    rw [turnStep_neg, hv] at this
    linarith
  · exact h
  · linarith [(turnStep_pos h).1]

/-- Off the unit interval the step turns to minus one. -/
theorem exp_turnStep_eq_neg_one {t : ℝ} (ht : 1 ≤ |t|) :
    Complex.exp ((π * turnStep t : ℝ) * I) = -1 := by
  rcases abs_turnStep_eq_one ht with h | h <;> simp [h, Complex.exp_pi_mul_I, Complex.exp_neg,
    inv_neg, neg_mul]

/-- The step, read on the circle, is regular at zero. -/
theorem exists_hasDerivAt_sin_turnStep {δ : ℝ} (hδ : 0 < δ) :
    ∃ c, c ≠ 0 ∧ HasDerivAt (fun t => Real.sin (π * turnStep (t / δ))) c 0 := by
  have hd : HasDerivAt turnStep 1 0 := by
    have hT : HasDerivAt Real.smoothTransition 0 0 := by
      have h := ((Real.smoothTransition.contDiff (n := 1)).differentiable (by simp) 0).hasDerivAt
      have hmin : IsLocalMin Real.smoothTransition 0 := Filter.Eventually.of_forall fun t => by
        rw [Real.smoothTransition.zero]
        exact Real.smoothTransition.nonneg t
      rwa [hmin.deriv_eq_zero] at h
    have hsq : HasDerivAt (fun t : ℝ => Real.smoothTransition (t * t)) 0 0 := by
      have hT' : HasDerivAt Real.smoothTransition 0 ((fun t : ℝ => t * t) 0) := by simpa using hT
      have h := HasDerivAt.comp (h₂ := Real.smoothTransition) (h := fun t : ℝ => t * t) 0 hT'
        ((hasDerivAt_id' (0 : ℝ)).fun_mul (hasDerivAt_id' 0))
      simpa [Function.comp_def] using h
    have hT'' : HasDerivAt Real.smoothTransition 0 (-(0 : ℝ)) := by simpa using hT
    have h := (hT.fun_sub (hT''.comp 0 (hasDerivAt_neg 0))).fun_add
      ((hasDerivAt_id' (0 : ℝ)).fun_mul (hsq.const_sub 1))
    unfold turnStep
    simpa using h
  refine ⟨π * (1 / δ), by positivity, ?_⟩
  have h0 : HasDerivAt turnStep 1 ((fun t : ℝ => t / δ) 0) := by simpa using hd
  have h := ((h0.comp 0 ((hasDerivAt_id' (0 : ℝ)).div_const δ)).const_mul π).sin
  simpa [turnStep_zero] using h

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {O : Set N} {P : Piece N}

omit [T2Space N] [SigmaCompactSpace N] [IsManifold (𝓡 3) ∞ N] in
/-- A submersion followed by a submersion is one. -/
theorem surjective_mfderiv_postcomp {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W] {H : N → V} {G : N → W} {Φ : V → W}
    {L : V →L[ℝ] W} {x : N} (hH : MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) H x)
    (hΦ : HasFDerivAt Φ L (H x)) (hL : Surjective L) (hG : G =ᶠ[𝓝 x] Φ ∘ H)
    (h : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, V) H x)) :
    Surjective (mfderiv (𝓡 3) 𝓘(ℝ, W) G x) := by
  rw [((hΦ.hasMFDerivAt.comp x hH.hasMFDerivAt).congr_of_eventuallyEq hG).mfderiv]
  exact hL.comp h

/-- Discs of a frame that reach no core and are closed and open among the discs are the sheet of
a map that is `-1` outside any given neighbourhood of them. -/
theorem Frame.exists_discSheet (F : Frame O P) (Q : Piece N) (hh : Q.height = P.height)
    (hs : Q.sign = P.sign) {S : Set N} (hS : S ⊆ discSet P F.core F.disc) (hSc : IsCompact S)
    (hrest : IsClosed (discSet P F.core F.disc \ S)) (hcore : ∀ x ∈ S, ∀ i, F.core i x ≠ 0)
    (hfill : Disjoint S Q.filled) {U : Set N} (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ φ : N → ℂ, Q.IsSheet φ ∧ Q.sheet φ = S ∧ (∀ x ∉ U, φ x = -1) ∧
      Q.rim φ = S ∩ P.edge := by
  classical
  have hψ := F.contMDiff.continuous
  -- a neighbourhood that holds no other point of the discs and nothing of the cores
  have hre : ∀ x ∈ S, 0 < (F.disc x).re := fun x hx => by
    rw [show F.disc x = 1 from (hS hx).2]; simp
  let W : Set N := U ∩ {x | 0 < (F.disc x).re} ∩ (discSet P F.core F.disc \ S)ᶜ ∩
    ⋂ i, {x | F.core i x < 0}
  have hW : IsOpen W := ((hU.inter (isOpen_lt continuous_const
    (continuous_re.comp hψ))).inter hrest.isOpen_compl).inter
      (isOpen_iInter_of_finite fun i => isOpen_lt (F.continuous_core i) continuous_const)
  have hSW : S ⊆ W := fun x hx => ⟨⟨⟨hSU hx, hre x hx⟩, fun h => h.2 hx⟩,
    mem_iInter.2 fun i => lt_of_le_of_ne ((hS hx).1.2 i) (hcore x hx i)⟩
  have := ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨K, hK, hSK, hKW⟩ := exists_compact_between hSc hW hSW
  obtain ⟨K', hK', hSK', hK'W⟩ := exists_compact_between hSc isOpen_interior hSK
  obtain ⟨χ, hχ0, hχ1, hχmem⟩ := exists_contMDiffMap_zero_one_of_isClosed (𝓡 3)
    (n := (⊤ : ℕ∞)) isOpen_interior.isClosed_compl hK'.isClosed
    (disjoint_left.2 fun x hx hxS => hx (hK'W hxS))
  -- off the inner neighbourhood the imaginary part is bounded below
  have hM : IsCompact ((K ∩ P.side) \ interior K') :=
    (hK.inter_right P.isCompact_side.isClosed).diff isOpen_interior
  have hne : ∀ x ∈ (K ∩ P.side) \ interior K', (F.disc x).im ≠ 0 := by
    rintro x ⟨⟨hxK, hx0⟩, hxK'⟩ him
    obtain ⟨⟨⟨-, hxre⟩, hxrest⟩, hxc⟩ := hKW hxK
    have hoff : x ∈ offCores P F.core := ⟨hx0, fun i => (mem_iInter.1 hxc i).le⟩
    have hone : F.disc x = 1 := by
      have h1 : (F.disc x).re * (F.disc x).re + (F.disc x).im * (F.disc x).im = 1 := by
        rw [← normSq_apply, normSq_eq_norm_sq, F.norm_eq_one x hoff, one_pow]
      refine Complex.ext ?_ (by simpa using him)
      rw [one_re]
      have : (0 : ℝ) < (F.disc x).re := hxre
      rw [him] at h1
      nlinarith
    exact hxK' (hSK' (not_not.1 fun hxS => hxrest ⟨⟨hoff, hone⟩, hxS⟩))
  obtain ⟨δ, hδ, hδM⟩ : ∃ δ, 0 < δ ∧ ∀ x ∈ (K ∩ P.side) \ interior K', δ ≤ |(F.disc x).im| := by
    rcases ((K ∩ P.side) \ interior K').eq_empty_or_nonempty with he | hne'
    · exact ⟨1, one_pos, by simp [he]⟩
    · obtain ⟨x, hx, hmin⟩ := hM.exists_isMinOn hne'
        (continuous_im.comp hψ).abs.continuousOn
      exact ⟨_, abs_pos.2 (hne x hx), fun y hy => hmin hy⟩
  let e : N → ℂ := fun x => Complex.exp ((π * turnStep ((F.disc x).im / δ) : ℝ) * I)
  let φ : N → ℂ := fun x => χ x • (e x + 1) - 1
  have hes : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ e :=
    (((contDiff_const.mul (contDiff_turnStep.comp (Complex.imCLM.contDiff.div_const δ))).comp
      contDiff_id).contMDiff.comp F.contMDiff |> fun h =>
        ((Complex.ofRealCLM.contDiff.mul contDiff_const).cexp).contMDiff.comp h)
  have hφs : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ φ :=
    (χ.contMDiff.smul (hes.add contMDiff_const)).sub contMDiff_const
  have hout : ∀ x, x ∉ interior K → φ x = -1 := fun x hx => by simp [φ, hχ0 hx]
  have hin : ∀ x ∈ interior K', φ x = e x := fun x hx => by
    simp [φ, hχ1 (interior_subset hx)]
  have hmid : ∀ x, 0 ≤ P.height x → x ∉ interior K' → φ x = -1 := fun x h0 hx => by
    by_cases hxK : x ∈ interior K
    · have hge := hδM x ⟨⟨interior_subset hxK, h0⟩, hx⟩
      have : e x = -1 := exp_turnStep_eq_neg_one (by
        rwa [abs_div, abs_of_pos hδ, le_div_iff₀ hδ, one_mul])
      simp [φ, this]
    · exact hout x hxK
  have hK'K : interior K' ⊆ K := interior_subset.trans (hK'W.trans interior_subset)
  have hone : ∀ x, 0 ≤ P.height x → (φ x = 1 ↔ x ∈ S) := fun x h0 => by
    refine ⟨fun h => ?_, fun hx => ?_⟩
    · by_cases hx : x ∈ interior K'
      · rw [hin x hx, show e x = _ from rfl, exp_turnStep_eq_one_iff,
          div_eq_zero_iff] at h
        obtain ⟨⟨⟨-, hxre⟩, hxrest⟩, hxc⟩ := hKW (hK'K hx)
        have hoff : x ∈ offCores P F.core := ⟨h0, fun i => (mem_iInter.1 hxc i).le⟩
        have him : (F.disc x).im = 0 := h.resolve_right hδ.ne'
        have h1 : (F.disc x).re * (F.disc x).re + (F.disc x).im * (F.disc x).im = 1 := by
          rw [← normSq_apply, normSq_eq_norm_sq, F.norm_eq_one x hoff, one_pow]
        refine not_not.1 fun hxS => hxrest ⟨⟨hoff, Complex.ext ?_ (by simpa using him)⟩, hxS⟩
        rw [one_re]
        have : (0 : ℝ) < (F.disc x).re := hxre
        rw [him] at h1
        nlinarith
      · rw [hmid x h0 hx] at h
        norm_num at h
    · rw [hin x (hSK' hx)]
      exact exp_turnStep_eq_one_iff.2 (by simp [show F.disc x = 1 from (hS hx).2])
  have hev : ∀ x ∈ S, (fun y => (φ y).im) =ᶠ[𝓝 x]
      fun y => Real.sin (π * turnStep ((F.disc y).im / δ)) := fun x hx => by
    filter_upwards [isOpen_interior.mem_nhds (hSK' hx)] with y hy
    rw [hin y hy]
    exact Complex.exp_ofReal_mul_I_im _
  obtain ⟨c, hc, hder⟩ := exists_hasDerivAt_sin_turnStep hδ
  have ht : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun y => (F.disc y).im :=
    Complex.imCLM.contMDiff.comp F.contMDiff
  have him0 : ∀ x ∈ S, (F.disc x).im = 0 := fun x hx => by
    simp [show F.disc x = 1 from (hS hx).2]
  have hk : ∀ x ∈ S, HasFDerivAt (fun t => Real.sin (π * turnStep (t / δ)))
      (ContinuousLinearMap.toSpanSingleton ℝ c) (F.disc x).im := fun x hx => by
    rw [him0 x hx]
    exact hder.hasFDerivAt
  have hsurj : Surjective (ContinuousLinearMap.toSpanSingleton ℝ c) := fun y => ⟨y / c, by
    simp [div_mul_cancel₀ y hc]⟩
  have hmd : ∀ {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] {H : N → V} (x : N),
      ContMDiff (𝓡 3) 𝓘(ℝ, V) ∞ H → MDifferentiableAt (𝓡 3) 𝓘(ℝ, V) H x :=
    fun x hH => (hH x).mdifferentiableAt (by simp)
  refine ⟨φ, ⟨hφs, fun x hx => ?_, fun x hx h1 => ?_, fun x hx h1 => ?_, fun x hx hx' h1 => ?_,
    fun x hx h1 => disjoint_left.1 hfill ((hone x (hh ▸ (Q.filled_subset hx).1.ge)).1 h1) hx⟩,
    ?_, fun x hx => hout x fun hK' => hx (hKW (interior_subset hK')).1.1.1, ?_⟩
  · rw [hh] at hx
    by_cases hx' : x ∈ interior K'
    · rw [hin x hx']; exact norm_exp_ofReal_mul_I _
    · rw [hmid x hx hx']; simp
  · rw [hh] at hx
    have hxS := (hone x hx).1 h1
    have hz : Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x) := fun t => by
      let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (F.disc y).im) x
      obtain ⟨v, hv⟩ : ∃ v, D v ≠ 0 := by
        by_contra! h
        exact F.regular x (hS hxS) (ContinuousLinearMap.ext h)
      let t' : ℝ := t
      exact ⟨(t' / D v) • v, show D _ = t' by rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hv]⟩
    intro h0
    obtain ⟨v, hv⟩ := surjective_mfderiv_postcomp (hmd x ht) (hk x hxS) hsurj (hev x hxS) hz
      (1 : ℝ)
    rw [h0] at hv
    exact (show (0 : ℝ) ≠ 1 from zero_ne_one) hv
  · rw [hh] at hx
    have hxS := (hone x hx.ge).1 h1
    refine surjective_mfderiv_postcomp (H := fun y => (P.height y, (F.disc y).im))
      (Φ := Prod.map id fun t => Real.sin (π * turnStep (t / δ)))
      (hmd x (P.isCompactSide.contMDiff.prodMk_space ht))
      ((hasFDerivAt_id _).prodMap _ (hk x hxS)) (surjective_id.prodMap hsurj) ?_
      (F.transverse_edge x (hS hxS) hx)
    filter_upwards [hev x hxS] with y hy using Prod.ext (congrFun hh y) hy
  · rw [hh] at hx
    rw [hs] at hx'
    have hxS := (hone x hx.ge).1 h1
    refine surjective_mfderiv_postcomp (H := fun y => (P.height y, P.sign y, (F.disc y).im))
      (Φ := Prod.map id (Prod.map id fun t => Real.sin (π * turnStep (t / δ))))
      (hmd x (P.isCompactSide.contMDiff.prodMk_space (P.contMDiff_sign.prodMk_space ht)))
      ((hasFDerivAt_id _).prodMap _ ((hasFDerivAt_id _).prodMap _ (hk x hxS)))
      (surjective_id.prodMap (surjective_id.prodMap hsurj)) ?_
      (F.transverse_sutures x (hS hxS) hx hx')
    filter_upwards [hev x hxS] with y hy using
      Prod.ext (congrFun hh y) (Prod.ext (congrFun hs y) hy)
  · ext x
    exact ⟨fun ⟨h0, h1⟩ => (hone x (hh ▸ h0)).1 h1,
      fun hx => ⟨hh ▸ (hS hx).1.1, (hone x (hS hx).1.1).2 hx⟩⟩
  · ext x
    simp only [Piece.rim, Piece.edge, mem_inter_iff, Set.mem_ofPred_eq, hh]
    exact ⟨fun ⟨h0, h1⟩ => ⟨(hone x h0.ge).1 h1, h0⟩, fun ⟨hx, h0⟩ => ⟨h0, (hone x h0.ge).2 hx⟩⟩

end Canon.Sutured

end
