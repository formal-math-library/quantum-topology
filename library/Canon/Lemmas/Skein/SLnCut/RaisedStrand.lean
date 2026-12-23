import Canon.Lemmas.Skein.SLnCut.Staged
import Canon.Lemmas.Skein.SLnCut.WindowMove

/-!
# Raising one crossing

Near a straight horizontal crossing the height is changed by a change of heights `g` applied to
`τ` times a bump in the distance from the level, which is `1` near the level: the crossing goes to
the height `g τ` above the old one.  This is a step at the parameters of the level at which the
heights stay different all the way.

## Main definitions

* `Skein.SLnCut.IsStraightWindow`: a window of a straight crossing.
* `Skein.SLnCut.raisedStrand`: the raised crossing.

## Main results

* `Skein.SLnCut.IsSweepWindow.sweepStep_raise`: raising is a step.
* `Skein.SLnCut.IsStraightWindow.splice`: the windows of the other crossings stay.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

/-- The bump in the distance from the level which a raised crossing follows: the product of the
height stages of a leg on the two sides. -/
def raiseProfile (z : ℝ) : ℝ :=
  WallTangle.stageH (fun _ => 1) z * WallTangle.stageH (fun _ => 1) (-z)

/-- The bump of a raised crossing is smooth. -/
theorem contDiff_raiseProfile : ContDiff ℝ ∞ raiseProfile :=
  (WallTangle.contDiff_stageH contDiff_const).mul
    ((WallTangle.contDiff_stageH contDiff_const).comp contDiff_neg)

/-- The bump of a raised crossing is not negative. -/
theorem raiseProfile_nonneg (z : ℝ) : 0 ≤ raiseProfile z := by
  simp only [raiseProfile, WallTangle.stageH, one_mul]
  exact mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The bump of a raised crossing is at most one. -/
theorem raiseProfile_le_one (z : ℝ) : raiseProfile z ≤ 1 := by
  simp only [raiseProfile, WallTangle.stageH, one_mul]
  exact mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The bump vanishes from the distance `5/2` on. -/
theorem raiseProfile_of_le_abs {z : ℝ} (hz : 5 / 2 ≤ |z|) : raiseProfile z = 0 := by
  rcases le_abs.1 hz with h | h
  · simp [raiseProfile, WallTangle.stageH_of_ge h]
  · simp [raiseProfile, WallTangle.stageH_of_ge h]

/-- The profile is the height stage of a leg at the distance from the level. -/
theorem raiseProfile_eq_stageH (z : ℝ) :
    raiseProfile z = WallTangle.stageH (fun _ => 1) |z| := by
  rcases le_total 0 z with h | h
  · rw [abs_of_nonneg h, raiseProfile, WallTangle.stageH_of_le (x := -z) (by linarith), mul_one]
  · rw [abs_of_nonpos h, raiseProfile, WallTangle.stageH_of_le (x := z) (by linarith), one_mul]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {n nC nE : ℕ}

/-- A window of a crossing of a level at which the strand is straight, horizontal, at the speed
`k`, and has upward framing. -/
structure IsStraightWindow (ψ : Coords → S × ℝ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : Fin nC ⊕ Fin nE)
    (t₀ ρ : ℝ) (N : Set (S × ℝ)) (r : Coords) (k : ℝ) : Prop where
  /-- The window. -/
  window : IsStrandWindow c e κ t₀ ρ N
  /-- It is around the crossing. -/
  mem : ψ r ∈ N
  /-- It has positive length. -/
  pos : 0 < ρ
  /-- It crosses. -/
  ne_zero : k ≠ 0
  /-- The strand is straight. -/
  straight : ∀ s, |s| < ρ → strandCurve c e κ (t₀ + s) = coordFrame ψ
    (r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The straight crossing at `r` of the speed `k` raised by `g (τ b)`, where `b` is the profile
at the scale `lam`, with the framing scaled as the change of heights does. -/
def raisedStrand (ψ : Coords → S × ℝ) (r : Coords) (k lam : ℝ) (g : ℝ → ℝ) (τ s : ℝ) :
    TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  coordFrame ψ
    (r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      g (τ * raiseProfile (s * k / lam)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
    (deriv g (τ * raiseProfile (s * k / lam)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

variable {ψ : Coords → S × ℝ} {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ : Fin nC ⊕ Fin nE}
  {t₀ ρ : ℝ} {N : Set (S × ℝ)} {r : Coords} {k lam : ℝ} {g : ℝ → ℝ}

/-- The raised crossing at a time far out is the straight one. -/
theorem raisedStrand_of_le (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1) (hlam : 0 < lam) (hk : k ≠ 0)
    {τ s : ℝ} (hs : 3 * lam / |k| ≤ |s|) :
    raisedStrand ψ r k lam g τ s = coordFrame ψ
      (r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  have hz : (5 : ℝ) / 2 ≤ |s * k / lam| := by
    rw [div_le_iff₀ (abs_pos.2 hk)] at hs
    rw [abs_div, abs_of_pos hlam, abs_mul, le_div_iff₀ hlam]
    linarith
  simp [raisedStrand, raiseProfile_of_le_abs hz, hg0, hg1]

/-- Raised by zero, the crossing is the straight one. -/
theorem raisedStrand_zero (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1) (s : ℝ) :
    raisedStrand ψ r k lam g 0 s = coordFrame ψ
      (r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
      (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
  simp [raisedStrand, hg0, hg1]

variable [IsManifold (𝓡∂ 2) ∞ S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {χ : Coords → ℝ} {U : Set Coords}
  {Kc : Set (S × ℝ)} {w : ℝ} {L : Set Coords}

/-- **Straight windows exist**, as small as wanted. -/
theorem IsStraightCrossing.exists_isStraightWindow [T2Space S] (hp : IsWebParam n c e)
    (hF : (strandCurve c e κ t₀).proj = ψ r) (hψ : IsWallChart o A ch ψ)
    (ht₀ : ∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1)
    (h : IsStraightCrossing ψ (strandCurve c e κ) t₀) {O : Set (S × ℝ)} (hO : IsOpen O)
    (hrO : ψ r ∈ O) :
    ∃ ρ N k, IsOpen N ∧ N ⊆ O ∧ IsStraightWindow ψ c e κ t₀ ρ N r k ∧
      ∀ s, |s| < ρ → ψ (r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ O := by
  obtain ⟨k, hk, hev⟩ := h
  have hseg : ∀ᶠ s in 𝓝 (0 : ℝ),
      ψ (r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)) ∈ O :=
    (hψ.isFibreChart.contMDiff.continuous.comp (by fun_prop : Continuous fun s : ℝ =>
      r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))).continuousAt.preimage_mem_nhds
      (hO.mem_nhds (by simpa using hrO))
  obtain ⟨ρ₀, hρ₀, hball⟩ := Metric.eventually_nhds_iff.1 (hev.and hseg)
  obtain ⟨ρ, ⟨⟨N, hN, hrN, hW⟩, hρlt⟩, hρ⟩ :=
    (((exists_isStrandWindow ((𝓡∂ 2).isOpen_interior (n := ∞) (by simp)) hp κ ht₀).and
      ((eventually_lt_nhds hρ₀).filter_mono nhdsWithin_le_nhds)).and self_mem_nhdsWithin).exists
  refine ⟨ρ, N ∩ O, k, hN.inter hO, inter_subset_right,
    ⟨hW.mono inter_subset_left, ⟨hF ▸ hrN, hrO⟩, hρ, hk, fun s hs => ?_⟩, fun s hs =>
      (hball (by rw [Real.dist_eq, sub_zero]; exact hs.trans hρlt)).2⟩
  rw [(hball (by rw [Real.dist_eq, sub_zero]; exact hs.trans hρlt)).1, hF,
    hψ.isFibreChart.fibreInv_apply]

namespace IsStraightWindow

variable (hS : IsStraightWindow ψ c e κ t₀ ρ N r k)
include hS

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- The strand at the crossing time. -/
theorem proj_eq : (strandCurve c e κ t₀).proj = ψ r := by
  have h := hS.straight 0 (by simpa using hS.pos)
  rw [add_zero, zero_mul, zero_smul, add_zero] at h
  rw [h]
  rfl

omit [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of the level on the window is the crossing. -/
theorem eq_zero_of_mem (hψ : Function.Injective ψ) (hrw : r 0 + w = 0) {L : Set Coords}
    (hL : ∀ q ∈ L, q 0 + w = 0) {s : ℝ} (hs : |s| < ρ)
    (hmem : (strandCurve c e κ (t₀ + s)).proj ∈ ψ '' L) : s = 0 := by
  obtain ⟨q, hq, hqs⟩ := hmem
  rw [hS.straight s hs] at hqs
  have h1 : q 0 = r 0 + s * k := by
    simpa using congrArg (fun v : Coords => v 0) (hψ hqs)
  have h2 : s * k = 0 := by linarith [hL q hq]
  exact (mul_eq_zero.1 h2).resolve_right hS.ne_zero

variable (hw : IsSweepWindow o A ch ψ χ U Kc) (hlam : 0 < lam) (hlamρ : 3 * lam / |k| < ρ)
  (hg : ContDiff ℝ ∞ g) (hg0 : g 0 = 0) (hg1 : deriv g 0 = 1) (hgpos : ∀ z, 0 < deriv g z)
  (hN : ∀ x v : ℝ, |x| ≤ 3 * lam → |v| ≤ 1 →
    ψ (r + x • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
      g v • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) ∈ N)
include hw hlam hlamρ hg hg0 hg1 hgpos hN

/-- The raised crossing is a patch. -/
theorem isStrandPatch_raise {τ : ℝ} (hτ : |τ| ≤ 1) :
    IsStrandPatch c e κ t₀ ρ (3 * lam / |k|) N (raisedStrand ψ r k lam g τ) where
  lt := hlamρ
  isFramedCurve := by
    refine isFramedCurve_coordFrame hw.isWallChart isOpen_Ioo ?_ ?_ fun s _ => ?_
    · exact (((contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)).add
        ((hg.comp (contDiff_const.mul (contDiff_raiseProfile.comp
          ((contDiff_id.mul contDiff_const).div_const lam)))).smul contDiff_const))).contDiffOn
    · exact (((hg.continuous_deriv (by simp)).comp (continuous_const.mul
        (contDiff_raiseProfile.continuous.comp (by fun_prop)))).smul continuous_const).continuousOn
    · have hd : HasDerivAt (fun s : ℝ => r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
          g (τ * raiseProfile (s * k / lam)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
          (k • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
            deriv (fun s => g (τ * raiseProfile (s * k / lam))) s •
              EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) s := by
        have h2 := ((hg.comp (contDiff_const.mul (contDiff_raiseProfile.comp
          ((contDiff_id.mul contDiff_const).div_const lam)))).differentiable (by simp) s
            (f := fun s => g (τ * raiseProfile (s * k / lam)))).hasDerivAt
        exact (((((hasDerivAt_id s).mul_const k).smul_const _).const_add r).add
          (h2.smul_const _)).congr_deriv (by simp)
      rw [hd.deriv]
      refine linearIndependent_of_planePart_ne_zero (by simp [hS.ne_zero]) fun h => ?_
      simp [planePart, (hgpos _).ne'] at h
  eq_of_le := fun s hs hsρ => by
    rw [raisedStrand_of_le hg0 hg1 hlam hS.ne_zero hs, hS.straight s hsρ]
  mem := fun s hs => by
    refine hN (s * k) _ ?_ ?_
    · rw [lt_div_iff₀ (abs_pos.2 hS.ne_zero)] at hs
      rw [abs_mul]
      linarith
    · rw [abs_mul, abs_of_nonneg (raiseProfile_nonneg _)]
      exact mul_le_one₀ hτ (raiseProfile_nonneg _) (raiseProfile_le_one _)
  injOn := fun s _ s' _ h => by
    have h1 := congrArg (fun v : Coords => v 0) (hw.isWallChart.isFibreChart.injective h)
    simp at h1
    exact h1.resolve_right hS.ne_zero

variable (h : IsLevelWeb n ψ U Kc w L c e) (ht₀ : ∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1)
  (hr : r ∈ L) (hNK : N ⊆ ψ '' U ∩ interior Kc)
include h ht₀ hr hNK

/-- The raised crossing on the level. -/
theorem isLevelWeb_raise {τ : ℝ} (hτ : |τ| ≤ 1) :
    IsLevelWeb n ψ U Kc w
      (insert (r + g τ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (L \ {r}))
      (spliceCircles c κ t₀ (3 * lam / |k|) (raisedStrand ψ r k lam g τ))
      (spliceEdges e κ t₀ (3 * lam / |k|) (raisedStrand ψ r k lam g τ)) := by
  have hF := hw.isWallChart.isFibreChart
  have hlev : ∀ q ∈ L, q 0 + w = 0 := fun q hq => by
    rw [← h.levelPoints_eq] at hq
    exact hq.2.2
  have hG := hS.isStrandPatch_raise hw hlam hlamρ hg hg0 hg1 hgpos hN hτ
  have hb : raiseProfile 0 = 1 := by
    rw [raiseProfile_eq_stageH, abs_zero, WallTangle.stageH_of_le (by norm_num)]
  set Γ : ℝ → Coords := fun s => r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    g (τ * raiseProfile (s * k / lam)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)
  have hΓ : ContDiff ℝ ∞ Γ :=
    (contDiff_const.add ((contDiff_id.mul contDiff_const).smul contDiff_const)).add
      ((hg.comp (contDiff_const.mul (contDiff_raiseProfile.comp
        ((contDiff_id.mul contDiff_const).div_const lam)))).smul contDiff_const)
  have hΓ0 : Γ 0 = r + g τ • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) := by
    simp [Γ, hb]
  have hΓx : ∀ s, Γ s 0 = r 0 + s * k := fun s => by simp [Γ]
  have h1 := hw.isLevelWeb_splice h (by positivity) ht₀ hS.proj_eq (fun p hp => (hNK hp).2) hS.mem
    hS.window (Γ := Γ) hΓ.contDiffOn hG (fun s _ h0 => ?_) ?_ (by rw [hΓx]; simp [hlev r hr])
    (fun s _ hs => ?_) fun s hs => hS.eq_zero_of_mem hF.injective (hlev r hr) hlev (abs_lt.2 hs)
  · rwa [hΓ0] at h1
  · have hd : HasDerivAt (fun s => Γ s 0) k s := by
      simpa [hΓx] using ((hasDerivAt_id s).mul_const k).const_add (r 0)
    have hd' := (EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt s
      ((hΓ.differentiable (by simp) s).hasDerivAt)
    exact hS.ne_zero ((hd.unique hd').trans h0)
  · have hR0 : |(0 : ℝ)| < 3 * lam / |k| := by
      rw [abs_zero]
      exact div_pos (mul_pos three_pos hlam) (abs_pos.2 hS.ne_zero)
    obtain ⟨q, hq, hqΓ⟩ := (hNK (hG.mem 0 hR0)).1
    rw [← hF.injective (show ψ q = ψ (Γ 0) from hqΓ)]
    exact hq
  · rw [hΓx] at hs
    have h2 : s * k = 0 := by linarith [hlev r hr]
    exact (mul_eq_zero.1 h2).resolve_right hS.ne_zero

/-- **Raising a crossing is a step** at the parameters at which the heights of the crossings stay
different all the way. -/
theorem sweepStep_raise {T : Set (ℝ × ℝ)} {τ : ℝ} (hτ : |τ| ≤ 1)
    (hT : ∀ a ∈ T, a.1 = w ∧
      (∀ p ∈ Kc, (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + w = 0) ∧
      ∀ u ∈ Icc (0 : ℝ) 1, InjOn (levelHeight a.2)
        (insert (r + g (u * τ) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) (L \ {r}))) :
    SweepStep n A ψ χ Kc T (c, e)
      (spliceCircles c κ t₀ (3 * lam / |k|) (raisedStrand ψ r k lam g τ),
        spliceEdges e κ t₀ (3 * lam / |k|) (raisedStrand ψ r k lam g τ)) := by
  have hF := hw.isWallChart.isFibreChart
  set σ : ℝ → ℝ := Real.smoothTransition
  set R := 3 * lam / |k|
  set G : ℝ × ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
    fun z => raisedStrand ψ r k lam g (σ z.1 * τ) z.2
  have hσ : ∀ u, |σ u * τ| ≤ 1 := fun u => by
    rw [abs_mul, abs_of_nonneg (Real.smoothTransition.nonneg u)]
    exact mul_le_one₀ (Real.smoothTransition.le_one u) (abs_nonneg τ) hτ
  have hpatch : ∀ u, IsStrandPatch c e κ t₀ ρ R N fun s => G (u, s) := fun u =>
    hS.isStrandPatch_raise hw hlam hlamρ hg hg0 hg1 hgpos hN (hσ u)
  have harg : ContDiff ℝ ∞ fun z : ℝ × ℝ => σ z.1 * τ * raiseProfile (z.2 * k / lam) :=
    ((Real.smoothTransition.contDiff.comp contDiff_fst).mul contDiff_const).mul
      (contDiff_raiseProfile.comp ((contDiff_snd.mul contDiff_const).div_const lam))
  have hΓ : ContDiff ℝ ∞ fun z : ℝ × ℝ =>
      r + (z.2 * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
        g (σ z.1 * τ * raiseProfile (z.2 * k / lam)) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ) :=
    (contDiff_const.add ((contDiff_snd.mul contDiff_const).smul contDiff_const)).add
      ((hg.comp harg).smul contDiff_const)
  have hsmooth := contMDiffOn_spliceCurve h.isWebParam hS.window hpatch
    (hF.contMDiff.comp_contMDiffOn hΓ.contMDiff.contMDiffOn)
    (continuousOn_coordFrame hF hΓ.continuous.continuousOn
      (((hg.continuous_deriv (by simp)).comp harg.continuous).smul continuous_const).continuousOn)
  refine ⟨fun u => spliceCircles c κ t₀ R fun s => G (u, s),
    fun u => spliceEdges e κ t₀ R fun s => G (u, s), fun i => ?_, fun j => hsmooth (.inr j),
    fun u _ => ?_, ?_, ?_⟩
  · have h1 := hsmooth (.inl i)
    simp only [strandTimes, Sum.elim_inl, univ_prod_univ, contMDiffOn_univ, continuousOn_univ] at h1
    exact h1
  · have hlev := hS.isLevelWeb_raise hw hlam hlamρ hg hg0 hg1 hgpos hN h ht₀ hr hNK (hσ u)
    refine ⟨hlev.isWebParam, hlev.subset, fun a ha => ?_⟩
    obtain ⟨rfl, hiff, hinj⟩ := hT a ha
    exact (hlev.isSweepGood hw hiff
      (hinj _ ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩)).2.2 a rfl
  · have hzero : ∀ κ', strandCurve (spliceCircles c κ t₀ R fun s => G (0, s))
        (spliceEdges e κ t₀ R fun s => G (0, s)) κ' = strandCurve c e κ' := by
      intro κ'
      rw [strandCurve_splice]
      split_ifs with hκ'
      · subst hκ'
        funext t
        simp only [spliceCurve]
        split_ifs with ht
        · simp only [G, σ, Real.smoothTransition.zero, zero_mul]
          rw [raisedStrand_zero hg0 hg1, ← hS.straight _ (ht.trans hlamρ)]
          exact IsStrandWindow.curve_eq_add_offset h.isWebParam t
        · rfl
      · rfl
    exact Prod.ext (funext fun i => hzero (.inl i)) (funext fun j => hzero (.inr j))
  · simp only [G, σ, Real.smoothTransition.one, one_mul]

omit hNK in
/-- **The windows of the other crossings stay.** -/
theorem splice {τ : ℝ} (hτ : |τ| ≤ 1) {κ' : Fin nC ⊕ Fin nE} {t' ρ' : ℝ} {N' : Set (S × ℝ)}
    {r' : Coords} {k' : ℝ} (hS' : IsStraightWindow ψ c e κ' t' ρ' N' r' k') (hr' : r' ∈ L)
    (hne : r' ≠ r) (hdis : Disjoint N N') :
    IsStraightWindow ψ (spliceCircles c κ t₀ (3 * lam / |k|) (raisedStrand ψ r k lam g τ))
      (spliceEdges e κ t₀ (3 * lam / |k|) (raisedStrand ψ r k lam g τ)) κ' t' ρ' N' r' k' := by
  have hG := hS.isStrandPatch_raise hw hlam hlamρ hg hg0 hg1 hgpos hN hτ
  have hlev : ∀ q ∈ L, q 0 + w = 0 := fun q hq => by
    rw [← h.levelPoints_eq] at hq
    exact hq.2.2
  refine ⟨⟨hS'.window.lt_half, hS'.window.inside, hS'.window.interior, fun κ₁ t ht hmem => ?_⟩,
    hS'.mem, hS'.pos, hS'.ne_zero, fun s hs => ?_⟩
  · refine hS'.window.only κ₁ t ht ?_
    rcases hG.splice_cases hS.window h.isWebParam κ₁ t with ⟨a, rfl, ha, hoff, heq⟩ | ⟨-, heq⟩
    · rw [show _ = raisedStrand ψ r k lam g τ (t - a) from heq.self_of_nhds] at hmem
      rcases le_or_gt (3 * lam / |k|) |t - a| with hs | hs
      · rw [hG.eq_of_le _ hs (abs_lt.2 ha), hoff,
          IsStrandWindow.curve_eq_add_offset h.isWebParam] at hmem
        exact hmem
      · exact absurd hmem (Set.disjoint_left.1 hdis (hG.mem _ hs))
    · rwa [heq.self_of_nhds] at hmem
  · rw [strandCurve_splice]
    split_ifs with hκ
    · subst hκ
      rcases le_or_gt (3 * lam / |k|) |strandOffset κ' t₀ (t' + s)| with hle | hlt
      · rw [IsStrandPatch.splice_eq_of_le hle, hS'.straight s hs]
      · refine absurd ?_ hne
        have h1 := hS.straight _ (hlt.trans hlamρ)
        rw [IsStrandWindow.curve_eq_add_offset h.isWebParam, hS'.straight s hs] at h1
        have h2 := hw.isWallChart.isFibreChart.injective (congrArg TotalSpace.proj h1)
        ext i
        fin_cases i
        · simpa using (hlev r' hr').trans (hlev r hr).symm
        · simpa using congrArg (fun v : Coords => v 1) h2
        · simpa using congrArg (fun v : Coords => v 2) h2
    · exact hS'.straight s hs

end IsStraightWindow

end Skein.SLnCut
