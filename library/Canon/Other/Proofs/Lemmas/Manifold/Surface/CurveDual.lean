import Canon.Other.Proofs.Lemmas.Analysis.SmoothTransition
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.Tube
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# The map to the circle dual to a simple closed curve

An embedded band gives a map to the circle that winds once across the band and is `1` away from
it, so it has compact support. It is smooth, takes the value `exp π` exactly on the core, and its
differential does not vanish there. Every simple closed curve of an oriented surface has such a map.
-/

noncomputable section

open Set Function Filter Real
open scoped Manifold ContDiff Topology

namespace Canon

namespace Band

/-- The phase across a band at a height. -/
def phase (s : ℝ) : Circle := Circle.exp (2 * π * step s)

/-- The phase is smooth. -/
lemma contDiff_phase : ContDiff ℝ ∞ fun s => (phase s : ℂ) := by
  have : (fun s => (phase s : ℂ)) = fun s => Complex.exp ((2 * π * step s : ℝ) * Complex.I) :=
    funext fun s => by rw [phase, Circle.coe_exp]
  rw [this]
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.mul contDiff_step)).mul
    contDiff_const).cexp

/-- Beyond `±1/2` the phase is one. -/
lemma phase_of_notMem_Icc {s : ℝ} (h : s ∉ Icc (-(1 / 2) : ℝ) (1 / 2)) : phase s = 1 := by
  obtain ⟨m, hm⟩ := exists_step_eq h
  rw [phase, hm, ← Circle.exp_zero, Circle.exp_eq_exp]
  exact ⟨m, by ring⟩

/-- The step takes the value one half at zero only. -/
lemma step_eq_half_iff {s : ℝ} : step s = 1 / 2 ↔ s = 0 := by
  constructor
  · intro h
    have h0 : 0 < s + 1 / 2 := by
      by_contra hn
      rw [step, smoothTransition.zero_of_nonpos (not_lt.1 hn)] at h
      norm_num at h
    have h1 : s + 1 / 2 < 1 := by
      by_contra hn
      rw [step, smoothTransition.one_of_one_le (not_lt.1 hn)] at h
      norm_num at h
    have := smoothTransition_strictMonoOn.injOn ⟨h0.le, h1.le⟩ ⟨by norm_num, by norm_num⟩
      (h.trans smoothTransition_half.symm)
    linarith
  · rintro rfl
    rw [step, zero_add, smoothTransition_half]

/-- The phase is `exp π` at zero only. -/
lemma phase_eq_exp_pi_iff {s : ℝ} : phase s = Circle.exp π ↔ s = 0 := by
  rw [← step_eq_half_iff, phase, Circle.exp_eq_exp]
  constructor
  · rintro ⟨m, hm⟩
    have h0 : step s ∈ Icc (0 : ℝ) 1 := ⟨smoothTransition.nonneg _, smoothTransition.le_one _⟩
    have h1 : step s = 1 / 2 + m := mul_left_cancel₀ two_pi_pos.ne' (by linarith)
    rw [h1] at h0
    obtain rfl : m = 0 := by
      have a : (-1 : ℝ) < m := by linarith [h0.1]
      have b : (m : ℝ) < 1 := by linarith [h0.2]
      have a' : -1 < m := by exact_mod_cast a
      have b' : m < 1 := by exact_mod_cast b
      omega
    simp [h1]
  · intro h
    exact ⟨0, by rw [h]; push_cast; ring⟩

/-- The phase moves at zero. -/
lemma hasDerivAt_phase_zero :
    HasDerivAt (fun s => (phase s : ℂ)) ((phase 0 : ℂ) * ((4 * π : ℝ) * Complex.I)) 0 := by
  have h1 : HasDerivAt step 2 0 := by
    have := smoothTransition_hasDerivAt_half
    rw [show (1 / 2 : ℝ) = 0 + 1 / 2 by norm_num] at this
    have := this.comp_add_const 0 (1 / 2)
    exact this
  have h2 : HasDerivAt (fun s => 2 * π * step s) (4 * π) 0 :=
    (h1.const_mul (2 * π)).congr_deriv (by ring)
  have e : (fun s => (phase s : ℂ)) = fun s => Complex.exp ((2 * π * step s : ℝ) * Complex.I) :=
    funext fun s => by rw [phase, Circle.coe_exp]
  rw [e, phase, Circle.coe_exp]
  exact ((h2.ofReal_comp).mul_const Complex.I).cexp

end Band

namespace IsAnnularBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {e : ℝ × ℝ → M}

/-- The map to the circle that winds once across a band and is one away from it. -/
def dualMap (e : ℝ × ℝ → M) : M → Circle := extend e (fun q => Band.phase q.2) fun _ => 1

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The dual map read in the band is the phase. -/
lemma dualMap_apply (he : IsAnnularBand I e) (q : ℝ × ℝ) : dualMap e (e q) = Band.phase q.2 :=
  (he.factorsThrough (g := fun q => Band.phase q.2) fun _ _ _ => rfl).extend_apply _ q

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The dual map is `exp π` exactly on the core. -/
lemma dualMap_eq_exp_pi_iff (he : IsAnnularBand I e) {x : M} :
    dualMap e x = Circle.exp π ↔ ∃ t, e (t, 0) = x := by
  constructor
  · intro h
    by_cases hx : x ∈ range e
    · obtain ⟨q, rfl⟩ := hx
      rw [he.dualMap_apply, Band.phase_eq_exp_pi_iff] at h
      exact ⟨q.1, congrArg e (Prod.ext rfl h.symm)⟩
    · rw [dualMap, extend_apply' _ _ _ hx] at h
      exact absurd h Circle.exp_pi_ne_one.symm
  · rintro ⟨t, rfl⟩
    rw [he.dualMap_apply, Band.phase_eq_exp_pi_iff]

variable [T2Space M]

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- Outside the image of the middle of one period of the band the dual map is one. -/
theorem dualMap_eq_one (he : IsAnnularBand I e) {y : M}
    (hy : y ∉ e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) : dualMap e y = 1 := by
  by_cases hyr : y ∈ range e
  · obtain ⟨⟨u, s⟩, rfl⟩ := hyr
    rw [he.dualMap_apply, Band.phase_of_notMem_Icc]
    refine fun hs => hy ⟨(Int.fract u, s),
      ⟨⟨Int.fract_nonneg u, (Int.fract_lt_one u).le⟩, hs⟩, ?_⟩
    rw [← he.apply_add_int (Int.fract u) s ⌊u⌋, Int.fract_add_floor]
  · exact extend_apply' _ _ _ hyr

omit [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M] in
/-- The dual map has compact support. -/
theorem hasCompactMulSupport_dualMap (he : IsAnnularBand I e) :
    HasCompactMulSupport (dualMap e) :=
  HasCompactMulSupport.intro ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous)
    fun _ hy => he.dualMap_eq_one hy

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The dual map is smooth. -/
theorem contMDiff_dualMap (he : IsAnnularBand I e) :
    ContMDiff I 𝓘(ℝ, ℂ) ∞ fun x => (dualMap e x : ℂ) := by
  intro x
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    have hloc : IsLocalDiffeomorphAt 𝓘(ℝ, ℝ × ℝ) I ∞ e q :=
      isLocalDiffeomorphAt_of_injOn (U := {p : ℝ × ℝ | p.1 ∈ Ioo (q.1 - 1 / 2) (q.1 + 1 / 2)})
        (isOpen_Ioo.preimage continuous_fst) he.contMDiff.contMDiffOn
        (fun a ha b hb hab => by
          obtain ⟨h2, m, h1⟩ := he.injective_mod a b hab
          obtain rfl : m = 0 := by
            have u : (-1 : ℝ) < m := by linarith [ha.2, hb.1]
            have v : (m : ℝ) < 1 := by linarith [ha.1, hb.2]
            have u' : -1 < m := by exact_mod_cast u
            have v' : m < 1 := by exact_mod_cast v
            omega
          exact Prod.ext (by simpa using h1.symm) h2)
        (fun p _ => he.bijective_mfderiv p) (show q.1 ∈ Ioo _ _ from ⟨by linarith, by linarith⟩)
    refine (hloc.contMDiffAt_comp_iff_o).1 ?_
    have : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) ∞ fun p : ℝ × ℝ => (Band.phase p.2 : ℂ) :=
      (Band.contDiff_phase.comp contDiff_snd).contMDiff
    exact this.contMDiffAt.congr_of_eventuallyEq
      (.of_forall fun p => congrArg (fun z : Circle => (z : ℂ)) (he.dualMap_apply p))
  · have hC : IsClosed (e '' (Icc (0 : ℝ) 1 ×ˢ Icc (-(1 / 2) : ℝ) (1 / 2))) :=
      ((isCompact_Icc.prod isCompact_Icc).image he.contMDiff.continuous).isClosed
    refine (contMDiffAt_const (c := (1 : ℂ))).congr_of_eventuallyEq ?_
    filter_upwards [hC.isOpen_compl.mem_nhds fun ⟨q, _, hq⟩ => hx ⟨q, hq⟩] with y hy
    rw [he.dualMap_eq_one hy, Circle.coe_one]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The dual map has a non-zero differential on the core. -/
theorem mfderiv_dualMap_ne_zero (he : IsAnnularBand I e) (u : ℝ) :
    mfderiv I 𝓘(ℝ, ℂ) (fun x => (dualMap e x : ℂ)) (e (u, 0)) ≠ 0 := by
  intro h0
  set Φ : M → ℂ := fun x => (dualMap e x : ℂ)
  have hband := mfderiv_comp ((u, 0) : ℝ × ℝ) (f := e) (g := Φ)
    ((he.contMDiff_dualMap _).mdifferentiableAt (by simp))
    (he.contMDiff.mdifferentiableAt (by simp))
  have hfun : Φ ∘ e = fun q : ℝ × ℝ => (Band.phase q.2 : ℂ) :=
    funext fun q => congrArg (fun z : Circle => (z : ℂ)) (he.dualMap_apply q)
  rw [hfun, mfderiv_eq_fderiv, h0, ContinuousLinearMap.zero_comp] at hband
  have hd : HasFDerivAt (fun q : ℝ × ℝ => (Band.phase q.2 : ℂ))
      ((ContinuousLinearMap.toSpanSingleton ℝ
        ((Band.phase 0 : ℂ) * ((4 * π : ℝ) * Complex.I))).comp (ContinuousLinearMap.snd ℝ ℝ ℝ))
      ((u, 0) : ℝ × ℝ) :=
    Band.hasDerivAt_phase_zero.hasFDerivAt.comp (f := (Prod.snd : ℝ × ℝ → ℝ)) ((u, 0) : ℝ × ℝ)
      (hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := ((u, 0) : ℝ × ℝ)))
  have h2 := DFunLike.congr_fun hband ((0, 1) : ℝ × ℝ)
  rw [hd.fderiv] at h2
  have h3 : (1 : ℝ) • ((Band.phase 0 : ℂ) * ((4 * π : ℝ) * Complex.I)) = 0 := h2
  simp [pi_ne_zero] at h3

end IsAnnularBand

namespace SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [Fact (Module.finrank ℝ E = 2)]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace E M] [IsManifold 𝓘(ℝ, E) ∞ M]

/-- Every simple closed curve of an oriented surface has a smooth map to the circle that takes
the value `exp π` exactly on it, has non-zero differential there and is one outside a compact
set. -/
theorem exists_dualMap (o : ManifoldOrientation 𝓘(ℝ, E) M) (γ : SimpleClosedCurve 𝓘(ℝ, E) M) :
    ∃ q : M → Circle, ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ (fun x => (q x : ℂ)) ∧
      (∀ x, q x = Circle.exp π ↔ x ∈ γ.range) ∧
      (∀ x ∈ γ.range, mfderiv 𝓘(ℝ, E) 𝓘(ℝ, ℂ) (fun y => (q y : ℂ)) x ≠ 0) ∧
      HasCompactMulSupport q := by
  obtain ⟨e, he, hcore, -⟩ := γ.exists_band o (Module.finBasis ℝ (ℝ × ℝ)).orientation
  refine ⟨IsAnnularBand.dualMap e, he.contMDiff_dualMap, fun x => ?_, ?_,
    he.hasCompactMulSupport_dualMap⟩
  · rw [he.dualMap_eq_exp_pi_iff]
    exact exists_congr fun t => by rw [hcore]
  · rintro _ ⟨u, rfl⟩
    rw [← hcore u]
    exact he.mfderiv_dualMap_ne_zero u

end SimpleClosedCurve

end Canon
