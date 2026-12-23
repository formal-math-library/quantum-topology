import Canon.Other.Proofs.Lemmas.Braid.StrandSystem.Words
import Canon.Other.Proofs.Lemmas.FiniteType.Gluing.BraidValue
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.ClosedBraid.Exchange

/-!
# The transport along the track of a word

Of `n + n` points the left `n` rest on the real line and the right `n` follow the track of a
braid word, scaled and turned to point to the left. A letter is homotopic to an exchange of two
neighbouring real points; hence the transport along the track is the product, between the values
of solutions at the resting configuration, of the values of the letters.

## Main definitions

* `Canon.Kontsevich.ClosedBraid.restConfig`: the resting configuration.
* `Canon.Kontsevich.ClosedBraid.trackConfig`: the configuration that follows the track.
* `Canon.Kontsevich.ClosedBraid.permFamily`: the family with the right strands renamed.

## Main results

* `Canon.Kontsevich.ClosedBraid.trackConfig_apply`: the transport as a product over the letters.
-/

noncomputable section

open Set Function
open Real (smoothTransition)
open scoped ContDiff

namespace Canon.Kontsevich.ClosedBraid

open NilpotentODE FiniteType.CupTree
open BraidWord (layerBump layerBump_mem layerBump_pos layerBump_outside)

variable {n : ℕ} {x : Fin n → ℝ} {c ε : ℝ}

/-- The left points at `x`, the right point of the position `q` at `c - ε (q + 1)`. -/
def restConfig (x : Fin n → ℝ) (c ε : ℝ) : Fin (n + n) → ℝ :=
  Fin.addCases x fun q => c - ε * ((q : ℝ) + 1)

/-- The left points at `x`; the right points at `c - ε (v₁ + i v₂)` for the points `v` of the track
of a word. -/
def trackConfig (x : Fin n → ℝ) (c ε : ℝ) (w : BraidWord n) : Fin (n + n) → ℝ → ℂ :=
  Fin.addCases (fun q _ => (x q : ℂ)) fun p t =>
    (c : ℂ) - (ε : ℂ) * (((w.track.point p t).1 : ℂ) + ((w.track.point p t).2 : ℂ) * Complex.I)

/-- The family with the right strands renamed by a permutation of the positions. -/
def permFamily {B : Type*} (σ : Equiv.Perm (Fin n)) (T : Fin (n + n) → Fin (n + n) → B)
    (a b : Fin (n + n)) : B :=
  T (rightPerm σ a) (rightPerm σ b)

/-- Renaming twice. -/
theorem permFamily_mul {B : Type*} (σ τ : Equiv.Perm (Fin n))
    (T : Fin (n + n) → Fin (n + n) → B) :
    permFamily τ (permFamily σ T) = permFamily (σ * τ) T := by
  funext a b
  simp [permFamily, rightPerm_mul]

/-- Renaming keeps infinitesimal braid families. -/
theorem isInfinitesimalBraidFamily_permFamily {B : Type*} [Semiring B]
    {T : Fin (n + n) → Fin (n + n) → B} (hT : IsInfinitesimalBraidFamily T)
    (σ : Equiv.Perm (Fin n)) : IsInfinitesimalBraidFamily (permFamily σ T) where
  symm _ _ := hT.symm _ _
  diag _ := hT.diag _
  disjoint h₁ h₂ h₃ h₄ h₅ h₆ := hT.disjoint ((rightPerm σ).injective.ne h₁)
    ((rightPerm σ).injective.ne h₂) ((rightPerm σ).injective.ne h₃)
    ((rightPerm σ).injective.ne h₄) ((rightPerm σ).injective.ne h₅)
    ((rightPerm σ).injective.ne h₆)
  fourTerm h₁ h₂ h₃ := hT.fourTerm ((rightPerm σ).injective.ne h₁)
    ((rightPerm σ).injective.ne h₂) ((rightPerm σ).injective.ne h₃)

/-- The exchange of the two strands of a letter, as a permutation of the positions. -/
abbrev letterPerm (l : Fin (n - 1) × Bool) : Equiv.Perm (Fin n) :=
  Equiv.swap (BraidGroup.left l.1) (BraidGroup.right l.1)

/-- The resting points are distinct. -/
theorem restConfig_injective (hε : 0 < ε) (hx : Injective x) (hxc : ∀ q, x q < c - ε * n) :
    Injective (restConfig x c ε) := by
  have hlr : ∀ i j : Fin n, x i ≠ c - ε * ((j : ℝ) + 1) := fun i j => ne_of_lt
    (lt_of_lt_of_le (hxc i) (by
      have : (j : ℝ) + 1 ≤ n := by exact_mod_cast j.isLt
      nlinarith))
  intro a b h
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j => simp only [restConfig, Fin.addCases_left] at h; rw [hx h]
    | right j =>
      simp only [restConfig, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd h (hlr i j)
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      simp only [restConfig, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd h.symm (hlr j i)
    | right j =>
      simp only [restConfig, Fin.addCases_right] at h
      rw [Fin.ext (Nat.cast_injective (R := ℝ) (mul_left_cancel₀ hε.ne'
        (show ε * (i : ℝ) = ε * (j : ℝ) by linarith)))]

/-- The points move smoothly. -/
theorem contDiff_trackConfig (w : BraidWord n) (a : Fin (n + n)) :
    ContDiff ℝ ∞ (trackConfig x c ε w a) := by
  induction a using Fin.addCases with
  | left i => simpa [trackConfig] using contDiff_const
  | right i =>
    simp only [trackConfig, Fin.addCases_right]
    exact contDiff_const.sub (contDiff_const.mul
      ((Complex.ofRealCLM.contDiff.comp (w.track.contDiff i).fst).add
        ((Complex.ofRealCLM.contDiff.comp (w.track.contDiff i).snd).mul contDiff_const)))

/-- The first coordinate of a track lies between the first and the last position. -/
theorem track_fst_mem (w : BraidWord n) (p : Fin n) (t : ℝ) :
    1 ≤ (w.track.point p t).1 ∧ (w.track.point p t).1 ≤ n := by
  simpa [BraidWord.track, BraidWord.Layer.x_ofWord] using
    (BraidWord.Layer.bounds (BraidWord.Layer.ofWord w) (fun l hl => by
      simp only [BraidWord.Layer.ofWord, List.mem_map] at hl
      obtain ⟨a, -, rfl⟩ := hl
      simp only [BraidWord.Layer.coeff]
      split_ifs <;> simp) p t).1

/-- The points stay distinct. -/
theorem trackConfig_injective (hε : 0 < ε) (hx : Injective x) (hxc : ∀ q, x q < c - ε * n)
    (w : BraidWord n) (t : ℝ) : Injective fun a => trackConfig x c ε w a t := by
  have hlr : ∀ i j, (x i : ℂ) ≠ (c : ℂ) - (ε : ℂ) *
      (((w.track.point j t).1 : ℂ) + ((w.track.point j t).2 : ℂ) * Complex.I) := fun i j h => by
    have := congrArg Complex.re h
    simp at this
    nlinarith [hxc i, (track_fst_mem w j t).2]
  intro a b h
  simp only at h
  induction a using Fin.addCases with
  | left i =>
    induction b using Fin.addCases with
    | left j =>
      simp only [trackConfig, Fin.addCases_left, Complex.ofReal_inj] at h
      rw [hx h]
    | right j =>
      simp only [trackConfig, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd h (hlr i j)
  | right i =>
    induction b using Fin.addCases with
    | left j =>
      simp only [trackConfig, Fin.addCases_left, Fin.addCases_right] at h
      exact absurd h.symm (hlr j i)
    | right j =>
      simp only [trackConfig, Fin.addCases_right, sub_right_inj, mul_eq_mul_left_iff,
        Complex.ofReal_eq_zero, hε.ne', or_false] at h
      have e := w.track.injective t (Prod.ext (by simpa using congrArg Complex.re h)
        (by simpa using congrArg Complex.im h) : (w.track.point i t) = w.track.point j t)
      rw [e]

/-- The track configuration is a distinct path. -/
theorem isDistinctPath_trackConfig (hε : 0 < ε) (hx : Injective x) (hxc : ∀ q, x q < c - ε * n)
    (w : BraidWord n) (p q : ℝ) :
    IsDistinctPath Finset.univ (trackConfig x c ε w) p q := fun t _ =>
  ⟨fun a _ => ((contDiff_trackConfig w a).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt,
    (trackConfig_injective hε hx hxc w t).injOn⟩

/-- Until the first letter the points rest. -/
theorem trackConfig_of_nonpos (w : BraidWord n) {t : ℝ} (ht : t ≤ 0) (a : Fin (n + n)) :
    trackConfig x c ε w a t = restConfig x c ε a := by
  induction a using Fin.addCases with
  | left i => simp [trackConfig, restConfig]
  | right i =>
    rw [trackConfig, Fin.addCases_right, w.track.before i t ht, restConfig, Fin.addCases_right]
    simp [StrandSystem.base]

/-- The track of a word after its first letter is split off. -/
theorem track_point_cons (l : Fin (n - 1) × Bool) (w : BraidWord n) (p : Fin n) (t : ℝ) :
    (BraidWord.track (l :: w)).point p t =
      ((w.track.point (letterPerm l p) (t - 1)).1 +
          ((p : ℝ) - (letterPerm l p : ℝ)) * (1 - smoothTransition t),
        (w.track.point (letterPerm l p) (t - 1)).2 -
          BraidWord.Layer.push (some (l.1, if l.2 then 1 else -1)) p * (layerBump t / 2)) := by
  simp only [BraidWord.track, ← BraidWord.Layer.x_ofWord, ← BraidWord.Layer.y_ofWord]
  simp only [BraidWord.Layer.ofWord, List.map_cons, BraidWord.Layer.x, BraidWord.Layer.y,
    BraidWord.Layer.perm, letterPerm, Prod.mk.injEq, true_and]
  ring

/-- After the first letter the other letters follow, the strands renamed. -/
theorem trackConfig_cons (l : Fin (n - 1) × Bool) (w : BraidWord n) {t : ℝ} (ht : 1 ≤ t)
    (a : Fin (n + n)) : trackConfig x c ε (l :: w) a t =
      trackConfig x c ε w (rightPerm (letterPerm l) a) (t - 1) := by
  induction a using Fin.addCases with
  | left i =>
    rw [show Fin.castAdd n i = leftStrand i from rfl, rightPerm_leftStrand]
    simp [trackConfig, leftStrand]
  | right i =>
    rw [show Fin.natAdd n i = rightStrand i from rfl, rightPerm_rightStrand]
    simp only [trackConfig, rightStrand, Fin.addCases_right, track_point_cons,
      smoothTransition.one_of_one_le ht, layerBump_outside (Or.inr ht), sub_self, zero_div,
      mul_zero, add_zero, sub_zero]

/-- During a letter only its two strands leave the line, on opposite sides. -/
theorem trackConfig_im (hε : 0 < ε) (l : Fin (n - 1) × Bool) (w : BraidWord n) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ h ≥ 0, (t ∈ Ioo (0 : ℝ) 1 → 0 < h) ∧
      (trackConfig x c ε (l :: w) (rightStrand (BraidGroup.left l.1)) t).im =
        (if l.2 then h else -h) ∧
      (trackConfig x c ε (l :: w) (rightStrand (BraidGroup.right l.1)) t).im =
        (if l.2 then -h else h) ∧
      ∀ a, a ≠ rightStrand (BraidGroup.left l.1) → a ≠ rightStrand (BraidGroup.right l.1) →
        trackConfig x c ε (l :: w) a t = restConfig x c ε a := by
  have hne : BraidGroup.right l.1 ≠ BraidGroup.left l.1 := by
    simp [BraidGroup.left, BraidGroup.right, Fin.ext_iff]
  refine ⟨ε * (layerBump t / 2), ?_, fun h => ?_, ?_, ?_, fun a ha₁ ha₂ => ?_⟩
  · have := (layerBump_mem t).1
    positivity
  · have := layerBump_pos h.1 h.2
    positivity
  · simp only [trackConfig, rightStrand, Fin.addCases_right, track_point_cons,
      w.track.before _ _ (sub_nonpos.2 ht.2)]
    cases l.2 <;> simp [StrandSystem.base, BraidWord.Layer.push]
  · simp only [trackConfig, rightStrand, Fin.addCases_right, track_point_cons,
      w.track.before _ _ (sub_nonpos.2 ht.2)]
    cases l.2 <;> simp [StrandSystem.base, BraidWord.Layer.push, hne]
  induction a using Fin.addCases with
  | left i => simp [trackConfig, restConfig]
  | right i =>
    have h₁ : i ≠ BraidGroup.left l.1 := fun h => ha₁ (by rw [h]; rfl)
    have h₂ : i ≠ BraidGroup.right l.1 := fun h => ha₂ (by rw [h]; rfl)
    simp only [trackConfig, restConfig, Fin.addCases_right, track_point_cons,
      w.track.before _ _ (sub_nonpos.2 ht.2), StrandSystem.base, BraidWord.Layer.push, letterPerm,
      Equiv.swap_apply_of_ne_of_ne h₁ h₂, if_neg h₁, if_neg h₂]
    push_cast
    ring

/-- The right strand of the left position of a letter lies to the right. -/
theorem restConfig_left_sub_right (i : Fin (n - 1)) :
    restConfig x c ε (rightStrand (BraidGroup.left i)) -
      restConfig x c ε (rightStrand (BraidGroup.right i)) = ε := by
  simp only [restConfig, rightStrand, Fin.addCases_right, BraidGroup.left, BraidGroup.right]
  push_cast
  ring

/-- An exchange of the two strands of a letter and the imaginary parts on it. -/
theorem exchangePath_im (hε : 0 < ε) (l : Fin (n - 1) × Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ h ≥ 0, (t ∈ Ioo (0 : ℝ) 1 → 0 < h) ∧
      (exchangePath (restConfig x c ε) (rightStrand (BraidGroup.left l.1))
        (rightStrand (BraidGroup.right l.1)) l.2 (rightStrand (BraidGroup.left l.1)) t).im =
        (if l.2 then h else -h) ∧
      (exchangePath (restConfig x c ε) (rightStrand (BraidGroup.left l.1))
        (rightStrand (BraidGroup.right l.1)) l.2 (rightStrand (BraidGroup.right l.1)) t).im =
        (if l.2 then -h else h) := by
  have hne : rightStrand (BraidGroup.right l.1) ≠ rightStrand (BraidGroup.left l.1) := by
    simp [rightStrand, BraidGroup.left, BraidGroup.right, Fin.ext_iff]
  have hπ := Real.pi_pos
  refine ⟨ε / 2 * Real.sin (Real.pi * t), mul_nonneg (by positivity)
    (Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hπ.le ht.1) (by nlinarith [ht.2])),
    fun h => mul_pos (by positivity)
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos hπ h.1) (by nlinarith [h.2])), ?_, ?_⟩
  all_goals
    simp [exchangePath, hne, restConfig_left_sub_right, Complex.exp_im, Complex.exp_re]
    split_ifs <;> simp

variable {𝔸 : Type*} [NormedRing 𝔸] [NormedAlgebra ℂ 𝔸] [CompleteSpace 𝔸]
  {I : Submodule ℂ 𝔸} {k : ℕ}

/-- During its letter the track has the transport of an exchange. -/
theorem trackConfig_letter (hI : I ^ k = ⊥) {T : Fin (n + n) → Fin (n + n) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I) (hε : 0 < ε)
    (hx : Injective x) (hxc : ∀ q, x q < c - ε * n) (l : Fin (n - 1) × Bool) (w : BraidWord n)
    {W : 𝔸} (h : IsPathTransport T Finset.univ (trackConfig x c ε (l :: w)) 0 1 W) :
    IsPathTransport T Finset.univ (exchangePath (restConfig x c ε)
      (rightStrand (BraidGroup.left l.1)) (rightStrand (BraidGroup.right l.1)) l.2) 0 1 W := by
  set a := rightStrand (BraidGroup.left l.1)
  set b := rightStrand (BraidGroup.right l.1)
  set E := exchangePath (restConfig x c ε) a b l.2
  set P := trackConfig x c ε (l :: w)
  have hab : a ≠ b := by simp [a, b, rightStrand, BraidGroup.left, BraidGroup.right, Fin.ext_iff]
  have hr := restConfig_injective hε hx hxc
  obtain ⟨W', hW'⟩ := exists_isPathTransport hI hT hmem
    (isDistinctPath_exchangePath (restConfig x c ε) a b l.2 hr hab 0 1) zero_le_one
  have hend : ∀ j t, t = 0 ∨ t = 1 → E j t = P j t := by
    rintro j t (rfl | rfl)
    · rw [show E j 0 = _ from exchangePath_zero _ a b l.2 j,
        show P j 0 = _ from trackConfig_of_nonpos _ le_rfl j]
    · rw [show E j 1 = _ from exchangePath_one _ a b l.2 j, show P j 1 = _ from
        trackConfig_cons l w le_rfl j, sub_self, trackConfig_of_nonpos _ le_rfl]
      congr 2
      induction j using Fin.addCases with
      | left i =>
        rw [show Fin.castAdd n i = leftStrand i from rfl, rightPerm_leftStrand,
          Equiv.swap_apply_of_ne_of_ne] <;>
          simp [a, b, leftStrand, rightStrand, Fin.ext_iff] <;> omega
      | right i =>
        rw [show Fin.natAdd n i = rightStrand i from rfl, rightPerm_rightStrand]
        exact ((show Injective (rightStrand (n := n)) from
          Fin.natAdd_injective _ _).map_swap _ _ i).symm
  suffices W' = W from this ▸ hW'
  have hw : ∀ z ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      (∀ j ∈ Finset.univ, ContDiffAt ℝ 2
        (fun z : ℝ × ℝ => (1 - z.1 : ℂ) * P j z.2 + (z.1 : ℂ) * E j z.2) z) ∧
      InjOn (fun j => (1 - z.1 : ℂ) * P j z.2 + (z.1 : ℂ) * E j z.2)
        (Finset.univ : Finset (Fin (n + n))) := by
    intro z hz
    have hf : ContDiffAt ℝ 2 (fun z : ℝ × ℝ => (z.1 : ℂ)) z :=
      (Complex.ofRealCLM.contDiff.comp contDiff_fst).contDiffAt
    refine ⟨fun j _ => ((contDiffAt_const.sub hf).mul
      (((contDiff_trackConfig _ j).of_le (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp z
        contDiffAt_snd)).add (hf.mul (((contDiff_exchangePath _ a b l.2 j).of_le
          (WithTop.coe_le_coe.2 le_top)).contDiffAt.comp z contDiffAt_snd)), ?_⟩
    by_cases h01 : z.2 = 0 ∨ z.2 = 1
    · intro i _ j _ hij
      simp only [hend _ _ h01, ← add_mul, sub_add_cancel, one_mul] at hij
      exact trackConfig_injective hε hx hxc _ _ hij
    have ht : z.2 ∈ Ioo (0 : ℝ) 1 := by
      obtain ⟨h0, h1⟩ := not_or.1 h01
      exact ⟨hz.2.1.lt_of_ne (Ne.symm h0), hz.2.2.lt_of_ne h1⟩
    obtain ⟨h, -, hpos, hPa, hPb, hPr⟩ := trackConfig_im (x := x) (c := c) hε l w hz.2
    obtain ⟨g, -, gpos, hEa, hEb⟩ := exchangePath_im (x := x) (c := c) hε l hz.2
    have hm : 0 < (1 - z.1) * h + z.1 * g := by
      rcases hz.1.1.eq_or_lt with e | e
      · rw [← e]; simpa using hpos ht
      · nlinarith [mul_pos e (gpos ht), mul_nonneg (sub_nonneg.2 hz.1.2) (hpos ht).le]
    set m := if l.2 then (1 - z.1) * h + z.1 * g else -((1 - z.1) * h + z.1 * g) with hm_def
    have hm0 : m ≠ 0 := by rw [hm_def]; split_ifs <;> linarith
    have hcases : ∀ j, (j = a ∧ ((1 - z.1 : ℂ) * P j z.2 + (z.1 : ℂ) * E j z.2).im = m) ∨
        (j = b ∧ ((1 - z.1 : ℂ) * P j z.2 + (z.1 : ℂ) * E j z.2).im = -m) ∨
        (j ≠ a ∧ j ≠ b ∧ (1 - z.1 : ℂ) * P j z.2 + (z.1 : ℂ) * E j z.2 = restConfig x c ε j) := by
      intro j
      by_cases h₁ : j = a
      · refine Or.inl ⟨h₁, ?_⟩
        subst h₁
        simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, P, E, a, b, hPa, hEa, hm_def]
        split_ifs <;> ring
      by_cases h₂ : j = b
      · refine Or.inr (Or.inl ⟨h₂, ?_⟩)
        subst h₂
        simp only [Complex.add_im, Complex.mul_im, Complex.sub_re, Complex.sub_im, Complex.one_re,
          Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, P, E, a, b, hPb, hEb, hm_def]
        split_ifs <;> ring
      · refine Or.inr (Or.inr ⟨h₁, h₂, ?_⟩)
        rw [show P j z.2 = _ from hPr j h₁ h₂,
          show E j z.2 = restConfig x c ε j by simp [E, exchangePath, h₁, h₂]]
        ring
    intro i _ j _ hij
    simp only at hij
    have him := congrArg Complex.im hij
    rcases hcases i with ⟨hi, ei⟩ | ⟨hi, ei⟩ | ⟨-, -, ei⟩ <;>
      rcases hcases j with ⟨hj, ej⟩ | ⟨hj, ej⟩ | ⟨-, -, ej⟩
    · rw [hi, hj]
    · rw [ei, ej] at him; exact absurd (by linarith) hm0
    · rw [ei, ej, Complex.ofReal_im] at him; exact absurd him hm0
    · rw [ei, ej] at him; exact absurd (by linarith) hm0
    · rw [hi, hj]
    · rw [ei, ej, Complex.ofReal_im] at him; exact absurd (by linarith) hm0
    · rw [ei, ej, Complex.ofReal_im] at him; exact absurd him.symm hm0
    · rw [ei, ej, Complex.ofReal_im] at him; exact absurd (by linarith) hm0
    · exact hr (Complex.ofReal_injective (ei.symm.trans (hij.trans ej)))
  refine IsPathTransport.homotopic hI hT hmem
    (w := fun j (z : ℝ × ℝ) => (1 - z.1 : ℂ) * P j z.2 + (z.1 : ℂ) * E j z.2) zero_le_one hw
    (fun j u => by simp only [hend j 0 (Or.inl rfl)]; push_cast; ring)
    (fun j u => by simp only [hend j 1 (Or.inr rfl)]; push_cast; ring) (W₀ := W) (W₁ := W') ?_ ?_
  · simpa using h
  · simpa using hW'

/-- The transport along the track of a word, from any time before it to any time after it, carries
the value of the solution of the bottom to that of the top times the product of the values of the
letters. -/
theorem trackConfig_apply (hI : I ^ k = ⊥) {T : Fin (n + n) → Fin (n + n) → 𝔸}
    (hT : IsInfinitesimalBraidFamily T) (hmem : ∀ a b, T a b ∈ I) (hε : 0 < ε)
    (hx : Injective x) (hxc : ∀ q, x q < c - ε * n)
    {G : Equiv.Perm (Fin n) → 𝔸} {V : Equiv.Perm (Fin n) → Fin (n - 1) × Bool → 𝔸}
    (hV : ∀ σ l W, IsPathTransport (permFamily σ T) Finset.univ (exchangePath (restConfig x c ε)
      (rightStrand (BraidGroup.left l.1)) (rightStrand (BraidGroup.right l.1)) l.2) 0 1 W →
        W * G σ = G (σ * letterPerm l) * V σ l)
    {val : Equiv.Perm (Fin n) → BraidWord n → 𝔸} (hnil : ∀ σ, val σ [] = 1)
    (hcons : ∀ σ l w, val σ (l :: w) = val (σ * letterPerm l) w * V σ l)
    (w : BraidWord n) :
    ∀ σ {p q : ℝ}, p ≤ 0 → (w.length : ℝ) ≤ q → ∀ {W : 𝔸},
      IsPathTransport (permFamily σ T) Finset.univ (trackConfig x c ε w) p q W →
        W * G σ = G (σ * BraidGroup.toPerm (BraidGroup.ofWord w)) * val σ w := by
  induction w with
  | nil =>
    intro σ p q hp hq W hW
    have e : trackConfig x c ε ([] : BraidWord n) = fun a _ => ((restConfig x c ε a : ℝ) : ℂ) :=
      funext₂ fun a t => by
        rcases le_total t 0 with ht | ht
        · exact trackConfig_of_nonpos _ ht a
        induction a using Fin.addCases with
        | left i => simp only [trackConfig, restConfig, Fin.addCases_left]
        | right i =>
          simp only [trackConfig, restConfig, Fin.addCases_right,
            (BraidWord.track ([] : BraidWord n)).after i t (by simpa [BraidWord.track] using ht)]
          simp [StrandSystem.base, BraidWord.track]
    rw [e] at hW
    have := hW.unique (isPathTransport_const _ _ _) hI (fun _ _ => hmem _ _)
      (hp.trans (by simpa using hq))
    simp [hnil, ← this]
  | cons l w ih =>
    intro σ p q hp hq W hW
    have hq1 : (1 : ℝ) + w.length ≤ q := by simpa [add_comm] using hq
    have hT' := isInfinitesimalBraidFamily_permFamily hT σ
    have hm' : ∀ a b, permFamily σ T a b ∈ I := fun _ _ => hmem _ _
    have hd := fun u v => isDistinctPath_trackConfig hε hx hxc (l :: w) u v
    have hq0 : (0 : ℝ) ≤ q := by
      linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]
    obtain ⟨W₀, hW₀⟩ := exists_isPathTransport hI hT' hm' (hd p 0) hp
    obtain ⟨W₁, hW₁⟩ := exists_isPathTransport hI hT' hm' (hd 0 1) zero_le_one
    obtain ⟨W₂, hW₂⟩ := exists_isPathTransport hI hT' hm' (hd 1 q)
      (by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)])
    have h12 := hW₁.trans hW₂ hI hT' hm' (hd 0 q) zero_le_one
      (by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)])
    have hall := hW.unique (hW₀.trans h12 hI hT' hm' (hd p q) hp hq0) hI hm' (hp.trans hq0)
    have hW₀1 : W₀ = 1 := by
      rcases hp.eq_or_lt with rfl | hp'
      · exact hW₀.refl_iff
      refine (isPathTransport_const (fun a => ((restConfig x c ε a : ℝ) : ℂ)) p 0).unique
        (hW₀.congr hp' (fun t _ a _ => ⟨(contDiff_trackConfig _ a).differentiable (by simp) t,
          differentiableAt_const _⟩) fun t ht a => (trackConfig_of_nonpos _ ht.2 a).symm) hI hm' hp
    have hl := hV σ l W₁ (trackConfig_letter hI hT' hm' hε hx hxc l w hW₁)
    -- the rest of the word, with the strands renamed and the time moved back
    set s := letterPerm l
    obtain ⟨R, hR⟩ := exists_isPathTransport hI
      (isInfinitesimalBraidFamily_permFamily hT (σ * s)) (fun _ _ => hmem _ _)
      (isDistinctPath_trackConfig hε hx hxc w 0 (q - 1))
      (by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)])
    have hrest := ih (σ * s) le_rfl (by linarith) hR
    have hRW : R = W₂ := by
      have h₁ := hR.relabel (rightPerm s)
      have e : (fun a b => permFamily (σ * s) T (rightPerm s a) (rightPerm s b)) =
          permFamily σ T := funext₂ fun a b => by
        change permFamily s (permFamily (σ * s) T) a b = _
        rw [permFamily_mul, mul_assoc, Equiv.swap_mul_self, mul_one]
      rw [e] at h₁
      have hd' : IsDistinctPath Finset.univ
          (fun a => trackConfig x c ε w (rightPerm s a)) 0 (q - 1) := fun t ht =>
        ⟨fun a _ => (isDistinctPath_trackConfig hε hx hxc w 0 (q - 1) t ht).1 _ (Finset.mem_univ _),
          ((trackConfig_injective hε hx hxc w t).comp (rightPerm s).injective).injOn⟩
      have h₂ := h₁.comp hI hT' hm' hd' (φ := fun t => t - 1) (φ' := fun _ => 1) (p' := 1) (q' := q)
        (by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)])
        (fun t _ => (hasDerivAt_id' t).sub_const 1)
        (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) (sub_self 1) rfl
      rcases (show (1 : ℝ) ≤ q by linarith [(Nat.cast_nonneg w.length : (0 : ℝ) ≤ w.length)]
        ).eq_or_lt with rfl | hq'
      · rw [h₂.refl_iff, hW₂.refl_iff]
      exact hW₂.unique (h₂.congr hq' (fun t _ a _ =>
        ⟨((contDiff_trackConfig _ _).differentiable (by simp) _).comp t
          (differentiableAt_id.sub_const 1),
        (contDiff_trackConfig _ a).differentiable (by simp) t⟩)
        fun t ht a => trackConfig_cons l w ht.1 a) hI hm' hq'.le
    rw [show W = W₂ * W₁ by rw [← hall, hW₀1, mul_one], mul_assoc, hl, ← mul_assoc, ← hRW, hrest,
      hcons, mul_assoc]
    congr 2
    rw [mul_assoc, BraidGroup.ofWord_cons, map_mul]
    congr 1
    cases l.2 <;> simp [BraidGroup.toPerm_σ, s]

end Canon.Kontsevich.ClosedBraid
