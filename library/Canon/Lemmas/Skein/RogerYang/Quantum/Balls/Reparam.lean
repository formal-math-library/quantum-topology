/-
Paths of changes of parameters from the identity to prescribed germs at two ends.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.PunctureEnds
import Canon.Lemmas.Skein.RogerYang.Classical.RectStrip

/-!
# Paths of changes of parameters

A change of parameters of the rectangle which keeps the end `t = 0` has, at a slow enough speed,
its germ at this end, read at any small enough speed, at the time `1` of a path of changes of
parameters which starts at the identity and moves nothing away from the end.  So do two such
germs at two ends of the rectangles of a link at once, read at one speed.

## Main statements

* `Skein.IsRectReparam.isEndEmbedding`, `Skein.IsRectReparam.exists_path_germ`.
* `Skein.RogerYang.exists_path_germs`: the path for two ends.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter
open Skein.RibbonSurgery

noncomputable section

namespace Skein

/-- A change of parameters read with the transversals reversed is one. -/
theorem IsRectReparam.mirror {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectReparam Ψ) :
    IsRectReparam fun p => ((Ψ (p.1, -p.2)).1, -(Ψ (p.1, -p.2)).2) := by
  set M : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hMM : ∀ p, M (M p) = p := fun p => by simp [M]
  have hM : ∀ {p}, p ∈ bandRect → M p ∈ bandRect := fun {p} hp =>
    ⟨hp.1, by simp [M]; linarith [hp.2.2], by simp [M]; linarith [hp.2.1]⟩
  have he : (fun p => ((Ψ (p.1, -p.2)).1, -(Ψ (p.1, -p.2)).2)) = M ∘ Ψ ∘ M := by
    funext p
    simp [M]
  rw [he]
  have hMd : ∀ p : ℝ × ℝ, HasFDerivWithinAt M M bandRect p := fun p => M.hasFDerivAt.hasFDerivWithinAt
  refine ⟨M.contDiff.comp_contDiffOn (hΨ.contDiffOn.comp M.contDiff.contDiffOn fun p => hM),
    fun p hp => hM (hΨ.mapsTo (hM hp)),
    fun p hp q hq e => by
      simpa [hMM] using congrArg M (hΨ.injOn (hM hp) (hM hq)
        ((LeftInverse.injective hMM) e)),
    fun q hq => ?_, fun p hp => ?_, fun p hp => by simpa [M] using hΨ.end_iff _ (hM hp),
    fun t ht s hs => ?_, fun t ht s hs s' hs' hlt => ?_⟩
  · obtain ⟨p, hp, e⟩ := hΨ.surjOn (hM hq)
    exact ⟨M p, hM hp, by simp [hMM, e]⟩
  · have hd : HasFDerivWithinAt (M ∘ Ψ ∘ M)
        (M.comp ((fderivWithin ℝ Ψ bandRect (M p)).comp M)) bandRect p :=
      M.hasFDerivAt.comp_hasFDerivWithinAt p
        ((hΨ.hasFDerivWithinAt (hM hp)).comp p (hMd p) fun q => hM)
    rw [hd.fderivWithin (uniqueDiffOn_rect p hp)]
    exact (LeftInverse.injective hMM).comp ((hΨ.injective_fderivWithin _ (hM hp)).comp
      (LeftInverse.injective hMM))
  · have h1 := hΨ.end_fst t ht (-s) ⟨by linarith [hs.2], by linarith [hs.1]⟩
    simpa [M] using h1
  · have := hΨ.strictMonoOn t ht (show -s' ∈ Icc (-1 : ℝ) 1 from
      ⟨by linarith [hs'.2], by linarith [hs'.1]⟩)
      ⟨by linarith [hs.2], by linarith [hs.1]⟩ (neg_lt_neg hlt)
    simpa [M] using this

/-- A change of parameters keeps both long sides. -/
theorem IsRectReparam.snd_apply_side {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectReparam Ψ) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : (Ψ (t, -1)).2 = -1 ∧ (Ψ (t, 1)).2 = 1 :=
  ⟨by simpa [neg_eq_iff_eq_neg] using hΨ.mirror.snd_apply_top ht, hΨ.snd_apply_top ht⟩

/-- A change of parameters which keeps the end `t = 0` is an embedding at this end. -/
theorem IsRectReparam.isEndEmbedding {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectReparam Ψ)
    (h₀ : (Ψ (0, 0)).1 = 0) : IsEndEmbedding Ψ :=
  ⟨hΨ.contDiffOn, hΨ.mapsTo, hΨ.injOn, hΨ.injective_fderivWithin,
    fun _ hs => hΨ.fst_apply_of_keep h₀ (Or.inl rfl) hs, fun _ hx => hΨ.snd_apply_side hx⟩

/-- A path of changes of the first parameter from the identity to the division of the speed near
`0` by a given factor, which fixes the times after `1 / 4`. -/
theorem exists_slowPath {ν : ℝ} (hν : ν ∈ Ioc (0 : ℝ) 1) :
    ∃ T : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (uncurry T) ∧
      (∀ u, IsRectReparam fun p => (T u p.1, p.2)) ∧ (∀ t, T 0 t = t) ∧
      (∀ t, t ≤ 1 / 8 → T 1 t = ν * t) ∧ (∀ u t, 1 / 4 ≤ t → T u t = t) ∧
      ∀ u t, t ≤ 1 / 4 → T u t ≤ 1 / 4 := by
  set τ := Real.smoothTransition
  set β : ℝ → ℝ := fun t => τ ((1 / 4 - t) * 8) with hβ
  set T : ℝ → ℝ → ℝ := fun u t => t - (1 - ν) * τ u * (t * β t) with hT
  have hβc : ContDiff ℝ ∞ β := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hTc : ContDiff ℝ ∞ (uncurry T) :=
    contDiff_snd.sub ((contDiff_const.mul (Real.smoothTransition.contDiff.comp contDiff_fst)).mul
      (contDiff_snd.mul (hβc.comp contDiff_snd)))
  have hfix : ∀ u t, 1 / 4 ≤ t → T u t = t := fun u t ht => by
    simp only [T, β, τ, Real.smoothTransition.zero_of_nonpos
      (show (1 / 4 - t) * 8 ≤ 0 by linarith)]
    ring
  have hd : ∀ u t, 0 ≤ t → 0 < deriv (T u) t := fun u t ht => by
    have hb := (hβc.differentiable (by simp) t).hasDerivAt
    have hh : HasDerivAt (T u) (1 - (1 - ν) * τ u * (1 * β t + t * deriv β t)) t :=
      (hasDerivAt_id t).sub (((hasDerivAt_id t).mul hb).const_mul ((1 - ν) * τ u))
    rw [hh.deriv]
    have hanti : deriv β t ≤ 0 := Antitone.deriv_nonpos fun x y hxy =>
      Real.smoothTransition.monotone (by linarith)
    have h1 : 1 * β t + t * deriv β t ≤ 1 := by
      have := Real.smoothTransition.le_one ((1 / 4 - t) * 8)
      have e : β t = τ ((1 / 4 - t) * 8) := rfl
      nlinarith [mul_nonpos_of_nonneg_of_nonpos ht hanti]
    have h2 : (1 - ν) * τ u ∈ Icc (0 : ℝ) (1 - ν) := by
      have h0 := Real.smoothTransition.nonneg u
      have h1 := Real.smoothTransition.le_one u
      constructor <;> nlinarith [hν.2]
    nlinarith [mul_le_mul_of_nonneg_left h1 h2.1, h2.2, hν.1]
  have hmono : ∀ u, StrictMonoOn (T u) (Ici 0) := fun u =>
    strictMonoOn_of_deriv_pos (convex_Ici 0)
      (hTc.comp (contDiff_const.prodMk contDiff_id)).continuous.continuousOn
      fun t ht => hd u t (interior_subset ht)
  have hle : ∀ u t, t ≤ 1 / 4 → T u t ≤ 1 / 4 := fun u t ht => by
    rcases le_total 0 t with h0 | h0
    · exact hfix u (1 / 4) le_rfl ▸ (hmono u).monotoneOn h0 (by norm_num [mem_Ici]) ht
    · have hβ0 := Real.smoothTransition.nonneg ((1 / 4 - t) * 8)
      have hβ1 := Real.smoothTransition.le_one ((1 / 4 - t) * 8)
      have hτ1 : (1 - ν) * τ u * β t ≤ 1 := by
        have := mul_le_one₀ (Real.smoothTransition.le_one u) hβ0 hβ1
        nlinarith [hν.1, hν.2, mul_nonneg (Real.smoothTransition.nonneg u) hβ0]
      simp only [T]
      nlinarith
  refine ⟨T, hTc, fun u => ?_, fun t => by simp [T, τ], fun t ht => ?_, hfix, hle⟩
  · have hsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => (T u p.1, p.2)) bandRect :=
      (((hTc.comp (contDiff_const.prodMk contDiff_id)).comp contDiff_fst).prodMk
        contDiff_snd).contDiffOn
    have hF : ∀ p ∈ bandRect, HasFDerivWithinAt (fun q : ℝ × ℝ => (T u q.1, q.2))
        ((deriv (T u) p.1 • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
          (ContinuousLinearMap.snd ℝ ℝ ℝ)) bandRect p := fun p hp =>
      ((((hTc.comp (contDiff_const.prodMk contDiff_id)).differentiable
        (by simp) p.1).hasDerivAt.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.1) p
          hasFDerivAt_fst).prodMk hasFDerivAt_snd).hasFDerivWithinAt
    refine isRectReparam_of_sides hsm hF (fun p hp => ?_) (fun p hp => ?_) (fun t _ => ?_)
      (fun t _ => ?_) fun x _ => ⟨rfl, rfl⟩
    · intro x y e
      have e1 := congrArg Prod.fst e
      have e2 := congrArg Prod.snd e
      simp [(hd u p.1 hp.1.1).ne'] at e1 e2
      exact Prod.ext e1 e2
    · simpa using hd u p.1 hp.1.1
    · simp [T]
    · simpa using hfix u 1 (by norm_num)
  · simp only [T, τ, β, Real.smoothTransition.one, Real.smoothTransition.one_of_one_le
      (show 1 ≤ (1 / 4 - t) * 8 by linarith)]
    ring

/-- **A path to a germ.**  A path of changes of parameters leads from the identity to the germ of
`Ψ` at the end, read at a slow speed, and moves only the points at distance less than `1 / 4` from
the end, keeping them there. -/
theorem IsRectReparam.exists_path_germ {Ψ : ℝ × ℝ → ℝ × ℝ} (hΨ : IsRectReparam Ψ)
    (h₀ : (Ψ (0, 0)).1 = 0) :
    ∃ μ : ℝ, μ ∈ Ioc (0 : ℝ) 1 ∧ ∀ ν ∈ Ioc 0 μ, ∃ R : ℝ → ℝ × ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ (uncurry R) (univ ×ˢ bandRect) ∧ (∀ u, IsRectReparam (R u)) ∧
      (∀ p, R 0 p = p) ∧ (∀ p ∈ bandRect, p.1 ≤ 1 / 16 → R 1 p = Ψ (ν * p.1, p.2)) ∧
      (∀ u, ∀ p ∈ bandRect, 1 / 4 ≤ p.1 → R u p = p) ∧
      ∀ u, ∀ p ∈ bandRect, p.1 ≤ 1 / 4 → (R u p).1 ≤ 1 / 4 := by
  obtain ⟨F, μ, hμ, hF, hgerm, hfix, hdet⟩ :=
    exists_isRectReparam_blend (hΨ.isEndEmbedding h₀) (δ := 1 / 4) ⟨by norm_num, by norm_num⟩
  set τ := Real.smoothTransition
  let R : ℝ → ℝ × ℝ → ℝ × ℝ := fun u p => p + τ u • (F p - p)
  have hfix' : ∀ u, ∀ p ∈ bandRect, 1 / 4 ≤ p.1 → R u p = p := fun u p hp h => by
    simp [R, hfix p hp h]
  have hd : ∀ u, ∀ p ∈ bandRect, HasFDerivWithinAt (R u)
      (ContinuousLinearMap.id ℝ (ℝ × ℝ) +
        τ u • (fderivWithin ℝ F bandRect p - ContinuousLinearMap.id ℝ (ℝ × ℝ))) bandRect p :=
    fun u p hp => (hasFDerivWithinAt_id p _).add
      (((hF.hasFDerivWithinAt hp).sub (hasFDerivWithinAt_id p _)).const_smul (τ u))
  have hτ : ∀ u, τ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hpos : ∀ u, ∀ p ∈ bandRect, 0 < ((ContinuousLinearMap.id ℝ (ℝ × ℝ) +
      τ u • (fderivWithin ℝ F bandRect p - ContinuousLinearMap.id ℝ (ℝ × ℝ))) (1, 0)).1 :=
    fun u p hp => by
      obtain ⟨ha, -, -⟩ := hdet p hp
      simp
      nlinarith [(hτ u).1, (hτ u).2, mul_nonneg (hτ u).1 ha.le]
  have hR : ∀ u, IsRectReparam (R u) := fun u => by
    have hsm : ContDiffOn ℝ ∞ (R u) bandRect :=
      contDiffOn_id.add ((hF.contDiffOn.sub contDiffOn_id).const_smul (τ u))
    refine isRectReparam_of_sides hsm (hd u) (fun p hp => injective_of_det_ne_zero (ne_of_gt ?_))
      (hpos u) (fun t ht => ?_) (fun t ht => ?_) fun x hx => ?_
    · obtain ⟨ha, hd', hD⟩ := hdet p hp
      obtain ⟨h0, h1⟩ := hτ u
      simp
      rcases eq_or_ne (τ u) 1 with e | e
      · rw [e]; ring_nf; ring_nf at hD; linarith
      · have h1' : 0 < 1 - τ u := sub_pos.2 (lt_of_le_of_ne h1 e)
        nlinarith [mul_pos h1' h1', mul_nonneg (mul_nonneg h0 h1'.le) (add_nonneg ha.le hd'.le),
          mul_nonneg (mul_nonneg h0 h0) hD.le]
    · have e : F (0, t) = Ψ (0, t) := by
        simpa using hgerm (0, t) ⟨⟨le_rfl, zero_le_one⟩, ht⟩ (by norm_num)
      simp [R, e, hΨ.fst_apply_of_keep h₀ (Or.inl rfl) ht]
    · simp [hfix' u (1, t) ⟨⟨zero_le_one, le_rfl⟩, ht⟩ (by norm_num)]
    · obtain ⟨e1, e2⟩ := hF.snd_apply_side hx
      constructor <;> simp [R, e1, e2]
  suffices hμR : ContDiffOn ℝ ∞ (uncurry R) (univ ×ˢ bandRect) ∧
      (∀ p ∈ bandRect, p.1 ≤ 1 / 16 → R 1 p = Ψ (μ * p.1, p.2)) ∧
      ∀ u, ∀ p ∈ bandRect, p.1 ≤ 1 / 4 → (R u p).1 ≤ 1 / 4 by
    obtain ⟨hRc, hRg, hRle⟩ := hμR
    refine ⟨μ, hμ, fun ν hν => ?_⟩
    obtain ⟨T, hTc, hT, hT0, hT1, hTfix, hTle⟩ :=
      exists_slowPath (ν := ν / μ) ⟨div_pos hν.1 hμ.1, (div_le_one hμ.1).2 hν.2⟩
    refine ⟨fun u => R u ∘ fun p => (T u p.1, p.2), ?_,
      fun u => RogerYang.isRectReparam_comp (hR u) (hT u), fun p => by simp [hT0, R, τ],
      fun p hp h => ?_, fun u p hp h => ?_,
      fun u p hp h => hRle u _ ((hT u).mapsTo hp) (hTle u _ h)⟩
    · exact hRc.comp (contDiff_fst.prodMk ((hTc.comp (contDiff_fst.prodMk
        (contDiff_fst.comp contDiff_snd))).prodMk (contDiff_snd.comp contDiff_snd))).contDiffOn
        fun q hq => ⟨trivial, (hT q.1).mapsTo hq.2⟩
    · have hm := (hT 1).mapsTo hp
      have e := hT1 p.1 (by linarith)
      simp only [comp_apply, e] at hm ⊢
      rw [hRg _ hm (le_trans (mul_le_of_le_one_left hp.1.1 ((div_le_one hμ.1).2 hν.2)) h)]
      congr 2
      field_simp [hμ.1.ne']
    · simp only [comp_apply, hTfix u p.1 h]
      exact hfix' u p hp h
  refine ⟨?_, fun p hp h => ?_, fun u p hp h => ?_⟩
  · exact contDiffOn_snd.add (((Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn).smul
      ((hF.contDiffOn.comp contDiffOn_snd fun q hq => hq.2).sub contDiffOn_snd))
  · simp [R, τ, hgerm p hp (by linarith)]
  · have hmem : ∀ x ∈ Icc (0 : ℝ) 1, ((x, p.2) : ℝ × ℝ) ∈ bandRect := fun x hx => ⟨hx, hp.2⟩
    have hmono : MonotoneOn (fun x => (R u (x, p.2)).1) (Icc 0 1) := by
      refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc 0 1)
        (f' := fun x => ((ContinuousLinearMap.id ℝ (ℝ × ℝ) + τ u •
          (fderivWithin ℝ F bandRect (x, p.2) - ContinuousLinearMap.id ℝ (ℝ × ℝ))) (1, 0)).1)
        (continuous_fst.comp_continuousOn ((hR u).contDiffOn.continuousOn.comp (by fun_prop) hmem))
        (fun x hx => ?_) fun x hx => (hpos u _ (hmem x (interior_subset hx))).le
      exact hasFDerivAt_fst.comp_hasDerivWithinAt x ((hd u _ (hmem x (interior_subset hx))).comp_hasDerivWithinAt
        x ((hasDerivAt_id x).prodMk (hasDerivAt_const x p.2)).hasDerivWithinAt
        fun y hy => hmem y (interior_subset hy))
    have := hmono hp.1 (show (1 / 4 : ℝ) ∈ Icc (0 : ℝ) 1 by norm_num) h
    simp only [hfix' u (1 / 4, p.2) (hmem _ (by norm_num)) le_rfl] at this
    exact this

namespace RogerYang

open Straighten

/-- The path `P` moved to the end `e`. -/
def endPath (e : Bool) (P : ℝ → ℝ × ℝ → ℝ × ℝ) (u : ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  endFlip e (P u (endFlip e p))

/-- **Paths to two germs.**  Changes of parameters of all rectangles lead from the identity to
two germs at two different ends, read at one slow speed. -/
theorem exists_path_germs {m : ℕ} {j₁ j₂ : Fin m} {e₁ e₂ : Bool} (hne : j₁ ≠ j₂ ∨ e₁ ≠ e₂)
    {Ψ₁ Ψ₂ : ℝ × ℝ → ℝ × ℝ} (hΨ₁ : IsRectReparam Ψ₁) (h₁ : (Ψ₁ (0, 0)).1 = 0)
    (hΨ₂ : IsRectReparam Ψ₂) (h₂ : (Ψ₂ (0, 0)).1 = 0) :
    ∃ (R : ℝ → Fin m → ℝ × ℝ → ℝ × ℝ) (μ : ℝ), μ ∈ Ioc (0 : ℝ) 1 ∧
      (∀ j, ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => R q.1 j q.2) (univ ×ˢ bandRect)) ∧
      (∀ u j, IsRectReparam (R u j)) ∧ (∀ j p, R 0 j p = p) ∧
      (∀ p ∈ bandRect, p.1 ≤ 1 / 16 →
        R 1 j₁ (endFlip e₁ p) = endFlip e₁ (Ψ₁ (μ * p.1, p.2))) ∧
      ∀ p ∈ bandRect, p.1 ≤ 1 / 16 →
        R 1 j₂ (endFlip e₂ p) = endFlip e₂ (Ψ₂ (μ * p.1, p.2)) := by
  obtain ⟨μ₁, hμ₁, hP₁⟩ := hΨ₁.exists_path_germ h₁
  obtain ⟨μ₂, hμ₂, hP₂⟩ := hΨ₂.exists_path_germ h₂
  set μ := min μ₁ μ₂
  have hμ : 0 < μ := lt_min hμ₁.1 hμ₂.1
  obtain ⟨P₁, hs₁, hr₁, h0₁, hg₁, hf₁, hn₁⟩ := hP₁ μ ⟨hμ, min_le_left _ _⟩
  obtain ⟨P₂, hs₂, hr₂, h0₂, hg₂, hf₂, hn₂⟩ := hP₂ μ ⟨hμ, min_le_right _ _⟩
  have hsm : ∀ (P : ℝ → ℝ × ℝ → ℝ × ℝ) (e : Bool), ContDiffOn ℝ ∞ (uncurry P) (univ ×ˢ bandRect) →
      ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => endPath e P q.1 q.2) (univ ×ˢ bandRect) :=
    fun P e hP => (contDiff_endFlip e).comp_contDiffOn (hP.comp
      (contDiff_fst.prodMk ((contDiff_endFlip e).comp contDiff_snd)).contDiffOn
      fun q hq => ⟨trivial, mapsTo_endFlip e hq.2⟩)
  have hrp : ∀ (P : ℝ → ℝ × ℝ → ℝ × ℝ) (e : Bool), (∀ u, IsRectReparam (P u)) → ∀ u,
      IsRectReparam (endPath e P u) := fun P e hP u =>
    isRectReparam_comp (isRectReparam_endFlip e)
      (isRectReparam_comp (hP u) (isRectReparam_endFlip e))
  let Q₁ : ℝ → Fin m → ℝ × ℝ → ℝ × ℝ := fun u j => if j = j₁ then endPath e₁ P₁ u else id
  let Q₂ : ℝ → Fin m → ℝ × ℝ → ℝ × ℝ := fun u j => if j = j₂ then endPath e₂ P₂ u else id
  have hid : IsRectReparam (id : ℝ × ℝ → ℝ × ℝ) := isRectReparam_endFlip false
  have hQ₁ : ∀ u j, IsRectReparam (Q₁ u j) := fun u j => by
    simp only [Q₁]; split_ifs
    exacts [hrp P₁ e₁ hr₁ u, hid]
  have hQ₂ : ∀ u j, IsRectReparam (Q₂ u j) := fun u j => by
    simp only [Q₂]; split_ifs
    exacts [hrp P₂ e₂ hr₂ u, hid]
  have hflip : ∀ {e e' : Bool}, e ≠ e' → ∀ p : ℝ × ℝ, (endFlip e (endFlip e' p)).1 = 1 - p.1 :=
    fun {e e'} h p => by cases e <;> cases e' <;> simp [endFlip] at h ⊢
  refine ⟨fun u j => Q₁ u j ∘ Q₂ u j, μ, ⟨hμ, (min_le_left _ _).trans hμ₁.2⟩, fun j => ?_,
    fun u j => isRectReparam_comp (hQ₁ u j) (hQ₂ u j), fun j p => ?_, fun p hp h => ?_,
    fun p hp h => ?_⟩
  · have e₁' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Q₁ q.1 j q.2) (univ ×ˢ bandRect) := by
      by_cases hj : j = j₁
      · simpa [Q₁, hj] using hsm P₁ e₁ hs₁
      · simp [Q₁, hj]; exact contDiffOn_snd
    have e₂' : ContDiffOn ℝ ∞ (fun q : ℝ × ℝ × ℝ => Q₂ q.1 j q.2) (univ ×ˢ bandRect) := by
      by_cases hj : j = j₂
      · simpa [Q₂, hj] using hsm P₂ e₂ hs₂
      · simp [Q₂, hj]; exact contDiffOn_snd
    exact e₁'.comp (contDiffOn_fst.prodMk e₂') fun q hq => ⟨trivial, (hQ₂ q.1 j).mapsTo hq.2⟩
  · simp only [Q₁, Q₂, comp_apply]
    split_ifs <;> simp [endPath, h0₁, h0₂, endFlip_endFlip]
  · have hinner : Q₂ 1 j₁ (endFlip e₁ p) = endFlip e₁ p := by
      simp only [Q₂]
      split_ifs with hj
      · rw [endPath, hf₂ 1 _ (mapsTo_endFlip _ (mapsTo_endFlip _ hp))
          (by rw [hflip ((hne.resolve_left (not_not.2 hj)).symm)]; linarith), endFlip_endFlip]
      · rfl
    simp only [comp_apply]
    rw [hinner]
    simp [Q₁, endPath, endFlip_endFlip, hg₁ p hp h]
  · have hinner : Q₂ 1 j₂ (endFlip e₂ p) = endFlip e₂ (P₂ 1 p) := by
      simp [Q₂, endPath, endFlip_endFlip]
    simp only [comp_apply]
    rw [hinner, ← hg₂ p hp h]
    simp only [Q₁]
    split_ifs with hj
    · rw [endPath, hf₁ 1 _ (mapsTo_endFlip _ (mapsTo_endFlip _ ((hr₂ 1).mapsTo hp)))
        (by rw [hflip (hne.resolve_left (not_not.2 hj.symm))]
            linarith [hn₂ 1 p hp (by linarith)]), endFlip_endFlip]
    · rfl

end RogerYang

end Skein
