/-
A parametrisation of a boundary tangle whose rectangles are reparametrised crosswise, so that
the middle points of the ends are prescribed points of the ends.
-/
import Canon.Lemmas.Skein.TangleEnds
import Canon.Lemmas.Skein.Wall.ArcReparam

/-!
# Rectangles of a boundary tangle reparametrised crosswise

The middle point `a j (t, 0)` of an end of a rectangle of a parametrisation of a boundary tangle
is a point of the end which depends on the parametrisation, not only on the tangle.  Here the
rectangles are read in other crosswise parameters: for every end `(j, e)` a parameter
`s j e ∈ (-1, 1)` is given, and the rectangle `a j` is composed with the map
`(t, x) ↦ (t, (x + u t) / (1 + u t * x))`, where `u t = (1 - t) * s j false + t * s j true`.
For every `t` this is an increasing diffeomorphism of `[-1, 1]` which sends `0` to `u t`.  The
result is a parametrisation of the same boundary tangle, with the same ends, whose ends have the
points `a j (t, s j e)` as middle points.

## Main statement

* `Skein.IsTangleParam.exists_comp_crosswise`: a tangle param with prescribed middle points of
  the ends.
-/

open Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  {X : Set S} {n m : ℕ} {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}

/-- **A tangle param with prescribed middle points of the ends.**  For every choice of a point
in the relative interior of each end of the rectangles of a parametrisation of a boundary
tangle, given by its crosswise parameter `s j e ∈ (-1, 1)`, there is a parametrisation of the
same boundary tangle, with the same ends, in which these points are the middle points of the
ends. -/
theorem IsTangleParam.exists_comp_crosswise (hp : IsTangleParam I X c a) (s : Fin m → Bool → ℝ)
    (hs : ∀ j e, s j e ∈ Ioo (-1 : ℝ) 1) :
    ∃ a' : Fin m → ℝ × ℝ → S × ℝ, IsTangleParam I X c a' ∧
      bandSystemSet c a' = bandSystemSet c a ∧
      (∀ {L : Type*} (σ : Fin m → Bool → L), bandEnds a' σ = bandEnds a σ) ∧
      ∀ j e, a' j (endParam e, 0) = a j (endParam e, s j e) := by
  obtain ⟨u, hu⟩ : ∃ u : Fin m → ℝ → ℝ, ∀ j t, u j t = (1 - t) * s j false + t * s j true :=
    ⟨_, fun _ _ => rfl⟩
  -- the shift `u j t` stays in `(-1, 1)`
  have hu1 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, u j t < 1 := by
    intro j t ht
    rw [hu]
    have h0 := (hs j false).2
    have h1 := (hs j true).2
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 h0).le, mul_pos h (sub_pos.2 h1)]
  have hu2 : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, -1 < u j t := by
    intro j t ht
    rw [hu]
    have h0 := (hs j false).1
    have h1 := (hs j true).1
    rcases eq_or_lt_of_le ht.1 with rfl | h
    · linarith
    · nlinarith [mul_nonneg (sub_nonneg.2 ht.2) (sub_pos.2 h0).le, mul_pos h (sub_pos.2 h1)]
  have hden : ∀ v x : ℝ, -1 < v → v < 1 → x ∈ Icc (-1 : ℝ) 1 → 0 < 1 + v * x := by
    intro v x hv hv' hx
    rcases le_total x 0 with h | h
    · nlinarith [mul_nonneg (sub_pos.2 hv').le (neg_nonneg.2 h), hx.1]
    · nlinarith [mul_nonneg (sub_pos.2 hv).le h, hx.2]
  have hmem : ∀ v x : ℝ, -1 < v → v < 1 → x ∈ Icc (-1 : ℝ) 1 →
      (x + v) / (1 + v * x) ∈ Icc (-1 : ℝ) 1 := by
    intro v x hv hv' hx
    have hd := hden v x hv hv' hx
    refine ⟨(le_div_iff₀ hd).2 ?_, (div_le_iff₀ hd).2 ?_⟩
    · nlinarith [mul_nonneg (sub_nonneg.2 hx.1) (sub_pos.2 hv).le]
    · nlinarith [mul_nonneg (sub_nonneg.2 hx.2) (sub_pos.2 hv').le]
  -- the crosswise shift by `-v` inverts the crosswise shift by `v`
  have hinv : ∀ v x : ℝ, -1 < v → v < 1 → x ∈ Icc (-1 : ℝ) 1 →
      ((x + v) / (1 + v * x) + -v) / (1 + -v * ((x + v) / (1 + v * x))) = x := by
    intro v x hv hv' hx
    have hd := hden v x hv hv' hx
    have hd' := hden (-v) _ (by linarith) (by linarith) (hmem v x hv hv' hx)
    have hy : (x + v) / (1 + v * x) * (1 + v * x) = x + v := div_mul_cancel₀ _ hd.ne'
    rw [div_eq_iff hd'.ne']
    have h3 : (1 + v * x) * ((x + v) / (1 + v * x) + -v - x * (1 + -v * ((x + v) / (1 + v * x))))
        = 0 := by
      linear_combination (1 + v * x) * hy
    have h4 := (mul_eq_zero.1 h3).resolve_left hd.ne'
    linarith
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : Fin m → ℝ × ℝ → ℝ × ℝ,
      ∀ j p, Θ j p = (p.1, (p.2 + u j p.1) / (1 + u j p.1 * p.2)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨Ψ, hΨ⟩ : ∃ Ψ : Fin m → ℝ × ℝ → ℝ × ℝ,
      ∀ j p, Ψ j p = (p.1, (p.2 + -u j p.1) / (1 + -u j p.1 * p.2)) := ⟨_, fun _ _ => rfl⟩
  have husm : ∀ j, ContDiff ℝ ∞ fun p : ℝ × ℝ => u j p.1 := by
    intro j
    have : (fun p : ℝ × ℝ => u j p.1) =
        fun p : ℝ × ℝ => (1 - p.1) * s j false + p.1 * s j true := funext fun p => hu j p.1
    rw [this]
    fun_prop
  have hΘsm : ∀ j, ContDiffOn ℝ ∞ (Θ j) bandRect := by
    intro j
    have : Θ j = fun p : ℝ × ℝ => (p.1, (p.2 + u j p.1) / (1 + u j p.1 * p.2)) :=
      funext fun p => hΘ j p
    rw [this]
    refine contDiff_fst.contDiffOn.prodMk (ContDiffOn.div ?_ ?_ fun p hp => ?_)
    · exact (contDiff_snd.add (husm j)).contDiffOn
    · exact (contDiff_const.add ((husm j).mul contDiff_snd)).contDiffOn
    · exact (hden _ _ (hu2 j _ hp.1) (hu1 j _ hp.1) hp.2).ne'
  have hΨsm : ∀ j, ContDiffOn ℝ ∞ (Ψ j) bandRect := by
    intro j
    have : Ψ j = fun p : ℝ × ℝ => (p.1, (p.2 + -u j p.1) / (1 + -u j p.1 * p.2)) :=
      funext fun p => hΨ j p
    rw [this]
    refine contDiff_fst.contDiffOn.prodMk (ContDiffOn.div ?_ ?_ fun p hp => ?_)
    · exact (contDiff_snd.add (husm j).neg).contDiffOn
    · exact (contDiff_const.add ((husm j).neg.mul contDiff_snd)).contDiffOn
    · exact (hden _ _ (by linarith [hu1 j _ hp.1]) (by linarith [hu2 j _ hp.1]) hp.2).ne'
  have hΘmaps : ∀ j, MapsTo (Θ j) bandRect bandRect := by
    intro j p hp
    rw [hΘ]
    exact ⟨hp.1, hmem _ _ (hu2 j _ hp.1) (hu1 j _ hp.1) hp.2⟩
  have hΨΘ : ∀ j, ∀ p ∈ bandRect, Ψ j (Θ j p) = p := by
    intro j p hp
    rw [hΨ, hΘ]
    exact Prod.ext rfl (hinv _ _ (hu2 j _ hp.1) (hu1 j _ hp.1) hp.2)
  have hΘΨ : ∀ j, ∀ p ∈ bandRect, Ψ j p ∈ bandRect ∧ Θ j (Ψ j p) = p := by
    intro j p hp
    rw [hΘ, hΨ]
    have h1 : -1 < -u j p.1 := by linarith [hu1 j _ hp.1]
    have h2 : -u j p.1 < 1 := by linarith [hu2 j _ hp.1]
    refine ⟨⟨hp.1, hmem _ _ h1 h2 hp.2⟩, Prod.ext rfl ?_⟩
    have h3 := hinv _ _ h1 h2 hp.2
    rw [neg_neg] at h3
    exact h3
  have hbij : ∀ j, BijOn (Θ j) bandRect bandRect := fun j =>
    ⟨hΘmaps j, fun p hp q hq hpq => by rw [← hΨΘ j p hp, ← hΨΘ j q hq, hpq],
      fun q hq => ⟨Ψ j q, (hΘΨ j q hq).1, (hΘΨ j q hq).2⟩⟩
  -- the differential has a left inverse, by the chain rule
  have hder : ∀ j, ∀ p ∈ bandRect, Injective (fderivWithin ℝ (Θ j) bandRect p) := by
    intro j p hp
    have hxs : UniqueDiffWithinAt ℝ bandRect p :=
      ((uniqueDiffOn_Icc zero_lt_one).prod (uniqueDiffOn_Icc (by norm_num))) p hp
    have hf : DifferentiableWithinAt ℝ (Θ j) bandRect p :=
      ((hΘsm j).differentiableOn (by simp)) p hp
    have hg : DifferentiableWithinAt ℝ (Ψ j) bandRect (Θ j p) :=
      ((hΨsm j).differentiableOn (by simp)) _ (hΘmaps j hp)
    have h5 : fderivWithin ℝ (Ψ j ∘ Θ j) bandRect p = ContinuousLinearMap.id ℝ (ℝ × ℝ) := by
      have h7 : EqOn (Ψ j ∘ Θ j) id bandRect := fun q hq => hΨΘ j q hq
      rw [fderivWithin_congr h7 (hΨΘ j p hp)]
      exact fderivWithin_id hxs
    rw [fderivWithin_comp p hg hf (hΘmaps j) hxs] at h5
    intro v w hvw
    have h6 := congrArg (fderivWithin ℝ (Ψ j) bandRect (Θ j p)) hvw
    rw [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_apply, h5] at h6
    exact h6
  have hend : ∀ j, ∀ p ∈ bandRect, ((Θ j p).1 = 0 ↔ p.1 = 0) ∧ ((Θ j p).1 = 1 ↔ p.1 = 1) := by
    intro j p _
    rw [hΘ]
    exact ⟨Iff.rfl, Iff.rfl⟩
  have hmono : ∀ j, ∀ t ∈ ({0, 1} : Set ℝ),
      StrictMonoOn (fun x => (Θ j (t, x)).2) (Icc (-1) 1) := by
    intro j t ht
    have ht' : t ∈ Icc (0 : ℝ) 1 := by
      rcases ht with rfl | rfl
      · exact ⟨le_rfl, zero_le_one⟩
      · exact ⟨zero_le_one, le_rfl⟩
    intro x hx y hy hxy
    change (Θ j (t, x)).2 < (Θ j (t, y)).2
    rw [hΘ, hΘ]
    have hv := hu2 j t ht'
    have hv' := hu1 j t ht'
    rw [div_lt_div_iff₀ (hden _ _ hv hv' hx) (hden _ _ hv hv' hy)]
    nlinarith [mul_pos (sub_pos.2 hxy) (mul_pos (sub_pos.2 hv') (by linarith : 0 < 1 + u j t))]
  obtain ⟨h1, h2, h3⟩ := hp.comp_arc hΘsm hbij hder hend hmono
  refine ⟨fun j => a j ∘ Θ j, h1, h2, h3, fun j e => ?_⟩
  change a j (Θ j (endParam e, 0)) = _
  rw [hΘ]
  have h4 : u j (endParam e) = s j e := by
    rw [hu]
    cases e <;> simp [endParam]
  simp only [zero_add, mul_zero, add_zero, div_one, h4]

end Skein
