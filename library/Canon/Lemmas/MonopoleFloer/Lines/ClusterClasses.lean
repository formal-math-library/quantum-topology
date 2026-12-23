/-
The clusters of the monopoles of perturbations near a one-form.
-/
import Canon.Lemmas.MonopoleFloer.Levels.ConstantPerturbation
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Lines.LabelledData
import Canon.Lemmas.MonopoleFloer.Lines.NearStationary

/-!
# The clusters of near perturbations

The stationary pairs of perturbations which tend to a one-form are near those of the one-form.  So
if the latter lie in clusters, then so do the former, and their levels are near the actions of the
clusters.

## Main results

* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.exists_hasClusters`: labels of
  generators.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_isLevelled`: the levels for
  near perturbations.
* `FurtherProofs.MonopoleKnot.SliceDatum.IsClusterLabelling.eventually_hasClusters`: the clusters
  in degrees up to a given one.
-/

open Filter Manifold MonopoleFloer Set

noncomputable section

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {Λ : Type*} {A : Λ → ℝ}
  {lab : GradedLabel A → Set (MonopoleFloer.Field D.Slice)}

/-- Gauge transformations change the degrees for all perturbations by the same number. -/
private theorem degree_sub_eq
    {q : MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
    {hq : IsTame D.isLocalFrameOn D.field q} {x : MonopoleFloer.Field D.Slice}
    (hx : IsSmoothField x) {g : D.Slice → ℂ} (hg : g ∈ gaugeGroup D.Slice) {k l k' l' : ℤ}
    (hk : D.HasDegree x k) (hl : D.HasDegree (gaugeField D.isLocalFrameOn D.field g x) l)
    (hk' : (D.perturb hq).HasDegree x k')
    (hl' : (D.perturb hq).HasDegree (gaugeField D.isLocalFrameOn D.field g x) l') :
    l - k = l' - k' := by
  obtain ⟨m, h1, h2⟩ := hk.gaugeField hx hg
  obtain rfl := h1.eq hl
  obtain ⟨m', h3, h4⟩ := hk'.gaugeField hx hg
  obtain rfl := h3.eq hl'
  have h5 := D.isTame.exists_gradient.choose_spec.1 g hg x hx
  have h6 := hq.exists_gradient.choose_spec.1 g hg x hx
  simp only [value, functional, h5, h6] at h2 h4
  have h7 : 2 * Real.pi ^ 2 * (((m - k : ℤ) : ℝ) - ((m' - k' : ℤ) : ℝ)) = 0 := by
    push_cast
    linarith
  exact Int.cast_injective (sub_eq_zero.1 ((mul_eq_zero.1 h7).resolve_left (by positivity)))

variable {w : ℝ → D.Slice → Fin 3 → ℝ} {κ : ℝ} {b : ℝ → ℝ} {a η E : ℝ}

namespace IsClusterLabelling

variable (h : D.IsClusterLabelling lab w κ b a η E)
include h

/-- **Labels of the generators** exist for all perturbations. -/
theorem exists_hasClusters {a' : ℝ} {l₀ : Λ} (h₀ : a' < A l₀) (c : D.Change) :
    ∃ l deg, c.datum.HasClusters lab a' l deg := by
  have key (g : c.datum.CriticalClass) : ∃ (l : Λ) (deg : ℤ),
      (A l ≤ a' → ∃ x, g.IsRepresentedBy x ∧ ∃ m, x ∈ lab m) ∧ ∀ {x k m}, g.IsRepresentedBy x →
        c.datum.HasDegree x k → x ∈ lab m → l = m.label ∧ deg = k - m.degree := by
    by_cases hx : ∃ x, g.IsRepresentedBy x ∧ ∃ m, x ∈ lab m
    · obtain ⟨x, hx, m, hm⟩ := hx
      have hxs := hx.isMonopole.smooth
      obtain ⟨k, hk⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := c.datum) hxs)
      refine ⟨m.label, k - m.degree, fun _ => ⟨x, hx, m, hm⟩, fun {y k' m'} hy hk' hm' => ?_⟩
      obtain ⟨f, hf, rfl⟩ : ∃ f ∈ gaugeGroup D.Slice,
        y = gaugeField D.isLocalFrameOn D.field f x := hx.iff.1 hy
      obtain ⟨k₁, hk₁⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hxs)
      obtain ⟨l₁, hl₁⟩ := exists_hasFlow (zeroPart_mem_symmOps (D := D) hy.isMonopole.smooth)
      have h1 := degree_sub_eq (hq := c.isTame) hxs hf hk₁ hl₁ hk hk'
      obtain rfl := h.isLabelling.eq_of_mem hm' (h.gaugeField_mem hf hm hxs hk₁ hl₁)
      exact ⟨rfl, by linarith⟩
    · exact ⟨l₀, 0, fun h1 => (h₀.not_ge h1).elim, fun h1 _ h2 => (hx ⟨_, h1, _, h2⟩).elim⟩
  choose l deg h1 h2 using key
  exact ⟨l, deg, fun hc => h1 _ hc, fun hc hk hx => h2 _ hc hk hx⟩

variable {c : D.Slice → Fin 3 → ℝ} (hc : D.perturbation = fun _ => (c, 0)) {t : ℝ}
  {q : ℕ → MonopoleFloer.Field D.Slice → MonopoleFloer.Field D.Slice}
include hc

/-- **The levels persist** for near perturbations. -/
theorem eventually_isLevelled (ht : t ∈ Icc 0 1) (hqw : D.TendsToForm q (w t)) {ε : ℝ} (hε : η < ε)
    (hε0 : 0 < ε) : ∀ᶠ n in atTop, ∀ hq : IsTame D.isLocalFrameOn D.field (q n),
      (D.perturb hq).IsLevelled lab κ (b t) a ε := by
  obtain ⟨r, hr, hr1, hrη, hrε⟩ : ∃ r > 0, r ≤ 1 ∧ r ≤ ε - η ∧ r ≤ ε :=
    ⟨min 1 (min (ε - η) ε), by simp [hε, hε0], by simp, by simp, by simp⟩
  obtain ⟨δ, hδ, hδ1, hκδ⟩ : ∃ δ > 0, δ ≤ 1 ∧ |κ| * δ ≤ r := by
    obtain ⟨δ, hδ, h1⟩ := exists_pos_mul_lt hr |κ|
    exact ⟨min δ 1, lt_min hδ one_pos, min_le_right _ _,
      (mul_le_mul_of_nonneg_left (min_le_left _ _) (abs_nonneg κ)).trans h1.le⟩
  filter_upwards [hqw.eventually_exists_isStationary h.isLabelling (h.isTame t) (fun x hx =>
    (h.keepsLabels ht (fun _ => 0) 0).exists_mem (w := fun _ => 1) (fun _ => zero_le_one) (by simp)
      (by simpa using hx)) hδ] with n hn hq
  have key {x : MonopoleFloer.Field D.Slice}
      (hx : IsStationary D.isLocalFrameOn D.field (q n) x) :
      ∃ x₀, IsStationary D.isLocalFrameOn D.field (fun _ => (w t, 0)) x₀ ∧
        ‖(D.perturb hq).zeroPart x - D.zeroPart x₀‖ ≤ 1 ∧
        (∀ k, |κ * (D.perturb hq).value x k - κ * (D.perturb (h.isTame t)).value x₀ k| ≤ r) ∧
        ∀ m, x ∈ lab m ↔ x₀ ∈ lab m := by
    obtain ⟨x₀, hx₀, h1, h2, h3, -⟩ := hn hq x hx
    rw [zeroPart_eq_of_const hc (h.isTame t) hx₀.smooth] at h1
    refine ⟨x₀, hx₀, h1.trans hδ1, fun k => ?_, h3⟩
    rw [← mul_sub, abs_mul]
    refine (mul_le_mul_of_nonneg_left ?_ (abs_nonneg κ)).trans hκδ
    simpa only [value, Int.cast_zero, mul_zero, add_zero, add_sub_add_right_eq_sub] using h2
  refine ⟨fun {x k} hx hk => ?_, fun {x k} hx hk ha => ?_, fun {x k m} hx hk hm => ?_⟩ <;>
    obtain ⟨x₀, hx₀, h1, h2, h3⟩ := key hx <;>
    have h4 := abs_le.1 (h2 k) <;>
    have hT := zeroPart_mem_symmOps (D := D.perturb hq) hx.smooth
  · linarith [h.neg_one_le ht hx₀ hT h1 hk]
  · obtain ⟨m, hm⟩ := h.exists_mem ht hx₀ hT h1 hk (by linarith)
    exact ⟨m, (h3 m).2 hm⟩
  · have h5 := abs_le.1 (h.abs_level_sub_le ht hx₀ hT h1 hk ((h3 m).1 hm))
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- **The classes of near perturbations** lie in the clusters of the one-form. -/
theorem eventually_hasClusters (hη : 0 < η) (ht : t ∈ Icc 0 1)
    (hq : ∀ i, IsTame D.isLocalFrameOn D.field (q i)) (hqw : D.TendsToForm q (w t)) {a' : ℝ}
    (ha : a' + 4 * η ≤ a) (hA : ∀ l, A l ≤ a' ∨ a' + 4 * η < A l) (hA' : ∃ l, a' < A l) (m : ℤ) :
    ∀ᶠ i in atTop, ∃ l deg, ((D.perturb (hq i)).upTo m).HasClusters lab a' l deg ∧
      ∀ {c : ((D.perturb (hq i)).upTo m).CriticalClass} {x : MonopoleFloer.Field D.Slice} {k : ℤ},
        c.IsRepresentedBy x → (D.perturb (hq i)).HasDegree x k →
          let s := κ * (D.perturb (hq i)).value x k + b t
          A (l c) ≤ a' ∧ |s - A (l c)| ≤ 2 * η ∨ a' < A (l c) ∧ a' + 2 * η < s := by
  filter_upwards [h.eventually_isLevelled hc ht hqw (ε := 2 * η) (by linarith) (by positivity)]
    with i hi
  obtain ⟨l₀, h₀⟩ := hA'
  obtain ⟨l, deg, hl⟩ := h.exists_hasClusters h₀
    { perturbation := q i, isTame := hq i, allowed := ((D.perturb (hq i)).upTo m).allowed,
      gaugeField_mem := ((D.perturb (hq i)).upTo m).gaugeField_mem }
  refine ⟨l, deg, hl, fun {c x k} hx hk => ?_⟩
  have hx' : IsStationary D.isLocalFrameOn D.field (q i) x := hx.isMonopole.toIsStationary
  by_cases hm : ∃ m, x ∈ lab m
  · obtain ⟨m, hm⟩ := hm
    have h5 := (hi (hq i)).abs_sub_le hx' hk hm
    rw [← (hl.eq_of_mem hx hk hm).1] at h5
    refine (hA (l c)).imp (⟨·, h5⟩) fun h6 => ⟨by linarith, ?_⟩
    linarith [(abs_le.1 h5).1]
  · refine .inr ⟨lt_of_not_ge fun h5 => ?_, ?_⟩
    · obtain ⟨y, hy, m, hym⟩ := hl.exists_mem h5
      obtain ⟨g, hg, rfl⟩ : ∃ g ∈ gaugeGroup D.Slice,
        x = gaugeField D.isLocalFrameOn D.field g y := hy.iff.1 hx
      obtain ⟨σ, -, hσ⟩ := h.isLabelling.exists_gaugeField_mem hg
      exact hm ⟨_, hσ _ _ hym hy.isMonopole.smooth⟩
    · have h5 := lt_of_not_ge (mt ((hi (hq i)).exists_mem hx' hk) hm)
      change a < _ + b t + 2 * η at h5
      linarith

end IsClusterLabelling

end FurtherProofs.MonopoleKnot.SliceDatum
