/-
Solutions of linear Cauchy-Riemann systems on the punctured strip are smooth up to the edges and
have bounded derivatives at the ends.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Realisation.EdgeSmooth
import Canon.Lemmas.Links5.Proofs.PuncturedStrip.Field

/-!
# Regularity on the punctured strip

A continuous solution of a linear Cauchy-Riemann system on the punctured strip with values in `ℝ^d`
on the edges is smooth up to the edges.  If it is bounded near an end, where the coefficients and
the right-hand side have bounded derivatives, so does it.

## Main results

* `Links5.contDiffOn_of_equation`: smoothness up to the edges.
* `Links5.hasBoundedDerivs_beyond`: bounded derivatives at an end.
-/

open Set Filter FloerAnalysis.Orientation
open HeegaardFloer hiding halfPlanePoint
open FloerAnalysis
open FloerAnalysis.Punctured (moveTime puncturedStrip)
open FloerAnalysis.Transverse (endMap endMap_apply endMap_endMap endMap_mem_strip)
open scoped ContDiff Topology Pointwise

noncomputable section

namespace Links5

variable {C : Finset ℝ} {d : ℕ} {A B : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}
  {g u : ℝ × ℝ → Fin d → ℂ}

/-- **Smoothness up to the edges.** -/
theorem contDiffOn_of_equation (hA : ContDiffOn ℝ ∞ A (puncturedStrip C))
    (hB : ContDiffOn ℝ ∞ B (puncturedStrip C)) (hg : ContDiffOn ℝ ∞ g (puncturedStrip C))
    (hsq : ∀ x ∈ puncturedStrip C, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hu : ContinuousOn u (puncturedStrip C)) (hsm : ContDiffOn ℝ ∞ u openStrip)
    (heq : ∀ z ∈ openStrip, fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (hedge : ∀ x ∈ puncturedStrip C, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0) :
    ContDiffOn ℝ ∞ u (puncturedStrip C) := by
  -- a translation of the half plane, reflected for the edge `s = 1`, reads a point of an edge
  have key : ∀ {c t₀ η : ℝ} (L : ℝ × ℝ →L[ℝ] ℝ × ℝ), (∀ z, L (L z) = z) → η * η = 1 →
      L (1, 0) = (η, 0) → L (0, 1) = (0, 1) → ((c, t₀) : ℝ × ℝ) ∈ puncturedStrip C →
      (∀ z ∈ Icc (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ), (c, t₀) + L z ∈ strip) →
      (∀ z ∈ Ioo (0 : ℝ) (1 / 2) ×ˢ (univ : Set ℝ), (c, t₀) + L z ∈ openStrip) →
      (∀ y ∈ strip, 0 ≤ (L (y - (c, t₀))).1) → (c = 0 ∨ c = 1) →
      ContDiffWithinAt ℝ ∞ u (puncturedStrip C) (c, t₀) := by
    intro c t₀ η L hL hη hL₁ hL₂ hx hmaps' hopen' hback hc
    set e : ℝ × ℝ → ℝ × ℝ := fun z => (c, t₀) + L z with he
    have hes : ContDiff ℝ ∞ e := contDiff_const.add L.contDiff
    have h00 : e (0, 0) = (c, t₀) := by simp [he, Prod.mk_zero_zero]
    obtain ⟨r₀, hr₀, hr₂, hmaps⟩ : ∃ r₀ > 0, r₀ ≤ 1 / 2 ∧
        ∀ z ∈ closedRect r₀ r₀, e z ∈ puncturedStrip C := by
      have h1 : ∀ᶠ z in 𝓝 ((0 : ℝ), (0 : ℝ)), e z ∈ strip → e z ∈ puncturedStrip C :=
        hes.continuous.continuousAt.eventually (by
          rw [h00]
          exact eventually_nhdsWithin_iff.1 (Punctured.puncturedStrip_mem_nhdsWithin hx))
      obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 h1
      refine ⟨min (1 / 2) (ε / 2), by positivity, min_le_left _ _, fun z hz => hball ?_
        (hmaps' z ⟨⟨hz.1.1, hz.1.2.trans (min_le_left _ _)⟩, mem_univ _⟩)⟩
      have h2 := min_le_right (1 / 2) (ε / 2)
      rw [Prod.mk_zero_zero, dist_zero_right, Prod.norm_def]
      refine max_lt ?_ ?_ <;> rw [Real.norm_eq_abs, abs_lt]
      · constructor <;> linarith [hz.1.1, hz.1.2]
      · constructor <;> linarith [hz.2.1, hz.2.2]
    have hopen : ∀ z ∈ openRect r₀ r₀, e z ∈ openStrip := fun z hz =>
      hopen' z ⟨⟨hz.1.1, hz.1.2.trans_le hr₂⟩, mem_univ _⟩
    have hR : MapsTo (fun q : (ℝ × ℝ) × (Fin d → ℂ) => e q.1) (closedRect r₀ r₀ ×ˢ univ)
        (puncturedStrip C) := fun q hq => hmaps q.1 hq.1
    have hs := (hes.comp (contDiff_fst (F := Fin d → ℂ))).contDiffOn (s := closedRect r₀ r₀ ×ˢ univ)
    obtain ⟨r, hr, hsmooth⟩ := exists_contDiffOn_closedRect (P := TorusChart.coordIm d)
      (A := fun q => η • A (e q.1)) (B := fun q => η • (g (e q.1) - B (e q.1) q.2))
      (u := u ∘ e) isOpen_univ hr₀ hr₀ ((hA.comp hs hR).const_smul η)
      (((hg.comp hs hR).sub ((hB.comp hs hR).clm_apply contDiffOn_snd)).const_smul η)
      (fun q hq v => by
        simp only [smul_apply, map_smul, smul_smul, hη, one_smul]
        exact hsq _ (hR hq) v)
      (fun v h₁ h₂ => by
        have h₃ : TorusChart.coordIm d (A (c, t₀) v) = 0 := by
          rw [show η • A (e (0, 0)) = η • A (c, t₀) by rw [h00], smul_apply, map_smul] at h₂
          exact (smul_eq_zero.1 h₂).resolve_left fun h => by simp [h] at hη
        have h := hinj _ hx hc v
        simp only [h₁, h₃, norm_zero, add_zero, mul_zero] at h
        exact norm_le_zero_iff.1 h)
      (hu.comp hes.continuous.continuousOn fun z hz => hmaps z hz) (mapsTo_univ _ _)
      (hsm.comp hes.contDiffOn fun z hz => hopen z hz)
      (fun z hz => by
        have hd : DifferentiableAt ℝ u (e z) := (hsm.differentiableOn (by simp)).differentiableAt
          (isOpen_openStrip.mem_nhds (hopen z hz))
        have h1 : fderiv ℝ (u ∘ e) z = (fderiv ℝ u (e z)).comp L :=
          (hd.hasFDerivAt.comp z ((L.hasFDerivAt).const_add (c, t₀))).fderiv
        have hη' : ((η, 0) : ℝ × ℝ) = η • ((1 : ℝ), (0 : ℝ)) := by simp
        simp only [dirDeriv, h1, ContinuousLinearMap.comp_apply, hL₁, hL₂, Function.comp_apply,
          hη', map_smul, smul_apply]
        rw [← heq (e z) (hopen z hz), add_sub_cancel_right, smul_add])
      (fun t ht => by
        refine hedge _ (hmaps (0, t) ⟨⟨le_rfl, hr₀.le⟩, ht⟩) ?_
        have h1 : L (0, t) = t • ((0 : ℝ), (1 : ℝ)) := by rw [← hL₂, ← map_smul]; simp
        simpa [he, h1] using hc)
    -- back at the point
    set e' : ℝ × ℝ → ℝ × ℝ := fun y => L (y - (c, t₀)) with he'
    have hes' : ContDiff ℝ ∞ e' := L.contDiff.comp (contDiff_id.sub contDiff_const)
    have h0' : e' (c, t₀) = 0 := by simp [he']
    have hnhds : e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∈ 𝓝 (c, t₀) :=
      hes'.continuous.continuousAt.preimage_mem_nhds (by
        rw [h0']
        exact prod_mem_nhds (Ioo_mem_nhds (neg_neg_of_pos hr) hr)
          (Ioo_mem_nhds (neg_neg_of_pos hr) hr))
    have hfin : ContDiffWithinAt ℝ ∞ ((u ∘ e) ∘ e')
        (e' ⁻¹' (Ioo (-r) r ×ˢ Ioo (-r) r) ∩ puncturedStrip C) (c, t₀) :=
      (hsmooth (e' (c, t₀)) (by rw [h0']; exact ⟨⟨le_rfl, hr.le⟩, by simp [hr.le]⟩)).comp
        (c, t₀) hes'.contDiffAt.contDiffWithinAt fun y hy =>
          ⟨⟨hback y hy.2.1, hy.1.1.2.le⟩, hy.1.2.1.le, hy.1.2.2.le⟩
    refine (hfin.mono_of_mem_nhdsWithin (inter_mem (mem_nhdsWithin_of_mem_nhds hnhds)
      self_mem_nhdsWithin)).congr (fun y _ => ?_) ?_ <;> simp [he, he', hL]
  rintro ⟨s, t₀⟩ hx
  rcases hx.1.1.1.eq_or_lt with h0 | h0
  · obtain rfl : 0 = s := h0
    refine key (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (fun z => rfl) (one_mul 1) rfl rfl hx
      (fun z hz => ⟨?_, mem_univ _⟩) (fun z hz => ⟨?_, mem_univ _⟩)
      (fun y hy => by simpa using hy.1.1) (Or.inl rfl) <;> simp <;>
        constructor <;> linarith [hz.1.1, hz.1.2]
  rcases hx.1.1.2.eq_or_lt with h1 | h1
  · obtain rfl : s = 1 := h1
    refine key flipS (fun z => by simp [flipS_apply]) (η := -1) (by norm_num)
      (by simp [flipS_apply]) (by simp [flipS_apply]) hx (fun z hz => ⟨?_, mem_univ _⟩)
      (fun z hz => ⟨?_, mem_univ _⟩) (fun y hy => by simpa [flipS_apply] using hy.1.2)
      (Or.inr rfl) <;> simp [flipS_apply] <;> constructor <;> linarith [hz.1.1, hz.1.2]
  · exact (hsm.contDiffAt (isOpen_openStrip.mem_nhds ⟨⟨h0, h1⟩, mem_univ _⟩)).contDiffWithinAt

/-- Bounded derivatives of a translated map. -/
theorem hasBoundedDerivs_comp_moveTime {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × ℝ → F} {T : ℝ} (hf : HasBoundedDerivs f T) (τ : ℝ) :
    HasBoundedDerivs (f ∘ moveTime τ) (T + τ) := by
  have hs : ((0 : ℝ), -τ) +ᵥ halfStrip (T + τ) = halfStrip T := by
    ext y
    rw [mem_vadd_set_iff_neg_vadd_mem]
    simp [halfStrip, add_comm T]
  have hmem : ∀ p ∈ halfStrip (T + τ), p + (0, -τ) ∈ halfStrip T := fun p hp =>
    ⟨by simpa using hp.1, by have := hp.2; simp at this ⊢; linarith⟩
  rw [moveTime_eq_add]
  refine ⟨hf.1.comp (contDiff_id.add contDiff_const).contDiffOn hmem, fun n => ?_⟩
  obtain ⟨K, hK⟩ := hf.2 n
  refine ⟨K, fun p hp => ?_⟩
  have h := iteratedFDerivWithin_comp_add_right (𝕜 := ℝ) (f := f) (s := halfStrip (T + τ)) n
    ((0 : ℝ), -τ) p
  rw [hs] at h
  exact (congrArg norm h).trans_le (hK _ (hmem p hp))

/-- **Bounded derivatives at an end.**  A solution that is smooth and bounded near an end, with
values in `ℝ^d` on the edges, has bounded derivatives there when the coefficients and the
right-hand side do. -/
theorem hasBoundedDerivs_beyond {σ : ℤˣ} {R : ℝ} (hA : ContDiffOn ℝ ∞ A (endRegion σ R))
    (hB : ContDiffOn ℝ ∞ B (endRegion σ R)) (hg : ContDiffOn ℝ ∞ g (endRegion σ R)) {T : ℝ}
    (hAb : HasBoundedDerivs (A ∘ endMap σ) T) (hBb : HasBoundedDerivs (B ∘ endMap σ) T)
    (hgb : HasBoundedDerivs (g ∘ endMap σ) T)
    (hsq : ∀ x ∈ endRegion σ R, ∀ v, A x (A x v) = -v) {k : ℝ}
    (hinj : ∀ x ∈ endRegion σ R, x.1 = 0 ∨ x.1 = 1 → ∀ v,
      ‖v‖ ≤ k * (‖TorusChart.coordIm d v‖ + ‖TorusChart.coordIm d (A x v)‖))
    (hu : ContDiffOn ℝ ∞ u (endRegion σ R)) {M : ℝ} (hM : ∀ x ∈ endRegion σ R, ‖u x‖ ≤ M)
    (heq : ∀ z ∈ openStrip ∩ endRegion σ R,
      fderiv ℝ u z (1, 0) + A z (fderiv ℝ u z (0, 1)) + B z (u z) = g z)
    (hedge : ∀ x ∈ endRegion σ R, x.1 = 0 ∨ x.1 = 1 → TorusChart.coordIm d (u x) = 0) :
    ∃ T', HasBoundedDerivs (u ∘ endMap σ) T' := by
  set s : ℝ × ℝ → ℝ × ℝ := moveTime (-(((σ : ℤ) : ℝ) * R)) with hs
  have hmaps : MapsTo s (endRegion σ 0) (endRegion σ R) := fun p hp => by
    refine ⟨moveTime_mem_strip.2 hp.1, ?_⟩
    have h := hp.2
    show R < ((σ : ℤ) : ℝ) * (p.2 - -(((σ : ℤ) : ℝ) * R))
    rcases Int.units_eq_one_or σ with rfl | rfl <;> simp at h ⊢ <;> linarith
  have hss : ContDiffOn ℝ ∞ s (endRegion σ 0) := (contDiff_moveTime _).contDiffOn
  have hend : ∀ {F : Type} (f : ℝ × ℝ → F), (f ∘ s) ∘ endMap σ = (f ∘ endMap σ) ∘ moveTime (-R) :=
    fun f => funext fun p => congrArg f (by
      rcases Int.units_eq_one_or σ with rfl | rfl <;> simp [hs, moveTime, endMap_apply]; ring)
  have hb : ∀ {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : ℝ × ℝ → F},
      HasBoundedDerivs (f ∘ endMap σ) T → HasBoundedDerivs ((f ∘ s) ∘ endMap σ) (T + -R) :=
    fun hf => by
      rw [hend]
      exact hasBoundedDerivs_comp_moveTime hf (-R)
  have hopen : ∀ z ∈ openStrip, s z ∈ openStrip := fun z hz => ⟨hz.1, mem_univ _⟩
  have h := FarFloer.Signs.hasBoundedDerivs_of_equation (hA.comp hss hmaps) (hB.comp hss hmaps)
    (hg.comp hss hmaps) (hb hAb) (hb hBb) (hb hgb) (fun x hx => hsq _ (hmaps hx))
    (fun x hx he => hinj _ (hmaps hx) he) (hu.comp hss hmaps) (fun x hx => hM _ (hmaps hx))
    (fun z hz => by
      have hz' := hopen z hz.1
      have hd : fderiv ℝ (u ∘ s) z = fderiv ℝ u (s z) := by
        rw [hs, moveTime_eq_add]
        exact fderiv_comp_add_right _
      rw [hd]
      exact heq _ ⟨hz', hmaps hz.2⟩)
    fun x hx he => hedge _ (hmaps hx) he
  refine ⟨_, Transverse.hasBoundedDerivs_congr (hasBoundedDerivs_comp_moveTime h R) fun p _ => ?_⟩
  rw [hend]
  simp [moveTime]

end Links5

end
