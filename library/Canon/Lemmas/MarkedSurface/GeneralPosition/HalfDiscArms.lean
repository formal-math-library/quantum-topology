/-
Straightening the arms of a star in the half disc of another chart: the plane topology of the
general position of two diagrams at a marked point of the boundary.
-/
import Canon.Lemmas.MarkedSurface.GeneralPosition.MarkedTools
import Canon.Lemmas.MarkedSurface.GeneralPosition.HalfCone

/-!
# New arms for a star in a half disc

Two half-planar charts at a point are compared through their transition maps `φ` and `ψ`, both
defined on the closed unit half disc `‖z‖ ≤ 1`, `0 ≤ im z`, with `φ (ψ z) = z`: the map `ψ`
carries the half disc of the first chart into the open half disc of the second.  In the second
chart a diagram is the star with the unit directions `dL`.

Each radius of the second chart is followed from its end `u` on the unit circle inwards to its
first point `ψ b` on the image of the unit half circle of the first chart, and then replaced by
the image under `ψ` of the radius from `b` to the origin of the first chart, twisted in the disc
of radius `1` so that its final direction avoids a given finite set of directions.  These new
arms are arcs from the origin to the points `u`, they meet one another in the origin only, and a
homeomorphism of the plane which carries the radii of the second chart onto them (it exists by
the cone lemma for the half disc) turns the star, near the origin of the first chart, into a
star of that chart with the new directions.

* `MarkedSurface.exists_homeomorph_star_of_transition`: the homeomorphism and the new directions.
-/

open Set Topology Complex

namespace MarkedSurface

/-- **New arms for a star in a half disc.**  Let `φ` and `ψ` be the transition maps between two
half-planar charts, on the closed unit half discs: `φ` is continuous and injective, fixes the
origin and preserves the open upper half-plane in both directions; `ψ` is continuous, maps the
half disc into the open unit disc, and `φ (ψ z) = z`.  Let `dL` be unit directions of the open
upper half-plane and `dK` a finite set.  Then there are a homeomorphism `H` of the plane, the
identity off the open unit disc and on the closed lower half-plane, and unit directions `d` of
the open upper half-plane, none of them in `dK`, such that near the origin a point `z` of the
half disc lies on the star with the directions `d` exactly when `H.symm (ψ z)` lies on the star
with the directions `dL`. -/
theorem exists_homeomorph_star_of_transition {dK dL : Finset ℂ} {φ ψ : ℂ → ℂ}
    (hdL : ∀ u ∈ dL, ‖u‖ = 1) (hdL' : ∀ u ∈ dL, 0 < u.im)
    (hφc : ContinuousOn φ {w | ‖w‖ ≤ 1 ∧ 0 ≤ w.im})
    (hφi : InjOn φ {w | ‖w‖ ≤ 1 ∧ 0 ≤ w.im}) (hφ0 : φ 0 = 0)
    (hφim : ∀ w, ‖w‖ ≤ 1 → 0 ≤ w.im → (0 < (φ w).im ↔ 0 < w.im))
    (hψc : ContinuousOn ψ {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im})
    (hψ : ∀ z, ‖z‖ ≤ 1 → 0 ≤ z.im → ‖ψ z‖ < 1 ∧ 0 ≤ (ψ z).im)
    (hφψ : ∀ z, ‖z‖ ≤ 1 → 0 ≤ z.im → φ (ψ z) = z) :
    ∃ (H : ℂ ≃ₜ ℂ) (d : Finset ℂ), (∀ z : ℂ, 1 ≤ ‖z‖ ∨ z.im ≤ 0 → H z = z) ∧
      (∀ v ∈ d, ‖v‖ = 1) ∧ (∀ v ∈ d, 0 < v.im) ∧ (∀ v ∈ d, v ∉ dK) ∧
      (dL.Nonempty → d.Nonempty) ∧
      ∀ z, ‖z‖ < 1 / 2 → 0 ≤ z.im → (H.symm (ψ z) ∈ star dL ↔ z ∈ star d) := by
  classical
  -- the closed unit half disc, and the first consequences of the hypotheses
  set D : Set ℂ := {w | ‖w‖ ≤ 1 ∧ 0 ≤ w.im} with hD
  have h0D : (0 : ℂ) ∈ D := ⟨by simp, by simp⟩
  have hψD : ∀ z ∈ D, ψ z ∈ D := fun z hz => ⟨(hψ z hz.1 hz.2).1.le, (hψ z hz.1 hz.2).2⟩
  have hψφ : ∀ w ∈ D, φ w ∈ D → ψ (φ w) = w := fun w hw hφw =>
    hφi (hψD _ hφw) hw (hφψ _ hφw.1 hφw.2)
  have hψi : InjOn ψ D := fun z hz z' hz' h => by
    rw [← hφψ z hz.1 hz.2, ← hφψ z' hz'.1 hz'.2, h]
  have hψ0 : ψ 0 = 0 := by
    have h := hψφ 0 h0D (by rw [hφ0]; exact h0D)
    rwa [hφ0] at h
  have hψim : ∀ z ∈ D, 0 < z.im → 0 < (ψ z).im := fun z hz hz' => by
    have h := hφim (ψ z) (hψD z hz).1 (hψD z hz).2
    rw [hφψ z hz.1 hz.2] at h
    exact h.1 hz'
  -- the points of the radii of the second chart
  have hnorm : ∀ u ∈ dL, ∀ t : ℝ, 0 ≤ t → ‖t • u‖ = t := fun u hu t ht => by
    rw [norm_smul, hdL u hu, mul_one, Real.norm_of_nonneg ht]
  have him : ∀ (u : ℂ) (t : ℝ), (t • u).im = t * u.im := fun u t => by
    rw [Complex.smul_im, smul_eq_mul]
  have hrayD : ∀ u ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, t • u ∈ D := fun u hu t ht =>
    ⟨by rw [hnorm u hu t ht.1]; exact ht.2, by
      rw [him]
      exact mul_nonneg ht.1 (hdL' u hu).le⟩
  have hne0 : ∀ u ∈ dL, u ≠ 0 := fun u hu h => by
    have := hdL u hu
    rw [h, norm_zero] at this
    exact zero_ne_one this
  -- the first hits of the unit half circle of the first chart
  have hhit : ∀ u ∈ dL, ∃ t ∈ Ioo (0 : ℝ) 1, ‖φ (t • u)‖ = 1 ∧
      ∀ s ∈ Ioc t 1, 1 < ‖φ (s • u)‖ := by
    intro u hu
    have hcont : ContinuousOn (fun t : ℝ => ‖φ (t • u)‖) (Icc 0 1) :=
      continuous_norm.comp_continuousOn
        (hφc.comp (by fun_prop) fun t ht => hrayD u hu t ht)
    refine exists_first_hit hcont (by simp [hφ0]) ?_
    rw [one_smul]
    by_contra hle
    have huD : u ∈ D := ⟨(hdL u hu).le, (hdL' u hu).le⟩
    have hφuD : φ u ∈ D := ⟨not_lt.1 hle, ((hφim u huD.1 huD.2).2 (hdL' u hu)).le⟩
    have h2 := (hψ (φ u) hφuD.1 hφuD.2).1
    rw [hψφ u huD hφuD, hdL u hu] at h2
    exact lt_irrefl _ h2
  choose! τ hτ using hhit
  have hτ0 : ∀ u ∈ dL, 0 < τ u := fun u hu => (hτ u hu).1.1
  have hτ1 : ∀ u ∈ dL, τ u < 1 := fun u hu => (hτ u hu).1.2
  have hτD : ∀ u ∈ dL, τ u • u ∈ D := fun u hu =>
    hrayD u hu _ ⟨(hτ0 u hu).le, (hτ1 u hu).le⟩
  -- the points `b u` of the unit half circle of the first chart
  set b : ℂ → ℂ := fun u => φ (τ u • u) with hb
  have hb1 : ∀ u ∈ dL, ‖b u‖ = 1 := fun u hu => (hτ u hu).2.1
  have hbim : ∀ u ∈ dL, 0 < (b u).im := fun u hu => by
    refine (hφim _ (hτD u hu).1 (hτD u hu).2).2 ?_
    rw [him]
    exact mul_pos (hτ0 u hu) (hdL' u hu)
  have hbD : ∀ u ∈ dL, b u ∈ D := fun u hu => ⟨(hb1 u hu).le, (hbim u hu).le⟩
  have hψb : ∀ u ∈ dL, ψ (b u) = τ u • u := fun u hu => hψφ _ (hτD u hu) (hbD u hu)
  have hsmul_inj : ∀ u ∈ dL, ∀ v ∈ dL, ∀ s t : ℝ, 0 < s → 0 ≤ t → s • u = t • v → u = v := by
    intro u hu v hv s t hs ht h
    have h1 : s = t := by
      rw [← hnorm u hu s hs.le, ← hnorm v hv t ht, h]
    rw [← h1] at h
    exact smul_right_injective ℂ hs.ne' h
  have hbinj : ∀ u ∈ dL, ∀ v ∈ dL, b u = b v → u = v := fun u hu v hv h => by
    have h1 : τ u • u = τ v • v := by rw [← hψb u hu, ← hψb v hv, h]
    exact hsmul_inj u hu v hv _ _ (hτ0 u hu) (hτ0 v hv).le h1
  have hb0 : ∀ u ∈ dL, b u ≠ 0 := fun u hu h => by
    have := hb1 u hu
    rw [h, norm_zero] at this
    exact zero_ne_one this
  have hnormb : ∀ u ∈ dL, ∀ t : ℝ, 0 ≤ t → ‖t • b u‖ = t := fun u hu t ht => by
    rw [norm_smul, hb1 u hu, mul_one, Real.norm_of_nonneg ht]
  -- a lower bound for the heights of the points `b u`, and the parameter of the twist
  obtain ⟨δ, hδ, hδb⟩ : ∃ δ : ℝ, 0 < δ ∧ ∀ u ∈ dL, δ ≤ (b u).im := by
    rcases dL.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun u hu => by simp [h] at hu⟩
    · exact ⟨dL.inf' h fun u => (b u).im, (Finset.lt_inf'_iff h).2 hbim,
        fun u hu => Finset.inf'_le _ hu⟩
  obtain ⟨c, hc, hcK⟩ := exists_twistDir_mul_notMem (B := b '' (dL : Set ℂ))
    (D := (dK : Set ℂ)) (dL.finite_toSet.image b) dK.finite_toSet
    (by rintro _ ⟨u, hu, rfl⟩; exact hb0 u hu) hδ
  have hcabs : |c| = c := abs_of_pos hc.1
  have hΘnorm : ∀ u ∈ dL, ∀ t : ℝ, 0 ≤ t → ‖twist c (t • b u)‖ = t := fun u hu t ht => by
    rw [norm_twist, hnormb u hu t ht]
  have hΘim : ∀ u ∈ dL, ∀ t : ℝ, 0 < t → t ≤ 1 → 0 < (twist c (t • b u)).im := by
    intro u hu t ht ht1
    refine twist_im_pos ?_
    rw [hcabs, hnormb u hu t ht.le, him, mul_comm]
    exact mul_lt_mul_of_pos_left (lt_of_lt_of_le hc.2 (hδb u hu)) ht
  have hΘD : ∀ u ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1, twist c (t • b u) ∈ D := by
    intro u hu t ht
    refine ⟨by rw [hΘnorm u hu t ht.1]; exact ht.2, ?_⟩
    rcases eq_or_lt_of_le ht.1 with h | h
    · rw [← h, zero_smul, twist_zero]
      exact le_rfl
    · exact (hΘim u hu t h ht.2).le
  have hφΘ : ∀ u ∈ dL, ∀ t ∈ Icc (0 : ℝ) 1,
      φ (ψ (twist c (t • b u))) = twist c (t • b u) := fun u hu t ht =>
    hφψ _ (hΘD u hu t ht).1 (hΘD u hu t ht).2
  -- on the outer part of a radius the first chart has norm at least one
  have houter : ∀ u ∈ dL, ∀ s ∈ Icc (τ u) 1, 1 ≤ ‖φ (s • u)‖ ∧ (‖φ (s • u)‖ = 1 → s = τ u) := by
    intro u hu s hs
    rcases eq_or_lt_of_le hs.1 with h | h
    · rw [← h]
      exact ⟨(hb1 u hu).ge, fun _ => rfl⟩
    · have h1 := (hτ u hu).2.2 s ⟨h, hs.2⟩
      exact ⟨h1.le, fun h2 => absurd h2 h1.ne'⟩
  -- the two parts of the new arms
  set inner : ℂ → Set ℂ := fun u => (fun t : ℝ => ψ (twist c (t • b u))) '' Icc 0 1 with hinner
  set outer : ℂ → Set ℂ := fun u => (fun s : ℝ => s • u) '' Icc (τ u) 1 with houterdef
  -- an inner part meets an outer part at most in the first hit, on the same radius
  have hmixed : ∀ u ∈ dL, ∀ v ∈ dL, ∀ w, w ∈ inner u → w ∈ outer v → u = v ∧ w = τ v • v := by
    rintro u hu v hv w ⟨t, ht, rfl⟩ ⟨s, hs, hsw⟩
    simp only at hsw
    have h1 : φ (s • v) = twist c (t • b u) := by rw [hsw, hφΘ u hu t ht]
    have h2 : ‖φ (s • v)‖ = t := by rw [h1, hΘnorm u hu t ht.1]
    have h3 := houter v hv s hs
    have ht1 : t = 1 := le_antisymm ht.2 (h2 ▸ h3.1)
    have hsτ : s = τ v := h3.2 (by rw [h2, ht1])
    have h4 : ψ (twist c (t • b u)) = τ u • u := by
      rw [ht1, one_smul, twist_of_one_le c (hb1 u hu).ge, hψb u hu]
    rw [h4, hsτ] at hsw
    exact ⟨(hsmul_inj v hv u hu _ _ (hτ0 v hv) (hτ0 u hu).le hsw).symm, h4.trans hsw.symm⟩
  -- the new arms are arcs
  have harc : ∀ u ∈ dL, Jordan.IsArc (inner u ∪ outer u) 0 u := by
    intro u hu
    have h1 : Jordan.IsArc (inner u) 0 (τ u • u) := by
      have hc1 : ContinuousOn (fun t : ℝ => ψ (twist c (t • b u))) (Icc 0 1) :=
        hψc.comp (by fun_prop) fun t ht => hΘD u hu t ht
      have hi1 : InjOn (fun t : ℝ => ψ (twist c (t • b u))) (Icc 0 1) := by
        intro t ht t' ht' h
        have h2 := (twist c).injective (hψi (hΘD u hu t ht) (hΘD u hu t' ht') h)
        exact smul_left_injective ℝ (hb0 u hu) h2
      have h2 := Jordan.IsArc.of_Icc zero_lt_one hc1 hi1
      simp only [zero_smul, twist_zero, hψ0, one_smul, twist_of_one_le c (hb1 u hu).ge,
        hψb u hu] at h2
      exact h2
    have h2 : Jordan.IsArc (outer u) (τ u • u) u := by
      have hi2 : InjOn (fun s : ℝ => s • u) (Icc (τ u) 1) := fun s _ s' _ h =>
        smul_left_injective ℝ (hne0 u hu) h
      have h3 := Jordan.IsArc.of_Icc (hτ1 u hu) (γ := fun s : ℝ => s • u)
        (by fun_prop) hi2
      simp only [one_smul] at h3
      exact h3
    refine h1.union h2 (Subset.antisymm ?_ ?_)
    · rintro w ⟨hw1, hw2⟩
      exact (hmixed u hu u hu w hw1 hw2).2
    · rintro w rfl
      exact ⟨h1.right_mem, h2.left_mem⟩
  -- the new arms lie in the open half disc, apart from their ends
  have hball : ∀ u ∈ dL, inner u ∪ outer u ⊆ {z | ‖z‖ < 1 ∧ 0 < z.im} ∪ {0, u} := by
    rintro u hu w (⟨t, ht, rfl⟩ | ⟨s, hs, rfl⟩)
    · rcases eq_or_lt_of_le ht.1 with h | h
      · right
        left
        simp only [← h, zero_smul, twist_zero, hψ0]
      · left
        have hz := hΘD u hu t ht
        exact ⟨(hψ _ hz.1 hz.2).1, hψim _ hz (hΘim u hu t h ht.2)⟩
    · rcases eq_or_lt_of_le hs.2 with h | h
      · right
        right
        simp only [h, one_smul, mem_singleton_iff]
      · left
        have hs0 : 0 < s := lt_of_lt_of_le (hτ0 u hu) hs.1
        refine ⟨by simp only [hnorm u hu s hs0.le]; exact h, ?_⟩
        simp only [him]
        exact mul_pos hs0 (hdL' u hu)
  -- two new arms meet in the origin only
  have hzero : ∀ u ∈ dL, (0 : ℂ) ∈ inner u := fun u hu =>
    ⟨0, left_mem_Icc.2 zero_le_one, by simp only [zero_smul, twist_zero, hψ0]⟩
  have hdisj : ∀ u ∈ dL, ∀ v ∈ dL, u ≠ v →
      (inner u ∪ outer u) ∩ (inner v ∪ outer v) = {0} := by
    intro u hu v hv huv
    refine Subset.antisymm ?_ ?_
    · rintro w ⟨hwu | hwu, hwv | hwv⟩
      · obtain ⟨t, ht, rfl⟩ := hwu
        obtain ⟨t', ht', h⟩ := hwv
        have h1 : t' • b v = t • b u :=
          (twist c).injective (hψi (hΘD v hv t' ht') (hΘD u hu t ht) h)
        have h2 : t' = t := by
          rw [← hnormb v hv t' ht'.1, ← hnormb u hu t ht.1, h1]
        rcases eq_or_lt_of_le ht.1 with h3 | h3
        · simp only [← h3, zero_smul, twist_zero, hψ0, mem_singleton_iff]
        · rw [h2] at h1
          exact absurd (hbinj u hu v hv (smul_right_injective ℂ h3.ne' h1.symm)) huv
      · exact absurd (hmixed u hu v hv w hwu hwv).1 huv
      · exact absurd (hmixed v hv u hu w hwv hwu).1.symm huv
      · obtain ⟨s, hs, rfl⟩ := hwu
        obtain ⟨s', hs', h⟩ := hwv
        simp only at h
        exact absurd (hsmul_inj v hv u hu _ _ (lt_of_lt_of_le (hτ0 v hv) hs'.1)
          ((hτ0 u hu).le.trans hs.1) h).symm huv
    · rintro w rfl
      exact ⟨Or.inl (hzero u hu), Or.inl (hzero v hv)⟩
  -- the cone lemma for the half disc
  obtain ⟨H, hH, hHa⟩ := exists_homeomorph_halfCone (fun u : dL => (u : ℂ))
    (fun u => hdL u u.2) (fun u => hdL' u u.2) Subtype.val_injective
    (fun u : dL => inner u ∪ outer u) (fun u => harc u u.2) (fun u => hball u u.2)
    (fun u v huv => hdisj u u.2 v v.2 fun h => huv (Subtype.ext h))
  refine ⟨H, dL.image fun u => twistDir c * b u, hH, ?_, ?_, ?_, fun h => h.image _, ?_⟩
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    rw [norm_mul, norm_twistDir, one_mul, hb1 u hu]
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    refine twistDir_mul_im_pos ?_
    rw [hcabs, hb1 u hu, mul_one]
    exact lt_of_lt_of_le hc.2 (hδb u hu)
  · intro v hv
    obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
    exact hcK (b u) ⟨u, hu, rfl⟩
  · intro z hz hzim
    have hzD : z ∈ D := ⟨by linarith, hzim⟩
    constructor
    · rintro ⟨u, hu, t, ht, hw⟩
      have ht1 : t < 1 := by
        by_contra hge
        have h1 : ‖H.symm (ψ z)‖ = t := by
          rw [hw, ← Complex.real_smul, hnorm u hu t ht]
        have h2 : H (H.symm (ψ z)) = H.symm (ψ z) := hH _ (Or.inl (by rw [h1]; exact not_lt.1 hge))
        rw [H.apply_symm_apply] at h2
        have h3 := (hψ z hzD.1 hzD.2).1
        rw [h2, h1] at h3
        exact hge h3
      have h1 : ψ z ∈ inner u ∪ outer u := by
        have h2 : H.symm (ψ z) ∈ segment ℝ 0 u :=
          HalfCone.mem_segment_zero.2 ⟨t, ht, ht1.le, by rw [hw, Complex.real_smul]⟩
        have h3 := mem_image_of_mem H h2
        rw [H.apply_symm_apply, hHa ⟨u, hu⟩] at h3
        exact h3
      rcases h1 with ⟨t', ht', h⟩ | ⟨s, hs, h⟩
      · have h2 : twist c (t' • b u) = z := hψi (hΘD u hu t' ht') hzD h
        have h3 : t' < 1 / 2 := by
          rw [← hΘnorm u hu t' ht'.1, h2]
          exact hz
        refine ⟨twistDir c * b u, Finset.mem_image.2 ⟨u, hu, rfl⟩, t', ht'.1, ?_⟩
        rw [← h2, twist_of_le_half c (by rw [hnormb u hu t' ht'.1]; exact h3.le),
          Complex.real_smul]
        ring
      · simp only at h
        have h2 := (houter u hu s hs).1
        rw [h, hφψ z hzD.1 hzD.2] at h2
        linarith
    · rintro ⟨v, hv, t, ht, rfl⟩
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hv
      have ht2 : t < 1 / 2 := by
        have h1 : ‖(t : ℂ) * (twistDir c * b u)‖ = t := by
          rw [norm_mul, norm_mul, norm_twistDir, hb1 u hu, Complex.norm_real,
            Real.norm_of_nonneg ht, mul_one, mul_one]
        rw [h1] at hz
        exact hz
      have h1 : (t : ℂ) * (twistDir c * b u) = twist c (t • b u) := by
        rw [twist_of_le_half c (by rw [hnormb u hu t ht]; exact ht2.le), Complex.real_smul]
        ring
      have h2 : ψ ((t : ℂ) * (twistDir c * b u)) ∈ inner u ∪ outer u :=
        Or.inl ⟨t, ⟨ht, by linarith⟩, by rw [h1]⟩
      rw [← hHa ⟨u, hu⟩] at h2
      obtain ⟨w, hw, hwz⟩ := h2
      obtain ⟨t', ht', -, rfl⟩ := HalfCone.mem_segment_zero.1 hw
      rw [← hwz, H.symm_apply_apply]
      exact ⟨u, hu, t', ht', by rw [Complex.real_smul]⟩

end MarkedSurface
