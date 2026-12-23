import Canon.Other.Proofs.Lemmas.Manifold.CompactInverseFunction
import Canon.Other.Proofs.Lemmas.Manifold.CompactSupportFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.BandFlow
import Canon.Other.Proofs.Lemmas.Manifold.Sutured.Frame.Slide.MouthPlane

/-!
# Coordinates on the band of a core

The band of a core is the product of its mouth, the unit disc of a plane in the edge, and the
interval of heights: the flow of the band carries the plane up at unit speed, keeps the core near
the rim and keeps a third function near the set where it is asked to.

## Main results

* `Canon.Sutured.exists_bandCoordinates`
-/

noncomputable section

open Set Metric Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.Sutured

variable {N : Type} [TopologicalSpace N] [T2Space N] [SigmaCompactSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]

/-- **The coordinates of a band.** -/
theorem exists_bandCoordinates {h k q : N → ℝ} (hh : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ h)
    (hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k) (hq : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ q) {η : ℝ} (hη : 0 < η)
    (hC : IsCompact {x | h x ∈ Icc 0 η ∧ 0 ≤ k x}) {Z : Set N} (hZ : IsClosed Z)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hedge : ∀ x, h x = 0 → k x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, k y)) x))
    (hdh : ∀ x, h x ∈ Icc 0 η → 0 ≤ k x → mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x ≠ 0)
    (hhk : ∀ x, h x ∈ Icc 0 η → k x = 0 →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ) (fun y => (h y, k y)) x))
    (hZk : ∀ x ∈ Z, k x = 0 ∧ q x = 0)
    (hhkq : ∀ x ∈ Z, h x ∈ Icc 0 η →
      Surjective (mfderiv (𝓡 3) 𝓘(ℝ, ℝ × ℝ × ℝ) (fun y => (h y, k y, q y)) x))
    (hZloc : ∀ x ∈ Z, h x ∈ Icc 0 η →
      ∀ᶠ y in 𝓝 x, h y ∈ Icc 0 η → k y = 0 → q y = 0 → y ∈ Z)
    (m : {x | h x = 0 ∧ 0 ≤ k x} ≃ₜ closedBall (0 : ℂ) 1) :
    ∃ E : OpenPartialHomeomorph (ℂ × ℝ) N, closedBall 0 1 ×ˢ Icc 0 η ⊆ E.source ∧
      ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ E ∧
      ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ × ℝ) ∞ E.symm E.target ∧
      (∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc 0 η, ∀ᶠ r in 𝓝 p, h (E r) = r.2 ∧
        (0 ≤ k (E r) ↔ ‖r.1‖ ≤ 1) ∧ (k (E r) = 0 ↔ ‖r.1‖ = 1)) ∧
      (∀ x, h x ∈ Icc 0 η → 0 ≤ k x → ∃ z ∈ closedBall (0 : ℂ) 1, E (z, h x) = x) ∧
      ∀ u : ℂ, ‖u‖ = 1 → ∀ t ∈ Icc 0 η, (E (u, t) ∈ Z ↔ E (u, 0) ∈ Z) ∧
        (E (u, 0) ∈ Z → (∀ᶠ r in 𝓝 (u, t), q (E r) = q (E (r.1, 0))) ∧
          fderiv ℝ (fun z => q (E (z, 0))) u (u * Complex.I) ≠ 0) := by
  have := ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) N
  obtain ⟨X, C, V, W, hX, hCc, hX0, -, -, -, -, -, -, hflow⟩ :=
    exists_bandField hh hk hq hC hZ hdh hhk hZk hhkq hZloc
  obtain ⟨Φ, h0, hadd, hint, -⟩ := exists_flow_of_eq_zero hX hCc hX0
  have hΦ := contMDiff_flow_of_eq_zero hX h0 hint hCc hX0
  have hline := hflow Φ h0 hint hΦ.continuous
  obtain ⟨j, hj, hji, hjh, hjL, hjk, hjsurj, hjq⟩ := exists_mouthPlane hh hk hreg hedge m
  let f : ℂ × ℝ → N := fun p => Φ p.2 (j p.1)
  have hf : ContMDiff 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ f :=
    hΦ.comp (contDiff_snd.contMDiff.prodMk (hj.comp contDiff_fst.contMDiff))
  have hcore : ∀ z : ℂ, ‖z‖ ≤ 1 → ∀ t ∈ Icc 0 η, 0 ≤ k (f (z, t)) ∧ h (f (z, t)) = t ∧
      (k (f (z, t)) = 0 ↔ ‖z‖ = 1) ∧ (f (z, t) ∈ Z ↔ j z ∈ Z) ∧
      ∀ᶠ r in 𝓝 (z, t), h (f r) = r.2 ∧ (‖z‖ = 1 → k (f r) = k (j r.1)) ∧
        (j z ∈ Z → q (f r) = q (j r.1)) := fun z hz t ht => by
    obtain ⟨h1, h2, h3, h4, hev⟩ := hline (j z) (by rw [hjh]; exact ⟨le_rfl, hη.le⟩)
      ((hjk z).1.2 hz) t (by rw [hjh, zero_add]; exact ht)
    rw [hjh, zero_add] at h2
    refine ⟨h1, h2, h3.trans (hjk z).2, h4, ?_⟩
    filter_upwards [((continuous_snd.prodMk (hj.continuous.comp continuous_fst)).tendsto
      (z, t)).eventually hev] with r ⟨hr1, hr2, hr3⟩
    simp only [comp_apply, hjh, zero_add] at hr1
    exact ⟨hr1, fun hz1 => hr2 ((hjk z).2.2 hz1), hr3⟩
  set K := closedBall (0 : ℂ) 1 ×ˢ Icc (0 : ℝ) η
  have hmem : ∀ p ∈ K, ‖p.1‖ ≤ 1 ∧ p.2 ∈ Icc 0 η := fun p hp =>
    ⟨mem_closedBall_zero_iff.1 hp.1, hp.2⟩
  obtain ⟨E, hKE, -, hEf, -, hEs'⟩ := exists_openPartialHomeomorph_of_leftInverse
    (I := 𝓘(ℝ, ℂ × ℝ)) (J := 𝓡 3) (by simp [Complex.finrank_real_complex]) (f := f)
    ((isCompact_closedBall (0 : ℂ) 1).prod (isCompact_Icc (a := (0 : ℝ)) (b := η))) isOpen_univ
    (subset_univ K) hf.contMDiffOn
    (fun p hp r hr hpr => by
      obtain ⟨hp1, hp2⟩ := hmem p hp
      obtain ⟨hr1, hr2⟩ := hmem r hr
      have h1 : h (f p) = p.2 := (hcore _ hp1 _ hp2).2.1
      have h2 : h (f r) = r.2 := (hcore _ hr1 _ hr2).2.1
      have ht : p.2 = r.2 := by rw [← h1, hpr, h2]
      refine Prod.ext (hji ?_) ht
      calc j p.1 = Φ (-p.2) (f p) := by rw [← hadd, neg_add_cancel, h0]
        _ = Φ (-r.2) (f r) := by rw [hpr, ht]
        _ = j r.1 := by rw [← hadd, neg_add_cancel, h0])
    fun p hp => by
      obtain ⟨L, hL, hLj⟩ := hjL p.1
      obtain ⟨hp1, hp2⟩ := hmem p hp
      obtain ⟨-, hhp, -, -, hev⟩ := hcore _ hp1 _ hp2
      refine ⟨fun y => (L (Φ (-h y) y), h y), ?_, ?_⟩
      · refine ContMDiffAt.prodMk_space (ContMDiffAt.comp (g := L) (f p) ?_
          ((hΦ.comp (hh.neg.prodMk contMDiff_id)).contMDiffAt)) hh.contMDiffAt
        have h1 : Φ (-h (f p)) (f p) = j p.1 := by rw [hhp, ← hadd, neg_add_cancel, h0]
        show ContMDiffAt (𝓡 3) 𝓘(ℝ, ℂ) ∞ L (Φ (-h (f p)) (f p))
        rw [h1]
        exact hL
      · filter_upwards [hev, (continuous_fst.tendsto p).eventually hLj] with r hr hrL
        rw [hr.1, ← hadd, neg_add_cancel, h0, hrL]
  refine ⟨E, hKE, hEf ▸ hf, hEs', fun p hp => ?_, fun x hxI hxk => ?_, fun u hu t ht => ?_⟩
  · obtain ⟨hp1, hp2⟩ := hmem p hp
    obtain ⟨hk0, -, hk1, -, hev⟩ := hcore _ hp1 _ hp2
    rw [hEf]
    rcases hp1.lt_or_eq with h | h
    · filter_upwards [hev, ((hk.continuous.comp hf.continuous).tendsto p).eventually_const_lt
          (hk0.lt_of_ne' fun h' => h.ne (hk1.1 h')),
        ((continuous_norm.comp continuous_fst).tendsto p).eventually_lt_const h] with r hr hr2 hr3
      simp only [comp_apply] at hr2 hr3
      exact ⟨hr.1, iff_of_true hr2.le hr3.le, iff_of_false hr2.ne' hr3.ne⟩
    · filter_upwards [hev] with r hr
      rw [hr.2.1 h]
      exact ⟨hr.1, hjk r.1⟩
  · obtain ⟨h1, h2, -⟩ := hline x hxI hxk (-h x) (by rw [add_neg_cancel]; exact ⟨le_rfl, hη.le⟩)
    rw [add_neg_cancel] at h2
    obtain ⟨z, hz⟩ := hjsurj _ h2 h1
    refine ⟨z, mem_closedBall_zero_iff.2 ((hjk z).1.1 (by rw [hz]; exact h1)), ?_⟩
    rw [hEf]
    show Φ (h x) (j z) = x
    rw [hz, ← hadd, add_neg_cancel, h0]
  · obtain ⟨-, -, -, h4, hev⟩ := hcore u hu.le t ht
    have hE0 : ∀ z, E (z, 0) = j z := fun z => by rw [hEf]; exact h0 _
    simp only [hE0, hEf] at h4 ⊢
    refine ⟨h4, fun huZ => ⟨hev.mono fun r hr => hr.2.2 huZ, hjq q hq u hu ?_⟩⟩
    exact hhkq _ huZ (by rw [hjh]; exact ⟨le_rfl, hη.le⟩)

end Canon.Sutured

end
