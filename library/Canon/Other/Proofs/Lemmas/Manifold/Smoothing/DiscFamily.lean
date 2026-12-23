import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.CollarDomain
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.DiscAvoid
import Canon.Other.Proofs.Lemmas.Manifold.Smoothing.EdgeDisc

/-!
# Disjoint thickened discs for finitely many null cores

Finitely many disjoint collars of bands in the level `H = 0`, whose cores bound discs running
into `0 < H`, give disjoint thickened discs, each a band about its core near its rim. They are
found one after another: the disc of the next core is made to avoid the discs found before it
above a small level, and then spans its core in the complement of thinner ones.

## Main definitions

* `Canon.Smoothing.RimDisc`: a thickened disc with rim in a collar.

## Main results

* `Canon.Smoothing.exists_discFamily`
-/

noncomputable section

open Set Filter Topology Metric Function
open scoped Manifold ContDiff

namespace Canon.Smoothing

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

variable {N : Type*} [TopologicalSpace N]

/-- A thickened disc in `0 ≤ H` which, up to the height `η`, is the standard band in the collar
`ι` scaled by `c`, moved by the motions `T r`, lies above that height elsewhere, and is relatively
open in the side. -/
structure RimDisc (H : N → ℝ) (ι : ℂ × ℝ → N) where
  /-- The motions of the annulus. -/
  T : ℝ → ℂ ≃ₜ ℂ
  /-- A compact set outside which they are trivial. -/
  K : Set ℂ
  /-- The scale of the collar. -/
  c : ℝ
  /-- The height of the band. -/
  η : ℝ
  /-- The half width of the band. -/
  δ : ℝ
  /-- The thickened disc. -/
  e : ℂ × ℝ → N
  c_pos : 0 < c
  c_le : c ≤ 1
  η_pos : 0 < η
  η_lt : η < 1 / 2
  δ_pos : 0 < δ
  δ_lt : δ < 1 / 2
  continuous_T : Continuous fun p : ℝ × ℂ => T p.1 p.2
  continuous_symm : Continuous fun p : ℝ × ℂ => (T p.1).symm p.2
  isCompact_K : IsCompact K
  norm_mem : ∀ z ∈ K, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)
  T_eq_self : ∀ r, ∀ z ∉ K, T r z = z
  T_of_le : ∀ r ≤ η / 2, ∀ z, T r z = z
  T_of_ge : ∀ r, η ≤ r → T r = T η
  continuousOn : ContinuousOn e (closedBall 0 1 ×ˢ Icc (-1) 1)
  injOn : InjOn e (closedBall 0 1 ×ˢ Icc (-1) 1)
  nonneg : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, 0 ≤ H (e p)
  rim : ∀ θ : ℂ, ‖θ‖ = 1 → ∀ r ∈ Icc 0 η, ∀ s ∈ Icc (-1 : ℝ) 1,
    (T r ((1 + δ * s) • θ), c * r) ∈ collarDomain ∧
      e ((1 - r) • θ, s) = ι (T r ((1 + δ * s) • θ), c * r)
  above : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1, ‖p.1‖ < 1 - η → c * η < H (e p)
  isOpen_in_side : ∃ O, IsOpen O ∧
    O ∩ {y | 0 ≤ H y} = e '' (closedBall 0 1 ×ˢ Ioo (-1) 1)

namespace RimDisc

variable {H : N → ℝ} {ι : ℂ × ℝ → N} (d : RimDisc H ι)

/-- Up to the height of its band a disc lies in the collar, at the height of the level of `H`. -/
theorem height_of_le (hιH : ∀ p ∈ collarDomain, H (ι p) = p.2) {p : ℂ × ℝ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : 1 - d.η ≤ ‖p.1‖) :
    d.e p ∈ ι '' collarDomain ∧ H (d.e p) = d.c * (1 - ‖p.1‖) := by
  have hn : ‖p.1‖ ≠ 0 := by linarith [d.η_lt]
  have hr : 1 - ‖p.1‖ ∈ Icc 0 d.η :=
    ⟨by linarith [mem_closedBall_zero_iff.1 hp.1], by linarith⟩
  obtain ⟨h1, h2⟩ := d.rim ((‖p.1‖⁻¹ : ℝ) • p.1)
    (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn]) _ hr p.2 hp.2
  rw [sub_sub_cancel, smul_smul, mul_inv_cancel₀ hn, one_smul] at h2
  exact ⟨h2 ▸ mem_image_of_mem ι h1, by rw [h2, hιH _ h1]⟩

/-- The part of a disc below the height of its band is in its collar. -/
theorem mem_collar (hιH : ∀ p ∈ collarDomain, H (ι p) = p.2) {p : ℂ × ℝ}
    (hp : p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1) (h : H (d.e p) ≤ d.c * d.η) :
    d.e p ∈ ι '' collarDomain :=
  (d.height_of_le hιH hp (le_of_not_gt fun h' => (d.above p hp h').not_ge h)).1

/-- A disc a quarter as thick. -/
def thin [T2Space N] : RimDisc H ι where
  T := d.T
  K := d.K
  c := d.c
  η := d.η
  δ := d.δ / 4
  e := fun p => d.e (p.1, p.2 / 4)
  c_pos := d.c_pos
  c_le := d.c_le
  η_pos := d.η_pos
  η_lt := d.η_lt
  δ_pos := by linarith [d.δ_pos]
  δ_lt := by linarith [d.δ_pos, d.δ_lt]
  continuous_T := d.continuous_T
  continuous_symm := d.continuous_symm
  isCompact_K := d.isCompact_K
  norm_mem := d.norm_mem
  T_eq_self := d.T_eq_self
  T_of_le := d.T_of_le
  T_of_ge := d.T_of_ge
  continuousOn := d.continuousOn.comp (by fun_prop) fun p hp =>
    ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  injOn p hp q hq h := by
    have hm : ∀ p ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1,
        (p.1, p.2 / 4) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
      ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
    have := Prod.mk.inj (d.injOn (hm p hp) (hm q hq) h)
    exact Prod.ext this.1 (by linarith [this.2])
  nonneg p hp := d.nonneg _ ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
  rim θ hθ r hr s hs := by
    simpa [show d.δ / 4 * s = d.δ * (s / 4) by ring] using
      d.rim θ hθ r hr (s / 4) ⟨by linarith [hs.1], by linarith [hs.2]⟩
  above p hp h := d.above _ ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩ h
  isOpen_in_side := by
    obtain ⟨O, hO, hOe⟩ := d.isOpen_in_side
    set B := closedBall (0 : ℂ) 1 ×ˢ (Icc (-1) (-(1 / 4)) ∪ Icc (1 / 4) 1 : Set ℝ)
    have hBD : B ⊆ closedBall 0 1 ×ˢ Icc (-1) 1 := Set.prod_mono_right
      (union_subset (Icc_subset_Icc le_rfl (by norm_num)) (Icc_subset_Icc (by norm_num) le_rfl))
    refine ⟨O \ d.e '' B, hO.sdiff (((isCompact_closedBall _ _).prod (isCompact_Icc.union
      isCompact_Icc)).image_of_continuousOn (d.continuousOn.mono hBD)).isClosed, ?_⟩
    ext y
    constructor
    · rintro ⟨⟨hyO, hyB⟩, hy⟩
      obtain ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩ := hOe.subset ⟨hyO, hy⟩
      have h1 : -(1 / 4) < s := lt_of_not_ge fun h => hyB ⟨(z, s), ⟨hz, .inl ⟨hs.1.le, h⟩⟩, rfl⟩
      have h2 : s < 1 / 4 := lt_of_not_ge fun h => hyB ⟨(z, s), ⟨hz, .inr ⟨h, hs.2.le⟩⟩, rfl⟩
      exact ⟨(z, 4 * s), ⟨hz, by linarith, by linarith⟩, by simp⟩
    · rintro ⟨⟨z, s⟩, ⟨hz, hs⟩, rfl⟩
      obtain ⟨h1, h2⟩ := hOe.ge ⟨(z, s / 4), ⟨hz, by linarith [hs.1], by linarith [hs.2]⟩, rfl⟩
      refine ⟨⟨h1, fun ⟨q, hq, hqe⟩ => ?_⟩, h2⟩
      have hmem : (z, s / 4) ∈ closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1 :=
        ⟨hz, by linarith [hs.1], by linarith [hs.2]⟩
      have := d.injOn (hBD hq) hmem hqe
      rw [this] at hq
      rcases hq.2 with h | h
      · linarith [h.2, hs.1]
      · linarith [h.1, hs.2]

end RimDisc

variable [ChartedSpace E3 N]

/-- The collar scaled by `c` is again a collar. -/
private theorem isLocalDiffeomorphAt_scale {ι : ℂ × ℝ → N} {c : ℝ} (hc : c ≠ 0) {p : ℂ × ℝ}
    (h : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι (p.1, c * p.2)) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun q : ℂ × ℝ => ι (q.1, c * q.2)) p := by
  let L : (ℂ × ℝ) ≃L[ℝ] ℂ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℂ).prodCongr (ContinuousLinearEquiv.smulLeft (Units.mk0 c hc))
  have hL : (⇑L.toDiffeomorph : ℂ × ℝ → ℂ × ℝ) = fun q => (q.1, c * q.2) := rfl
  have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) ∞ (fun q : ℂ × ℝ => (q.1, c * q.2)) p :=
    hL ▸ (L.toDiffeomorph.isLocalDiffeomorph p)
  exact h1.comp (𝓡 3) N h

variable [IsManifold (𝓡 3) ∞ N] [T2Space N] [SigmaCompactSpace N]

/-- The next disc: from finitely many discs over other collars, a disc over `ι` disjoint from
their thinner copies. -/
private theorem exists_next {J : Type*} [Finite J] {H : N → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {ι : ℂ × ℝ → N} {κ : J → ℂ × ℝ → N}
    (hd : ∀ p ∈ collarDomain, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ ι p)
    (hinj : InjOn ι collarDomain) (hιH : ∀ p ∈ collarDomain, H (ι p) = p.2)
    (hκH : ∀ j, ∀ p ∈ collarDomain, H (κ j p) = p.2)
    (hdisj : ∀ j, Disjoint (ι '' collarDomain) (κ j '' collarDomain))
    {F : ℂ → N} (hF : ContinuousOn F (closedBall 0 1))
    (hFι : ∀ z ∈ sphere (0 : ℂ) 1, F z = ι (z, 0)) (hFH : ∀ z ∈ ball (0 : ℂ) 1, 0 < H (F z))
    (d : ∀ j, RimDisc H (κ j))
    (hdd : Pairwise (Disjoint on fun j => (d j).e '' (closedBall 0 1 ×ˢ Icc (-1) 1))) :
    ∃ d₀ : RimDisc H ι, ∀ j, Disjoint (d₀.e '' (closedBall 0 1 ×ˢ Icc (-1) 1))
      ((d j).thin.e '' (closedBall 0 1 ×ˢ Icc (-1) 1)) := by
  classical
  have := Fintype.ofFinite J
  have : Nonempty N := ⟨F 0⟩
  set D := closedBall (0 : ℂ) 1 ×ˢ Icc (-1 : ℝ) 1
  have hHc : Continuous H := hH.continuous
  obtain ⟨ch, hsrc, hch⟩ := exists_collarChart isOpen_collarDomain hinj hd
  obtain rfl : (ch : ℂ × ℝ → N) = ι := funext hch
  obtain ⟨η₀, hη₀, hη₀1, hη₀le⟩ : ∃ η₀ > (0 : ℝ), η₀ ≤ 1 ∧ ∀ j, η₀ ≤ (d j).c * (d j).η := by
    obtain ⟨t, ht, hle⟩ := (Set.finite_range fun j => (d j).c * (d j).η).isCompact.exists_forall_le'
      (a := (0 : ℝ)) continuousOn_id (by rintro _ ⟨j, rfl⟩; exact mul_pos (d j).c_pos (d j).η_pos)
    exact ⟨min t 1, lt_min ht one_pos, min_le_right _ _,
      fun j => (min_le_left _ _).trans (hle _ ⟨j, rfl⟩)⟩
  have hlow : ∀ j, ∀ p ∈ D, H ((d j).e p) ≤ η₀ → (d j).e p ∉ ch '' collarDomain :=
    fun j p hp h hmem =>
    disjoint_left.1 (hdisj j) hmem ((d j).mem_collar (hκH j) hp (h.trans (hη₀le j)))
  have hcirc : ∀ z : ℂ, ‖z‖ = 1 → ∀ r ∈ Icc (0 : ℝ) (1 / 2), (z, r) ∈ ch.source := fun z hz r hr =>
    hsrc.symm ▸ ⟨by show ‖z‖ ∈ Ioo _ _; rw [hz]; norm_num, by linarith [hr.1], by linarith [hr.2]⟩
  -- push the disc above a small level
  have hFside : ∀ z ∈ closedBall (0 : ℂ) 1, 0 ≤ H (F z) ∧ (H (F z) = 0 → ‖z‖ = 1) := fun z hz => by
    rcases (mem_closedBall_zero_iff.1 hz).eq_or_lt with h | h
    · refine ⟨?_, fun _ => h⟩
      rw [hFι z (mem_sphere_zero_iff_norm.2 h), hιH _ (hsrc ▸ hcirc z h 0 ⟨le_rfl, by norm_num⟩)]
    · have := hFH z (mem_ball_zero_iff.2 h)
      exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  obtain ⟨η, σ, hη, hηη₀, hη2, hσc, -, -, hσ0, hσC⟩ := exists_collar_push
    (isOpen_Ioo.preimage continuous_norm) ch hsrc (subset_univ _) hHc.continuousOn (hsrc ▸ hιH)
    (isCompact_sphere (0 : ℂ) 1) (fun z hz => by
      show ‖z‖ ∈ Ioo _ _
      rw [mem_sphere_zero_iff_norm.1 hz]
      norm_num)
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn hF)
    (by rintro _ ⟨z, hz, rfl⟩; exact ⟨mem_univ _, (hFside z hz).1⟩)
    (by
      rintro _ ⟨z, hz, rfl⟩ h0
      have h := mem_sphere_zero_iff_norm.2 ((hFside z hz).2 h0)
      exact ⟨z, h, (hFι z h).symm⟩)
    hη₀
  -- avoid the discs above that level
  set Y : Set N := {y | η ≤ H y}
  have hηd : ∀ j, η < (d j).c * (d j).η := fun j => hηη₀.trans_le (hη₀le j)
  have hρ : ∀ j, 0 < 1 - η / (d j).c ∧ η / (d j).c < (d j).η := fun j => by
    have h2 : η / (d j).c < (d j).η := by rw [div_lt_iff₀ (d j).c_pos, mul_comm]; exact hηd j
    exact ⟨by linarith [(d j).η_lt], h2⟩
  have hlev : ∀ j, ∀ p ∈ D, (η ≤ H ((d j).e p) ↔ ‖p.1‖ ≤ 1 - η / (d j).c) := fun j p hp => by
    rcases lt_or_ge ‖p.1‖ (1 - (d j).η) with h | h
    · exact iff_of_true ((hηd j).le.trans ((d j).above p hp h).le) (by linarith [(hρ j).2])
    · rw [((d j).height_of_le (hκH j) hp h).2, ← div_le_iff₀' (d j).c_pos]
      constructor <;> intro h' <;> linarith
  let eY : J → ℂ × ℝ → N := fun j p => (d j).e ((1 - η / (d j).c) • p.1, p.2)
  have heY : ∀ j, ∀ p ∈ D, ((1 - η / (d j).c) • p.1, p.2) ∈ D ∧
      ‖(1 - η / (d j).c) • p.1‖ ≤ 1 - η / (d j).c := fun j p hp => by
    have h1 : ‖(1 - η / (d j).c) • p.1‖ ≤ 1 - η / (d j).c := by
      rw [norm_smul, Real.norm_of_nonneg (hρ j).1.le]
      exact mul_le_of_le_one_right (hρ j).1.le (mem_closedBall_zero_iff.1 hp.1)
    exact ⟨⟨mem_closedBall_zero_iff.2 (h1.trans (by linarith [div_pos hη (d j).c_pos])), hp.2⟩, h1⟩
  obtain ⟨G, hG, hGF, hGY⟩ := exists_disc_avoiding (Y := Y) eY
    (fun j => (d j).continuousOn.comp (by fun_prop) fun p hp => (heY j p hp).1)
    (fun j p hp q hq h => by
      obtain ⟨h1, h2⟩ := Prod.mk.inj ((d j).injOn (heY j p hp).1 (heY j q hq).1 h)
      exact Prod.ext (smul_right_injective ℂ (hρ j).1.ne' h1) h2)
    (fun j p hp => (hlev j _ (heY j p hp).1).2 (heY j p hp).2)
    (fun j => by
      obtain ⟨O, hO, hOe⟩ := (d j).isOpen_in_side
      refine ⟨O, hO, ext fun y => ⟨fun hy => ?_, ?_⟩⟩
      · obtain ⟨p, hp, rfl⟩ := hOe.subset ⟨hy.1, hη.le.trans hy.2⟩
        have hpD : p ∈ D := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
        refine ⟨((1 - η / (d j).c)⁻¹ • p.1, p.2), ⟨?_, hp.2⟩, by
          simp only [eY]
          rw [smul_smul, mul_inv_cancel₀ (hρ j).1.ne', one_smul]⟩
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hρ j).1.le,
          inv_mul_le_one₀ (hρ j).1]
        exact (hlev j p hpD).1 hy.2
      · rintro ⟨p, hp, rfl⟩
        have hpD : p ∈ D := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
        exact ⟨(hOe.ge ⟨_, ⟨(heY j p hpD).1.1, hp.2⟩, rfl⟩).1,
          (hlev j _ (heY j p hpD).1).2 (heY j p hpD).2⟩)
    (fun j k hjk => (hdd hjk).mono
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, (heY j p hp).1, rfl⟩)
      (by rintro _ ⟨p, hp, rfl⟩; exact ⟨_, (heY k p hp).1, rfl⟩))
    (F := σ ∘ F) (hσc.comp hF fun z hz => ⟨mem_univ _, (hFside z hz).1⟩)
    (fun z hz => (hσC _ (mem_image_of_mem F hz)).1)
    (fun j z hz ⟨p, hp, hpe⟩ => by
      have hz1 := mem_sphere_zero_iff_norm.1 hz
      have hmem := hcirc z hz1 η ⟨hη.le, hη2.le⟩
      have heq : (d j).e ((1 - η / (d j).c) • p.1, p.2) = ch (z, η) := by
        rw [← hσ0 z hz, ← hFι z hz]
        exact hpe
      refine hlow j _ (heY j p ⟨hp.1, Ioo_subset_Icc_self hp.2⟩).1 ?_ (heq ▸ ⟨_, hsrc ▸ hmem, rfl⟩)
      rw [heq, hιH _ (hsrc ▸ hmem)]
      exact hηη₀.le)
  -- down to the level along the collar
  set G' : ℂ → N := fun z => if ‖z‖ ≤ 1 / 2 then G ((2 : ℝ) • z)
    else ch ((‖z‖⁻¹ : ℝ) • z, 2 * η * (1 - ‖z‖))
  have hsource : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → ‖z‖ ≤ 1 →
      ((‖z‖⁻¹ : ℝ) • z, 2 * η * (1 - ‖z‖)) ∈ ch.source ∧
        2 * η * (1 - ‖z‖) ∈ Icc 0 η := fun z h1 h2 => by
    have hr : 2 * η * (1 - ‖z‖) ∈ Icc 0 η :=
      ⟨mul_nonneg (by linarith) (by linarith), by
        have := mul_le_mul_of_nonneg_left (show 1 - ‖z‖ ≤ 1 / 2 by linarith)
          (show (0 : ℝ) ≤ 2 * η by linarith)
        linarith⟩
    exact ⟨hcirc _ (norm_smul_inv_norm (norm_pos_iff.1 (by linarith))) _
      ⟨hr.1, hr.2.trans hη2.le⟩, hr⟩
  have h2mem : ∀ z : ℂ, ‖z‖ ≤ 1 / 2 → (2 : ℝ) • z ∈ closedBall (0 : ℂ) 1 := fun z h => by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_two]
    linarith
  have hG'out : ∀ z : ℂ, 1 / 2 ≤ ‖z‖ → G' z = ch ((‖z‖⁻¹ : ℝ) • z, 2 * η * (1 - ‖z‖)) :=
    fun z h => by
    rcases h.eq_or_lt with h | h
    · have hs : (2 : ℝ) • z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_two, ← h]; norm_num
      simp only [G', if_pos h.ge]
      rw [hGF hs, comp_apply, hFι _ hs, hσ0 _ hs, ← h, show (2 : ℝ) * η * (1 - 1 / 2) = η by ring,
        show ((1 / 2 : ℝ))⁻¹ = 2 by norm_num]
    · exact if_neg h.not_ge
  have hG'c : ContinuousOn G' (closedBall 0 1) := by
    set B₁ := closedBall (0 : ℂ) 1 ∩ {z | ‖z‖ ≤ 1 / 2}
    set B₂ := closedBall (0 : ℂ) 1 ∩ {z | 1 / 2 ≤ ‖z‖}
    have c1 : ContinuousOn G' B₁ := (hG.comp (f := fun z : ℂ => (2 : ℝ) • z) (by fun_prop)
      fun z hz => h2mem z hz.2).congr fun z hz => if_pos hz.2
    have c2 : ContinuousOn G' B₂ := (ch.continuousOn.comp
      (f := fun z : ℂ => ((‖z‖⁻¹ : ℝ) • z, 2 * η * (1 - ‖z‖)))
      (fun z hz => (((continuous_norm.continuousWithinAt).inv₀ (by
        have h' : 1 / 2 ≤ ‖z‖ := hz.2
        linarith)).smul continuousWithinAt_id).prodMk (by fun_prop))
      fun z hz => (hsource z hz.2 (mem_closedBall_zero_iff.1 hz.1)).1).congr
        fun z hz => hG'out z hz.2
    refine (c1.union_of_isClosed c2 (isClosed_closedBall.inter (isClosed_le continuous_norm
      continuous_const)) (isClosed_closedBall.inter (isClosed_le continuous_const
        continuous_norm))).mono fun z hz => ?_
    exact (le_total ‖z‖ (1 / 2)).imp (⟨hz, ·⟩) (⟨hz, ·⟩)
  -- the disc of `ι` in the complement of the thinner discs
  set c := η₀
  set A : Set ℂ := {z : ℂ | ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2)}
  set ι' : ℂ × ℝ → N := fun q => ch (q.1, c * q.2)
  have hscale : ∀ q ∈ A ×ˢ Ioo (-1 : ℝ) 1, (q.1, c * q.2) ∈ collarDomain := fun q hq => by
    have h : |c * q.2| ≤ |q.2| := by
      rw [abs_mul, abs_of_pos hη₀]
      exact mul_le_of_le_one_left (abs_nonneg _) hη₀1
    exact ⟨hq.1, abs_lt.1 (h.trans_lt (abs_lt.2 ⟨hq.2.1, hq.2.2⟩))⟩
  set Q := ⋃ j, (d j).thin.e '' D
  have hQ : IsClosed Q := isClosed_iUnion_of_finite fun j =>
    (((isCompact_closedBall _ _).prod isCompact_Icc).image_of_continuousOn
      (d j).thin.continuousOn).isClosed
  set W := ({y | H y ≠ 0} \ Q) ∪ ι' '' (A ×ˢ Ioo (-1) 1)
  have hι'eq : ι' '' (A ×ˢ Ioo (-1) 1) = ch '' (A ×ˢ Ioo (-c) c) := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact ⟨(q.1, c * q.2), ⟨hq.1, by linarith [mul_lt_mul_of_pos_left hq.2.1 hη₀],
        by linarith [mul_lt_mul_of_pos_left hq.2.2 hη₀]⟩, rfl⟩
    · rintro _ ⟨q, hq, rfl⟩
      refine ⟨(q.1, q.2 / c), ⟨hq.1, ?_, ?_⟩, by simp [ι', mul_div_cancel₀ _ hη₀.ne']⟩
      · rw [lt_div_iff₀ hη₀]; linarith [hq.2.1]
      · rw [div_lt_iff₀ hη₀]; linarith [hq.2.2]
  have hW : IsOpen W := by
    refine ((isOpen_ne_fun hHc continuous_const).sdiff hQ).union (hι'eq ▸ ?_)
    exact ch.isOpen_image_of_subset_source ((isOpen_Ioo.preimage continuous_norm).prod isOpen_Ioo)
      (hsrc.symm ▸ prod_mono_right (Ioo_subset_Ioo (by linarith) hη₀1))
  have hWd : ∀ j, ∀ p ∈ D, (d j).thin.e p ∉ W := fun j p hp h => by
    rcases h with h | h
    · exact h.2 (mem_iUnion.2 ⟨j, mem_image_of_mem _ hp⟩)
    · rw [hι'eq] at h
      obtain ⟨q, hq, hqe⟩ := h
      have hqB : q ∈ collarDomain := ⟨hq.1, Ioo_subset_Ioo (by linarith) hη₀1 hq.2⟩
      refine hlow j (p.1, p.2 / 4) ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩ ?_
        ⟨q, hqB, hqe⟩
      rw [show (d j).e (p.1, p.2 / 4) = ch q from hqe.symm, hιH _ hqB]
      exact hq.2.2.le
  have hHW : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => H y / c) W :=
    (hH.div_const c).contMDiffOn
  have hι'W : MapsTo ι' (A ×ˢ Ioo (-1) 1) W := fun q hq => .inr (mem_image_of_mem ι' hq)
  have hι'H : ∀ q ∈ A ×ˢ Ioo (-1 : ℝ) 1, H (ι' q) / c = q.2 := fun q hq => by
    rw [hιH _ (hscale q hq)]
    exact mul_div_cancel_left₀ _ hη₀.ne'
  have hlevel : ∀ y ∈ W, H y / c = 0 → ∃ z : ℂ, ‖z‖ ∈ Ioo (1 / 2 : ℝ) (3 / 2) ∧ ι' (z, 0) = y := by
    rintro y (hy | ⟨q, hq, rfl⟩) h0
    · exact absurd ((div_eq_zero_iff.1 h0).resolve_right hη₀.ne') hy.1
    · rw [hι'H q hq] at h0
      exact ⟨q.1, hq.1, congrArg ι' (Prod.ext rfl h0.symm)⟩
  have hG'W : MapsTo G' (closedBall 0 1) {y | y ∈ W ∧ 0 ≤ H y / c} := fun z hz => by
    rcases le_or_gt ‖z‖ (1 / 2) with h | h
    · obtain ⟨hY, hQz⟩ := hGY (h2mem z h)
      rw [show G' z = G ((2 : ℝ) • z) from if_pos h]
      have hpos : η ≤ H (G ((2 : ℝ) • z)) := hY
      refine ⟨.inl ⟨(hη.trans_le hpos).ne', fun hmem => hQz ?_⟩, div_nonneg (by linarith) hη₀.le⟩
      obtain ⟨j, p, hp, hpe⟩ := mem_iUnion.1 hmem
      have hpe' : (d j).e (p.1, p.2 / 4) = G ((2 : ℝ) • z) := hpe
      have hD4 : (p.1, p.2 / 4) ∈ D := ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩
      have hle := (hlev j _ hD4).1 (hpe' ▸ hpos)
      refine mem_iUnion.2 ⟨j, ((1 - η / (d j).c)⁻¹ • p.1, p.2 / 4),
        ⟨?_, by linarith [hp.2.1], by linarith [hp.2.2]⟩, ?_⟩
      · rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg (hρ j).1.le,
          inv_mul_le_one₀ (hρ j).1]
        exact hle
      · simp only [eY]
        rw [smul_smul, mul_inv_cancel₀ (hρ j).1.ne', one_smul, hpe']
    · obtain ⟨hs, hr⟩ := hsource z h.le (mem_closedBall_zero_iff.1 hz)
      rw [hG'out z h.le]
      refine ⟨.inr (hι'eq ▸ ⟨_, ⟨(hsrc ▸ hs).1, by linarith [hr.1], by linarith [hr.2]⟩, rfl⟩), ?_⟩
      rw [hιH _ (hsrc ▸ hs)]
      exact div_nonneg hr.1 hη₀.le
  have hG'ι : ∀ z ∈ sphere (0 : ℂ) 1, G' z = ι' (z, 0) := fun z hz => by
    have hz1 := mem_sphere_zero_iff_norm.1 hz
    rw [hG'out z (by linarith)]
    simp [ι', hz1]
  obtain ⟨T, K, θη, δ, e, h1, h2, h3, -, h5, -, h7, h8, h9, h10, h11, h12, h13, h14, h15, h16, -,
      h18, h19, O, hO, hOe⟩ := exists_edgeDisc (by norm_num) (by norm_num) (by norm_num) hW hHW
    (hinj.comp (fun q _ q' _ h => Prod.ext (Prod.mk.inj h).1
      (mul_left_cancel₀ hη₀.ne' (Prod.mk.inj h).2)) hscale)
    (fun q hq => isLocalDiffeomorphAt_scale hη₀.ne' (hd _ (hscale q hq))) hι'W hι'H hlevel hG'c
    hG'W hG'ι
  have hes : ∀ p ∈ D, e p ∈ W ∧ 0 ≤ H (e p) := fun p hp =>
    ⟨(h16 hp).1, (div_nonneg_iff.1 (h16 hp).2).elim And.left fun h => absurd h.2 hη₀.not_ge⟩
  refine ⟨⟨T, K, c, θη, δ, e, hη₀, hη₀1, h1, h2, h3, by linarith, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, fun p hp => (hes p hp).2, fun θ hθ r hr s hs => ⟨?_, h18 θ hθ r hr s hs⟩,
    fun p hp h => ?_, O ∩ W, hO.inter hW, ?_⟩, fun j => disjoint_left.2 ?_⟩
  · refine hscale (_, r) ⟨?_, by linarith [hr.1], by linarith [hr.2]⟩
    have hband : (1 + δ * s) • θ ∈ A := by
      obtain ⟨hs1, hs2⟩ := abs_le.1 (show |δ * s| ≤ δ by
        rw [abs_mul, abs_of_pos h3]; exact mul_le_of_le_one_right h3.le (abs_le.2 hs))
      show ‖_‖ ∈ Ioo _ _
      rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (by linarith)]
      exact ⟨by linarith, by linarith⟩
    by_contra hout
    exact hout ((((T r).injective (h11 r _ fun hK => hout (h10 _ hK)))).symm ▸ hband)
  · have := h19 p hp h
    rw [lt_div_iff₀ hη₀] at this
    linarith
  · refine ext fun y => ⟨fun ⟨⟨hyO, hyW⟩, hy⟩ => hOe.subset ⟨hyO, hyW, div_nonneg hy hη₀.le⟩, ?_⟩
    rintro ⟨p, hp, rfl⟩
    have hpD : p ∈ D := ⟨hp.1, Ioo_subset_Icc_self hp.2⟩
    exact ⟨⟨(hOe.ge ⟨p, hp, rfl⟩).1, (hes p hpD).1⟩, (hes p hpD).2⟩
  · rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hqe⟩
    exact hWd j q hq (hqe ▸ (hes p hp).1)

/-- Finitely many disjoint collars of bands in the level whose cores bound discs into `0 < H` have
disjoint thickened discs. -/
theorem exists_discFamily {J : Type*} [Finite J] {H : N → ℝ}
    (hH : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ H) {ι : J → ℂ × ℝ → N}
    (hd : ∀ j, ∀ p ∈ collarDomain, IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (ι j) p)
    (hinj : ∀ j, InjOn (ι j) collarDomain)
    (hdisj : Pairwise (Disjoint on fun j => ι j '' collarDomain))
    (hιH : ∀ j, ∀ p ∈ collarDomain, H (ι j p) = p.2)
    (hnull : ∀ j, ∃ F : ℂ → N, ContinuousOn F (closedBall 0 1) ∧
      (∀ z ∈ sphere (0 : ℂ) 1, F z = ι j (z, 0)) ∧ ∀ z ∈ ball (0 : ℂ) 1, 0 < H (F z)) :
    ∃ d : ∀ j, RimDisc H (ι j),
      Pairwise (Disjoint on fun j => (d j).e '' (closedBall 0 1 ×ˢ Icc (-1) 1)) := by
  classical
  have := Fintype.ofFinite J
  suffices h : ∀ s : Finset J, ∃ d : ∀ j : s, RimDisc H (ι j),
      Pairwise (Disjoint on fun j => (d j).e '' (closedBall 0 1 ×ˢ Icc (-1) 1)) by
    obtain ⟨d, hd'⟩ := h Finset.univ
    exact ⟨fun j => d ⟨j, Finset.mem_univ j⟩, fun j k hjk => hd' (by simpa using hjk)⟩
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨fun j => absurd j.2 (Finset.notMem_empty _),
      fun j => absurd j.2 (Finset.notMem_empty _)⟩
  | @insert k s hk ih =>
    obtain ⟨d, hdd⟩ := ih
    obtain ⟨F, hF, hFι, hFH⟩ := hnull k
    obtain ⟨d₀, hd₀⟩ := exists_next hH (hd k) (hinj k) (hιH k) (κ := fun j : s => ι j)
      (fun j => hιH j) (fun j => hdisj fun h => hk (h ▸ j.2)) hF hFι hFH d hdd
    let d' : ∀ j : ↥(insert k s), RimDisc H (ι j) := fun j =>
      if h : (j : J) = k then h.symm ▸ d₀
      else (d ⟨j, (Finset.mem_insert.1 j.2).resolve_left h⟩).thin
    refine ⟨d', fun a b hab => ?_⟩
    obtain ⟨a, ha⟩ := a
    obtain ⟨b, hb⟩ := b
    have hab' : a ≠ b := fun h => hab (Subtype.ext h)
    simp only [onFun, d']
    by_cases h1 : a = k
    · subst h1
      rw [dif_pos rfl, dif_neg (Ne.symm hab')]
      exact hd₀ _
    by_cases h2 : b = k
    · subst h2
      rw [dif_neg h1, dif_pos rfl]
      exact (hd₀ _).symm
    rw [dif_neg h1, dif_neg h2]
    have hsub : ∀ (j : s), (d j).thin.e '' (closedBall 0 1 ×ˢ Icc (-1) 1) ⊆
        (d j).e '' (closedBall 0 1 ×ˢ Icc (-1) 1) := fun j => image_subset_iff.2 fun p hp =>
      ⟨(p.1, p.2 / 4), ⟨hp.1, by linarith [hp.2.1], by linarith [hp.2.2]⟩, rfl⟩
    exact (hdd fun h => hab' (congrArg Subtype.val h)).mono (hsub _) (hsub _)

end Canon.Smoothing

end
