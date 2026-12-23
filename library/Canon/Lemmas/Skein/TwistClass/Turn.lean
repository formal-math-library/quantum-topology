/-
The twist of a component turns once more about the centre line.
-/
import Canon.Lemmas.Skein.IsotopyExtension.TwistedThin
import Canon.Lemmas.Skein.OrientedFraming
import Canon.Lemmas.Skein.RelTwist.Self
import Canon.Lemmas.Skein.TwistClass.Angle
import Canon.Lemmas.Skein.TwistClass.Crossing
import Canon.Lemmas.Skein.TwistClass.Transition
import Canon.Lemmas.Skein.TwistClass.Window
import Canon.Lemmas.Skein.TwistLinking
import Canon.Lemmas.Skein.TwistedBandFamily

/-!
# The turn of a twist

Let the annulus `a` be the twist of the component `k` of a framed oriented link `b`.  With the
centre line parametrised as that of `b k`, the annulus `a` makes one full turn about the centre
line relative to `b k` (`Skein.HasRelTwist`).

## Main results

* `Skein.IsFramingTwistAt.exists_hasRelTwist`: the turn of a twist.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open StripSurgery

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [T2Space M] {o : Manifold.Orientation I M} {n : ℕ} {b : Fin n → ℝ × ℝ → M}
  {k : Fin n} {a : ℝ × ℝ → M}

/-- The centre line of a component runs along that of its twist, in the same direction. -/
theorem IsFramingTwistAt.exists_strictMono (h : IsFramingTwistAt o b k a) :
    ∃ ρ : ℝ → ℝ, StrictMono ρ ∧ ∀ s, b k (s, 0) = a (ρ s, 0) := by
  obtain ⟨ρ, hρ, hc⟩ := h.2.2.1
  obtain ⟨θ, hθ, hθ1, hθc⟩ := h.1.exists_core_reparam h.2.1 hρ hc
  have hint : ∀ (j : ℤ) s, θ (s + j) = θ s + j := fun j s => by
    have hper : Periodic (fun s => θ s - s) 1 := fun s => by
      simp only [hθ1]
      ring
    have h1 := hper.int_mul j s
    simp only [mul_one] at h1
    linarith
  have hinj : Injective θ := fun s s' hs => by
    obtain ⟨-, -, j, rfl⟩ := h.2.1.2.2.2.1 k k s 0 s' 0 (by simp) (by simp)
      (by rw [update_self, hθc, hθc, hs])
    rw [hint, left_eq_add] at hs
    rw [hs, add_zero]
  have hmono : StrictMono θ := (hθ.strictMono_of_inj hinj).resolve_right fun h1 => by
    linarith [h1 (lt_add_one (0 : ℝ)), hθ1 0]
  have hsurj : Surjective θ := fun s => mem_range_of_exists_le_of_exists_ge hθ
    ⟨0 + ⌊s - θ 0⌋, by linarith [hint ⌊s - θ 0⌋ 0, Int.floor_le (s - θ 0)]⟩
    ⟨0 + (⌊s - θ 0⌋ + 1 : ℤ), by
      rw [hint]
      push_cast
      linarith [Int.lt_floor_add_one (s - θ 0)]⟩
  refine ⟨_, (hmono.orderIsoOfSurjective θ hsurj).symm.strictMono, fun s => ?_⟩
  rw [hθc]
  congr 2
  exact ((hmono.orderIsoOfSurjective θ hsurj).apply_symm_apply s).symm

/-- **A twist turns once more about the centre line.**  The annulus `a`, with its centre line
parametrised as that of `b k`, makes one full turn about it relative to `b k`. -/
theorem IsFramingTwistAt.exists_hasRelTwist (h : IsFramingTwistAt o b k a) :
    ∃ G : ℝ × ℝ → M, IsBandFamily I (update b k G) ∧ (∀ s, G (s, 0) = b k (s, 0)) ∧
      band (update b k G) k = band (update b k a) k ∧
      HasRelTwist o (fun i x => b i (x.1 / (2 * Real.pi), x.2))
        (fun i x => update b k G i (x.1 / (2 * Real.pi), x.2)) (Pi.single k 1) := by
  obtain ⟨m, c, φ, i₀, t₀, l, e, hw, hl, hbc, hac⟩ := h.exists_window
  obtain ⟨Φ, K, hΦ, hK, hΦK, hbΦ⟩ := h.1.exists_isAnnulusReparam hw.isBandFamily hbc
  have hφ := hw.isOrientedBall
  have hflat := (isStripOn_twistedStrip Fin.elim0).flat
  have hey : ∀ {y : ℝ}, |y| ≤ 1 → |e * y| ≤ 1 := fun hy => by rwa [abs_mul, hw.abs_e, one_mul]
  -- the centre line in the window
  have hcr : ∀ s, |coord t₀ l (Φ (s, 0)).1| < 1 → coord t₀ l (Φ (s, 0)).1 ≠ 0 →
      (Φ (s, 0)).2 = 0 := fun s h1 h2 => by
    obtain ⟨ρ, -, hρ⟩ := h.exists_strictMono
    have hmem : b k (s, 0) ∈ band (update b k a) k :=
      ⟨(ρ s, 0), ⟨mem_univ _, by simp⟩, by rw [update_self, hρ]⟩
    rw [hac] at hmem
    obtain ⟨⟨σ, v⟩, ⟨-, hv⟩, hσ⟩ := hmem
    have hy := hΦ.abs_snd_le s 0 (by simp)
    have h3 := hw.apply_eq (τ := (Φ (s, 0)).1) (by linarith) hy
    have hball := StripSurgery.flat_mem_standardBall (t := coord t₀ l (Φ (s, 0)).1) (by linarith)
      (hey hy)
    rw [← hbΦ s 0 (by simp)] at hσ
    rcases strip_cases hw hflat i₀ σ (abs_le.2 hv) with ⟨-, h4, h5⟩ | ⟨h5, h6, -⟩
    · have h7 := hφ.2.2 ((isStripOn_twistedStrip Fin.elim0).mem _ (abs_le.1 h4) _
        (hey (abs_le.2 hv))) hball (h5.symm.trans (hσ.trans h3))
      have e0 : coord t₀ l σ = coord t₀ l (Φ (s, 0)).1 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 0) h7
      have e1 : e * v / 4 * Real.cos (twistAngle (coord t₀ l σ)) = e * (Φ (s, 0)).2 / 4 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h7
      have e2 : e * v / 4 * Real.sin (twistAngle (coord t₀ l σ)) = 0 :=
        congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 2) h7
      rw [(mul_eq_zero.1 e2).resolve_right (e0 ▸ sin_twistAngle_ne_zero h1 h2), zero_mul] at e1
      linear_combination (-4 * e) * e1 + -(Φ (s, 0)).2 * hw.e_mul_e
    · exact absurd ⟨_, hball, h3.symm.trans (hσ.symm.trans h5)⟩ h6
  have hcross := fun s hs => hw.crossing hΦ hK hΦK hcr (s := s) hs
  set T := StripSurgery.strip c φ i₀ t₀ l e twistedStrip with hT
  have hTb : IsBandFamily I T := hw.isBandFamily_twistedStrip
  have hcore : ∀ s, T i₀ (Φ (s, 0)) = b k (s, 0) := fun s => by
    have hy := hΦ.abs_snd_le s 0 (by simp)
    rw [← hbΦ s 0 (by simp)]
    by_cases h1 : |coord t₀ l (Φ (s, 0)).1| ≤ 3
    · refine (strip_eq_of_le hw hflat h1 hy).trans ((congrArg φ ?_).trans (hw.apply_eq h1 hy).symm)
      by_cases h2 : |coord t₀ l (Φ (s, 0)).1| < 1
      · simp [twistedStrip, (hcross s h2).1]
      · simp [twistedStrip, cos_sin_twistAngle (not_lt.1 h2)]
    · exact (strip_eq_of_lt_abs hw hflat (not_le.1 h1) hy).1
  have hGa : (T i₀ ∘ Φ) '' (univ ×ˢ Icc (-1 : ℝ) 1) = band (update b k a) k := by
    rw [hac]
    refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨s, t⟩, ⟨-, ht⟩, rfl⟩
      exact ⟨Φ (s, t), ⟨mem_univ _, abs_le.1 (hΦ.abs_snd_le s t (abs_le.2 ht))⟩, rfl⟩
    · rintro _ ⟨⟨s', t'⟩, ⟨-, ht'⟩, rfl⟩
      obtain ⟨s, t, ht, j, hj⟩ := hΦ.exists_eq s' t' (abs_le.2 ht')
      exact ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, by
        rw [comp_apply, hj]
        exact apply_add_int_of_periodic (hTb.2.1 i₀) j s' t'⟩
  have hG : IsBandFamily I (update b k (T i₀ ∘ Φ)) := by
    refine h.1.update (hTb.comp_annulusReparam (π := fun _ : Fin 1 => i₀)
      (injective_of_subsingleton _) fun _ => hΦ) fun i hi s t s' t' ht ht' h1 => ?_
    have h2 : b i (s, t) ∈ band (update b k a) k :=
      hGa.subset ⟨(s', t'), ⟨mem_univ _, abs_le.1 ht'⟩, h1.symm⟩
    exact disjoint_left.1 (h.2.1.pairwise_disjoint_band hi)
      ⟨(s, t), ⟨mem_univ _, abs_le.1 ht⟩, by rw [update_of_ne hi]⟩ h2
  refine ⟨T i₀ ∘ Φ, hG, hcore, by rw [band, update_self, hGa], fun i => ?_⟩
  have hgerm := h.1.isTwistedBandFamily.isTwistedBandGerm
  beta_reduce
  rcases eq_or_ne i k with rfl | hi
  · obtain ⟨θ, hθ, hθ1, hθs⟩ := hw.exists_angle hl hΦ hK hΦK hcross
      (g := fun x => b i (x.1 / (2 * Real.pi), x.2))
      (g' := fun x => (T i₀ ∘ Φ) (x.1 / (2 * Real.pi), x.2)) (fun s t ht => (hbΦ _ _ ht).symm)
      fun s t _ => rfl
    rw [update_self, Pi.single_eq_same]
    refine ⟨θ, hθ, fun s => by rw [hθ1, Int.cast_one, mul_one], fun s => (hθs s).imp_right ?_⟩
    exact fun ⟨hj, h1⟩ => ⟨hj, fun ⟨x, r, hr, h2⟩ => hgerm.not_exists_mfderiv_eq_smul_sub_smul i s
      ⟨x, r, hr, (congrArg (fun A : ℝ × ℝ →L[ℝ] E => A (0, 1)) h1).symm.trans h2⟩⟩
  · rw [update_of_ne hi, Pi.single_eq_of_ne hi]
    exact hasRelTwist_self o hgerm i

end Skein
