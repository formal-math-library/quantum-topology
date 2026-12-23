/-
The levels of the complexes of a path of data.
-/
import Canon.Lemmas.MonopoleFloer.Levels.DegreeExists
import Canon.Lemmas.MonopoleFloer.Levels.NearValues
import Canon.Lemmas.MonopoleFloer.Levels.StationaryLevels

/-!
# The levels of the complexes of a path of data

Regular data arise from the data of a path by small further perturbations.  The levels of their
complexes at near times lie near finitely many values, and the change is bounded by the slopes of
the levels of stationary pairs.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.exists_forall_levelAt_sub_le`: the levels of the complexes
  are near those of stationary pairs.
* `FurtherProofs.MonopoleKnot.DataPath.exists_values`: near times, for any path of data.
* `FurtherProofs.MonopoleKnot.DataPath.exists_values_of_rate`: levels that grow in proportion.
* `FurtherProofs.MonopoleKnot.DataPath.exists_values_of_slope_le`: a half-line.
-/

open scoped ContDiff Manifold Matrix Topology
open Filter Set Manifold MonopoleFloer FarTopology.InstantonClosed

noncomputable section

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y}
  {S : Set ℤ} {ν : ℝ → ℤ} {N : ℕ} {R : Type*} [CommRing R]

/-- The levels of the complexes are near those of stationary pairs without further perturbation. -/
theorem exists_forall_levelAt_sub_le {κ c₀ : ℝ → ℝ} {s η : ℝ} (hκ : 0 < κ s) (hη : 0 < η) :
    ∃ δ > 0, ∀ K ∈ P.complexes κ c₀ ν N R s δ, ∀ a : K.Generator, ∃ x,
      IsStationary (P.datum s).isLocalFrameOn (P.datum s).field (P.datum s).perturbation x ∧
        ∃ T ∈ symmOps _, ‖T - (P.datum s).zeroPart x‖ ≤ 1 ∧ ∃ m, (P.datum s).HasFlow T m ∧
          ∀ k, |K.level a k - P.levelAt κ c₀ s x (m - k) s| ≤ η := by
  obtain ⟨δ, hδ, h⟩ := SliceDatum.exists_forall_isSmallChange (D := P.datum s) (c := P.form s) rfl
    (η := min 1 (η / κ s)) (lt_min one_pos (div_pos hη hκ))
  refine ⟨δ, hδ, ?_⟩
  rintro K ⟨q, hq, hn, -, -, d, z, σ, i, hK⟩ a
  obtain ⟨x, hax⟩ := (i a).exists_isRepresentedBy
  have hx := hax.isMonopole
  obtain ⟨l, hl⟩ := SliceDatum.exists_hasFlow
    (D := { P.datum s with perturbation := q, isTame := hq })
    (SliceDatum.zeroPart_mem_symmOps hx.smooth)
  obtain ⟨x₀, hx₀, -, T, hT, hT1, m, hm, h1⟩ := h q hq hn x hx.toIsStationary l hl
  refine ⟨x₀, hx₀, T, hT, hT1.trans (min_le_left _ _), m, hm, fun k => ?_⟩
  have h0 : P.levelAt κ c₀ s x₀ (m - k) s = κ s * (P.datum s).value x₀ (m - k) + c₀ s :=
    congrArg (fun z => κ s * (P.datum s).value z (m - k) + c₀ s) transfer_self
  have h2 : K.level a k = κ s * ((P.datum s).perturb hq).value x (l - k) + c₀ s :=
    hK.level_eq hax hl k
  rw [h2, h0]
  simp only [SliceDatum.value, Int.cast_sub] at h1 ⊢
  rw [add_sub_add_right_eq_sub, ← mul_sub, abs_mul, abs_of_pos hκ, ← le_div_iff₀' hκ]
  refine le_trans (le_of_eq (congrArg _ ?_)) (h1.trans (min_le_right _ _))
  ring

/-- **The levels of the complexes** at near times lie near finitely many values. -/
theorem exists_values {κ c₀ : ℝ → ℝ} {t : ℝ} (hκ : ContDiffAt ℝ 1 κ t) (hκ0 : 0 < κ t)
    (hc₀ : ContDiffAt ℝ 1 c₀ t) {b c : ℝ} {M : ℝ → ℝ} (hM : ContinuousAt M t)
    (h : ∀ᶠ s in 𝓝 t, ∀ x, IsStationary (P.datum s).isLocalFrameOn (P.datum s).field
        (P.datum s).perturbation x → ∀ T ∈ symmOps _, ‖T - (P.datum s).zeroPart x‖ ≤ 1 →
      ∀ m, (P.datum s).HasFlow T m → ∀ k ∈ S, P.levelAt κ c₀ s x (m - k) s ≤ c + 1 →
        b ≤ P.levelAt κ c₀ s x (m - k) s ∧ |deriv (P.levelAt κ c₀ s x (m - k)) s| ≤ M s) :
    ∃ V : Set ℝ, V.Finite ∧ ∀ ε > 0, ∃ ρ > 0, ∀ s, |s - t| < ρ → ∀ η > 0, ∃ δ > 0,
      ∀ K ∈ P.complexes κ c₀ ν N R s δ, ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ c →
        ∃ v ∈ V, |K.level x k - v| ≤ (M t + ε) * |s - t| + η := by
  obtain ⟨V, hV, hV'⟩ := P.exists_forall_levelAt hκ hκ0 hc₀ b (c + 1)
  refine ⟨V, hV, fun ε hε => ?_⟩
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 (h.and ((hV' (ε / 2) (half_pos hε)).and
    ((hM.eventually_lt_const (lt_add_of_pos_right (M t) (half_pos hε))).and
      (hκ.continuousAt.eventually_const_lt hκ0))))
  refine ⟨ρ, hρ, fun s hs η hη => ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ := h1 hs
  obtain ⟨δ, hδ, h6⟩ := P.exists_forall_levelAt_sub_le (ν := ν) (N := N) (R := R) (c₀ := c₀) h5
    (lt_min one_pos hη)
  refine ⟨δ, hδ, fun K hK k hk a _ ha => ?_⟩
  obtain ⟨x, hx, T, hT, hT1, m, hm, h7⟩ := h6 K hK a
  have h8 := abs_le.1 ((h7 k).trans (min_le_left _ _))
  obtain ⟨h9, h10⟩ := h2 x hx T hT hT1 m hm k hk (by linarith)
  obtain ⟨v, hv, h11⟩ := h3 x hx (m - k) ⟨h9, by linarith⟩
  refine ⟨v, hv, (abs_sub_le _ (P.levelAt κ c₀ s x (m - k) s) _).trans ?_⟩
  rw [add_comm]
  refine add_le_add (h11.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
    ((h7 k).trans (min_le_right _ _))
  linarith

/-- **Levels that grow in proportion**: those of the complexes at near times lie near finitely many
values, and the distance is bounded by these values. -/
theorem exists_values_of_rate {κ c₀ : ℝ → ℝ} {t : ℝ} (hκ : ContDiffAt ℝ 1 κ t) (hκ0 : 0 < κ t)
    (hc₀ : ContDiffAt ℝ 1 c₀ t) {M : ℝ → ℝ} (hM : ContinuousAt M t)
    (h : ∀ᶠ s in 𝓝 t, ∀ x, IsStationary (P.datum s).isLocalFrameOn (P.datum s).field
        (P.datum s).perturbation x → ∀ T ∈ symmOps _, ‖T - (P.datum s).zeroPart x‖ ≤ 1 →
      ∀ m, (P.datum s).HasFlow T m → ∀ k ∈ S, 0 ≤ P.levelAt κ c₀ s x (m - k) s ∧
        |deriv (P.levelAt κ c₀ s x (m - k)) s| ≤ M s * P.levelAt κ c₀ s x (m - k) s) (c : ℝ) :
    ∃ V : Set ℝ, V.Finite ∧ ∀ ε > 0, ∃ ρ > 0, ∀ s, |s - t| < ρ → ∀ η > 0, ∃ δ > 0,
      ∀ K ∈ P.complexes κ c₀ ν N R s δ, ∀ k ∈ S, ∀ x, K.degree x = k → K.level x k ≤ c →
        ∃ v ∈ V, |K.level x k - v| ≤ (M t * v + ε) * |s - t| + η := by
  obtain ⟨V, hV, hV'⟩ := P.exists_forall_levelAt hκ hκ0 hc₀ 0 (c + 1)
  refine ⟨V, hV, fun ε hε => ?_⟩
  -- the rate at near times
  have h0 : ∀ᶠ s in 𝓝 t, |M s - M t| * (c + 1) + |M t| * ((|M s| * (c + 1) + ε) * |s - t|) <
      ε / 2 := by
    have h1 : ContinuousAt (fun s => |M s - M t| * (c + 1) +
      |M t| * ((|M s| * (c + 1) + ε) * |s - t|)) t := by fun_prop
    exact h1.eventually_lt_const (by simpa using half_pos hε)
  obtain ⟨ρ, hρ, h1⟩ := Metric.eventually_nhds_iff.1 (h.and ((hV' (ε / 2) (half_pos hε)).and
    (h0.and (hκ.continuousAt.eventually_const_lt hκ0))))
  refine ⟨ρ, hρ, fun s hs η hη => ?_⟩
  obtain ⟨h2, h3, h4, h5⟩ := h1 hs
  obtain ⟨δ, hδ, h6⟩ := P.exists_forall_levelAt_sub_le (ν := ν) (N := N) (R := R) (c₀ := c₀) h5
    (lt_min one_pos hη)
  refine ⟨δ, hδ, fun K hK k hk a _ ha => ?_⟩
  obtain ⟨x, hx, T, hT, hT1, m, hm, h7⟩ := h6 K hK a
  have h8 := abs_le.1 ((h7 k).trans (min_le_left _ _))
  obtain ⟨h9, h10⟩ := h2 x hx T hT hT1 m hm k hk
  obtain ⟨v, hv, h11⟩ := h3 x hx (m - k) ⟨h9, by linarith⟩
  refine ⟨v, hv, (abs_sub_le _ (P.levelAt κ c₀ s x (m - k) s) _).trans ?_⟩
  set L := P.levelAt κ c₀ s x (m - k) s
  rw [add_comm]
  refine add_le_add (h11.trans (mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)))
    ((h7 k).trans (min_le_right _ _))
  have h12 : M s * L ≤ |M s| * (c + 1) :=
    mul_le_mul (le_abs_self _) (by linarith) h9 (abs_nonneg _)
  have h13 : |L - v| ≤ (|M s| * (c + 1) + ε) * |s - t| :=
    h11.trans (mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _))
  have h14 := mul_le_mul_of_nonneg_left h13 (abs_nonneg (M t))
  have h15 : (M s - M t) * L ≤ |M s - M t| * (c + 1) :=
    mul_le_mul (le_abs_self _) (by linarith) h9 (abs_nonneg _)
  have h16 := (le_abs_self (M t * (L - v))).trans_eq (abs_mul _ _)
  linarith

/-- **The levels of the complexes** along a half-line are bounded, and they lie near finitely many
values, which move slowly if the levels of stationary pairs do so. -/
theorem exists_values_of_slope_le {κ : ℝ → ℝ} (hκ : ∀ t > 0, ContDiffAt ℝ 1 κ t)
    (hκ0 : ∀ t > 0, 0 < κ t) {c₀ C p : ℝ} (h : ∀ t ≥ C, ∀ x, IsStationary (P.datum t).isLocalFrameOn
        (P.datum t).field (P.datum t).perturbation x → ∀ T ∈ symmOps _,
      ‖T - (P.datum t).zeroPart x‖ ≤ 1 → ∀ m, (P.datum t).HasFlow T m → ∀ k ∈ S,
        let w := P.levelAt κ (fun _ => c₀) t x (m - k)
        |w t| ≤ C * t ∧ |deriv w t| ≤ C * (max (w t) 0 + 1) / t ^ p) :
    ∃ B ≥ 0, ∃ r₀ > 0, ∀ t ≥ r₀, (∃ V, ∃ δ > 0, ∀ K ∈ P.complexes κ (fun _ => c₀) ν N R t δ,
        ∀ k ∈ S, ∀ x, K.level x k ≤ V) ∧
      ∀ c ≥ 0, ∃ V : Set ℝ, V.Finite ∧ ∀ ε > 0, ∃ ρ > 0, ∀ s, |s - t| < ρ → ∀ η > 0, ∃ δ > 0,
        ∀ K ∈ P.complexes κ (fun _ => c₀) ν N R s δ, ∀ k ∈ S, ∀ x, K.degree x = k →
          K.level x k ≤ c → ∃ v ∈ V,
            |K.level x k - v| ≤ (B * (c + 1) / t ^ p + ε) * |s - t| + η := by
  set D := max C 1
  have hD1 : 1 ≤ D := le_max_right _ _
  have hCD : C ≤ D := le_max_left _ _
  refine ⟨2 * D, by positivity, D + 1, by linarith, fun t ht => ⟨?_, fun c hc => ?_⟩⟩ <;>
    have ht0 : 0 < t := by linarith
  · obtain ⟨δ, hδ, h1⟩ := P.exists_forall_levelAt_sub_le (ν := ν) (N := N) (R := R)
      (c₀ := fun _ => c₀) (hκ0 t ht0) one_pos
    refine ⟨C * t + 1, δ, hδ, fun K hK k hk a => ?_⟩
    obtain ⟨x, hx, T, hT, hT1, m, hm, h2⟩ := h1 K hK a
    have h3 := (h t (by linarith) x hx T hT hT1 m hm k hk).1
    linarith [(abs_le.1 (h2 k)).2, (abs_le.1 h3).2]
  obtain ⟨V, hV, h1⟩ := P.exists_values (ν := ν) (N := N) (R := R) (S := S) (b := -(D * (t + 1)))
    (c := c) (M := fun s => D * (c + 1 + 1) / s ^ p) (hκ t ht0) (hκ0 t ht0)
    (contDiffAt_const (c := c₀)) (continuousAt_const.div (continuousAt_id.rpow_const (.inl ht0.ne'))
      (Real.rpow_pos_of_pos ht0 _).ne') <| by
      filter_upwards [eventually_gt_nhds (show D < t by linarith),
        eventually_lt_nhds (lt_add_one t)]
        with s hs hs' x hx T hT hT1 m hm k hk hw
      have hs0 : 0 < s := by linarith
      obtain ⟨h1, h2⟩ := h s (hCD.trans hs.le) x hx T hT hT1 m hm k hk
      have h3 : C * s ≤ D * (t + 1) := mul_le_mul hCD hs'.le hs0.le (by linarith)
      refine ⟨by linarith [(abs_le.1 h1).1], h2.trans (div_le_div_of_nonneg_right ?_
        (Real.rpow_nonneg hs0.le _))⟩
      exact mul_le_mul hCD (add_le_add (max_le hw (by linarith)) le_rfl) (by positivity)
        (by linarith)
  refine ⟨V, hV, fun ε hε => ?_⟩
  obtain ⟨ρ, hρ, h2⟩ := h1 ε hε
  refine ⟨ρ, hρ, fun s hs η hη => ?_⟩
  obtain ⟨δ, hδ, h3⟩ := h2 s hs η hη
  refine ⟨δ, hδ, fun K hK k hk x hx hxc => ?_⟩
  obtain ⟨v, hv, h4⟩ := h3 K hK k hk x hx hxc
  refine ⟨v, hv, h4.trans ?_⟩
  have h5 : D * (c + 1 + 1) / t ^ p ≤ 2 * D * (c + 1) / t ^ p :=
    div_le_div_of_nonneg_right (by nlinarith) (Real.rpow_nonneg ht0.le _)
  gcongr

end FurtherProofs.MonopoleKnot.DataPath
