/-
Turning a unit field until it is constant on small handles.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandles
import Canon.Lemmas.SeibergWitten.VortexSurface.SqueezedTube
import Canon.Lemmas.SeibergWitten.VortexSurface.TurnedBall

/-!
# Turning a unit field on small handles

The small handles of an aligned field lie in disjoint balls, far from the short orbit. So every unit
field can be turned until it is constant on each of them and standard near the short orbit.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_isUnitHomotopic`
-/

open Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M : Type} {S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **Every direction can be turned** so that it is standard near the short orbit, and constant on
all small handles in the flat balls about the zeros. -/
theorem PlugField.exists_isUnitHomotopic (F : PlugField o ι a b c thin T L) {r : ℝ}
    (hr : r < F.short.radius) {m : M → Fin 3 → ℝ} (hm : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ m)
    (hm1 : ∀ x, m x ⬝ᵥ m x = 1) :
    ∃ (h : M → ℍ[ℝ]) (n : M → Fin 3 → ℝ), IsUnitHomotopic h ∧
      ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ n ∧ (∀ x, n x ⬝ᵥ n x = 1) ∧
      (∀ x, imQ (n x) = star (h x) * imQ (m x) * h x) ∧
      (∀ x ∈ F.short.image r, n x = ![-1, 0, 0]) ∧ ∀ B, ∀ᶠ μ in 𝓝[>] (0 : ℝ),
        ∀ {thin' : Set (S × ℝ)} {F' : PlugField o ι a b c thin' T L} {w d ε δ : ℝ} {H : Handle w d}
          {A : Set M} {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ}
          (N : AlignedField F' A H P ν ε δ μ B), N.IsFlat F.scale (Sum.elim F.lower F.upper) →
            ∀ j, ∃ n₀, ∀ x ∈ (N.handle j).target, n x = n₀ := by
  have hf := F.isFlatZero
  set f := Sum.elim F.lower F.upper
  have hK : IsClosed (F.short '' {p | ‖p.2‖ ≤ r}) := EmbeddedContact.Flat.isClosed_image_of_eq_iff
    F.short.period_pos hr F.short.contMDiffOn.continuousOn F.short.eq_iff
  have h0 (j) : f j 0 ∉ F.short '' {p | ‖p.2‖ ≤ r} := by
    rintro ⟨p, hp, h2⟩
    have h3 := (hf j).field_zero
    rw [← h2, F.field_short p (lt_of_le_of_lt hp hr)] at h3
    exact one_ne_zero (congrFun h3 0)
  obtain ⟨k, hk, n, hn, hkn, h4⟩ := exists_isUnitHomotopic_tube F.isFrame F.short hr hm hm1
  by_cases h : Pairwise fun i j => f i 0 ≠ f j 0
  swap
  · refine ⟨k, n, hk, hn, dotProduct_self_of_imQ_eq hk hm1 hkn, hkn, h4, fun B => .of_forall
      fun μ thin' F' w d ε δ H A P ν N hN j => ⟨0, fun x hx => absurd (fun i j hij h1 => ?_) h⟩⟩
    have hB : 0 < B := (norm_nonneg _).trans_lt (mem_ball_zero_iff.1
      ((N.isScaled _).source_eq ▸ (N.handle _).map_target hx))
    have h2 (i) : f i 0 ∈ (N.handle i).target := by
      rw [hN.apply_zero hB]
      exact (N.handle i).map_source ((N.isScaled i).source_eq ▸ mem_ball_self hB)
    exact disjoint_left.1 (N.disjoint_wide hij) (.inl (h2 i)) (.inl (h1 ▸ h2 j))
  obtain ⟨U, hU, hUd⟩ := (finite_range fun j => f j 0).t2_separation
  have h1 : ∀ᶠ q in 𝓝 (0 : ℂ × ℝ), ∀ j, q ∈ (f j).source ∧ f j q ∈ U (f j 0) ∧
      f j q ∉ F.short '' {p | ‖p.2‖ ≤ r} := by
    refine eventually_all.2 fun j => ?_
    have h2 : (0 : ℂ × ℝ) ∈ (f j).source := by simp [(hf j).source_eq]
    have h3 := (f j).continuousAt h2
    filter_upwards [(f j).open_source.mem_nhds h2, h3.eventually_mem ((hU _).2.mem_nhds (hU _).1),
      h3.eventually_mem (hK.isOpen_compl.mem_nhds (h0 j))] with q h4 h5 h6 using ⟨h4, h5, h6⟩
  obtain ⟨s, hs, h2⟩ := Metric.eventually_nhds_iff_ball.1 h1
  have h3 (q : ℂ × ℝ) (hq : q ∈ closedBall (0 : ℂ × ℝ) (s / 2)) :=
    h2 q (closedBall_subset_ball (by linarith) hq)
  obtain ⟨k', hk', n', hn', hkn', h5, h6⟩ := exists_isUnitHomotopic_balls
    (fun j => (hf j).isSmoothChart) (half_pos hs) (fun j q hq => (h3 q hq j).1)
    (fun i j hij => disjoint_left.2 fun x ⟨q, hq, h7⟩ ⟨q', hq', h8⟩ =>
      disjoint_left.1 (hUd (mem_range_self i) (mem_range_self j) (h hij)) (h7 ▸ (h3 q hq i).2.1)
        (h8 ▸ (h3 q' hq' j).2.1)) hn (dotProduct_self_of_imQ_eq hk hm1 hkn)
  have h7 (x : M) : imQ (n' x) = star (k x * k' x) * imQ (m x) * (k x * k' x) := by
    rw [hkn', hkn, star_mul]
    simp only [mul_assoc]
  refine ⟨_, n', hk.mul hk', hn', dotProduct_self_of_imQ_eq (hk.mul hk') hm1 h7, h7, fun x hx => ?_,
    fun B => ?_⟩
  · rw [h6, h4 x hx]
    rintro j ⟨q, hq, rfl⟩
    obtain ⟨p, hp, hpx⟩ := hx
    exact (h3 q hq j).2.2 ⟨p, (mem_ofPred.1 hp).le, hpx⟩
  · have hρ := F.scale_pos
    filter_upwards [AlignedField.eventually_sq_mul_lt B
      (show 0 < F.scale ^ 2 * (s / 2 / 2) ^ 3 by positivity)]
      with μ hμ thin' F' w d ε δ H A P ν N hN j
    exact ⟨_, fun x hx => h5 j x (image_mono ball_subset_closedBall
      (hN.target_subset (by positivity) hμ j hx))⟩

end SeibergWitten.HeegaardPlug
