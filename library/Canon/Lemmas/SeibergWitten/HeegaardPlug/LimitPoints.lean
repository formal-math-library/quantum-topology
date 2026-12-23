/-
The points of the limit of a sequence of solutions.
-/
import Canon.Lemmas.EmbeddedContact.ThickCurve.UniqueZeros
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RaisedForm
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyForm

/-!
# Points of the limit

The zeros of the spinors of a sequence of solutions tend to a holomorphic curve. A point lies on the
curve if there are small spinors near it, so this does not depend on the coordinates.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.eventually_exists_mem`: points on the curve.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.eq_zero_iff`: points that are not on the curve.
-/

open EmbeddedContact Filter Metric Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o}
  [TopologicalSpace S] {Φ : ℂ × S → ℝ × M} {N : ℂ → S → ℕ∞} {q : ℂ × S} {D : ℝ}

/-- A chart of the second factor is a homeomorphism near a point. -/
theorem map_prodMk_symm_nhds {κ : OpenPartialHomeomorph S ℂ} (hq : q.2 ∈ κ.source) :
    map (fun x : ℂ × ℂ => (x.1, κ.symm x.2)) (𝓝 (q.1, κ q.2)) = 𝓝 q := by
  have h1 : map κ.symm (𝓝 (κ q.2)) = 𝓝 q.2 := κ.symm_map_nhds_eq hq
  rw [nhds_prod_eq]
  exact (prod_map_map_eq' id κ.symm _ _).symm.trans (by rw [map_id, h1, ← nhds_prod_eq])

variable [ChartedSpace ℂ S]

/-- **Coordinates** are open maps. -/
theorem IsBoxAt.map_nhds (h : P.IsBoxAt Φ q) : map Φ (𝓝 q) = 𝓝 (Φ q) := by
  obtain ⟨κ, -, hq, V, hV, hqV, hB⟩ := h
  obtain ⟨n, hn⟩ := hB.exists
  have h1 := hn.map_nhds hV hqV
  rw [show (fun x : ℂ × ℂ => Φ (x.1, κ.symm x.2)) = Φ ∘ fun x => (x.1, κ.symm x.2) from rfl,
    ← map_map, map_prodMk_symm_nhds hq] at h1
  rwa [κ.left_inv hq] at h1

variable [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]

/-- **Points of the curve**: near them there are small spinors. -/
theorem TendstoAt.eventually_exists_mem (h : P.TendstoAt Φ N q) (hs : P.IsSteadyAt D (Φ q).2)
    (hΦ : map Φ (𝓝 q) = 𝓝 (Φ q)) (h0 : N q.1 q.2 ≠ 0) {U : Set (ℝ × M)} (hU : U ∈ 𝓝 (Φ q)) :
    ∀ᶠ n in atTop, ∃ x ∈ U, x ∈ P.smallSet n := by
  obtain ⟨κ, -, hq, W, f, hW, hqW, -, hf, hN⟩ := h
  let Ψ (x : ℂ × ℂ) : ℝ × M := Φ (x.1, κ.symm x.2)
  have hΨ : Tendsto Ψ (𝓝 (q.1, κ q.2)) (𝓝 (Φ q)) := by
    rw [Tendsto, ← hΦ, ← map_prodMk_symm_nhds hq, map_map]
    exact le_rfl
  have h1 : f (q.1, κ q.2) = 0 := by
    have h2 : AnalyticAt ℂ (fun w => f (q.1, w)) (κ q.2) :=
      (hf.analyticOnNhd _ hqW).comp₂ analyticAt_const analyticAt_id
    by_contra h3
    refine h0 ?_
    rw [← κ.left_inv hq, hN _ hqW, h2.analyticOrderAt_eq_zero]
    exact h3
  obtain ⟨D', n₀, O, hO, hxO⟩ := exists_isSteadyOn (P := P) (D := D)
    (isCompact_singleton (x := (Φ q).2)) (by simpa using hs)
  obtain ⟨ρ, hρ, hρW⟩ := nhds_basis_ball.eventually_iff.1 ((hW.eventually_mem hqW).and
    ((hΨ.eventually_mem hU).and (hΨ.eventually (continuous_snd.continuousAt.eventually_mem
      (hO.isOpen.mem_nhds (hxO rfl))))))
  -- small spinors, and points at which the two-form does not vanish
  let Z (n : ℕ) : Set (ℂ × ℂ) := {p | Ψ p ∈ P.smallSet n ∨ boxForm Ψ (P.form n) p ≠ 0}
  have h5 : ∀ᶠ n in atTop, ∀ p ∈ ball (q.1, κ q.2) ρ, p ∈ Z n → Ψ p ∈ P.smallSet n := by
    filter_upwards [hO.eventually_form_eq_zero] with n hn p hp hpZ
    by_contra h6
    refine hpZ.elim h6 fun h7 => h7 ?_
    rw [boxForm, hn.1 _ (hρW hp).2.2 h6]
    rfl
  have h6 : TendstoZeros (ball (q.1, κ q.2) ρ) Z (fun n => boxForm Ψ (P.form n)) f := by
    have h7 := hf.mono (V := ball (q.1, κ q.2) ρ) fun p hp => (hρW hp).1
    exact ⟨h7.1, h7.2, fun K hK hKW hK0 => ((h7.3 K hK hKW hK0).and h5).mono fun n hn p hp hpZ =>
      hn.1 p hp (hn.2 p (hKW hp) hpZ), h7.4⟩
  filter_upwards [h6.eventually_nonempty isOpen_ball (fun n p hp => by_contra fun h7 =>
    hp.2 (.inr h7)) (mem_ball_self hρ) h1 (ball_mem_nhds _ hρ), h5] with n ⟨p, hp, hpZ⟩ hn
  exact ⟨Ψ p, (hρW hp).2.1, hn p hp hpZ⟩

/-- **Points off the curve** are those without small spinors near them. -/
theorem TendstoAt.eq_zero_iff (h : P.TendstoAt Φ N q) (hs : P.IsSteadyAt D (Φ q).2)
    (hΦ : map Φ (𝓝 q) = 𝓝 (Φ q)) :
    N q.1 q.2 = 0 ↔ ∀ᶠ z in atTop ×ˢ 𝓝 (Φ q), z.2 ∉ P.smallSet z.1 := by
  refine ⟨fun h0 => ?_, fun h1 => by_contra fun h0 => ?_⟩
  · obtain ⟨κ, -, hq, W, f, hW, hqW, -, hf, hN⟩ := h
    have h1 : f (q.1, κ q.2) ≠ 0 := by
      have h2 : AnalyticAt ℂ (fun w => f (q.1, w)) (κ q.2) :=
        (hf.analyticOnNhd _ hqW).comp₂ analyticAt_const analyticAt_id
      rwa [← κ.left_inv hq, hN _ hqW, h2.analyticOrderAt_eq_zero] at h0
    obtain ⟨ρ, hρ, hρW⟩ := nhds_basis_closedBall.eventually_iff.1
      ((hW.eventually_mem hqW).and ((hf.analyticOnNhd _ hqW).continuousAt.eventually_ne h1))
    rw [← hΦ, ← map_prodMk_symm_nhds hq, map_map]
    exact eventually_prod_iff.2 ⟨_, hf.eventually_notMem _ (isCompact_closedBall _ ρ)
      (fun p hp => (hρW hp).1) fun p hp => (hρW hp).2, _, image_mem_map (closedBall_mem_nhds _ hρ),
        fun {n} hn {_} ⟨p, hp, hpz⟩ => hpz ▸ hn p hp⟩
  · obtain ⟨pa, hpa, pb, hpb, hpab⟩ := eventually_prod_iff.1 h1
    obtain ⟨n, ⟨x, hx, hxn⟩, hn⟩ := ((h.eventually_exists_mem hs hΦ h0 hpb).and hpa).exists
    exact hpab hn hx hxn

end SeibergWitten.HeegaardPlug.PathSequence
