/-
The dimension of a moduli space of trajectories is the dimension of a manifold.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.Regular
import Canon.Lemmas.MonopoleFloer.Moduli.RegularCharts
import Canon.Lemmas.MonopoleFloer.Reducible.Dimension
import Canon.Lemmas.MonopoleFloer.Reducible.Ends
import Canon.Lemmas.MonopoleFloer.Signs.KernelBasis
import Canon.Lemmas.MonopoleFloer.Signs.RadialPart

/-!
# Moduli spaces of trajectories are manifolds

For an admissible perturbation the moduli space of the trajectories between two critical classes is
a topological manifold, with boundary at trajectories in the boundary of the blow-up from a boundary
unstable to a boundary stable class.  Its dimension at a trajectory is that of the decaying
solutions of the linearised equation modulo gauge.  The same holds for its reducible part.

## Main results

* `MonopoleFloer.hasDimension_iff_exists_isOpenEmbedding`
* `MonopoleFloer.hasReducibleDimension_iff_exists_isOpenEmbedding`
-/

open scoped Manifold ContDiff
open Filter Set Manifold Topology
open FurtherProofs FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
  (hγ : IsTrajectory he u q a b γ)

include hu hu0 hq ha

/-- **The dimension of the reducible part of a moduli space** at a reducible trajectory is `n` if
and only if this space is a manifold of dimension `n` there. -/
theorem hasReducibleDimension_iff_exists_isOpenEmbedding (hr : ∀ t, (γ t).radius = 0) {n : ℕ} :
    HasReducibleDimension he u q γ n ↔ ∃ Φ : EuclideanSpace ℝ (Fin n) → ModuliSpace he u
      {γ' | IsTrajectory he u q a b γ' ∧ ∀ t, (γ' t).radius = 0},
      IsOpenEmbedding Φ ∧ Φ 0 = .mk he u ⟨γ, hγ, hr⟩ := by
  have key {n : ℕ} (hn : HasReducibleDimension he u q γ n) :
      ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) (Φ : {x // 0 ≤ L x} → ModuliSpace he u
        {γ' | IsTrajectory he u q a b γ' ∧ ∀ t, (γ' t).radius = 0}),
        IsOpenEmbedding Φ ∧ L = 0 ∧ ∀ x, x.1 = 0 → Φ x = .mk he u ⟨γ, hγ, hr⟩ := by
    obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
    obtain ⟨L, Φ, hΦ, hL, hΦ0⟩ := exists_isOpenEmbedding_of_isRegularWithin hu hu0 hq ha.1 (a := a)
      (a' := b) (S := {γ' | IsTrajectory e.isFrame u q a b γ' ∧ ∀ t, (γ' t).radius = 0}) (by simp)
      ⟨γ, hγ, hr⟩ (.inr ⟨rfl, hr, rfl⟩) (ha.isRegularWithin_boundaryVariations hu hu0 hq hγ hr) hn
      (.inl rfl)
    exact ⟨L, Φ, hΦ, hL (.inl rfl), hΦ0⟩
  have hs {n : ℕ} : IsOpen {x : EuclideanSpace ℝ (Fin n) |
      0 ≤ (0 : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ) x} := by simp
  refine ⟨fun hn => ?_, fun ⟨Φ, hΦ, hΦ0⟩ => ?_⟩
  · obtain ⟨L, Φ, hΦ, rfl, hΦ0⟩ := key hn
    exact ⟨fun x => Φ ⟨x, le_rfl⟩, hΦ.comp (.of_comp _ hs.isOpenEmbedding_subtypeVal .id),
      hΦ0 _ rfl⟩
  · obtain ⟨m, hm⟩ := (exists_hasDimension hu hu0 hq hγ ha.1).2
    obtain ⟨L, Ψ, hΨ, -, hΨ0⟩ := key hm
    have h := HalfSpaceCharts.finrank_eq_of_halfSpaceCharts
      (hΦ.comp hs.isOpenEmbedding_subtypeVal) hΨ
      ⟨_, ⟨⟨0, le_rfl⟩, hΦ0⟩, ⟨0, (map_zero L).ge⟩, hΨ0 _ rfl⟩
    simp only [finrank_euclideanSpace_fin] at h
    exact h ▸ hm

/-- **The dimension of a moduli space** at a trajectory is `n` if and only if this space is there a
manifold of dimension `n`, with or without boundary: an open copy of `ℝⁿ` or of a half-space. -/
theorem hasDimension_iff_exists_isOpenEmbedding {n : ℕ} :
    HasDimension he u q γ n ↔ ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Φ : {x // 0 ≤ L x} → ModuliSpace he u {γ' | IsTrajectory he u q a b γ'}),
      IsOpenEmbedding Φ ∧ ∀ x, x.1 = 0 → Φ x = .mk he u ⟨γ, hγ⟩ := by
  have key {n : ℕ} (hn : HasDimension he u q γ n) : ∃ (L : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ)
      (Φ : {x // 0 ≤ L x} → ModuliSpace he u {γ' | IsTrajectory he u q a b γ'}),
      IsOpenEmbedding Φ ∧ ∀ x, x.1 = 0 → Φ x = .mk he u ⟨γ, hγ⟩ := by
    obtain ⟨o, e, rfl⟩ := PropertyP.exists_orientedFrame he
    by_cases h : a ∈ stableClasses e.isFrame u q ∨ b ∈ unstableClasses e.isFrame u q
    · have hr := radius_eq_zero_of_isTrajectory hu hu0 hq h hγ
      obtain ⟨L, Φ, hΦ, -, hΦ0⟩ := exists_isOpenEmbedding_of_isRegularWithin hu hu0 hq ha.1 (s := 0)
        (S := {γ' | IsTrajectory e.isFrame u q a b γ'})
        (fun γ' => ⟨fun hγ' => ⟨hγ', .inr (radius_eq_zero_of_isTrajectory hu hu0 hq h hγ')⟩,
          And.left⟩) ⟨γ, hγ⟩ (.inr ⟨rfl, hr, rfl⟩)
        (ha.isRegularWithin_boundaryVariations hu hu0 hq hγ hr)
        ((hasDimension_iff_hasReducibleDimension hu hu0 hq hγ hr h).1 hn) (.inl rfl)
      exact ⟨L, Φ, hΦ, hΦ0⟩
    · obtain ⟨L, Φ, hΦ, -, hΦ0⟩ := exists_isOpenEmbedding_of_isRegularWithin hu hu0 hq ha.1 (a := a)
        (a' := b) (S := {γ' | IsTrajectory e.isFrame u q a b γ'}) (by simp) ⟨γ, hγ⟩
        (.inl ⟨rfl, rfl⟩)
        ((ha.2.1 a b γ hγ).2 fun h' => h (.inl h'.1)) hn (.inr <| by
          refine (hγ.2.1 0).2.1.lt_or_eq.imp_right fun h0 => ?_
          have hr (t : ℝ) : (γ t).radius = 0 := by
            by_contra h1
            exact (hγ.radius_pos hu hu0 hq ((hγ.2.1 t).2.1.lt_of_ne' h1) 0).ne h0
          rw [not_or] at h
          exact ⟨(mem_stableClasses_or hu hu0 hq hr ha.1 hγ.2.2.2.1).resolve_left h.1,
            (mem_stableClasses_or hu hu0 hq hr ha.1 hγ.2.2.2.2).resolve_right h.2⟩)
      exact ⟨L, Φ, hΦ, hΦ0⟩
  refine ⟨key, fun ⟨L, Φ, hΦ, hΦ0⟩ => ?_⟩
  obtain ⟨m, hm⟩ := (exists_hasDimension hu hu0 hq hγ ha.1).1
  obtain ⟨L', Ψ, hΨ, hΨ0⟩ := key hm
  have h := HalfSpaceCharts.finrank_eq_of_halfSpaceCharts hΦ hΨ
    ⟨_, ⟨⟨0, (map_zero L).ge⟩, hΦ0 _ rfl⟩, ⟨0, (map_zero L').ge⟩, hΨ0 _ rfl⟩
  simp only [finrank_euclideanSpace_fin] at h
  exact h ▸ hm

end MonopoleFloer
