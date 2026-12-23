/-
Countably many charts of the moduli spaces.
-/
import Canon.Lemmas.MonopoleFloer.Moduli.CountableCover
import Canon.Lemmas.MonopoleFloer.Moduli.Ends
import Canon.Lemmas.MonopoleFloer.PathSections.Charts

/-!
# Countably many charts

Countably many families of trajectories contain all trajectories of regular data, up to gauge.

## Main result

* `MonopoleFloer.exists_countable_isTrajectoryChart`: the charts.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- The ends of a trajectory are unique. -/
theorem IsTrajectory.ends_eq {a b a' b' : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (h : IsTrajectory he u q a b γ) (h' : IsTrajectory he u q a' b' γ) : a = a' ∧ b = b' := by
  obtain ⟨c, hc, h0⟩ := h.2.2.2.1
  obtain ⟨d, hd, h1⟩ := h.2.2.2.2
  obtain ⟨c', hc', h0'⟩ := h'.2.2.2.1
  obtain ⟨d', hd', h1'⟩ := h'.2.2.2.2
  obtain rfl := h0.unique h0'
  obtain rfl := h1.unique h1'
  exact ⟨hc.unique hc', hd.unique hd'⟩

variable [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
  (ha : IsAdmissiblePerturbation he u q)

include hu hu0 hq ha

/-- **Countably many charts** contain all trajectories of regular data, up to gauge. -/
theorem exists_countable_isTrajectoryChart :
    ∃ S : Set (Σ k, (Fin k → ℝ) → ℝ → BlownUp Y), S.Countable ∧
      ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ →
        ∃ F ∈ S, ∃ T, IsTrajectoryChart he u q a b T F.2 ∧ ∃ s, γ ∈ gaugeOrbit he u (F.2 s) := by
  -- the trajectories of one kind
  have key (T : Set (ℝ → Tangent Y)) : ∃ S : Set (Σ k, (Fin k → ℝ) → ℝ → BlownUp Y), S.Countable ∧
      ∀ (a b : CriticalClass he u q) γ, IsTrajectory he u q a b γ →
        (T = univ ∧ (∀ t, 0 < (γ t).radius) ∨ T = boundaryVariations ∧ ∀ t, (γ t).radius = 0) →
        ∃ F ∈ S, IsTrajectoryChart he u q a b T F.2 ∧ ∃ s, γ ∈ gaugeOrbit he u (F.2 s) := by
    let S : Set (ℝ → BlownUp Y) := {γ | (∃ a b : CriticalClass he u q, IsTrajectory he u q a b γ) ∧
      (T = univ ∧ (∀ t, 0 < (γ t).radius) ∨ T = boundaryVariations ∧ ∀ t, (γ t).radius = 0)}
    choose a b hγ using fun γ : S => γ.2.1
    choose k F hF hF0 using fun γ : S => (hγ γ).exists_isTrajectoryChart hu hu0 hq ha γ.2.2
    obtain ⟨C, hCS, hC, hSC⟩ := exists_countable_cover hu hu0 hq (fun γ h => h.1) (S := S)
      (V := fun γ => {γ' | ∃ h : γ ∈ S, ∃ s, γ' ∈ gaugeOrbit he u (F ⟨γ, h⟩ s)})
      fun γ h γ' hγ' hlim => by
        obtain ⟨n, hn⟩ := eventually_atTop.1 <| hlim.eventually_isTrajectory hu hu0 hq ha.1
          (hγ ⟨γ, h⟩) (.of_forall fun i => (hγ' i).1)
        have h1 : TendsToPath he u (fun i => γ' (i + n)) (F ⟨γ, h⟩ 0) := by
          rw [hF0]
          exact hlim.comp fun i j hij => Nat.add_lt_add_right hij n
        obtain ⟨i, s, -, hs⟩ := ((hF ⟨γ, h⟩).eventually_mem_gaugeOrbit univ_mem (fun i =>
          ⟨hn _ (Nat.le_add_left n i), (hγ' _).2.imp And.left And.right⟩) h1).exists
        exact ⟨i + n, h, s, hs⟩
    refine ⟨(fun γ : S => ⟨k γ, F γ⟩) '' ((↑) ⁻¹' C), (hC.preimage Subtype.val_injective).image _,
      fun a' b' γ h h1 => ?_⟩
    obtain ⟨γ₀, h2, h3, s, hs⟩ := mem_iUnion₂.1 (hSC ⟨⟨a', b', h⟩, h1⟩)
    refine ⟨_, mem_image_of_mem _ (x := ⟨γ₀, h3⟩) h2, ?_, s, hs⟩
    obtain ⟨g, hg, rfl⟩ := hs
    obtain ⟨rfl, rfl⟩ := h.ends_eq (((hF ⟨γ₀, h3⟩).isTrajectory s).gauge hu hu0 hq hg)
    exact hF _
  obtain ⟨S, hS, h1⟩ := key univ
  obtain ⟨S', hS', h1'⟩ := key boundaryVariations
  refine ⟨S ∪ S', hS.union hS', fun a b γ h => ?_⟩
  rcases (h.2.1 0).2.1.eq_or_lt with h0 | h0
  · obtain ⟨F, hF, h2⟩ := h1' a b γ h (.inr ⟨rfl, fun t => ((h.2.1 t).2.1.eq_or_lt.resolve_right
      fun h1 => (h.radius_pos hu hu0 hq h1 0).ne h0).symm⟩)
    exact ⟨F, .inr hF, _, h2⟩
  · obtain ⟨F, hF, h2⟩ := h1 a b γ h (.inl ⟨rfl, h.radius_pos hu hu0 hq h0⟩)
    exact ⟨F, .inl hF, _, h2⟩

end MonopoleFloer
