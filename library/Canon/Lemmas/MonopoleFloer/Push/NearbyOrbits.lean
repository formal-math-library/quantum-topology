/-
Trajectories near a regular one belong to one orbit.
-/
import Canon.Lemmas.MonopoleFloer.BlownUp.RegularTrajectory
import Canon.Lemmas.MonopoleFloer.Push.HillTrajectories

/-!
# Trajectories near a regular one

For regular data let two sequences of trajectories tend to a trajectory in a moduli space of
dimension one, which is not constant.  Then in the end their members are translates of each other up
to gauge transformations.  In a moduli space of dimension two this holds without translations, if a
generic section vanishes at time zero of all these trajectories.

## Main result

* `MonopoleFloer.IsTrajectory.eventually_mem_orbit`: **nearby trajectories are in one orbit**.
-/

open scoped Manifold ContDiff Topology
open Filter Set Manifold

noncomputable section

namespace MonopoleFloer

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  [ConnectedSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {q : Field Y → Field Y}

/-- **Trajectories near a regular one** are in one orbit. -/
theorem IsTrajectory.eventually_mem_orbit
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0) (hq : IsTame he u q)
    (ha : IsAdmissiblePerturbation he u q) {a b : CriticalClass he u q} {γ : ℝ → BlownUp Y}
    (hγ : IsTrajectory he u q a b γ) {T : Set (ℝ → Tangent Y)} {γ' : Fin 2 → ℕ → ℝ → BlownUp Y}
    (hT : T = univ ∧ a ∉ stableClasses he u q ∨ T = boundaryVariations ∧
      (∀ t, (γ t).radius = 0) ∧ ∀ j, ∀ᶠ i in atTop, ∀ t, (γ' j i t).radius = 0)
    (hlim : ∀ j, TendsToPath he u (γ' j) γ)
    (hγ' : ∀ j, ∀ᶠ i in atTop, IsTrajectory he u q a b (γ' j i)) :
    (HasDimensionWithin he u q T γ 1 → ¬ IsConstantModuloGauge (e := e) he u γ →
      ∀ᶠ i in atTop, γ' 1 i ∈ unparametrisedOrbit he u (γ' 0 i)) ∧
    ∀ {p σ}, IsGenericSection he u q p σ → HasDimensionWithin he u q T γ 2 → σ (γ 0) = 0 →
      (∀ j, ∀ᶠ i in atTop, σ (γ' j i 0) = 0) →
        ∀ᶠ i in atTop, γ' 1 i ∈ gaugeOrbit he u (γ' 0 i) := by
  obtain ⟨s, hs, hs'⟩ : ∃ s : ℝ,
      (s = 1 ∧ T = univ ∨ s = 0 ∧ (∀ t, (γ t).radius = 0) ∧ T = boundaryVariations) ∧
      ∀ j, ∀ᶠ i in atTop, s = 1 ∨ ∀ t, (γ' j i t).radius = 0 := by
    rcases hT with ⟨h1, -⟩ | ⟨h1, h2, h3⟩
    exacts [⟨1, .inl ⟨rfl, h1⟩, fun _ => .of_forall fun _ => .inl rfl⟩,
      ⟨0, .inr ⟨rfl, h2, h1⟩, fun j => (h3 j).mono fun i hi => .inr hi⟩]
  have hr : IsRegularWithin he u q T γ := by
    rcases hT with ⟨rfl, h1⟩ | ⟨h1, h2, -⟩
    exacts [(ha.2.1 a b γ hγ).2 fun h => h1 h.1,
      ha.isRegularWithin hu hu0 hq hγ (.inr ⟨h2, h1⟩)]
  obtain ⟨h1, h2⟩ := (isReplacedAlong_self hu hu0 hq hγ hs).eventually_mem_orbit hu hu0 hq
    (fun _ => hq) (fun c hc => ha.1 c (hc.elim (·.1) (·.1))) hγ hr hlim
    (fun j => ((hγ' j).and (hs' j)).mono fun i hi => ⟨⟨a, b, hi.1⟩, hi.2⟩)
    fun _ => .of_forall fun _ _ => trivial
  refine ⟨h1, fun {p σ} hσ hd h0 hz => h2 (p := p) (S := fun _ : ℝ => σ)
    ⟨fun _ => hσ.1, fun l _ c _ hc => hσ.1.2 l c hc⟩ h0 ?_ (tendsto_const_nhds (x := 0)) hd hz⟩
  obtain ⟨h3, h4⟩ := hσ.2 a b γ hγ h0
  rcases hT with ⟨rfl, -⟩ | ⟨rfl, h5, -⟩
  exacts [h3, h4 h5]

end MonopoleFloer
