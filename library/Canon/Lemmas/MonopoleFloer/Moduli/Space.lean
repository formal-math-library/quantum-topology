/-
Moduli spaces of paths on the blow-up.
-/
import Canon.Lemmas.MonopoleFloer.Push.Paths

/-!
# Moduli spaces of paths

The gauge orbits of a set of paths on the blow-up are the points of a topological space: a set of
orbits is closed if the orbits of all limits of its paths belong to it.

## Main definition

* `MonopoleFloer.ModuliSpace he u S`: the gauge orbits of the paths in `S`.

## Main results

* `MonopoleFloer.ModuliSpace.isClosed_iff`: the closed sets.
* `MonopoleFloer.ModuliSpace.isOpenEmbedding_mk`: families of paths which are charts.
-/

open scoped Manifold ContDiff Topology
open Set Manifold Filter

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (u : (x : Y) → TangentSpace (𝓡 3) x) (S : Set (ℝ → BlownUp Y))

/-- The *moduli space* of the paths in `S`: their gauge orbits. -/
def ModuliSpace : Type _ := gaugeOrbit (e := e) he u '' S

namespace ModuliSpace

variable {S}

/-- The orbit of a path. -/
def mk (γ : S) : ModuliSpace he u S := ⟨gaugeOrbit (e := e) he u γ, mem_image_of_mem _ γ.2⟩

variable {he u}

theorem mk_eq_mk_iff (hu0 : ∀ x, u x ≠ 0) {γ γ' : S} :
    mk he u γ = mk he u γ' ↔ (γ : ℝ → BlownUp Y) ∈ gaugeOrbit (e := e) he u γ' :=
  ⟨fun h => (congrArg Subtype.val h).subset (mem_gaugeOrbit_self hu0 _),
    fun h => Subtype.ext (gaugeOrbit_eq hu0 h)⟩

variable [MeasurableSpace Y] [BorelSpace Y]

/-- A set of orbits is closed if it contains the orbits of the limits of its paths. -/
instance : TopologicalSpace (ModuliSpace he u S) :=
  .ofClosed {C | ∀ (γ' : ℕ → S) (γ : S), TendsToPath he u (fun i => γ' i) γ →
      (∀ i, mk he u (γ' i) ∈ C) → mk he u γ ∈ C} (fun _ _ _ h => h 0)
    (fun A hA γ' γ hγ h C hC => hA hC γ' γ hγ fun i => h i C hC) fun A hA B hB γ' γ hγ h => by
      by_cases h1 : ∃ᶠ i in atTop, mk he u (γ' i) ∈ A
      · obtain ⟨φ, hφ, h2⟩ := extraction_of_frequently_atTop h1
        exact .inl (hA _ _ (hγ.comp hφ) h2)
      · obtain ⟨φ, hφ, h2⟩ := extraction_of_eventually_atTop (not_frequently.1 h1)
        exact .inr (hB _ _ (hγ.comp hφ) fun i => (h _).resolve_left (h2 i))

theorem isClosed_iff {C : Set (ModuliSpace he u S)} : IsClosed C ↔ ∀ (γ' : ℕ → S) (γ : S),
    TendsToPath he u (fun i => γ' i) γ → (∀ i, mk he u (γ' i) ∈ C) → mk he u γ ∈ C := by
  obtain ⟨D, rfl⟩ := compl_surjective C
  exact isClosed_compl_iff

/-- **Charts.**  A family of paths is one if it is continuous, no two of its members are gauge
equivalent, and all paths near a member belong to the orbits of members near it. -/
theorem isOpenEmbedding_mk (hu0 : ∀ x, u x ≠ 0) {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    {c : X → S} (hc : ∀ (x : X) (a : ℕ → X), Tendsto a atTop (𝓝 x) →
      TendsToPath he u (fun i => c (a i)) (c x))
    (hinj : ∀ x x', (c x : ℝ → BlownUp Y) ∈ gaugeOrbit (e := e) he u (c x') → x = x')
    (hopen : ∀ (x : X) (γ : ℕ → S), TendsToPath he u (fun i => γ i) (c x) → ∀ W ∈ 𝓝 x,
      ∃ i, ∃ x' ∈ W, (γ i : ℝ → BlownUp Y) ∈ gaugeOrbit (e := e) he u (c x')) :
    Topology.IsOpenEmbedding fun x => mk he u (c x) := by
  refine .of_continuous_injective_isOpenMap ?_ (fun x x' h => hinj x x' ((mk_eq_mk_iff hu0).1 h))
    fun W hW => ?_
  · refine continuous_iff_isClosed.2 fun C hC => IsSeqClosed.isClosed fun a x ha hx => ?_
    exact isClosed_iff.1 hC _ _ (hc x a hx) ha
  · refine isClosed_compl_iff.1 (isClosed_iff.2 fun γ' γ hγ h => ?_)
    rintro ⟨x, hx, hxγ⟩
    obtain ⟨i, x', hx', hi⟩ := hopen x γ' (hγ.of_mem_gaugeOrbit hu0
      ((mk_eq_mk_iff hu0).1 hxγ.symm)) W (hW.mem_nhds hx)
    exact h i ⟨x', hx', ((mk_eq_mk_iff hu0).2 hi).symm⟩

end ModuliSpace

end MonopoleFloer
