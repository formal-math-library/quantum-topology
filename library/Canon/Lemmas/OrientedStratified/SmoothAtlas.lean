/-
Signed charts of smooth manifolds in the sense of Mathlib.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.OrientedStratified.LineOrientation
import Canon.Lemmas.OrientedStratified.LocalDiffeomorphism
import Canon.Lemmas.OrientedStratified.SmoothExtension

/-!
# Signed charts of a smooth manifold

A smooth manifold in the sense of Mathlib with an orientation, given by signed topological charts,
has a smooth atlas of signed charts with this orientation.

## Main result

* `MaximalAtlas.exists_isLocalDiffeomorph`: the smooth atlas of signed charts.
-/

open Set Filter Topology SignedModel OrientedStratified
open scoped ContDiff Manifold

namespace MaximalAtlas

variable {n : ℕ} {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]

/-- The coordinates of a signed chart are a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_coe {a : MaximalAtlas (smoothGroupoid (fullSpace n)) X}
    {c : OpenPartialHomeomorph X (SignedModel (fullSpace n))} (hc : c ∈ a.charts) {x : X}
    (hx : x ∈ c.source) : letI := a.chartedSpace
    IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun y => ((c y).2 : Fin n → ℝ)) x := by
  let _ := a.chartedSpace
  have _ := a.isManifold
  have hE : c ≫ₕ sheet n (c x).1 ∈ IsManifold.maximalAtlas (𝓡 n) ∞ X :=
    IsManifold.subset_maximalAtlas ⟨c, hc, _, rfl⟩
  exact ((Manifold.partialDiffeomorphOfChartSymm _ hE).symm.isLocalDiffeomorphAt (𝓡 n) (𝓡 n) ∞
    (show x ∈ (c ≫ₕ sheet n (c x).1).source from ⟨hx, rfl⟩)).comp 𝓘(ℝ, Fin n → ℝ) _
      ((EuclideanSpace.equiv (Fin n) ℝ).toDiffeomorph.isLocalDiffeomorph _)

/-- A smooth manifold with an orientation has a smooth atlas of signed charts. -/
theorem exists_isLocalDiffeomorph [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
    [IsManifold (𝓡 n) ∞ M] (k : M ≃ₜ X) (o : MaximalAtlas (degreeGroupoid (fullSpace n)) X) :
    ∃ s : MaximalAtlas (smoothGroupoid (fullSpace n)) X, s.charts ⊆ o.charts ∧
      letI := s.chartedSpace
      IsLocalDiffeomorph (𝓡 n) (𝓡 n) ∞ k := by
  let A : Set (OpenPartialHomeomorph X (SignedModel (fullSpace n))) := {e | e ∈ o.charts ∧
    ∀ m, k m ∈ e.source →
      IsLocalDiffeomorphAt (𝓡 n) 𝓘(ℝ, Fin n → ℝ) ∞ (fun y => ((e (k y)).2 : Fin n → ℝ)) m}
  have hA : ∀ x, ∃ e ∈ A, x ∈ e.source := fun x => by
    obtain ⟨m, rfl⟩ := k.surjective x
    let φ := k.symm.toOpenPartialHomeomorph ≫ₕ chartAt (EuclideanSpace ℝ (Fin n)) m
    have hm : k m ∈ φ.source := ⟨trivial, by simp⟩
    let q : X → Fin n → ℝ := fun y => φ y
    have hq : ContinuousOn q φ.source := (PiLp.continuous_ofLp 2 _).comp_continuousOn φ.continuousOn
    have hqi : InjOn q φ.source := fun y hy z hz h => φ.injOn hy hz (WithLp.ofLp_injective 2 h)
    obtain ⟨σ, hσ⟩ := exists_hasSign (a := o) φ.open_source hq hqi hm
    obtain ⟨V, hV, hVo, hmV⟩ := _root_.eventually_nhds_iff.1
      (hσ.eventually φ.open_source hq hqi le_rfl hm)
    have hs : ∀ y, y ∈ (φ.restr V ≫ₕ (sheet n σ).symm).source ↔ y ∈ φ.source ∧ y ∈ V := fun y => by
      rw [← mem_inter_iff, ← φ.restr_source' V hVo]
      exact ⟨fun h => h.1, fun h => ⟨h, trivial⟩⟩
    refine ⟨φ.restr V ≫ₕ (sheet n σ).symm, ⟨mem_charts_iff_hasSign.2 fun y hy =>
      hV y ((hs y).1 hy).2, fun m' hm' => ?_⟩, (hs _).2 ⟨hm, hmV⟩⟩
    have hm'' : m' ∈ (chartAt (EuclideanSpace ℝ (Fin n)) m).source := by
      have h : k.symm (k m') ∈ (chartAt (EuclideanSpace ℝ (Fin n)) m).source := ((hs _).1 hm').1.2
      rwa [k.symm_apply_apply] at h
    have h1 := ((Manifold.partialDiffeomorphOfChartSymm _
      (IsManifold.chart_mem_maximalAtlas (I := 𝓡 n) (n := ∞) m)).symm.isLocalDiffeomorphAt (𝓡 n)
        (𝓡 n) ∞ hm'').comp 𝓘(ℝ, Fin n → ℝ) _
          ((EuclideanSpace.equiv (Fin n) ℝ).toDiffeomorph.isLocalDiffeomorph _)
    refine Manifold.isLocalDiffeomorphAt_congr_of_eventuallyEq h1 (.of_forall fun y => ?_)
    exact congrArg (fun z => WithLp.ofLp (chartAt (EuclideanSpace ℝ (Fin n)) m z))
      (k.symm_apply_apply y).symm
  have hcompat : ∀ e ∈ A, ∀ e' ∈ A, e.symm ≫ₕ e' ∈ smoothGroupoid (fullSpace n) := by
    intro e he e' he'
    refine mem_smoothGroupoid_of_forall fun p hp => ?_
    have h := (o.compatible e he.1 e' he'.1).1 p hp
    obtain ⟨g, hg, -⟩ := h.2 (by simp [fullSpace])
    obtain ⟨m, hm⟩ := k.surjective (e.symm p)
    have hme : k m ∈ e.source := hm ▸ e.map_target hp.1
    have hep : e (k m) = p := hm ▸ e.right_inv hp.1
    have h1 : IsLocalDiffeomorphAt 𝓘(ℝ, Fin n → ℝ) 𝓘(ℝ, Fin n → ℝ) ∞ g (e (k m)).2 :=
      Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (ψ := g)
        (j := fun y => ((e (k y)).2 : Fin n → ℝ)) (he.2 m hme) (he'.2 m (hm ▸ hp.2)) (by
        filter_upwards [k.continuous.continuousAt.eventually ((e.open_source.eventually_mem hme).and
          ((e.continuousAt hme).eventually (by rwa [hep])))] with y hy
        rw [← hy.2.2]
        exact congrArg (fun z => ((e' z).2 : Fin n → ℝ)) (e.left_inv hy.1))
    rw [hep] at h1
    exact h.isSmoothChangeAt hg h1.contMDiffAt.contDiffAt h1.det_fderiv_ne_zero
  let s := generate A hA hcompat
  refine ⟨s, fun e he => o.mem_of_cover (fun _ h => h.1) hA fun f hf => ?_, fun m => ?_⟩
  · exact smoothGroupoid_le_degreeGroupoid (s.compatible e he f (subset_generate _ _ hf))
  · let _ := s.chartedSpace
    obtain ⟨e, he, hm⟩ := hA (k m)
    exact .of_comp_left k.continuous.continuousAt
      (isLocalDiffeomorphAt_coe (subset_generate _ _ he) hm) (he.2 m hm)

end MaximalAtlas
