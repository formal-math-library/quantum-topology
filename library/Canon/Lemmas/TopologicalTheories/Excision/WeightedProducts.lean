/-
Functions over a cobordism which are constant far out on the ends, and weighted Sobolev spaces.
-/
import Canon.Lemmas.TopologicalTheories.Excision.SobolevEnds

/-!
# Products in weighted Sobolev spaces over a cobordism

The weighted Sobolev space of the sections and self-dual two-forms over a cobordism is closed under
multiplication by the smooth functions which are constant far out on each end.

## Main result

* `FarTopology.Excision.smul_mem_weightedValues`: **products.**
-/

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb

noncomputable section

namespace FarTopology.Excision

variable {M M' W : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [TopologicalSpace M'] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M'] [TopologicalSpace W]
  [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W} {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {g : BifoldMetric A} {S : Set M} {S' : Set M'} {A₃ : BifoldAtlas 3 (𝓡 3) M S}
  {A₃' : BifoldAtlas 3 (𝓡 3) M' S'} {g₃ : BifoldMetric A₃} {g₃' : BifoldMetric A₃'}
  {collar : ℝ × M → W} {collar' : ℝ × M' → W} {f : W → ℝ}
  (hf : ∀ i, ContDiffOn ℝ ∞ (fun z => f (A.chart i z)) (A.domain i))
include hf

/-- Functions which are constant far out on an end have bounded derivatives there. -/
private theorem exists_bound_smul {T T' : Set ℝ} (e : CylindricalEnd g g₃ collar T) (hT : IsOpen T)
    (hT' : IsClosed T') (h : T' ⊆ T) {r c : ℝ} (hc : ∀ t ∈ T, r < |t| → ∀ y, f (collar (t, y)) = c)
    {i : A₃.Index} {C : Set (Coord 3)} (hC : C ⊆ A₃.domain i) (hC' : IsCompact C) {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] (j : ℕ) :
    ∃ b : ℝ, ∀ z ∈ {z : Coord 4 | z 0 ∈ T' ∧ spacePart z ∈ C},
      ‖iteratedFDeriv ℝ j (fun z => f (A.chart (e.index i) z) • ContinuousLinearMap.id ℝ G) z‖ ≤
        b := by
  have hs : Continuous (spacePart : Coord 4 → Coord 3) := by unfold spacePart; fun_prop
  have hp : Continuous fun z : Coord 4 => z 0 :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous
  have hz (z : Coord 4) : timeCons (z 0) (spacePart z) = z :=
    PiLp.ext fun k => by cases k using Fin.cases <;> simp [timeCons, spacePart]
  have hK : IsCompact {z : Coord 4 | z 0 ∈ T' ∩ Icc (-r) r ∧ spacePart z ∈ C} := by
    have h1 : Continuous fun q : ℝ × Coord 3 => timeCons q.1 q.2 :=
      (PiLp.continuous_toLp 2 _).comp (continuous_pi fun k => by
        cases k using Fin.cases <;> simp <;> fun_prop)
    exact ((((isCompact_Icc (a := -r) (b := r)).inter_left hT').prod hC').image
      h1).of_isClosed_subset (((hT'.inter isClosed_Icc).preimage hp).inter
        (hC'.isClosed.preimage hs)) fun z h => ⟨(z 0, spacePart z), h, hz z⟩
  obtain ⟨b, hb⟩ := exists_bound_of_isCompact (A.isOpen_domain (e.index i))
    (fun z hz => by rw [e.domain_index]; exact ⟨h hz.1.1, hC hz.2⟩) hK
    ((hf (e.index i)).smul (contDiffOn_const (c := ContinuousLinearMap.id ℝ G))) j
  obtain ⟨b', hb'⟩ : ∃ b' : ℝ, ∀ z : Coord 4, ‖iteratedFDeriv ℝ j
      (fun _ : Coord 4 => c • ContinuousLinearMap.id ℝ G) z‖ ≤ b' := by
    rcases Nat.eq_zero_or_pos j with rfl | hj
    · exact ⟨_, fun z => (norm_iteratedFDeriv_zero ..).le⟩
    · exact ⟨0, fun z => by simp [iteratedFDeriv_const_of_ne hj.ne']⟩
  refine ⟨max b b', fun z hzC => ?_⟩
  by_cases hr : |z 0| ≤ r
  · exact (hb z ⟨⟨hzC.1, abs_le.1 hr⟩, hzC.2⟩).trans (le_max_left _ _)
  · have h1 : (fun z => f (A.chart (e.index i) z) • ContinuousLinearMap.id ℝ G) =ᶠ[𝓝 z]
        fun _ => c • ContinuousLinearMap.id ℝ G := by
      filter_upwards [(hT.preimage hp).mem_nhds (h hzC.1),
        ((A₃.isOpen_domain i).preimage hs).mem_nhds (hC hzC.2),
        (isOpen_lt continuous_const (continuous_abs.comp hp)).mem_nhds (not_le.1 hr)]
        with y hy hy' hy''
      have h2 := e.chart_index i _ hy _ hy'
      rw [hz] at h2
      rw [h2, hc _ hy hy'']
    rw [(h1.iteratedFDeriv ℝ j).self_of_nhds]
    exact (hb' z).trans (le_max_right _ _)

variable {e : CylindricalEnd g g₃ collar (Iio (-1))} {e' : CylindricalEnd g g₃' collar' (Ioi 1)}
  {P : BifoldBundle A} {ε r c c' : ℝ} (hc : ∀ t < -1, r < |t| → ∀ y, f (collar (t, y)) = c)
  (hc' : ∀ t > 1, r < |t| → ∀ y, f (collar' (t, y)) = c')
include hc hc'

private theorem TendsToIn.function_smul {G : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] {k : ℕ}
    {φ : ℕ → A.Index → Coord 4 → G} {u : A.Index → Coord 4 → G}
    (hφ : ∀ n i, ContDiffOn ℝ ∞ (φ n i) (A.domain i)) (h : TendsToIn e e' ε k φ u) :
    TendsToIn e e' ε k (fun n i z => f (A.chart i z) • φ n i z)
      fun i z => f (A.chart i z) • u i z :=
  h.apply (a := fun i z => f (A.chart i z) • ContinuousLinearMap.id ℝ G) hφ
    (fun i => (hf i).smul contDiffOn_const)
    (fun _ _ hC hC' j _ => exists_bound_smul hf e isOpen_Iio isClosed_Iic
      (Iic_subset_Iio.2 (by norm_num)) hc hC hC' j)
    fun _ _ hC hC' j _ => exists_bound_smul hf e' isOpen_Ioi isClosed_Ici
      (Ici_subset_Ioi.2 (by norm_num)) hc' hC hC' j

omit hf hc hc' in
set_option maxSynthPendingDepth 3 in
private theorem valueAt_smul {v : FrameZeroForm A × FrameTwoForm A} {i : A.Index} {z : Coord 4}
    (h : valueAt v i z = 0) (t : ℝ) : ((t • v.1 i z, t • v.2 i z) : End3 × _) = 0 := by
  have h1 : valueAt v i z = (0, 0) := h
  rw [valueAt, Prod.mk.injEq] at h1
  simp [h1]

/-- **Products** of functions which are constant far out on the ends with weighted sections and
self-dual 2-forms. -/
theorem smul_mem_weightedValues {v : FrameZeroForm A × FrameTwoForm A}
    (hv : v ∈ weightedValues e e' P ε) :
    (fun i z => f (A.chart i z) • v.1 i z, fun i z => f (A.chart i z) • v.2 i z) ∈
      weightedValues e e' P ε := by
  obtain ⟨φ, hφ, h⟩ := hv
  exact ⟨fun n => (fun i z => f (A.chart i z) • (φ n).1 i z,
    fun i z => f (A.chart i z) • (φ n).2 i z), fun n => ⟨isZeroForm_smul hf (hφ n).1,
      isTwoForm_smul hf (hφ n).2.1, fun i z hz μ ν =>
      (selfDual_smul _ rfl μ ν).trans (congrArg (_ • ·) ((hφ n).2.2.1 i z hz μ ν)),
      (hφ n).2.2.2.mono fun i z _ hz => valueAt_smul hz _⟩,
      h.function_smul hf hc hc' fun n => contDiffOn_valueAt (hφ n).1 (hφ n).2.1⟩

end FarTopology.Excision
