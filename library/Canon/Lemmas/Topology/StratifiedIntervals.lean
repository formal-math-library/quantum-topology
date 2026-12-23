/-
Intervals as basic neighbourhoods in a stratified line.
-/
import Canon.Lemmas.Topology.StratifiedExamples
import Canon.Lemmas.Topology.StratifiedModels

/-!
# Intervals as basic neighbourhoods

For a filtration of the line whose strata have the dimensions `0` and `1`, an open interval with a
single point of dimension `0` is a basic neighbourhood of this point, with link two points, and an
open interval of points of dimension `1` is a basic neighbourhood of each of them. So the line is a
stratified space with any finite set of marked points as the stratum of dimension `0`.

## Main results

* `Topology.isStratifiedBasicNbhd_of_eq_zero`, `Topology.isStratifiedBasicNbhd_of_eq_one`
* `Topology.isStratifiedBasicNbhd_Ioo_of_eq_zero`, `Topology.isStratifiedBasicNbhd_Ioo_of_eq_one`
* `Topology.isFilteredStratification_line_of_finite`
-/

open TopologicalSpace

namespace Topology

variable {s : ℝ → ℕ} {x : ℝ} {U : Opens ℝ}

/-- The stratum of a point of the cone over two points, in the coordinate of the line. -/
private theorem coneLevel_coneBoolHomeomorph_symm (t : ℝ) :
    coneLevel 0 (fun _ : Bool => 0) (coneBoolHomeomorph.symm t) = if t = 0 then 0 else 1 := by
  change coneLevel 0 _ (if 0 ≤ t then OpenCone.mk t.toNNReal true
    else OpenCone.mk (-t).toNNReal false) = _
  split_ifs with h h' h'
  · exact if_pos (Real.toNNReal_eq_zero.2 h'.le)
  · exact if_neg fun h₀ => h' (le_antisymm (Real.toNNReal_eq_zero.1 h₀) h)
  · exact absurd h'.ge h
  · exact if_neg fun h₀ => h (neg_nonpos.1 (Real.toNNReal_eq_zero.1 h₀))

/-- An open subset that is homeomorphic to the line, and in which only `x` has dimension `0`, is a
basic neighbourhood of `x`. -/
theorem isStratifiedBasicNbhd_of_eq_zero (e : U ≃ₜ ℝ) (hx : x ∈ U) (h₀ : s x = 0)
    (h₁ : ∀ y ∈ U, y ≠ x → s y = 1) : IsStratifiedBasicNbhd 2 s U x := by
  let φ := e.trans (Homeomorph.subRight (e ⟨x, hx⟩))
  have hφ : φ ⟨x, hx⟩ = 0 := sub_self _
  refine ⟨hx, Bool, inferInstance, inferInstance, fun _ => 0, ?_⟩
  rw [h₀]
  refine ⟨(φ.trans coneBoolHomeomorph.symm).trans
      (Homeomorph.uniqueProd (EuclideanSpace ℝ (Fin 0)) (OpenCone Bool)).symm,
    isFilteredStratification_discrete, fun y => ?_, ?_⟩
  · refine Eq.trans ?_ (coneLevel_coneBoolHomeomorph_symm (φ y)).symm
    split_ifs with hy
    · rw [φ.injective (hy.trans hφ.symm), h₀]
    · exact h₁ y y.2 fun hyx => hy ((congrArg φ (Subtype.ext hyx : y = ⟨x, hx⟩)).trans hφ)
  · refine Prod.ext (Subsingleton.elim _ _) ?_
    change coneBoolHomeomorph.symm (φ ⟨x, hx⟩) = OpenCone.apex
    rw [hφ]
    exact coneBoolHomeomorph.symm_apply_apply OpenCone.apex

/-- An open subset that is homeomorphic to the line, and whose points all have dimension `1`, is a
basic neighbourhood of each of them. -/
theorem isStratifiedBasicNbhd_of_eq_one (e : U ≃ₜ ℝ) (hx : x ∈ U) (h₁ : ∀ y ∈ U, s y = 1) :
    IsStratifiedBasicNbhd 2 s U x := by
  let φ := e.trans (Homeomorph.subRight (e ⟨x, hx⟩))
  have hφ : φ ⟨x, hx⟩ = 0 := sub_self _
  refine ⟨hx, PEmpty.{1}, inferInstance, inferInstance, PEmpty.elim, ?_⟩
  rw [h₁ x hx]
  refine ⟨(φ.trans lineToEuclidean).trans
      (Homeomorph.prodUnique _ (OpenCone PEmpty.{1})).symm, isFilteredStratification_isEmpty _ _,
    fun y => h₁ y y.2, Prod.ext ?_ rfl⟩
  change lineToEuclidean (φ ⟨x, hx⟩) = 0
  rw [hφ]
  exact (EuclideanSpace.equiv (Fin 1) ℝ).symm.map_zero

/-- A bounded open interval is homeomorphic to the line. -/
private theorem exists_homeomorph_Ioo {a b : ℝ} (hx : x ∈ Set.Ioo a b)
    (hU : (U : Set ℝ) = Set.Ioo a b) : Nonempty (U ≃ₜ ℝ) := by
  obtain rfl : U = ⟨Metric.ball ((a + b) / 2) ((b - a) / 2), Metric.isOpen_ball⟩ :=
    Opens.ext (hU.trans (Real.Ioo_eq_ball a b))
  exact ⟨ballHomeomorph _ (half_pos (sub_pos.2 (hx.1.trans hx.2)))⟩

/-- A bounded open interval in which only `x` has dimension `0` is a basic neighbourhood of `x`. -/
theorem isStratifiedBasicNbhd_Ioo_of_eq_zero {s : ℝ → ℕ} {a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    {U : Opens ℝ} (hU : (U : Set ℝ) = Set.Ioo a b) (h₀ : s x = 0)
    (h₁ : ∀ y ∈ Set.Ioo a b, y ≠ x → s y = 1) : IsStratifiedBasicNbhd 2 s U x :=
  (exists_homeomorph_Ioo hx hU).elim fun e =>
    isStratifiedBasicNbhd_of_eq_zero e (hU.ge hx) h₀ fun y hy => h₁ y (hU.le hy)

/-- A bounded open interval of points of dimension `1` is a basic neighbourhood of each of them. -/
theorem isStratifiedBasicNbhd_Ioo_of_eq_one {s : ℝ → ℕ} {a b x : ℝ} (hx : x ∈ Set.Ioo a b)
    {U : Opens ℝ} (hU : (U : Set ℝ) = Set.Ioo a b) (h₁ : ∀ y ∈ Set.Ioo a b, s y = 1) :
    IsStratifiedBasicNbhd 2 s U x :=
  (exists_homeomorph_Ioo hx hU).elim fun e =>
    isStratifiedBasicNbhd_of_eq_one e (hU.ge hx) fun y hy => h₁ y (hU.le hy)

/-- **The line with finitely many marked points is a stratified space**: they have dimension `0` and
the other points dimension `1`. -/
theorem isFilteredStratification_line_of_finite (hs : ∀ x, s x < 2)
    (h : {x | s x = 0}.Finite) : IsFilteredStratification 2 ℝ s := by
  have h₁ {y : ℝ} (hy : s y ≠ 0) : s y = 1 := by
    have := hs y
    omega
  rw [IsFilteredStratification]
  refine ⟨inferInstance, inferInstance, hs, fun p => ?_, fun p => ?_, fun x V hV => ?_⟩
  · rcases Nat.eq_zero_or_pos p with rfl | hp
    · simpa only [Nat.le_zero] using h.isClosed
    · convert isClosed_univ (X := ℝ)
      exact Set.eq_univ_of_forall fun y => (Nat.lt_succ_iff.1 (hs y)).trans hp
  · rcases p with _ | _ | p
    · have : Finite {x : ℝ // s x = 0} := h
      exact ⟨ChartedSpace.ofDiscreteTopology⟩
    · have ho : IsOpen {x : ℝ | s x = 1} := by
        convert h.isClosed.isOpen_compl using 1
        ext y
        exact ⟨fun hy hy' => by
          rw [Set.mem_ofPred_eq] at hy hy'
          omega, h₁⟩
      let ι : {x : ℝ // s x = 1} → EuclideanSpace ℝ (Fin 1) := fun x => lineToEuclidean x.1
      have hι : IsOpenEmbedding ι := lineToEuclidean.isOpenEmbedding.comp
        (ho.isOpenEmbedding_subtypeVal (s := {x : ℝ | s x = 1}))
      rcases isEmpty_or_nonempty {x : ℝ // s x = 1} with h | h
      · exact ⟨ChartedSpace.empty _ _⟩
      · exact ⟨hι.singletonChartedSpace⟩
    · have : IsEmpty {x : ℝ // s x = p + 2} := ⟨fun y => by
        have := hs y
        have := y.2
        omega⟩
      exact ⟨ChartedSpace.empty _ _⟩
  · obtain ⟨r, hr, hrV⟩ := Metric.mem_nhds_iff.1 (Filter.inter_mem hV
      ((h.subset (Set.sdiff_subset (t := {x}))).isClosed.isOpen_compl.mem_nhds
        fun hx => hx.2 rfl))
    have key : IsStratifiedBasicNbhd 2 s ⟨Metric.ball x r, Metric.isOpen_ball⟩ x := by
      have hy (y) (hy : y ∈ Metric.ball x r) (hne : y ≠ x) : s y = 1 :=
        h₁ fun h => (hrV hy).2 ⟨h, hne⟩
      by_cases hx : s x = 0
      · exact isStratifiedBasicNbhd_of_eq_zero (ballHomeomorph x hr) (Metric.mem_ball_self hr) hx hy
      · refine isStratifiedBasicNbhd_of_eq_one (ballHomeomorph x hr) (Metric.mem_ball_self hr)
          fun y hy' => ?_
        by_cases hyx : y = x
        · exact hyx ▸ h₁ hx
        · exact hy y hy' hyx
    obtain ⟨hx, L, t, hc, sL, e, hL, he⟩ := key
    exact ⟨_, fun y hy => (hrV hy).1, hx, L, t, hc, sL, e, ⟨hs x, hL⟩, he⟩

end Topology
