/-
The complexes of a path of data at large times.
-/
import Canon.Lemmas.MonopoleFloer.Levels.CloseTimes
import Canon.Lemmas.MonopoleFloer.Levels.ComplexExists
import Canon.Lemmas.MonopoleFloer.Levels.Growth
import Canon.Lemmas.MonopoleFloer.Levels.Period
import Canon.Lemmas.MonopoleFloer.Levels.ReducibleDegree
import Canon.Lemmas.MonopoleFloer.Levels.Values
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Complexes at large times

Along a path of data whose levels grow slowly the complexes at all large times are close to each
other, up to each level, with a distance that depends on the level only.

## Main results

* `MonopoleFloer.LevelComplex.exists_abs_level_le`: the levels of finite complexes are bounded.
* `FurtherProofs.MonopoleKnot.SliceDatum.finite_generator`: the complexes of a datum are finite.
* `FurtherProofs.MonopoleKnot.DataPath.eventually_forall_isClose`: **large times**.
-/

open Filter Manifold MonopoleFloer MonopoleFloer.LevelComplex Set
open FarTopology.InstantonClosed (symmOps)
open scoped ContDiff Manifold Topology

noncomputable section

namespace MonopoleFloer.LevelComplex

/-- The levels of a finite complex are bounded in finitely many degrees. -/
theorem exists_abs_level_le {N : ℕ} {R : Type*} [CommRing R]
    (K : LevelComplex N R) [Finite K.Generator] {S : Set ℤ} (hS : S.Finite) :
    ∃ B ≥ 0, ∀ k ∈ S, ∀ x, |K.level x k| ≤ B := by
  obtain ⟨B, hB⟩ := ((hS.prod (finite_univ (α := K.Generator))).image
    fun p : ℤ × K.Generator => |K.level p.2 p.1|).bddAbove
  exact ⟨max B 0, le_max_right _ _, fun k hk x =>
    (hB ⟨(k, x), ⟨hk, mem_univ x⟩, rfl⟩).trans (le_max_left _ _)⟩

end MonopoleFloer.LevelComplex

namespace FurtherProofs.MonopoleKnot.SliceDatum

variable {D : SliceDatum} {κ c δ : ℝ} {m : ℤ} {N : ℕ} {R : Type*} [CommRing R]
  {K : LevelComplex N R}

/-- The complexes have finitely many generators. -/
theorem finite_generator (hK : K ∈ D.complexes κ c m N R δ) : Finite K.Generator := by
  obtain ⟨q, hq, -, -, hr, -, -, -, i, -⟩ := hK
  have := hr.finite_criticalClass
  exact .of_equiv _ i.symm

/-- The levels of a generator in different degrees. -/
theorem level_sub_level (hK : K ∈ D.complexes κ c m N R δ) (x : K.Generator) (k l : ℤ) :
    K.level x k - K.level x l = κ * (2 * Real.pi ^ 2 * (l - k)) := by
  obtain ⟨q, hq, -, -, -, d, z, σ, i, hi⟩ := hK
  obtain ⟨y, hy⟩ := (i x).exists_isRepresentedBy
  obtain ⟨n, hn⟩ := SliceDatum.exists_hasFlow (D := D.perturb hq)
    (SliceDatum.zeroPart_mem_symmOps hy.isMonopole.smooth)
  rw [hi.level_eq hy hn, hi.level_eq hy hn]
  simp only [SliceDatum.value]
  push_cast
  ring

end FurtherProofs.MonopoleKnot.SliceDatum

namespace FurtherProofs.MonopoleKnot.DataPath

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] [ConnectedSpace Y] {P : DataPath Y} {N : ℕ}
  {S : Set ℤ}

/-- **The complexes at large times** are close up to all levels, with a distance that depends on the
level only. -/
theorem eventually_forall_isClose (hN : ∀ t, (P.datum t).HasDegreePeriod N)
    (hf : ∀ t, HasFlatConnection (P.datum t).isLocalFrameOn (P.datum t).field → N = 0)
    (hP : ∀ᶠ t in atTop, (P.datum t).HasHighReducibles ⌊t⌋) (hS : S.Finite) {c₀ C p : ℝ}
    (hp : 1 < p) (h : ∀ t ≥ C, ∀ x, IsStationary (P.datum t).isLocalFrameOn (P.datum t).field
        (P.datum t).perturbation x → ∀ T ∈ symmOps _, ‖T - (P.datum t).zeroPart x‖ ≤ 1 →
      ∀ m, (P.datum t).HasFlow T m → ∀ k ∈ S,
        let w := P.levelAt (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) t x (m - k)
        |w t| ≤ C * t ∧ |deriv w t| ≤ C * (max (w t) 0 + 1) / t ^ p) :
    let D := P.complexes (fun r => (Real.pi * r)⁻¹) (fun _ => c₀) (⌊·⌋) N ℤ
    ∀ᶠ r in atTop, ∃ δ₀ > 0, ∀ K ∈ D r δ₀, ∀ V, ∃ η ≥ 0, ∀ t ≥ r, ∃ δ > 0, ∀ K' ∈ D t δ,
      IsClose S (V + 2 * η) η K K' := by
  intro D
  obtain ⟨B, hB, r₀, hr₀, h1⟩ := P.exists_values_of_slope_le (ν := (⌊·⌋)) (N := N) (R := ℤ)
    (κ := fun r => (Real.pi * r)⁻¹) (fun t ht => by fun_prop (disch := positivity))
    (fun t ht => by positivity) h
  obtain ⟨a, ha⟩ := eventually_atTop.1 hP
  obtain ⟨M, hM⟩ := hS.bddAbove
  have h2 : Tendsto (fun r : ℝ => 8 * B * r ^ (1 - p)) atTop (𝓝 (8 * B * 0)) := by
    have := tendsto_rpow_neg_atTop (sub_pos.2 hp)
    simp only [neg_sub] at this
    exact this.const_mul _
  rw [mul_zero] at h2
  filter_upwards [eventually_ge_atTop (max (max r₀ 1) (max (a + 1) (M + 4))),
    h2.eventually_le_const (sub_pos.2 hp)] with r hr hBr
  simp only [max_le_iff] at hr
  obtain ⟨⟨hr₁, hr1⟩, hra, hrM⟩ := hr
  refine exists_forall_isClose_of_slope hB hp (hr₀.trans_le hr₁) hBr
    (fun t ht δ hδ => complexes_nonempty (hN t) (ha t
        (((le_add_of_nonneg_right zero_le_one).trans hra).trans ht)) hδ)
    (fun t _ => P.monotone_complexes _ _ _ _ _ _) ?_ (fun t ht c η hη => ?_)
    fun c hc t ht => ?_
  · obtain ⟨V, δ, hδ, h3⟩ := (h1 r hr₁).1
    exact ⟨V, δ, hδ, fun K hK k hk x _ => h3 K hK k hk x⟩
  · obtain ⟨ρ, hρ, h3⟩ := exists_forall_isClose (P := P) (N := N) (ν := (⌊·⌋)) (t := t)
      (κ := fun r => (Real.pi * max r 1)⁻¹) (c₀ := fun _ => c₀) (M := M + 3) (S := S) (by
        refine Continuous.inv₀ (by fun_prop) fun r => ?_
        positivity) (fun r => by positivity) continuous_const
      ((eventually_gt_nhds (show t - 1 < t from sub_lt_self _ zero_lt_one)).mono fun s hs =>
        Int.le_floor.2 (by push_cast; linarith)) hS
      (fun h => ⟨hf t h, fun k hk => lt_add_of_le_of_pos (hM hk) zero_lt_three⟩) c hη
    refine ⟨ρ, hρ, fun s hs hst K hK K' hK' => h3 s hst K ?_ K' ?_⟩
    · rw [DataPath.complexes, max_eq_left (hr1.trans hs)]
      exact hK
    · rw [DataPath.complexes, max_eq_left (hr1.trans ht)]
      exact hK'
  · obtain ⟨V, hV, h3⟩ := (h1 t (hr₁.trans ht)).2 c hc
    exact ⟨V, hV, fun ε hε => (h3 ε hε).imp fun ρ hρ => ⟨hρ.1, fun s _ => hρ.2 s⟩⟩

end FurtherProofs.MonopoleKnot.DataPath
