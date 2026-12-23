import Canon.Other.Proofs.Lemmas.Analysis.PlaneIndex
import Canon.Other.Proofs.Lemmas.Analysis.PlaneTransport
import Mathlib.Topology.EMetricSpace.Paracompact

/-!
# The index along a homotopy of the axis

Let a family of second vectors be independent of a moving axis off the centre of a disc, and at
the start have a transverse zero at the centre. At the end it winds once, round small circles,
about any vector independent of the axis on the disc.

## Main results

* `Canon.eventually_hasLogShift_acrossCoord_homotopy`
-/

noncomputable section

open Set Filter Function Topology
open scoped Real

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- A transverse zero of the second vector at the start of a moving axis has index one about a
reference at the end. -/
theorem eventually_hasLogShift_acrossCoord_homotopy {A B : ℝ × ℂ → E3} {w b : ℂ → E3}
    {D : ℂ →L[ℝ] E3} {U : Set ℂ} (hU : U ∈ 𝓝 0) (hA : ContinuousOn A (Icc 0 1 ×ˢ U))
    (hw : ContinuousOn w U) (hb : ContinuousOn b U)
    (hA0 : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ U, A (s, z) ≠ 0)
    (hAw : ∀ z ∈ U, LinearIndependent ℝ ![A (1, z), w z])
    (hB : ContinuousOn B (Icc 0 1 ×ˢ (U \ {0})))
    (hAB : ∀ s ∈ Icc (0 : ℝ) 1, ∀ z ∈ U \ {0}, LinearIndependent ℝ ![A (s, z), B (s, z)])
    (hBb : ∀ z ∈ U \ {0}, B (0, z) = b z) (hD : HasFDerivAt b D 0) (hb0 : b 0 = 0)
    (hpos : 0 < tripleProduct (A (0, 0)) (D 1) (D Complex.I)) :
    ∀ᶠ r : ℝ in 𝓝[>] 0, HasLogShift (fun t => acrossCoord (A (1, r * unitPoint t))
      (w (r * unitPoint t)) (B (1, r * unitPoint t))) 1 := by
  obtain ⟨ε, hε, hεU⟩ := Metric.nhds_basis_closedBall.mem_iff.1 hU
  set K := Metric.closedBall (0 : ℂ) ε
  have hσ : ∀ s : unitInterval, (1 : ℝ) - s ∈ Icc (0 : ℝ) 1 := fun s =>
    ⟨sub_nonneg.2 s.2.2, sub_le_self 1 s.2.1⟩
  let a : C(unitInterval × ↥K, E3) := ⟨fun q => A (1 - (q.1 : ℝ), q.2),
    hA.comp_continuous (f := fun q : unitInterval × ↥K => (1 - (q.1 : ℝ), (q.2 : ℂ))) (by fun_prop)
      fun q => ⟨hσ q.1, hεU q.2.2⟩⟩
  obtain ⟨W, hW, hW0⟩ := exists_independent_family a (fun q => hA0 _ (hσ q.1) _ (hεU q.2.2))
    ⟨fun x : ↥K => w x, hw.comp_continuous continuous_subtype_val fun x => hεU x.2⟩
    fun x => by simpa [a] using hAw x (hεU x.2)
  classical
  let c : ℂ → E3 := fun z => if h : z ∈ K then W (1, ⟨z, h⟩) else 0
  have hc : ContinuousOn c K := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine (W.continuous.comp (g := W)
      (f := fun z : ↥K => ((1 : unitInterval), z)) (by fun_prop)).congr fun z => ?_
    simp [c, Set.domRestrict, dif_pos z.2]
  have h0K : (0 : ℂ) ∈ K := Metric.mem_closedBall_self hε.le
  have hac : LinearIndependent ℝ ![A (0, 0), c 0] := by
    have h := hW (1, ⟨0, h0K⟩)
    simpa [a, c, dif_pos h0K] using h
  have hev := eventually_hasLogShift_acrossCoord (a := fun z => A (0, z)) (c := c) (b := b)
    (U := K) (Metric.closedBall_mem_nhds 0 hε)
    (hA.comp (f := fun z : ℂ => ((0 : ℝ), z)) (by fun_prop)
      fun z hz => ⟨⟨le_rfl, zero_le_one⟩, hεU hz⟩)
    hc (hb.mono hεU) hD hb0 hac hpos
  filter_upwards [hev, Ioo_mem_nhdsGT hε] with r hr hrε
  have hz : ∀ t, (r : ℂ) * unitPoint t ∈ K ∧ (r : ℂ) * unitPoint t ∈ U \ {0} := fun t => by
    have hn : ‖(r : ℂ) * unitPoint t‖ = r := by
      rw [norm_mul, show ‖unitPoint t‖ = 1 from Circle.norm_coe _, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hrε.1.le]
    refine ⟨mem_closedBall_zero_iff.2 (hn.trans_le hrε.2.le),
      hεU (mem_closedBall_zero_iff.2 (hn.trans_le hrε.2.le)), fun h => ?_⟩
    simp [show (r : ℂ) * unitPoint t = 0 from h] at hn
    exact hrε.1.ne hn
  have hu : Continuous fun t => (r : ℂ) * unitPoint t := by unfold unitPoint; fun_prop
  have hup : ∀ t, (r : ℂ) * unitPoint (t + 1) = (r : ℂ) * unitPoint t := fun t => by
    simp [unitPoint, mul_add, Circle.exp_add]
  let π₁ : ℝ → unitInterval := projIcc 0 1 zero_le_one
  let F : ℝ → ℝ → ℂ := fun s t => acrossCoord (A (1 - (π₁ s : ℝ), r * unitPoint t))
    (W (π₁ s, ⟨_, (hz t).1⟩)) (B (1 - (π₁ s : ℝ), r * unitPoint t))
  have hπ : Continuous π₁ := continuous_projIcc
  have hFc : Continuous (uncurry F) := by
    have hg : Continuous fun q : ℝ × ℝ => ((1 : ℝ) - (π₁ q.1 : ℝ), (r : ℂ) * unitPoint q.2) :=
      (continuous_const.sub (continuous_subtype_val.comp (hπ.comp continuous_fst))).prodMk
        (hu.comp continuous_snd)
    exact continuous_acrossCoord (hA.comp_continuous hg fun q => ⟨hσ _, (hz q.2).2.1⟩)
      (W.continuous.comp ((hπ.comp continuous_fst).prodMk
        ((hu.comp continuous_snd).subtype_mk fun q : ℝ × ℝ => (hz q.2).1)))
      (hB.comp_continuous hg fun q => ⟨hσ _, (hz q.2).2⟩)
  have h1 : F 1 = fun t => acrossCoord (A (0, r * unitPoint t)) (c (r * unitPoint t))
      (b (r * unitPoint t)) := funext fun t => by
    simp only [F, π₁, projIcc_right, c, dif_pos (hz t).1, sub_self]
    rw [hBb _ (hz t).2]
    rfl
  have h0 : F 0 = fun t => acrossCoord (A (1, r * unitPoint t)) (w (r * unitPoint t))
      (B (1, r * unitPoint t)) := funext fun t => by
    simp only [F, π₁, projIcc_left, sub_zero]
    exact congrArg (fun x => acrossCoord _ x _) (hW0 ⟨_, (hz t).1⟩)
  exact h0 ▸ hasLogShift_of_homotopy hFc (fun s t => by simp only [F, hup])
    (fun s t => acrossCoord_ne_zero (hW (π₁ s, ⟨_, (hz t).1⟩)) (hAB _ (hσ _) _ (hz t).2))
    (a := 1) (h1 ▸ hr) 0

end Canon

end
