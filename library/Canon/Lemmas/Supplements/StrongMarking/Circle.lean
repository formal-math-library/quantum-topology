/-
Markings whose curve starts on a singular circle are strong.
-/
import Canon.Lemmas.GaugeAnalysis.StrongMarking.Vertex
import Canon.Lemmas.Supplements.StrongMarking.Extension
import Canon.Lemmas.Supplements.StrongMarking.OddRoot
import Canon.Lemmas.Supplements.StrongMarking.PathConnected
import Canon.Lemmas.FurtherProofs.Orbifold.Official.TorusChart

/-!
# Markings at a singular circle are strong

Let the marked region contain a solid torus round a circle of the singular set, and let the curve of
the marking start at one point of this circle.  This is so for a ball with a Hopf link and an arc
that joins its components.  An automorphism of a marked connection which is not the identity turns
the fibres about a parallel axis, and its lift to determinant one chooses a direction of this axis.
But near such a circle a marked bundle has no unit section.

## Main result

* `Supplements.StrongMarking.eq_one_of_circle`: such markings are strong.
-/

open scoped Manifold ContDiff Quaternion Topology
open Set Filter Metric InstantonWeb InstantonWeb.FlatModel
open GaugeAnalysis.StrongMarking
open FarTopology.Excision.ParallelFrame
open FurtherProofs.Orbifold.Official (IsTorusChart)

noncomputable section

namespace Supplements.StrongMarking

/-- A rotation is the identity if a quaternion over it is real. -/
theorem eq_one_of_vecPart_eq_zero {q : ℍ[ℝ]} {T : End3} (hq : LiftsRotation q T)
    (h : vecPart q = 0) : T = 1 := by
  have h1 : q = (q.re : ℍ[ℝ]) := by
    have e := fun l => congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v l) h
    ext
    · simp
    · simpa [vecPart] using e 0
    · simpa [vecPart] using e 1
    · simpa [vecPart] using e 2
  have h2 := hq.1
  rw [h1, Quaternion.norm_coe, Real.norm_eq_abs] at h2
  rcases (abs_eq zero_le_one).1 h2 with e | e <;> rw [h1, e] at hq
  · exact eq_of_lifts (by simpa using hq) liftsRotation_one
  · exact eq_of_lifts (by simpa using hq) liftsRotation_neg_one

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [PreconnectedSpace M] {S U w : Set M} {A : BifoldAtlas 3 I M S}

/-- **Markings at a singular circle are strong.**  Let the marked region contain a solid torus, in
which the singular set is the core, with stabilisers of order two, and the curve of the marking is
one half line from it.  On a connected bifold the identity is then the only automorphism of a marked
connection. -/
theorem eq_one_of_circle {Φ : OpenPartialHomeomorph M (Circle × ℂ)} {δ : ℝ}
    (hΦ : IsTorusChart S w Φ δ) (hU : Φ.source ⊆ U)
    (hS : ∀ i, ∀ x ∈ A.domain i, A.chart i x ∈ Φ.source ∩ S → {k ∈ A.axes i | x k = 0}.card = 2)
    {c : MarkedConnection A U w} {τ : FrameZeroForm A} (hτ : c.IsIso c τ) {i : A.Index}
    {x : Coord 3} (hx : x ∈ A.domain i) : τ i x = 1 := by
  by_contra h1
  have h2 {j : A.Index} {y : Coord 3} (hy : y ∈ A.domain j) : τ j y ≠ 1 := fun h =>
    h1 (eq_one_of_eq_one hτ hy h hx)
  obtain ⟨q, hq, hqτ, hqP⟩ := exists_quaternion hτ.1 hτ.2.2 Φ.open_source hU
  have h3 {j : A.Index} {y : Coord 3} (hy : y ∈ A.domain j) (hyΦ : A.chart j y ∈ Φ.source) :
      vecPart (q j y) ≠ 0 := fun h => h2 hy (eq_one_of_vecPart_eq_zero (hqτ j y hy hyΦ) h)
  have := locallyPathConnectedSpace A
  refine hΦ.not_isUnitField hU c.isMarking (fun j y hy hyΦ => exists_isOddRoot hy (hS j y hy hyΦ)
    ?_ ?_ (c := fun z => Φ.symm ((Φ (A.chart j y)).1, z)) ?_ ?_)
    (c := fun j y => ‖vecPart (q j y)‖⁻¹ • vecPart (q j y))
    ⟨fun {j y} hy hyΦ => ?_, fun {j l y z} hy hz e hyΦ => ?_, fun j y hy => ?_⟩
  · filter_upwards [Φ.open_source.mem_nhds hyΦ.1] with m hm using (Φ.continuousAt hm).snd
  · filter_upwards [Φ.open_source.mem_nhds hyΦ.1] with m hm using hΦ.mem_iff hm
  · rw [← (hΦ.mem_iff hyΦ.1).1 hyΦ.2]
    exact Φ.left_inv hyΦ.1
  · filter_upwards [ball_mem_nhds 0 hΦ.pos] with z hz
    have h4 : ((Φ (A.chart j y)).1, z) ∈ Φ.target := hΦ.target_eq ▸ ⟨mem_univ _, hz⟩
    exact ⟨ContinuousAt.comp (g := Φ.symm) (Φ.symm.continuousAt h4) (by fun_prop),
      congrArg Prod.snd (Φ.right_inv h4)⟩
  · rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (h3 hy hyΦ))]
  · have h4 : vecPart (q l z) = c.bundle.transition j l y z (vecPart (q j y)) := by
      rw [hqP j l y z hy hz e hyΦ, vecPart_turn]
    have h5 : ‖vecPart (q l z)‖ = ‖vecPart (q j y)‖ := by
      rw [h4]
      exact (ContinuousLinearMap.norm_map_iff_adjoint_comp_self _).2
        (c.bundle.isRotation j l y z hy hz e).1 _
    rw [map_smul, ← h4, h5]
  · have h4 := GaugeAnalysis.vecPartCLM.continuous.comp_continuousOn (hq j) y hy
    exact (h4.norm.inv₀ (norm_ne_zero_iff.2 (h3 hy.1 hy.2))).smul h4

end Supplements.StrongMarking

end
