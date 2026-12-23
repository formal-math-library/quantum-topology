/-
The degree of a continuous spinor without zeros.
-/
import Canon.Lemmas.SeibergWitten.SpinorFlow.SectionDegree
import Mathlib.Geometry.Manifold.SmoothApprox
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Degrees of continuous spinors

A continuous spinor without zeros on a three-manifold has the degree of the smooth ones near it.

## Main definition

* `SeibergWitten.SpinorFlow.HasDegree`

## Main results

* `SeibergWitten.SpinorFlow.exists_hasDegree`
* `SeibergWitten.SpinorFlow.HasDegree.eq_sub`: the number of zeros between two spinors.
* `SeibergWitten.SpinorFlow.HasDegree.eq_of_homotopy`: the degree does not change along paths of
  spinors without zeros.
-/

open InstantonFloer.Closed (OrientedFrame)
open Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} {e : OrientedFrame o} {φ : M → ℍ[ℝ]} {k k' : ℝ}

variable (e) in
/-- A path of spinors without zeros leads from a smooth one of degree `k` to `φ`. -/
def HasDegree (φ : M → ℍ[ℝ]) (k : ℝ) : Prop :=
  ∃ Φ : ℝ → M → ℍ[ℝ], Continuous (fun q : ℝ × M => Φ q.1 q.2) ∧ (∀ y, Φ 1 y = φ y) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, ∀ y, Φ t y ≠ 0) ∧ ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (Φ 0) ∧
      spinorDegree e (Φ 0) = k

/-- Continuous spinors without zeros have a degree. -/
theorem exists_hasDegree (hφ : Continuous φ) (h0 : ∀ y, φ y ≠ 0) : ∃ k, HasDegree e φ k := by
  obtain ⟨g, hg, -⟩ := hφ.exists_contMDiff_approx (𝓡 3) (⊤ : ℕ∞) hφ.norm
    fun y => norm_pos_iff.2 (h0 y)
  refine ⟨_, fun t y => g y + t • (φ y - g y), ?_, fun y => ?_, fun t ht y h => ?_, ?_, rfl⟩
  · have h1 := g.contMDiff.continuous
    fun_prop
  · simp
  · have h1 : φ y = (1 - t) • (φ y - g y) := by
      refine sub_eq_zero.1 (Eq.trans ?_ h)
      module
    have h2 := hg y
    rw [dist_comm, dist_eq_norm] at h2
    have h3 := congrArg norm h1
    rw [norm_smul, Real.norm_of_nonneg (sub_nonneg.2 ht.2)] at h3
    nlinarith [ht.1, norm_nonneg (φ y - g y)]
  · simpa using g.contMDiff

/-- **Zeros between two spinors**: their number is the difference of the degrees. -/
theorem HasDegree.eq_sub {c : ℝ × M → ℍ[ℝ]} {s s' : ℝ} (h : HasDegree e (fun y => c (s, y)) k)
    (h' : HasDegree e (fun y => c (s', y)) k') (hc : Continuous c) {n : ℤ}
    (hn : SignedZeros.HasZeroNumber (cylinderChart e) univ (fun q : ℝ × M => ((c q).re,
      (!₂[(c q).imI, (c q).imJ, (c q).imK] : EuclideanSpace ℝ (Fin 3)))) n) (hs : s < s')
    (h0 : ∀ q, c q = 0 → q.1 ∈ Ioo s s') : (n : ℝ) = k' - k := by
  obtain ⟨Φ, hΦ, h1, h2, h3, rfl⟩ := h
  obtain ⟨Φ', hΦ', h1', h2', h3', rfl⟩ := h'
  exact eq_spinorDegree_sub e hc hn hs h0 hΦ hΦ' h1 h1' h2 h2' h3 h3'

/-- **The degree** does not change along a path of spinors without zeros. -/
theorem HasDegree.eq_of_homotopy {Φ : ℝ → M → ℍ[ℝ]} (h : HasDegree e (Φ 0) k)
    (h' : HasDegree e (Φ 1) k') (hΦ : Continuous fun q : ℝ × M => Φ q.1 q.2)
    (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, Φ t y ≠ 0) : k = k' := by
  let c (q : ℝ × M) : ℍ[ℝ] := Φ (max 0 (min 1 q.1)) q.2
  have hc (q : ℝ × M) : c q ≠ 0 :=
    h0 _ ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩ _
  have h1 (q : ℝ × M) (hq : ((c q).re, (!₂[(c q).imI, (c q).imJ, (c q).imK] :
      EuclideanSpace ℝ (Fin 3))) = 0) : False := by
    have h2 := congrArg Prod.snd hq
    refine hc q (QuaternionAlgebra.ext (congrArg Prod.fst hq) ?_ ?_ ?_)
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h2
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h2
    · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h2
  have h3 := HasDegree.eq_sub (c := c) (s := 0) (s' := 1) (k := k) (k' := k') (n := 0)
    (by simpa [c] using h) (by simpa [c] using h')
    (hΦ.comp (f := fun q : ℝ × M => (max 0 (min 1 q.1), q.2)) (by fun_prop))
    ⟨∅, 1, isCompact_empty, empty_subset _, fun r _ hr => (h1 r hr).elim, one_pos,
      fun _ _ _ _ => by simp [SignedZeros.count]⟩ one_pos fun q hq => absurd hq (hc q)
  rw [Int.cast_zero] at h3
  exact le_antisymm (sub_nonneg.1 h3.le) (sub_nonpos.1 h3.ge)

/-- The degree is unique. -/
theorem HasDegree.unique (h : HasDegree e φ k) (h' : HasDegree e φ k') : k = k' := by
  obtain ⟨Φ, hΦ, h1, h2, -⟩ := id h
  obtain rfl : Φ 1 = φ := funext h1
  exact h.eq_of_homotopy (Φ := fun _ => Φ 1) h'
    (hΦ.comp (f := fun q : ℝ × M => ((1 : ℝ), q.2)) (by fun_prop))
    fun _ _ => h2 1 (right_mem_Icc.2 zero_le_one)

/-- The spinors along a path without zeros have the same degree. -/
theorem HasDegree.of_homotopy {Φ : ℝ → M → ℍ[ℝ]} (h : HasDegree e (Φ 0) k)
    (hΦ : Continuous fun q : ℝ × M => Φ q.1 q.2) (h0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, Φ t y ≠ 0) :
    HasDegree e (Φ 1) k := by
  obtain ⟨k', hk'⟩ := exists_hasDegree (e := e) (φ := Φ 1)
    (hΦ.comp (f := fun y : M => ((1 : ℝ), y)) (by fun_prop)) (h0 1 (right_mem_Icc.2 zero_le_one))
  rwa [h.eq_of_homotopy hk' hΦ h0]

end SeibergWitten.SpinorFlow
