/-
Lines of finite energy subconverge on slabs.
-/
import Canon.Lemmas.MonopoleFloer.Limits.SlabLines
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.CoulombSlab

/-!
# Limits of lines on slabs

Lines of bounded energy in Coulomb gauge have subsequences which converge on slabs.

## Main result

* `MonopoleFloer.exists_subseq_sobolevSize_cylinderTriple`
-/

open scoped Manifold ContDiff NNReal Topology
open Set Manifold MeasureTheory Filter
open FarTopology.InstantonClosed (FrameFields)
open InstantonFloer.Closed (OrientedFrame)
open InstantonFloer (cylinderFrame)
open FurtherProofs.MonopoleKnot

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] [T2Space Y]
  {o : Manifold.Orientation (𝓡 3) Y} {e : OrientedFrame o} {u : (x : Y) → TangentSpace (𝓡 3) x}
  (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
    (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
include hu hu0

/-- **Lines of bounded energy subconverge on slabs**, with one derivative more than the
perturbations are tame. -/
theorem exists_subseq_sobolevSize_cylinderTriple {m : ℕ∞} {q' : ℕ → ℝ → Field Y → Field Y}
    (hq' : IsTameFamily e.isFrame u m q') {A M : ℝ} {a a' b' b : ℝ} (ha : a < a')
    (hab : a' ≤ b') (hb : b' < b) (h0 : 0 ∈ Icc a b) {v : ℕ → ℝ → FrameFields e.isFrame SpinorPair}
    (hv : ∀ n, IsFiniteLine u (q' n) A (Icc a b) (v n)) (hM : ∀ n, ‖v n 0‖ ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ k : ℕ, k ≤ m + 1 → Tendsto (fun i : ℕ × ℕ =>
      sobolevSize (cylinderFrame e.toFun) (Icc a' b' ×ˢ univ) k
        (cylinderTriple (v (φ i.1)) - cylinderTriple (v (φ i.2)))) atTop (𝓝 0) := by
  obtain ⟨a₁, ha1, ha2⟩ := exists_between ha
  obtain ⟨b₁, hb2, hb1⟩ := exists_between hb
  obtain ⟨C, hC⟩ := exists_sobolevSize_cylinderTriple_le hu hu0 hq' A M ha1 (b' := b₁) (by linarith)
    hb1 h0
  have hI : Icc a₁ b₁ ⊆ Icc a b := Icc_subset_Icc ha1.le hb1.le
  obtain ⟨φ, hφ, h⟩ := hq'.exists_subseq_slabField e.isFrame hu hu0 ha2 hb2
    (c := fun n t y => 2 * (extendedSection.symm ⇑(v n t)).1 y)
    (w := fun n t => (extendedSection.symm ⇑(v n t)).2)
    (fun n => contMDiff_const.mul (hv n).isSmoothFamily_symm.1)
    (fun n => (hv n).isSmoothFamily_symm.2) (fun n x hx => (hv n).slabDivergence_eq_zero (hI hx))
    (fun n t ht => (hv n).gaugeVelocity_eq (hI ht)) (fun n => (hv n).integral_le a₁ b₁
      (hI (left_mem_Icc.2 (by linarith))) (hI (right_mem_Icc.2 (by linarith))))
    fun n => hC n (v n) (hv n) (hM n)
  exact ⟨φ, hφ, h⟩

end MonopoleFloer
