/-
Paths of pairs of a one-form and a spinor in frames that move.
-/
import Canon.Lemmas.MonopoleFloer.Levels.TransferLimits
import Canon.Lemmas.MonopoleFloer.Levels.TransferNorm

/-!
# Paths in moving frames

A path of data has frames at all times.  A smooth path of pairs of a one-form and a spinor is smooth
in frames that move, and limits of paths do not depend on the frame.

## Main results

* `FurtherProofs.MonopoleKnot.DataPath.isSmoothFamily_transfer_comp`: smooth paths.
* `FurtherProofs.MonopoleKnot.DataPath.exists_fieldNorm_le_transfer`: the norms at two times.
* `FurtherProofs.MonopoleKnot.TendsToPath.transfer`: limits of paths.
-/

open Filter Manifold MonopoleFloer Set SmoothConvergence
open InstantonFloer (isLocalFrameOn_cylinderFrame)
open scoped ContDiff Quaternion

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {V : Type} [NormedAddCommGroup V]
  [NormedSpace ℝ V] {P : DataPath Y V}

namespace DataPath

/-- **Smooth paths** are smooth in frames that move. -/
theorem isSmoothFamily_transfer_comp {σ τ : ℝ → V} (hσ : ContDiff ℝ ∞ σ) (hτ : ContDiff ℝ ∞ τ)
    {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
    IsSmoothFamily fun r => P.transfer (σ r) (τ r) (z r) := by
  have h1 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) (𝓘(ℝ, V × V).prod (𝓡 3)) ∞
      fun p : ℝ × Y => ((σ p.1, τ p.1), p.2) :=
    ((hσ.prodMk hτ).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd
  refine ⟨contMDiff_pi_space.2 fun i => contMDiff_finsetSum (t := Finset.univ)
    (f := fun j (p : ℝ × Y) => frameMatrix (P.isLocalFrameOn (σ p.1)) (P.frame (τ p.1)) p.2 i j *
      (z p.1).1 p.2 j) fun j _ => ContMDiff.mul ?_ (contMDiff_pi_space.1 hz.1 j), hz.2⟩
  exact contMDiff_pi_space.1 (contMDiff_pi_space.1 (P.contMDiff_frameMatrix_pair.comp h1) i) j

variable [MeasurableSpace Y] [BorelSpace Y]

/-- **The norms at two times** bound each other. -/
theorem exists_fieldNorm_le_transfer (P : DataPath Y V) (s t : V) : ∃ C : ℝ, ∀ x, IsSmoothField x →
    fieldNorm (P.frame s) 0 x ≤ C * fieldNorm (P.frame t) 0 (P.transfer s t x) := by
  refine PreconnectedSpace.induction₂' (fun s t => ∃ C : ℝ, ∀ x, IsSmoothField x →
    fieldNorm (P.frame s) 0 x ≤ C * fieldNorm (P.frame t) 0 (P.transfer s t x)) (fun t => ?_)
      ⟨fun r s t => ?_⟩ s t
  · obtain ⟨ρ, hρ, h⟩ := P.exists_fieldNorm_transfer_le t
    filter_upwards [Metric.closedBall_mem_nhds t hρ] with s hs
    rw [mem_closedBall_iff_norm] at hs
    refine ⟨⟨2, fun x hx => ?_⟩, 2, fun x hx => (h s hs x hx).2⟩
    have h1 := (h s hs _ (isSmoothField_transfer (P := P) (s := t) (t := s) hx)).1
    rwa [transfer_transfer, transfer_self] at h1
  · rintro ⟨C, hC⟩ ⟨C', hC'⟩
    refine ⟨|C| * C', fun x hx => (hC x hx).trans ?_⟩
    have h1 := hC' _ (isSmoothField_transfer (P := P) (s := r) (t := s) hx)
    rw [transfer_transfer] at h1
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_right (le_abs_self C) (Real.sqrt_nonneg _)).trans
      (mul_le_mul_of_nonneg_left h1 (abs_nonneg C))

end DataPath

open DataPath in
/-- **Limits of paths** do not depend on the frame. -/
theorem TendsToPath.transfer [MeasurableSpace Y] [BorelSpace Y] {s : V} {a b : ℝ}
    {z : ℕ → ℝ → MonopoleFloer.Field Y} {w : ℝ → MonopoleFloer.Field Y}
    (h : TendsToPath (P.frame s) (Icc a b) z w) (hz : ∀ n, IsSmoothFamily (z n))
    (hw : IsSmoothFamily w) (t : V) {c d : ℝ} (hac : a < c) (hdb : d < b) :
    TendsToPath (P.frame t) (Icc c d) (fun n r => P.transfer s t (z n r))
      fun r => P.transfer s t (w r) := by
  have h0 {z : ℝ → MonopoleFloer.Field Y} (hz : IsSmoothFamily z) :
      IsSmoothFamily fun r => P.transfer s t (z r) :=
    isSmoothFamily_transfer_comp contDiff_const contDiff_const hz
  refine tendsToPath_of_isSupClose (P.isLocalFrameOn t) (fun n => h0 (hz n)) (h0 hw)
    fun c' hc' d' hd' k => isSupClose_of_tendstoNearM (isLocalFrameOn_cylinderFrame
      (P.isLocalFrameOn t)) (isCompact_Icc.prod isCompact_univ) (fun p hp => ?_) k
  have hab : a ≤ b := by linarith [hc'.1, hd'.2, hp.1.1, hp.1.2]
  have h1 : TendstoNearM (𝓘(ℝ).prod (𝓡 3)) atTop (fun n => cylinderField (z n)) (cylinderField w)
      p := by
    refine tendstoNearM_of_isSupClose (isLocalFrameOn_cylinderFrame (P.isLocalFrameOn s))
      (fun n => contMDiff_cylinderField (hz n)) (contMDiff_cylinderField hw)
      (K := Icc ((a + c) / 2) ((d + b) / 2) ×ˢ univ) (prod_mem_nhds (Icc_mem_nhds ?_ ?_) univ_mem)
        fun k => h.isSupClose (P.isLocalFrameOn s) hz hw (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
          (isCompact_Icc.prod isCompact_univ) (prod_mono_left (Icc_subset_Ioo ?_ ?_)) k <;>
      linarith [hc'.1, hd'.2, hp.1.1, hp.1.2]
  have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → Fin 3 → ℝ) ∞ fun p : ℝ × Y => fun i j =>
      frameMatrix (P.isLocalFrameOn s) (P.frame t) p.2 i j :=
    contMDiff_pi_space.2 fun i => contMDiff_pi_space.2 fun j =>
      (Manifold.contMDiff_frameMatrix (P.isLocalFrameOn s) (P.isLocalFrameOn t) i j).comp
        contMDiff_snd
  have h3 : ContDiff ℝ ∞ fun p : (Fin 3 → Fin 3 → ℝ) × (Fin 3 → ℝ) × ℍ[ℝ] =>
      ((fun i => ∑ j, p.1 i j * p.2.1 j, p.2.2) : (Fin 3 → ℝ) × ℍ[ℝ]) := by
    fun_prop
  exact (tendstoNearM_const isOpen_univ (mem_univ p) h2.contMDiffOn).comp₂ h1
    (Φ := fun A w => (fun i => ∑ j, A i j * w.1 j, w.2)) h3

end FurtherProofs.MonopoleKnot
