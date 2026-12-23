/-
Countably many means over the points of discs determine the discs.
-/
import Canon.Lemmas.FloerAnalysis.SheetCurves.DiscMeanEnds
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageMeans
import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-!
# Countably many means determine discs

The means in the time of functions over the points of a holomorphic disc determine the disc.
Countably many of them are enough, and finitely many times do not matter.

## Main result

* `SeibergWitten.HeegaardPlug.exists_forall_eq_of_means`
-/

open Filter FloerAnalysis HeegaardFloer MeasureTheory Metric FurtherProofs.MonopoleKnot Set
open Topology
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T : ℝ}

/-- Countably many functions on the pages come near all others. -/
private theorem exists_forall_exists_abs_sub_le [CompactSpace S] [T2Space S]
    (c : OpenPartialHomeomorph S ℂ) : ∃ H : ℕ → PageFunction c, ∀ (h : PageFunction c), ∀ ε > 0,
      ∃ j, ∀ p, ∀ t ∈ Icc (1 : ℝ) 2, |h.1 (p, t) - (H j).1 (p, t)| ≤ ε := by
  have := ChartedSpace.secondCountable_of_sigmaCompact ℂ S
  let f (h : PageFunction c) : C(S × Icc (1 : ℝ) 2, ℝ) :=
    ⟨fun p => h.1 (p.1, p.2), h.2.1.continuous.comp (by fun_prop)⟩
  let h₀ : PageFunction c := ⟨0, contMDiff_const, .zero, by simp [tsupport]⟩
  have : Nonempty (range f) := ⟨⟨f h₀, h₀, rfl⟩⟩
  obtain ⟨H', hH'⟩ := TopologicalSpace.exists_dense_seq (range f)
  choose H hH using fun j => (H' j).2
  refine ⟨H, fun h ε hε => ?_⟩
  obtain ⟨j, hj⟩ := hH'.exists_dist_lt ⟨f h, h, rfl⟩ hε
  refine ⟨j, fun p t ht => ?_⟩
  have h1 : dist (f h) (f (H j)) < ε := by
    rw [hH]
    exact hj
  exact (ContinuousMap.dist_apply_le_dist (f := f h) (g := f (H j)) (p, ⟨t, ht⟩)).trans h1.le

/-- Functions of the time are determined by their means with countably many weights, at all but
finitely many times. -/
private theorem exists_forall_eq_of_integral : ∃ ρ : ℕ → Weight, ∀ f f' : ℝ → ℝ, Continuous f →
    Continuous f' → ∀ B : Set ℝ, B.Finite → (∀ i τ, (∀ t ∈ tsupport (ρ i).1, t + τ ∉ B) →
      ∫ t, (ρ i).1 t * f (t + τ) = ∫ t, (ρ i).1 t * f' (t + τ)) → f = f' := by
  let φ (i : ℕ) : ContDiffBump (0 : ℝ) := ⟨1 / (i + 2), 1 / (i + 1), by positivity,
    one_div_lt_one_div_of_lt (by positivity) (by linarith)⟩
  have hφ : Tendsto (fun i => (φ i).rOut) atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  refine ⟨fun i => ⟨(φ i).normed volume, (φ i).contDiff_normed, (φ i).hasCompactSupport_normed⟩,
    fun f f' hf hf' B hB h => hf.ext_on
      (hB.countable.dense_compl ℝ) hf' fun τ hτ => ?_⟩
  have key {f : ℝ → ℝ} (hf : Continuous f) : Tendsto (fun i => ∫ t, (φ i).normed volume t *
      f (t + τ)) atTop (𝓝 (f τ)) := by
    refine (ContDiffBump.convolution_tendsto_right_of_continuous (μ := volume) hφ hf τ).congr
      fun i => (integral_neg_eq_self _ volume).symm.trans
        (integral_congr_ae (.of_forall fun t => ?_))
    simp [add_comm τ, (φ i).normed_neg]
  refine tendsto_nhds_unique (key hf) ((key hf').congr' ?_)
  obtain ⟨r, hr, hrB⟩ := isOpen_iff.1 hB.isClosed.isOpen_compl τ hτ
  filter_upwards [hφ.eventually_lt_const hr] with i hi
  refine (h i τ fun t ht => hrB ?_).symm
  rw [ContDiffBump.tsupport_normed_eq, mem_closedBall, dist_zero_right] at ht
  rw [mem_ball, dist_eq_norm, add_sub_cancel_right]
  exact ht.trans_lt hi

/-- **Countably many means determine discs**: if two discs have the same means at countably many
places and at all but finitely many times, they are equal. -/
theorem exists_forall_eq_of_means [RiemannSurface S] [Nonempty S] [CompactSpace S]
    (hD : IsPlugDiagram a b c T) : ∃ Y : ℕ → Weight × PageFunction c,
      ∀ {y x y' x' : SymmetricProductSpace S g}
        {u u' : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S g)},
        IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y x u →
        IsWhitneyDisk (torus fun j => range (a j)) (torus fun j => range (b j)) y' x' u' →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u →
        IsHolomorphicDisk 𝓘(ℝ, Fin g → ℂ) (complexStructurePath _) u' →
        ∀ B : Set ℝ, B.Finite → (∀ i τ, (∀ t ∈ tsupport (Y i).1.1, t + τ ∉ B) →
          ∫ t, (Y i).1.1 t * discMean u (Y i).2.1 (t + τ) =
            ∫ t, (Y i).1.1 t * discMean u' (Y i).2.1 (t + τ)) → u = u' := by
  obtain ⟨H, hH⟩ := exists_forall_exists_abs_sub_le c
  obtain ⟨ρ, hρ⟩ := exists_forall_eq_of_integral
  refine ⟨fun i => (ρ i.unpair.1, H i.unpair.2), fun {y x y' x' u u'} hu hu' hJ hJ' B hB h => ?_⟩
  have h1 (j : ℕ) : discMean u (H j).1 = discMean u' (H j).1 :=
    hρ _ _ (continuous_discMean hu (H j).2.1.continuous).1
      (continuous_discMean hu' (H j).2.1.continuous).1 B hB fun i τ hi => by
        have := h (i.pair j) τ
        simp only [Nat.unpair_pair] at this
        exact this hi
  have hK : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall 0 1).image_of_continuousOn (c.continuousOn_symm.mono
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset))).isClosed
  have hKb : Disjoint (c.symm '' closedBall 0 1) (Manifold3.circleSet b) := by
    refine disjoint_right.2 fun p hp h4 => ?_
    obtain ⟨i, hi⟩ := mem_iUnion.1 hp
    exact disjoint_left.1 (hD.disjoint_upper i) hi
      (image_mono (closedBall_subset_closedBall one_le_two) h4)
  refine eq_of_discMean hu hu' hJ hJ' hK hKb fun k h₁ h₂ h₃ t =>
    eq_of_forall_dist_le fun ε hε => ?_
  obtain ⟨j, hj⟩ := hH ⟨k, h₁, h₂, h₃⟩ (ε / (2 * (g + 1))) (by positivity)
  have h4 := abs_discMean_sub_le u h₁.continuous (H j).2.1.continuous hj t
  have h5 := abs_discMean_sub_le u' h₁.continuous (H j).2.1.continuous hj t
  rw [h1] at h4
  have h6 : g * (ε / (2 * (g + 1))) ≤ ε / 2 := by
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) two_pos]
    nlinarith
  rw [Real.dist_eq, abs_le]
  rw [abs_le] at h4 h5
  constructor <;> linarith

end SeibergWitten.HeegaardPlug
