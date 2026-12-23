/-
Smooth cut-offs and uniform smallness of families near parameters where they vanish.
-/
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Cut-offs and uniform smallness

## Main statements

* `MicrolocalSheaf.exists_cutoff_eq_one_nhdsSet`: a cut-off that is one near a compact set.
* `MicrolocalSheaf.exists_open_forall_le_lipschitzWith`: a smooth family of compactly supported
  functions that vanishes at a compact set of parameters is small, with small Lipschitz constant,
  at all parameters near that set.
-/

open Filter Topology Set
open scoped ContDiff Manifold NNReal

noncomputable section

namespace MicrolocalSheaf

/-- A smooth function with values in the unit interval and compact support in an open set that is
one near a compact subset of it. -/
theorem exists_cutoff_eq_one_nhdsSet {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] {K O : Set V} (hK : IsCompact K) (hO : IsOpen O) (hKO : K ⊆ O) :
    ∃ f : V → ℝ, ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ O ∧
      (∀ᶠ v in 𝓝ˢ K, f v = 1) ∧ ∀ v, f v ∈ Icc 0 1 := by
  obtain ⟨C, hC, hKC, hCO⟩ := exists_compact_between hK hO hKO
  obtain ⟨f, hf1, hf0, hf⟩ := exists_contMDiffMap_one_nhds_of_subset_interior (n := ⊤) 𝓘(ℝ, V)
    hK.isClosed hKC
  have hsub : tsupport f ⊆ C := closure_minimal
    (fun v hv => by_contra fun hvC => hv (hf0 v hvC)) hC.isClosed
  exact ⟨f, contMDiff_iff_contDiff.1 f.contMDiff, HasCompactSupport.intro hC hf0,
    hsub.trans hCO, hf1, hf⟩

variable {P V W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [NormedAddCommGroup V]
  [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- A smooth family of functions, each supported in one compact set, that vanishes at the
parameters of a compact set is uniformly small and uniformly Lipschitz with a small constant at
the parameters of a neighbourhood of that set. -/
theorem exists_open_forall_le_lipschitzWith {f : P × V → W} {Ω Z : Set P} {S : Set V}
    (hΩ : IsOpen Ω) (hf : ContDiffOn ℝ ∞ f (Ω ×ˢ univ)) (hS : IsCompact S)
    (hfS : ∀ p ∈ Ω, ∀ v ∉ S, f (p, v) = 0) (hZ : IsCompact Z) (hZΩ : Z ⊆ Ω)
    (hfZ : ∀ p ∈ Z, ∀ v, f (p, v) = 0) {ε : ℝ≥0} (hε : 0 < ε) :
    ∃ N : Set P, IsOpen N ∧ Z ⊆ N ∧ N ⊆ Ω ∧
      ∀ p ∈ N, (∀ v, ‖f (p, v)‖ ≤ ε) ∧ LipschitzWith ε fun v => f (p, v) := by
  have hopen : IsOpen (Ω ×ˢ (univ : Set V)) := hΩ.prod isOpen_univ
  set O : Set (P × V) := (Ω ×ˢ univ) ∩
    (fun x => max ‖f x‖ ‖(fderiv ℝ f x).comp (.inr ℝ P V)‖) ⁻¹' Iio (ε : ℝ) with hO
  have hslice : ∀ p ∈ Ω, ∀ v, HasFDerivAt (fun v => f (p, v))
      ((fderiv ℝ f (p, v)).comp (.inr ℝ P V)) v := fun p hp v =>
    ((hf.contDiffAt (hopen.mem_nhds ⟨hp, mem_univ v⟩)).differentiableAt
      (by simp)).hasFDerivAt.comp v (hasFDerivAt_prodMk_right p v)
  have hOopen : IsOpen O := by
    exact ContinuousOn.isOpen_inter_preimage
      (hf.continuousOn.norm.sup ((hf.continuousOn_fderiv_of_isOpen hopen (by simp)).clm_comp
        continuousOn_const).norm) hopen isOpen_Iio
  have hsub : Z ×ˢ S ⊆ O := fun x hx => by
    refine ⟨⟨hZΩ hx.1, mem_univ _⟩, ?_⟩
    have h1 : (fderiv ℝ f x).comp (.inr ℝ P V) = 0 :=
      (hslice x.1 (hZΩ hx.1) x.2).unique ((hasFDerivAt_const (0 : W) x.2).congr_of_eventuallyEq
        (Eventually.of_forall fun v => hfZ x.1 hx.1 v))
    have h2 : f x = 0 := hfZ x.1 hx.1 x.2
    simp [h1, h2, hε]
  obtain ⟨N, S', hN, -, hZN, hSS', hNS⟩ := generalized_tube_lemma hZ hS hOopen hsub
  refine ⟨N ∩ Ω, hN.inter hΩ, subset_inter hZN hZΩ, inter_subset_right, fun p hp => ?_⟩
  have hbound : ∀ v, ‖f (p, v)‖ ≤ ε ∧ ‖fderiv ℝ (fun v => f (p, v)) v‖ ≤ ε := fun v => by
    by_cases hv : v ∈ S
    · obtain ⟨-, h1⟩ := hNS (Set.mk_mem_prod hp.1 (hSS' hv))
      rw [(hslice p hp.2 v).fderiv]
      exact ⟨(le_max_left _ _).trans (le_of_lt h1), (le_max_right _ _).trans (le_of_lt h1)⟩
    · have h1 : (fun v => f (p, v)) =ᶠ[𝓝 v] fun _ => (0 : W) := by
        filter_upwards [hS.isClosed.isOpen_compl.mem_nhds hv] with u hu
        exact hfS p hp.2 u hu
      simp [h1.fderiv_eq, hfS p hp.2 v hv]
  exact ⟨fun v => (hbound v).1, lipschitzWith_of_nnnorm_fderiv_le
    (fun v => (hslice p hp.2 v).differentiableAt) fun v => (hbound v).2⟩

end MicrolocalSheaf
