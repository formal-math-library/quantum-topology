/-
The dimension of the harmonic one-forms of a three-manifold with first Betti number one.
-/
import Canon.Lemmas.SeibergWitten.Chambers.HarmonicLine

/-!
# Harmonic forms for first Betti number one

On a closed connected three-manifold with first Betti number one the harmonic one-forms are a line.

## Main results

* `MonopoleFloer.finrank_harmonicForms_eq_one`: the dimension of the harmonic one-forms.
-/

open AlgebraicTopology Manifold Manifold.FrameHodge Module Set
open scoped ContDiff Manifold

noncomputable section

namespace MonopoleFloer

/-- **Harmonic forms are a line** if the first Betti number is one. -/
theorem finrank_harmonicForms_eq_one {Y : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [ConnectedSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
    [MeasurableSpace Y] [BorelSpace Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hb : AlgebraicTopology.bettiNumber 1 Y = 1) : finrank ℝ (harmonicForms he) = 1 := by
  obtain ⟨t, ht⟩ : ∃ t : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of Y), ¬ IsOfFinAddOrder t := by
    by_contra! h
    have h1 := (bettiNumber_eq_rank 1 Y).symm.trans hb
    rw [rank_eq_zero_iff.2 fun t => ?_] at h1
    · exact zero_ne_one h1
    · obtain ⟨n, hn, hnt⟩ := isOfFinAddOrder_iff_zsmul_eq_zero.1 (h t)
      exact ⟨n, hn, (int_smul_eq_zsmul _ n t).trans hnt⟩
  obtain ⟨h, -, -, -, hh, h0, hs, -⟩ := exists_harmonicLine he hb ht
  refine (finrank_eq_one_iff_of_nonzero' (⟨h, hh⟩ : harmonicForms he) fun h1 =>
    h0 (congrArg Subtype.val h1)).2 fun b => ?_
  obtain ⟨c, hc⟩ := hs b b.2
  exact ⟨c, Subtype.ext hc.symm⟩

end MonopoleFloer
