/-
Diffeomorphisms of compact support that agree with a map near a compact set.
-/
import Canon.Lemmas.Manifold.GermExtension

/-!
# Diffeomorphisms that agree with a map near a compact set

A map of a vector space defined near a compact set agrees near this set with a diffeomorphism of
compact support when the segments to the identity are injective on the set, with injective
differentials there.

## Main results

* `Links5.exists_supportedFamily_of_segments`
-/

open scoped ContDiff Topology
open Set Function

noncomputable section

namespace Links5

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

/-- **A map joined to the identity by segments**, all injective on a compact set with injective
differentials there, agrees near the set with the last stage of a supported family.  The family
fixes a closed set which the map fixes and into which the segments move no other point, and it keeps
the sides of a hyperplane which the segments keep. -/
theorem exists_supportedFamily_of_segments {K W : Set V} (hK : IsCompact K) (hW : IsOpen W)
    (hKW : K ⊆ W) {F : V → V} (hF : ContDiffOn ℝ ∞ F W)
    (hinj : ∀ s ∈ Icc (0 : ℝ) 1, InjOn (fun y => (1 - s) • y + s • F y) K)
    (hder : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, ∀ v, (1 - s) • v + s • fderiv ℝ F y v = 0 → v = 0)
    {A : Set V} (hA : IsClosed A) (hfix : ∀ y ∈ A ∩ W, F y = y)
    (hback : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K, (1 - s) • y + s • F y ∈ A → y ∈ A) :
    ∃ Θ : ℝ → V → V, Manifold.IsSupportedFamily univ Θ ∧ (∀ᶠ y in 𝓝ˢ K, Θ 1 y = F y) ∧
      (∀ x ∈ A, Θ 1 x = x) ∧
      ∀ (ℓ : V →L[ℝ] ℝ) (a : ℝ) (e : V), ℓ e = 1 → ‖ℓ‖ * ‖e‖ ≤ 1 →
        (∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ W, ℓ ((1 - s) • y + s • F y) = a ↔ ℓ y = a) →
          Manifold.KeepsSides ℓ a Θ := by
  have hbij : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      Bijective (fderiv ℝ (fun y => (1 - s) • y + s • F y) y) := fun s hs y hy => by
    have hd : HasFDerivAt (fun y => (1 - s) • y + s • F y)
        ((1 - s) • ContinuousLinearMap.id ℝ V + s • fderiv ℝ F y) y :=
      ((hasFDerivAt_id y).const_smul (1 - s)).fun_add
        ((((hF y (hKW hy)).contDiffAt (hW.mem_nhds (hKW hy))).differentiableAt
          (by simp)).hasFDerivAt.const_smul s)
    rw [hd.fderiv]
    have hi : Injective ((1 - s) • ContinuousLinearMap.id ℝ V + s • fderiv ℝ F y) :=
      (injective_iff_map_eq_zero _).2 (hder s hs y hy)
    exact ⟨hi, LinearMap.injective_iff_surjective.1 hi⟩
  obtain ⟨Θ, τ, hΘ, hs, -, hfixed, -, -, hτ, -, hev⟩ :=
    Manifold.exists_supportedFamily_extending_fixing hK hW hKW
      (f := fun s y => (1 - s) • y + s • F y)
      (((contDiff_const.sub contDiff_fst).smul contDiff_snd).contDiffOn.add
        (contDiff_fst.contDiffOn.smul (hF.comp contDiff_snd.contDiffOn fun p hp => hp.2)))
      (fun y _ => by simp) isOpen_univ isOpen_empty (fun _ _ h => h.1.elim) hinj hbij
      (fun _ _ _ _ => Or.inl trivial) hA
      (fun s _ y hy => by rw [hfix y hy, ← add_smul, sub_add_cancel, one_smul]) hback
  refine ⟨Θ, hΘ, ?_, hfixed 1, hs⟩
  filter_upwards [hev] with y hy
  rw [hy, hτ, sub_self, zero_smul, zero_add, one_smul]

end Links5

end
