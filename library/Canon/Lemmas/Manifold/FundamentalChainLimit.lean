/-
Fundamental chains as limits of fundamental cycles.
-/
import Canon.Lemmas.Manifold.LocalCyclePush
import Canon.Lemmas.Manifold.LocallyFiniteFundamental

/-!
# Fundamental chains as limits

An oriented manifold is covered by an increasing sequence of compact parts with fundamental cycles.
If each of these cycles agrees with the next one over larger and larger compact sets, they have a
limit, which is a fundamental chain.

## Main results

* `Manifold.exists_isFundamentalChain_limit`
-/

open AlgebraicTopology Set Function
open scoped Manifold ContDiff

noncomputable section

namespace Manifold

variable {E E' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup E']
  [NormedSpace ℝ E'] {H H' : Type*} [TopologicalSpace H] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {I' : ModelWithCorners ℝ E' H'}
  {A : ℕ → Type} [∀ n, TopologicalSpace (A n)] [∀ n, ChartedSpace H (A n)]
  [∀ n, IsManifold I 1 (A n)] {o : ∀ n, Orientation I (A n)}
  {W : Type} [TopologicalSpace W] [ChartedSpace H' W] [IsManifold I' 1 W] {oW : Orientation I' W}
  {k : ℕ}

/-- **Fundamental chains as limits of fundamental cycles.**  Let `ι n` map the manifold `A n`
injectively to `W`, over the member `K n` of an exhaustion of `W` onto it and as a local
diffeomorphism that preserves the orientations.  If the images of fundamental cycles `z n` and
`z (n + 1)` agree over `K n`, there is a fundamental chain of `W` that agrees with all of them
there. -/
theorem exists_isFundamentalChain_limit (K : CompactExhaustion W) {ι : ∀ n, C(A n, W)}
    (hι : ∀ n, Injective (ι n)) (hK : ∀ n, K n ⊆ range (ι n))
    (hd : ∀ n a, ι n a ∈ K n → IsLocalDiffeomorphAt I I' ∞ (ι n) a ∧ (o n).PreservesAt oW (ι n) a)
    {z : ∀ n, singularChain (A n) (k + 1)} (hz : ∀ n, IsFundamentalCycle (o n) (z n))
    (hzz : ∀ n, singularChainPush (k + 1) (ι (n + 1)) (z (n + 1)) -
      singularChainPush (k + 1) (ι n) (z n) ∈ singularChainsIn W (K n)ᶜ (k + 1)) :
    ∃ w : locallyFiniteChains W (k + 1), IsFundamentalChain oW 1 w ∧
      ∀ n s, SimplexMeets s (K n) → singularChainPush (k + 1) (ι n) (z n) s = w.1 s := by
  obtain ⟨w, hw⟩ := exists_locallyFinite_limit K ⊥
    (fun n => singularChainPush (k + 1) (ι n) (z n)) fun n => Submodule.mem_sup_right (hzz n)
  have hw' : ∀ n s, SimplexMeets s (K n) → singularChainPush (k + 1) (ι n) (z n) s = w.1 s :=
    fun n s hs => by
      obtain ⟨r, hr, h⟩ := hw n
      rw [← h s hs, (Submodule.mem_bot ℤ).1 hr, add_zero]
  refine ⟨w, ⟨fun s hs t => ?_, fun x hx => ?_⟩, hw'⟩
  · -- the boundary
    obtain ⟨n, hn⟩ := K.exists_mem (SingularSimplex.toMap s t)
    rw [locallyFiniteBoundary_apply_eq (hw' n) ⟨t, hn⟩] at hs
    have h1 : succBoundary W k (singularChainPush (k + 1) (ι n) (z n)) =
        singularChainPush k (ι n) (singularChainBoundary (A n) (k + 1) (z n)) :=
      singularChainBoundary_singularChainPush (k + 1) (ι n) (z n)
    rw [h1] at hs
    have h2 : singularChainPush k (ι n) (singularChainBoundary (A n) (k + 1) (z n)) ∈
        singularChainsIn W (ι n '' I.boundary (A n)) k :=
      singularChainPush_mem_singularChainsIn k (ι n) (fun a ha => mem_image_of_mem _ ha) (hz n).2.1
    obtain ⟨a, ha, hat⟩ := (mem_singularChainsIn_iff _).1 h2 s (Finsupp.mem_support_iff.2 hs) t
    rw [← hat]
    exact ((hd n a (hat ▸ hn)).1.isBoundaryPoint_iff (by simp)).1 ha
  · obtain ⟨n, hn⟩ := K.exists_mem x
    obtain ⟨a, rfl⟩ := hK n hn
    obtain ⟨h1, h2⟩ := hd n a hn
    have ha : I.IsInteriorPoint a := (h1.isInteriorPoint_iff (by simp)).2 hx
    refine ⟨_, IsLocalCycleAt.push (hz n).1 (ι n) ha hx (h1.mdifferentiableAt (by simp)) h2
      (fun y hy => hι n hy) ((hz n).2.2 a ha), _, fun s hs =>
        hw' n s (hs.mono (singleton_subset_iff.2 hn)), ?_⟩
    rw [Pi.one_apply, one_smul]
    exact HomologousRel.refl _ _

end Manifold
