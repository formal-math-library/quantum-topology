/-
The count of a lens for the paths of the wound triple.
-/
import Canon.Lemmas.FloerAnalysis.MINUS.Degeneration.Pairs
import Canon.Lemmas.RefinedNotions.OpenBookClass.Proofs.LensCount

/-!
# The lenses of the wound triple

The lenses of the longitude that winds forth and back miss the point of the radius at which it has
half a turn left.  So for all data of the wound triple at which this point is marked, and all their
paths near the complex structure, a lens has one disc up to translation, wherever the basepoint is.

## Main results

* `RefinedNotions.OpenBookClass.lensMultiplicity_bumpPoint_zero`: the lenses miss the point.
* `RefinedNotions.OpenBookClass.exists_nhds_ncard_lens`: the count.
-/

open Set Metric Function Filter HeegaardFloer FloerAnalysis FloerAnalysis.Surgery Manifold3
open FloerAnalysis.Degeneration (Gen Cls Orbits)
open scoped Manifold Topology Real

noncomputable section

namespace RefinedNotions.OpenBookClass

/-- The lenses miss the point of the radius at which half a turn is left. -/
theorem lensMultiplicity_bumpPoint_zero {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]
    {d n : ℕ} {v : ℝ} (F : WindingFrame S d) (hn : 0 < n) (hv : 0 < v) :
    lensMultiplicity F n (F.s₀ - 2 * π * v) (F.bumpPoint n 0) = 0 := by
  obtain ⟨ht, hb⟩ := WindingFrame.bumpPoint_height hn
  rw [lensMultiplicity, Nat.cast_eq_zero]
  convert ncard_empty (ℝ × ℝ)
  refine eq_empty_of_forall_notMem ?_
  rintro q ⟨⟨h1, h2, h3⟩, h4⟩
  have ht1 : |returnHeight n ((0 : ℕ) + 1 / 2)| < 1 := by
    rw [abs_of_pos (by linarith [ht.1])]
    linarith [ht.2]
  obtain ⟨h5, m, hm⟩ :=
    (F.isBand F.μ).injective q (F.s₀, returnHeight n ((0 : ℕ) + 1 / 2)) h1 ht1 h4
  rw [bumpShift, h5, hb] at h2
  have hπ := Real.two_pi_pos
  have hv' := mul_pos hπ hv
  push_cast at h2
  have h6 : (m : ℝ) < 0 := by nlinarith
  have h7 : (-1 : ℝ) < m := by nlinarith
  have h8 : m < 0 := by exact_mod_cast h6
  have h9 : -1 < m := by exact_mod_cast h7
  omega

variable {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d n : ℕ} {F : WindingFrame S d}

/-- **The count of a lens in the wound triple.**  For every path near the complex structure the
classes with the domain of a lens have one orbit of discs from the generator where the wound
longitude falls to the radius to the one where it returns. -/
theorem exists_nhds_ncard_lens
    {hw : F.bumpPoint n 1 ∉ circleSet F.lower ∪ circleSet (F.wound (bumpShift n)) ∪
      circleSet F.core} (Δ : MultiAnalyticData (F.bumpTriple n hw))
    (hmark : F.bumpPoint n 0 ∈ Δ.marked) {σ : Fin d → Circle} {k : ℕ}
    (hσ : IsCrossingTuple (range ∘ F.lower) F.core σ) (hk : k < n)
    {x y : Gen F.lower (F.wound (bumpShift n))}
    (hx : x.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.fallTuple n σ k j))
    (hy : y.1 = SymmetricProductSpace.mk fun j => F.wound (bumpShift n) j (F.returnTuple n σ k j)) :
    ∃ O ∈ 𝓝 (complexStructurePath (SymmetricProductSpace S d)), ∀ J ∈ O,
      (Δ.pairData 0 1 (by decide)).IsPath J →
        (⋃ (ψ : Cls F.lower (F.wound (bumpShift n)) x y)
            (_ : IsDomain (range ∘ F.lower) (range ∘ F.wound (bumpShift n)) ψ
              (lensMultiplicity F n (F.s₀ - 2 * π * F.turnsAt (σ F.μ) k))),
          Orbits F.lower (F.wound (bumpShift n)) J ψ).ncard = 1 := by
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have hw' := F.bumpPoint_notMem (n := n) (j := 0) (by omega)
  obtain ⟨e, he⟩ := id hσ
  let A : AnalyticData ((F.bumpTriple n hw').pair 0 1 h01) :=
    ⟨⟨Δ.marked, Δ.nearDiagonal, Δ.metric, (Δ.pairData 0 1 h01).isData,
      (Δ.pairData 0 1 h01).meetsEveryRegion⟩, (Δ.pairData 0 1 h01).disjoint_closure, fun _ => hmark⟩
  have h := eventually_ncard_lens A (F := F) rfl rfl hσ hk (x := x) (y := y) hx hy fun _ =>
    lensMultiplicity_bumpPoint_zero F (by omega) (F.turnsAt_mem_Ioo (he F.μ) hk).1
  exact ⟨_, eventually_nhdsWithin_iff.1 h, fun J hJ hJp => hJ hJp⟩

end RefinedNotions.OpenBookClass

end
