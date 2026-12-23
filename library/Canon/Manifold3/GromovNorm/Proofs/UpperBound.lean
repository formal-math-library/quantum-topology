/-
The volume of a hyperbolic 3-manifold is at most `v₃` times the norm of its fundamental cycles.
-/
import Canon.Manifold3.GromovNorm.Proofs.Straighten.RealChain
import Canon.Manifold3.GromovNorm.Proofs.CompactTransfer.Chains
import Canon.Manifold3.GromovNorm.Proofs.CuspNeighbourhood
import Canon.Manifold3.GromovNorm.Proofs.DegreeBound.Volume
import Canon.TopManifold.ROrientation

/-!
# Straightening bounds the volume

Let `X` be a complete hyperbolic 3-manifold.  A real chain that is a cycle away from a
neighbourhood of the ends has, once straightened, straight simplices covering the rest of `X`
with total degree one, so that the volume there is at most `v₃` times the norm.  Exhausting `X`
by the complements of the cusp neighbourhoods bounds its volume by `v₃` times any bound of the
norms of such cycles.

## Main results

* `Manifold3.Straighten.volume_le_v3_mul_of_cycles`: the bound on the volume.
-/

open AlgebraicTopology CategoryTheory Opposite Simplicial Set Hyperbolic MeasureTheory
open SingularSubdivision

noncomputable section

universe u

namespace Manifold3.Straighten

variable {X : Type u} [TopologicalSpace X]

variable (S : CompleteStructure X)

/-- **Straightening bounds the volume.**  Let `X` be a complete hyperbolic 3-manifold of finite
volume with orientation preserving group and suppose that for every compact set there are real
cycles modulo its complement, of the classes of `μ` at its points, with norms arbitrarily close
to `r`.  Then the volume of `X` is at most `v₃ r`. -/
theorem volume_le_v3_mul_of_cycles (hΓ : S.Γ ≤ orientationPreserving) (hvol : S.volume ≠ ⊤)
    (μ : TopManifold.ROrientation ℤ 3 X) {r : ℝ}
    (hc : ∀ K : Set X, IsCompact K → ∀ ε > 0,
      ∃ c : (singularChainComplexB ℝ (univ : Set X)).X 3,
        IsCycleModulo ℝ univ Kᶜ (subset_univ _) 3 c ∧ relativeChainNorm univ Kᶜ 3 c ≤ r + ε ∧
          ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) 3 c =
            relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) 3
              (μ.toFun x).val) :
    S.volume ≤ ENNReal.ofReal (v3 * r) := by
  have hpos : (0 : ℝ) ≤ v3 := ENNReal.toReal_nonneg
  obtain ⟨U, -, -, hUc, hKU, hA⟩ := exists_cuspNeighbourhoods hΓ hvol.lt_top
  have key : ∀ B : Set UpperHalfSpace, MeasurableSet B →
      (∀ g ∈ S.Γ, g ≠ 1 → Disjoint (g '' B) B) → ∀ ε > 0, ∀ K : Set X, IsCompact K →
        volume (B ∩ S.proj ⁻¹' K) ≤ ENNReal.ofReal (v3 * (r + ε)) := by
    intro B hB hdis ε hε K hK
    obtain ⟨j, hj⟩ := hKU K hK
    obtain ⟨c, hcyc, hnorm, hloc⟩ := hc (U j)ᶜ (hUc j) ε hε
    have hcyc' : IsCycleModulo ℝ univ (U j) (subset_univ _) 3 c := by
      simpa only [compl_compl] using hcyc
    have hnorm' : relativeChainNorm univ (U j) 3 c ≤ r + ε := by
      simpa only [compl_compl] using hnorm
    obtain ⟨c', hc', hcls, hle, hstr⟩ :=
      exists_straight_cycle S (fun _ σ hσ => hA j σ hσ) c hcyc'
    refine (measure_mono (inter_subset_inter_right B (preimage_mono
      (fun x hx => show x ∈ (U j)ᶜ from fun hxU => disjoint_left.1 hj hx hxU)))).trans ?_
    refine (GromovThurston.volume_le_v3_mul_of_straight_cycle S μ c' hstr (fun x hx => ?_)
      hB hdis).trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (hle.trans hnorm') hpos))
    have hsub : U j ⊆ {x}ᶜ := subset_compl_singleton_iff.2 hx
    rw [(GromovThurston.isCycleModulo_mono hsub hc').2, hcls,
      ← (GromovThurston.isCycleModulo_mono hsub hcyc').2]
    exact hloc x hx
  refine iSup₂_le fun B hB => ?_
  refine le_of_forall_gt_imp_ge_of_dense fun t ht => ?_
  obtain ⟨ε, hε, hεt⟩ : ∃ ε > 0, ENNReal.ofReal (v3 * (r + ε)) < t := by
    have hcont : Filter.Tendsto (fun ε : ℝ => ENNReal.ofReal (v3 * (r + ε))) (nhdsWithin 0 (Ioi 0))
        (nhds (ENNReal.ofReal (v3 * r))) := by
      refine ((ENNReal.continuous_ofReal.comp
        (continuous_const.mul (continuous_const.add continuous_id))).tendsto' 0 _ ?_).mono_left
          nhdsWithin_le_nhds
      simp
    obtain ⟨ε, h1, h2⟩ := ((hcont.eventually_lt_const ht).and self_mem_nhdsWithin).exists
    exact ⟨ε, h2, h1⟩
  obtain ⟨p⟩ : Nonempty UpperHalfSpace := inferInstance
  have hun : B ⊆ ⋃ j : ℕ, B ∩ Metric.closedBall p j := fun q hq =>
    mem_iUnion.2 ⟨⌈dist q p⌉₊, hq, Metric.mem_closedBall.2 (Nat.le_ceil _)⟩
  refine (measure_mono hun).trans ?_
  rw [Monotone.measure_iUnion fun i j hij => inter_subset_inter_right _
    (Metric.closedBall_subset_closedBall (Nat.cast_le.2 hij))]
  refine iSup_le fun j => ?_
  refine le_trans (measure_mono (inter_subset_inter_right B
    (subset_preimage_image S.proj (Metric.closedBall p j)))) ?_
  exact (key B hB.1 hB.2 ε hε _ ((isCompact_closedBall p j).image
    S.proj_isQuotientCoveringMap.isCoveringMap.continuous)).trans hεt.le

end Manifold3.Straighten
