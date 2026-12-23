import Canon.Lemmas.Plumbing.GaussianSum
import Canon.Lemmas.Plumbing.TreeSum

/-!
# Radial limits of weighted Gaussian sums on a tree

Attach to every vertex `v` of a tree the half-sum of the two expansions of
`(z - z⁻¹) ^ (2 - deg v)`. The lattice sum of the products of these coefficients, weighted by a
finite Fourier sum with weights factorised along the tree and by a Gaussian of width `1/ε`, tends,
as `ε` tends to `0` from the right, to the sum of the products of the rational functions over
the characters that are no fixed points of negation. The principal parts vanish along the tree.

## Main statements

* `Plumbing.tendsto_gaussianTreeSum`: the radial limit.
-/

open Filter Topology
open scoped Matrix

namespace Plumbing

variable {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} [NeZero N] (G : SimpleGraph V)
  [DecidableRel G.Adj]

/-- The weight of a colouring, factorised along the graph. -/
noncomputable def treeWeight (q : V → ZMod N → ℂ) (K : ZMod N → ZMod N → ℂ)
    (hK : ∀ a b, K a b = K b a) (μ : V → ZMod N) : ℂ :=
  (∏ v, q v (μ v)) * edgeProd G K hK μ

/-- The sum of the rational functions over the colourings without fixed colours. -/
noncomputable def treeValue (q : V → ZMod N → ℂ) (K : ZMod N → ZMod N → ℂ)
    (hK : ∀ a b, K a b = K b a) : ℂ :=
  ∑ μ ∈ Fintype.piFinset fun _ : V => nonFixed (ZMod N),
    treeWeight G q K hK μ *
      ∏ v, (ZMod.stdAddChar (μ v) - ZMod.stdAddChar (-(μ v))) ^ (2 - (G.degree v : ℤ))

variable {G}

/-- **The radial limit of a weighted Gaussian sum on a tree.** -/
theorem tendsto_gaussianTreeSum (hG : G.IsTree) {A : Matrix V V ℝ} (hA : A.PosDef)
    (q : V → ZMod N → ℂ) (hq : ∀ v a, q v (-a) = q v a) (K : ZMod N → ZMod N → ℂ)
    (hK : ∀ a b, K a b = K b a) (hKneg : ∀ a b, K (-a) (-b) = K a b) :
    Tendsto (fun ε : ℝ => ∑' n : V → ℤ, fourierSum (treeWeight G q K hK) n *
        halfCoeffProd (fun v => 2 - (G.degree v : ℤ)) n *
        Complex.exp (-((ε ^ 2 * (Real.pi ^ 2 * ((fun v => (n v : ℝ)) ⬝ᵥ A⁻¹ *ᵥ
          fun v => (n v : ℝ))) : ℝ) : ℂ)))
      (𝓝[>] 0) (𝓝 (treeValue G q K hK)) := by
  have hadm : IsAdmissible G
      (fun v (a : ZMod N) x => sinhTwoPi (residueFrac a) (x v) ^ (2 - (G.degree v : ℤ)))
      (fun v (a : ZMod N) =>
        (ZMod.stdAddChar a - ZMod.stdAddChar (-a)) ^ (2 - (G.degree v : ℤ))) := by
    refine ⟨fun v a => ?_, fun v a ha => ?_, fun v a ha => ?_⟩
    · have h : ZMod.stdAddChar (-a) - ZMod.stdAddChar a =
          (-1 : ℂ) * (ZMod.stdAddChar a - ZMod.stdAddChar (-a)) := by ring
      rw [neg_neg, h, mul_zpow]
      congr 1
      rw [zpow_sub₀ (by norm_num : (-1 : ℂ) ≠ 0), zpow_two, neg_one_mul, neg_neg, one_div,
        zpow_natCast, ← inv_pow, inv_neg, inv_one]
    · have h := poleOrderGE_sinhPow_of_ne_zero (mt (sinhTwoPi_residueFrac_eq_zero a).1 ha) v
        (2 - (G.degree v : ℤ))
      rwa [sinhTwoPi_residueFrac] at h
    · exact poleOrderGE_sinhPow_of_eq_zero ((sinhTwoPi_residueFrac_eq_zero a).2 ha) v _
  have h := poleOrderGE_treeSum_sub G hG q hq K hK hKneg _ _ hadm
  exact tendsto_gaussianSum hA h

end Plumbing
