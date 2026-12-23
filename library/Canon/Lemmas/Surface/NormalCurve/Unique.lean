/-
Normal multicurves of an ideal triangulation: two normal multicurves with the same numbers of
points on the edges are isotopic.
-/
import Canon.Lemmas.Surface.NormalCurve.Follow
import Canon.Lemmas.Surface.NormalCurve.PieceHomotopy
import Canon.Lemmas.Surface.NormalCurveClass
import Canon.Lemmas.Surface.NormalCurvePieces
import Canon.Lemmas.Surface.SmoothMulticurve

/-!
# Uniqueness of the normal position of a multicurve

A smooth multicurve in normal position with respect to a smooth ideal triangulation of a
surface is determined up to isotopy by the numbers of its points on the edges
(Bonahon–Wong, *Quantum traces*, Proposition 29; the uniqueness half of the classical
description of multicurves by their edge numbers).

Cut the curves of two normal systems with the same edge numbers at the edges.  The curves of
the two systems correspond bijectively, corresponding curves running through the same faces and
sides, the second one possibly backwards
(`Surface.IdealTriangulation.IsNormalSystem.exists_equiv_isAligned`).  Two closed curves with
the same faces and sides are freely homotopic, by the straight homotopy in every face
(`Surface.IdealTriangulation.IsCutStructure.loopHomotopic`), and a curve system which is a
multicurve is isotopic to a curve system whose curves are freely homotopic to its curves
(`Surface.IsCurveSystem.smoothIsotopic_of_homotopic`).

## Main statements

* `Surface.IdealTriangulation.IsNormalSystem.exists_equiv_loopHomotopic`: the curves of two
  normal systems with the same edge numbers correspond bijectively, each curve being freely
  homotopic to its partner or to the reverse of its partner.
* `Surface.IdealTriangulation.IsNormalCurve.mk_eq_mk`: two smooth multicurves in normal
  position with the same edge numbers are isotopic.
-/

open scoped Manifold ContDiff
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- **The curves of two normal systems with the same edge numbers correspond.**  If two normal
curve systems of a smooth ideal triangulation meet every edge in the same number of points,
then their curves correspond bijectively, each curve of the first system being freely homotopic
to its partner in the second, run forwards or backwards. -/
theorem IsNormalSystem.exists_equiv_loopHomotopic {o : Manifold.Orientation (𝓡∂ 2) S}
    (h : lam.IsSmooth (𝓡∂ 2) o) {n n' : ℕ} {γ : Fin n → ℝ → S} {γ' : Fin n' → ℝ → S}
    (hn : lam.IsNormalSystem γ) (hn' : lam.IsNormalSystem γ')
    (hk : ∀ e, ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard =
      ((⋃ i, range (γ' i)) ∩ lam.edgeSet e).ncard) :
    ∃ (σ : Fin n ≃ Fin n') (ε : Fin n → ℝ), (∀ i, ε i = 1 ∨ ε i = -1) ∧
      ∀ i, LoopHomotopic (γ i) fun s => γ' (σ i) (ε i * s) := by
  choose m t f a b y hcs using fun i =>
    (hn.isEdgeTransverse i).exists_isCutStructure h (hn.contMDiff i) (hn.periodic i)
      (hn.exists_mem_edgeSet i)
  choose m' t' f' a' b' y' hcs' using fun i =>
    (hn'.isEdgeTransverse i).exists_isCutStructure h (hn'.contMDiff i) (hn'.periodic i)
      (hn'.exists_mem_edgeSet i)
  have hN : ∀ g k, (lam.sideParams (⋃ i, range (γ i)) g k).ncard =
      (lam.sideParams (⋃ i, range (γ' i)) g k).ncard := fun g k => by
    rw [ncard_sideParams, ncard_sideParams, hk]
  obtain ⟨σ, ε, t'', y'', hε, hal⟩ := hn.exists_equiv_isAligned hn' hcs hcs' hN
  refine ⟨σ, ε, hε, fun i => ?_⟩
  have hc : Continuous (γ i) := (hn.contMDiff i).continuous
  have hc' : Continuous fun s => γ' (σ i) (ε i * s) :=
    (hn'.contMDiff (σ i)).continuous.comp (continuous_const.mul continuous_id)
  exact (hal i).left.loopHomotopic hc hc' (hn.periodic i)
    (hn'.toIsCurveSystem.periodic_mul (σ i) (hε i)) (hal i).right

/-- **Uniqueness of the normal position.**  Two smooth multicurves in normal position with
respect to a smooth ideal triangulation of a surface which meet every edge in the same number
of points are isotopic: they have the same class. -/
theorem IsNormalCurve.mk_eq_mk [T2Space S]
    {o : Manifold.Orientation (𝓡∂ 2) S} (h : lam.IsSmooth (𝓡∂ 2) o) {C C' : Set S}
    {k : E → ℤ} (hC : IsSmoothMulticurve C) (hC' : IsSmoothMulticurve C')
    (hn : lam.IsNormalCurve C k) (hn' : lam.IsNormalCurve C' k) :
    SmoothMulticurveClass.mk C hC = SmoothMulticurveClass.mk C' hC' := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hn
  obtain ⟨n', γ', hγ', rfl, hk'⟩ := hn'
  have hkk : ∀ e, ((⋃ i, range (γ i)) ∩ lam.edgeSet e).ncard =
      ((⋃ i, range (γ' i)) ∩ lam.edgeSet e).ncard := fun e => by
    exact_mod_cast (hk e).symm.trans (hk' e)
  obtain ⟨σ, ε, hε, hH⟩ := hγ.exists_equiv_loopHomotopic h hγ' hkk
  obtain ⟨hcs, hU⟩ := hγ'.toIsCurveSystem.comp_equiv_mul σ hε
  have hiso := (hγ.toIsCurveSystem.smoothIsotopic_of_homotopic o hcs hC hH).2
  rw [hU] at hiso
  exact (SmoothMulticurveClass.mk_eq_mk_iff hC hC').2 hiso

end IdealTriangulation

end Surface
