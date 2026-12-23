import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Assembly
import Canon.Other.Proofs.Lemmas.Floer.Heegaard.Nice.Slide.Curve

/-!
# Slides of systems with further base points

A site of a system with further base points is one of the system, and its slid system is that of
the system with the points added; it misses the points if the system did.

## Main definitions

* `Canon.Floer.Heegaard.CurveSystem.SlideSite.ofAddBases`: the site of the system.

## Main results

* `Canon.Floer.Heegaard.CurveSystem.base_addBases_mem_complement`;
* `Canon.Floer.Heegaard.CurveSystem.SlideSite.mem_complement_slidSystem_ofAddBases`.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.Floer.Heegaard

/-- The base points and further points off the curves are off the curves. -/
theorem CurveSystem.base_addBases_mem_complement {S : Type} {m k l : ℕ} {H : CurveSystem S m k}
    {z : Fin l → S} (hw : ∀ i, H.base i ∈ H.complement) (hz : ∀ i, z i ∈ H.complement) :
    ∀ i, (H.addBases z).base i ∈ (H.addBases z).complement :=
  Fin.addCases
    (fun i => show Fin.append H.base z _ ∈ H.complement by rw [Fin.append_left]; exact hw i)
    fun i => show Fin.append H.base z _ ∈ H.complement by rw [Fin.append_right]; exact hz i

namespace CurveSystem.SlideSite

variable {S : Type} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S] {m k l : ℕ} {H : CurveSystem S m k}
  {o : ManifoldOrientation (𝓡 2) S} {z : Fin l → S}

/-- A site of a system with further base points, as a site of the system. -/
def ofAddBases (site : (H.addBases z).SlideSite o) : H.SlideSite o :=
  { site with
    base_notMem := fun i => by
      simpa [addBases, CurveSystem.base_triple] using site.base_notMem (Fin.castAdd l i) }

/-- The slid system misses further points off the curves. -/
theorem mem_complement_slidSystem_ofAddBases (site : (H.addBases z).SlideSite o) {i : Fin l}
    (h : z i ∈ H.complement) : z i ∈ site.ofAddBases.slidSystem.complement := by
  have hn : z i ∉ site.map '' bridgeDomain site.width := by
    simpa [addBases, CurveSystem.base_triple] using site.base_notMem (Fin.natAdd k i)
  rintro (ha | hb)
  · exact h (Or.inl ha)
  obtain ⟨j, hj⟩ := mem_iUnion.1 hb
  simp only [slidSystem, beta_triple] at hj
  by_cases hs : j = site.ofAddBases.src
  · rw [hs, update_self] at hj
    exact hn (site.ofAddBases.slidCircle_subset hj)
  · rw [update_of_ne hs] at hj
    exact h (Or.inr (mem_iUnion.2 ⟨j, hj⟩))

end CurveSystem.SlideSite

end Canon.Floer.Heegaard

end
