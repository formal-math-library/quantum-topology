import Canon.Bridge.Proofs.Clasper.GluingRegluing
import Canon.Lemmas.Clasper.FramedDehn
import Canon.Lemmas.Clasper.FramedSurgeryResult

/-!
# Surgery on a framed link: the two relations have the same results

A framed link is given by solid tori, read on `Circle × ℂ` by `Canon.IsFramedSurgery` and on
`ℝ × ℂ`, with an angle of period `2π`, by `Clasper.IsFramedSurgery`.  The first relation says that
an oriented manifold is a result of surgery on the link; the second also names the maps that
present it as one.

* `SharedLemmasB.isFramedSurgery_iff_exists`: on a closed oriented 3-manifold the results of surgery
  on a framed link are those which maps present as such.
-/

open scoped Manifold ContDiff

namespace SharedLemmasB

variable {M N : Type} [TopologicalSpace M] [T2Space M] [CompactSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] [TopologicalSpace N]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N] [IsManifold (𝓡 3) ∞ N]
  {oM : Manifold.Orientation (𝓡 3) M} {oN : Manifold.Orientation (𝓡 3) N} {ι : Type*}
  {τ : ι → Circle × ℂ → M}

/-- **The two relations of surgery on a framed link have the same results.**  An oriented
3-manifold is a result of surgery on the framed link `τ` in a closed oriented 3-manifold exactly
when some maps present it as the result of surgery along the solid tori `τ i`, read on `ℝ × ℂ`. -/
theorem isFramedSurgery_iff_exists (hτ : Canon.IsFramedLinkTubes oM.toOther τ) :
    Canon.IsFramedSurgery oM.toOther oN.toOther τ ↔
      ∃ (f : M → N) (ν : ι → ℝ × ℂ → N),
        Clasper.IsFramedSurgery oM (fun i => Canon.solidTorusCover (τ i)) oN f ν := by
  refine ⟨fun ⟨_, _, g⟩ => ⟨_, _, g.isFramedSurgery⟩, fun ⟨f, ν, h⟩ => ?_⟩
  have := hτ.finite
  obtain ⟨c, ⟨e⟩⟩ := Finite.exists_equiv_fin ι
  have hτ' : Canon.IsFramedLinkTubes oM.toOther (τ ∘ e.symm) :=
    ⟨fun i => hτ.tube _, fun _ _ hij => hτ.disjoint (e.symm.injective.ne hij), inferInstance⟩
  obtain ⟨L, T, -, hTe, hTc⟩ := hτ'.exists_tube
  have hT := (Clasper.isOrientedDehnSurgery_iff_exists_isFramedSurgery (oY := oM) (oN := oN) T).2
    ⟨f, _, by simpa only [hTe, Function.comp_apply] using h.reindex e.symm⟩
  have hS := Manifold3.isFramedSurgery_of_isOrientedDehnSurgery T hT
  rw [hTc] at hS
  simpa [Function.comp_assoc] using hS.reindex e

end SharedLemmasB
