/-
Thin bands of a germ of bands with immersed shadows realise the marked shadows of its cores.
-/
import Canon.Lemmas.Skein.MarkedReidemeister.Kink.Realize
import Canon.Lemmas.Skein.IsotopyExtension.ThinCarries

/-!
# Thin bands of a blackboard germ

Let `M` be an oriented three-manifold which is a smooth `I`-bundle with zero section over a
Hausdorff surface `F`, and let `G` be a germ of a family of annuli and Möbius bands in `M`
(`Skein.IsTwistedBandGerm`) whose shadows in `F` are immersed along the cores.

* `Diagram.MarkedDiagram.IsMarkedShadow.exists_isRealizationBand_thinCarries`: if the marked
  diagram `D` is a marked shadow of the cores of `G`, then thin bands of `G` realise `D`, and the
  thin bands of `G` are carried to the thin bands of these bands by ambient isotopies
  (`Skein.ThinCarries`).

The thin bands are those of `Skein.exists_isTwistedBandFamily_thinBand`; they realise `D` by
`Diagram.MarkedDiagram.IsMarkedShadow.isRealizationBand`, and a band is carried to its thinner
bands by `Skein.isotopyCarries_thinBand`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Diagram

namespace MarkedDiagram

variable {E H E' H' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [NormedAddCommGroup E'] [NormedSpace ℝ E'] [TopologicalSpace H']
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {J : ModelWithCorners ℝ E' H'} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H' F] [IsManifold J ∞ F] {n : ℕ}
  {D : MarkedDiagram J F n} {o : Manifold.Orientation I M} {p : M → F} {s : F → M}

/-- **Thin bands of a blackboard germ realise the marked shadows of its cores.**  Let `M` be an
oriented three-manifold which is a smooth `I`-bundle with zero section over a Hausdorff surface
`F`, with projection `p`, and let `G` be a germ of a family of annuli and Möbius bands in `M`
whose shadows under `p` are immersed at the points of the cores.  If the marked diagram `D` is a
marked shadow of the cores of `G`, then there is a family of bands which realises `D` to whose
thin bands the thin bands of `G` are carried by ambient isotopies: the bands
`(s, t) ↦ G i (s, δ t)` for a small width `δ`. -/
theorem IsMarkedShadow.exists_isRealizationBand_thinCarries {G : Fin n → ℝ × ℝ → M}
    (hsh : D.IsMarkedShadow o p fun i u => G i (u, 0)) (hE : Module.finrank ℝ E = 3)
    (hE' : Module.finrank ℝ E' = 2) (hps : Manifold.IsIBundleWithZeroSection I J p s)
    (hG : Skein.IsTwistedBandGerm I G)
    (himm : ∀ i u, Function.Injective
      (mfderiv 𝓘(ℝ, ℝ × ℝ) J (fun x => p (G i x)) (u, 0))) :
    ∃ b, IsRealizationBand D o p b ∧ Skein.ThinCarries I G b := by
  have hp : ContMDiff I J ∞ p := hps.contMDiff_proj
  -- thin bands of the germ are a family of bands with immersed shadows
  obtain ⟨ε, hε, hfam, hshadow⟩ := Skein.exists_isTwistedBandFamily_thinBand hG.1 hG.2.1
    (fun i j u u' h => by
      obtain ⟨hij, k, hk⟩ := hG.eq_of_core_eq h
      exact ⟨hij, k, by rw [hk]; ring⟩) hG.2.2.2.2 hp himm
  have hthin : ∀ {w : ℝ}, (fun i (q : ℝ × ℝ) => Skein.thinBand ε G i (q.1, w / ε * q.2)) =
      fun i q => G i (q.1, w * q.2) := by
    intro w
    funext i q
    rw [Skein.thinBand_apply]
    congr 2
    field_simp
  have hR : IsRealizationBand D o p (Skein.thinBand ε G) := by
    refine IsMarkedShadow.isRealizationBand ?_ hE hE' hps hfam hshadow
    have e1 : (fun i u => Skein.thinBand ε G i (u, 0)) = fun i u => G i (u, 0) := by
      funext i u
      rw [Skein.thinBand_apply, mul_zero]
    rw [e1]
    exact hsh
  -- the bands of a width at most one
  set δ : ℝ := min ε 1 with hδ
  have hδpos : 0 < δ := lt_min hε one_pos
  have hR' := hR.thinBand hp (div_pos hδpos hε) ((div_le_one hε).2 (min_le_left _ _))
  rw [hthin] at hR'
  refine ⟨fun i q => G i (q.1, δ * q.2), hR', δ, hδpos, fun w hw => ?_⟩
  -- the bands of a smaller width `w` are carried to their thinner bands
  have hfw : Skein.IsTwistedBandFamily I fun i q => G i (q.1, w * q.2) := by
    have h1 := hfam.thinBand (div_pos hw.1 hε)
      ((div_le_one hε).2 (hw.2.trans (min_le_left _ _)))
    rwa [hthin] at h1
  have h2 := Skein.isotopyCarries_thinBand hE hfw hδpos (min_le_right _ _)
  have e2 : (fun x : Fin n × ℝ × ℝ => G x.1 (x.2.1, w * (δ * x.2.2))) =
      fun x => G x.1 (x.2.1, δ * (w * x.2.2)) := by
    funext x
    congr 2
    ring
  exact e2 ▸ h2

end MarkedDiagram

end Diagram
