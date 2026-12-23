/-
Isotopies of ribbon diagrams over a surface, given by normals, are isotopies of the diagrams given
by bands.
-/
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.BandedDiagram
import Canon.Lemmas.Links5.Proofs.SurfaceSkein.BandedFamily
import Canon.Published5.RibbonIsotopy

/-!
# Isotopies of ribbon diagrams given by bands

An isotopy of ribbon diagrams over a surface, given by normals, is drawn by an isotopy of diagrams
given by vectors in their bands.

## Main results

* `Links5.SurfaceSkein.exists_isotopyStep`

This file contains auxiliary lemmas only.
-/

open CategoryTheory MonoidalCategory Set TopologicalSpace
open scoped ContDiff Manifold Topology

universe w v u

noncomputable section

namespace Links5.SurfaceSkein

open Canon (SkeinObject SkeinDiagram)
open FurtherNotions FurtherNotions.RibbonGraphB.SurfaceDiagram
open Published5 (RibbonIsotopyStep)
open RibbonGraphB (SurfaceDiagram IsOrientedAtlas dirParam shear contDiff_dirParam)

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {M : Type w} [TopologicalSpace M] [T2Space M] [ChartedSpace (ℝ × ℝ) M]
  [IsManifold 𝓘(ℝ, ℝ × ℝ) ∞ M] [IsOrientedAtlas M] {X Y : SkeinObject C 𝓘(ℝ, ℝ × ℝ) M}

/-- **Isotopies of diagrams given by normals are drawn by isotopies of diagrams given by bands.** -/
theorem exists_isotopyStep {S S' : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y)}
    (h : RibbonIsotopyStep S S') :
    ∃ T T' : SkeinDiagram X Y, T.IsotopyStep T' ∧ IsDrawnFrom T S ∧ IsDrawnFrom T' S' := by
  obtain ⟨D, ⟨Γ, x, γ, ν, κ, hγ, hκ, hD⟩, rfl, rfl⟩ := h
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  have hσ' (t : ℝ) : σ t ∈ Icc (0 : ℝ) 1 :=
    ⟨Real.smoothTransition.nonneg t, Real.smoothTransition.le_one t⟩
  have hc : ContDiff ℝ ∞ fun p : ℝ × ℝ => (σ p.1, p.2) :=
    (hσ.comp contDiff_fst).prodMk contDiff_snd
  have hc' : ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => (σ p.1, p.2) :=
    (hσ.comp contDiff_fst).prodMk contDiff_snd
  have hm : MapsTo (fun p : ℝ × ℝ => (σ p.1, p.2)) (univ ×ˢ univ) (Icc 0 1 ×ˢ univ) :=
    fun p _ => ⟨hσ' p.1, mem_univ _⟩
  have hm' : MapsTo (fun p : ℝ × ℝ × ℝ => (σ p.1, p.2)) (univ ×ˢ univ) (Icc 0 1 ×ˢ univ) :=
    fun p _ => ⟨hσ' p.1, mem_univ _⟩
  have hs : IsSmoothFamily univ (fun r p => γ r (σ p.1, p.2)) (fun r p => ν r (σ p.1, p.2))
      (fun c p => κ c (σ p.1, p.2)) :=
    { strand := fun r =>
        ⟨(contMDiff_fst.comp_contMDiffOn (hγ r).1).comp hc.contMDiff.contMDiffOn hm,
          (contMDiff_snd.comp_contMDiffOn (hγ r).1).contDiffOn.comp hc.contDiffOn hm⟩
      framing := fun r => ⟨(hγ r).2.1.comp hc.contMDiff.contMDiffOn hm,
        (hγ r).2.2.comp hc.contDiffOn hm⟩
      plaque := fun c =>
        ⟨(contMDiff_fst.comp_contMDiffOn (hκ c)).comp hc'.contMDiff.contMDiffOn hm',
          (contMDiff_snd.comp_contMDiffOn (hκ c)).contDiffOn.comp hc'.contDiffOn hm'⟩ }
  have hS : ∀ t, ∃ S : SurfaceDiagram (⊤ : Opens M) (boundaryOf X) (boundaryOf Y), S.data =
      dataAt x (fun r p => γ r (σ p.1, p.2)) (fun r p => ν r (σ p.1, p.2))
        (fun c p => κ c (σ p.1, p.2)) t := fun t => ⟨D ⟨σ t, hσ' t⟩, hD ⟨σ t, hσ' t⟩⟩
  obtain ⟨g, w, hg, hw, hB⟩ := exists_isBanded_family hs hS hσ hσ'
  have hd : ∀ r, ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1, dirParam (Γ.dir r) p.2) := fun r =>
    contDiff_fst.prodMk ((contDiff_dirParam _).comp contDiff_snd)
  have hband : ∀ r : Fin Γ.ribbons, ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓘(ℝ, ℝ × ℝ).prod 𝓘(ℝ)).tangent ∞
      fun p : ℝ × ℝ => directedBand (ofData _ (hS (σ p.1))) (fun r s => w r (p.1, s)) r p.2 :=
    fun r => (hw r).comp (hd r).contMDiff
  have hend : ∀ t : unitInterval, σ t = t → IsDrawnFrom (hB t).diagram (D t) := fun t ht => by
    refine (congrArg (IsDrawnFrom (hB t).diagram) (data_injective ?_)).mp (hB t).isDrawnFrom_diagram
    rw [hD t, data_ofData]
    simp only [dataAt, ht]
  refine ⟨(hB 0).diagram, (hB 1).diagram, ⟨
    fun i p => directedBand (ofData _ (hS (σ p.1))) (fun r s => w r (p.1, s)) (loopIndex Γ i).1 p.2,
    fun i p => directedBand (ofData _ (hS (σ p.1))) (fun r s => w r (p.1, s)) (edgeIndex Γ i).1 p.2,
    fun c p => κ c (σ (σ p.1), shear (fun q => g c (p.1, q)) p.2), fun i => hband _,
    fun i => (hband _).contMDiffOn, fun c => ?_, fun s => ⟨(hB s).diagram, Equiv.refl _,
      Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl, fun _ _ => rfl,
      fun _ _ _ => rfl, fun _ _ _ => rfl⟩, fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl,
    Equiv.refl _, Equiv.refl _, Equiv.refl _, fun _ => rfl, fun _ => rfl, fun _ => rfl,
    fun _ _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩,
    hend 0 Real.smoothTransition.zero, hend 1 Real.smoothTransition.one⟩
  exact (contMDiff_plaque hs c).comp ((hσ.comp contDiff_fst).prodMk ((hg c).prodMk
    (contDiff_snd.comp contDiff_snd))).contMDiff

end Links5.SurfaceSkein

end
