/-
The plug of a function on a three-manifold with its lines.
-/
import Canon.Lemmas.FloerAnalysis.CLS.Bridge
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Band
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DiscBoundary
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MoveBox
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PlugOfBands
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SphereCharts

/-!
# The plug of a skeleton

The lines of a skeleton can be bent such that they are those of a closed two-form. So the skeleton
gives a plug for any box of the three-sphere.

## Main result

* `SeibergWitten.HeegaardPlug.Skeleton.exists_plug`
-/

open Complex HeegaardFloer Manifold Metric Set
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M X S : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) X]
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsManifold 𝓘(ℝ, ℂ) ∞ S] {g : ℕ}

/-- **The plug of a skeleton.** -/
theorem Skeleton.exists_plug [T2Space M] [CompactSpace M] [ConnectedSpace M] [RiemannSurface S]
    {o : Manifold.Orientation (𝓡 3) M} {H₁ H₂ : Set M} {a b : Fin (g + 1 - 1) → Circle → S} {z : S}
    {ι : S → M} (L : Skeleton o ι a b) (hD : IsComplexHeegaardDiagram o g 1 H₁ H₂
      (fun i => ι ∘ a i) (fun i => ι ∘ b i) (fun _ => ι z) ι) {c : OpenPartialHomeomorph S ℂ}
    (hc : c ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hct : closedBall 0 2 ⊆ c.target)
    (hLa : ∀ i, Disjoint (L.lower.annulus i).target (c.symm '' closedBall 0 2))
    (hLb : ∀ i, Disjoint (L.upper.annulus i).target (c.symm '' closedBall 0 2))
    {μ : (p : S) → TangentSpace 𝓘(ℝ, ℂ) p [⋀^Fin 1]→L[ℝ] ℝ} (hμ : IsAreaPrimitive a b c μ)
    (hX : Nonempty (X ≃ₘ⟮𝓡 3, 𝓡 3⟯ sphere (0 : EuclideanSpace ℝ (Fin 4)) 1))
    {β : OpenPartialHomeomorph (ℂ × ℝ) X} (hβ : IsSmoothChart 𝓘(ℝ, ℂ × ℝ) (𝓡 3) β)
    (hβs : cylinder 1 0 3 ⊆ β.source) : ∃ P : Plug o ι a b c μ β, P.IsOver L := by
  have hcr := FurtherProofs.ContactClass.Stein.mem_maximalAtlas_real hc
  have hcs : IsSmoothChart 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) c :=
    ⟨contMDiffOn_of_mem_maximalAtlas hcr, contMDiffOn_symm_of_mem_maximalAtlas hcr⟩
  have hT : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => 3 - L.time x :=
    (contDiff_const.sub contDiff_id).contMDiff.comp L.contMDiff_time
  have h12 : c.symm '' ball 0 1 ⊆ c.symm '' closedBall 0 2 :=
    image_mono (ball_subset_closedBall.trans (closedBall_subset_closedBall one_le_two))
  have hpos (p : S) (hp : p ∉ c.symm '' ball 0 1) (v : ℂ) (hv : v ≠ 0) :=
    hμ.extDeriv_pos_of_notMem_ball hc hct hp hv
  obtain ⟨lo⟩ := L.lower.exists_band L.contMDiff_time L.isSmoothChart_line L.line_source L.time_line
    L.isPositiveLine
    (fun i => FloerAnalysis.PointedDiagram.isSmoothEmbedding_lift hD.complexStructure
      (fun _ => rfl) (hD.lower_isSmoothEmbedding i)) hμ.isSmoothForm hpos
    (fun i => (hLa i).mono_right h12) hμ.lower_eq_zero
  obtain ⟨up⟩ := L.upper.exists_band hT (isSmoothChart_reverseTime.trans L.isSmoothChart_line)
    L.reverse_source (fun q hq => L.time_reverse hq)
    (L.isPositiveLine.reverse L.isSmoothChart_line)
    (fun i => FloerAnalysis.PointedDiagram.isSmoothEmbedding_lift hD.complexStructure
      (fun _ => rfl) (hD.upper_isSmoothEmbedding i)) hμ.isSmoothForm hpos
    (fun i => (hLb i).mono_right h12) hμ.upper_eq_zero
  obtain ⟨β', hβ', hβs', hβb⟩ := exists_boxChart
  obtain ⟨P, hP⟩ := L.exists_isOver hcs hct (fun i => (hLa i).mono_left (L.lower.range_subset i))
    (fun i => (hLb i).mono_left (L.upper.range_subset i)) hμ lo up (disjoint_iUnion_left.2 hLa)
    (disjoint_iUnion_left.2 hLb) hβ' hβs' hβb
  obtain ⟨G, hG⟩ := exists_diffeomorph_sphere hX hβ hβs
  have hs : cylinder 1 0 3 ⊆ β'.source := fun q hq =>
    hβs' ▸ ⟨mem_univ _, by linarith [hq.2.1], by linarith [hq.2.2]⟩
  obtain ⟨P', -, h1, -, -, h2, -, h3⟩ := P.exists_move (G := G) (β' := β) <| by
    filter_upwards [hG, β'.open_source.mem_nhdsSet.2 hs] with q h h'
      using Subtype.ext (h.trans (hβb q h').symm)
  exact ⟨P', h2.trans hP.time_eq, h1 ▸ hP.strip_lower, h1 ▸ hP.strip_upper, h3 ▸ hP.time_mem,
    h3 ▸ hP.line_notMem⟩

end SeibergWitten.HeegaardPlug
