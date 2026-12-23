/-
Conical smoothness of a map can be tested in one pair of charts at each point.
-/
import Canon.Lemmas.Topology.Conical.AlongLocus

/-!
# Charts with a point on the cone-locus

A stratified map is conically smooth as soon as every point and its image lie on the cone-loci of
charts in which the map is `C^k` along the cone-locus, for every `k`, near the point.

## Main results

* `Topology.isConicallySmoothMap_of_locus_cover`.
-/

open Set

noncomputable section

namespace Topology

variable {X Y : ConicallySmoothStratifiedSpace} {f : X.carrier → Y.carrier}

/-- A stratified map is conically smooth if near every point it is, in some charts with this point
and its image on the cone-loci, `C^k` along the cone-locus for every `k`. -/
theorem isConicallySmoothMap_of_locus_cover
    (F : StratifiedHom X.toStratifiedSpace.strat Y.toStratifiedSpace.strat)
    (hF : ⇑F.toContinuousMap = f)
    (h : ∀ x, ∃ φ ∈ X.charts, ∃ ψ ∈ Y.charts, ∃ p,
      ∃ W g, IsOpen W ∧ (p, OpenCone.apex) ∈ W ∧ φ.map (p, OpenCone.apex) = x ∧
        (g (p, OpenCone.apex)).2 = OpenCone.apex ∧ EqOn (ψ.map ∘ g) (f ∘ φ.map) W ∧
          ∀ k, ConicallyContDiffAlong k (EuclideanSpace ℝ (Fin φ.dim))
            (EuclideanSpace ℝ (Fin ψ.dim)) W g) :
    IsConicallySmoothMap f := by
  have hfc : Continuous f := hF ▸ F.toContinuousMap.continuous
  refine isConicallySmoothMap_iff_along.2 ⟨⟨F, hF⟩, fun φ' hφ' ψ' hψ' hlocus g' hg' k => ?_⟩
  have hφ'e := X.str.isOpenEmbedding_map hφ'
  have hψ'e := Y.str.isOpenEmbedding_map hψ'
  have := X.str.compactSpace_link hφ'
  refine ConicallyContDiffAlong.of_local (hψ'e.isOpen_range.preimage (hfc.comp hφ'e.continuous))
    (hψ'e.toIsEmbedding.continuousOn_iff.2
      ((hfc.comp hφ'e.continuous).continuousOn.congr hg')) fun p' hp' => ?_
  obtain ⟨φ, hφ, ψ, hψ, p, W, g, hW, hpW, hp, hgp, hg, hA⟩ := h (φ'.map (p', OpenCone.apex))
  have hφe := X.str.isOpenEmbedding_map hφ
  have : Nonempty (EuclideanSpace ℝ (Fin φ.dim) × OpenCone φ.link.carrier) := ⟨(p, OpenCone.apex)⟩
  have : Nonempty (EuclideanSpace ℝ (Fin ψ'.dim) × OpenCone ψ'.link.carrier) :=
    ⟨g' (p', OpenCone.apex)⟩
  -- The change of charts in the source.
  let k₁ := Function.invFun φ.map ∘ φ'.map
  have hk₁ : ∀ y ∈ φ'.map ⁻¹' range φ.map, φ.map (k₁ y) = φ'.map y :=
    fun y hy => Function.invFun_eq hy
  have hp₁ : (p', OpenCone.apex) ∈ φ'.map ⁻¹' range φ.map := ⟨_, hp⟩
  have hkp : k₁ (p', OpenCone.apex) = (p, OpenCone.apex) :=
    hφe.injective ((hk₁ _ hp₁).trans hp.symm)
  have h₁ := smoothOn_transition X.str hφ' hφ k₁ _ hk₁
  have hc₁ := h₁.continuousOn
  rw [ConicalLevel.SmoothOn.eq_1] at h₁
  obtain ⟨W₁, hW₁, hpW₁, hA₁⟩ := h₁.2.1 p' hp₁ (by rw [hkp])
  -- The change of charts in the target.
  let k₂ := Function.invFun ψ'.map ∘ ψ.map
  have hk₂ : ∀ y ∈ ψ.map ⁻¹' range ψ'.map, ψ'.map (k₂ y) = ψ.map y :=
    fun y hy => Function.invFun_eq hy
  obtain ⟨q', hq'⟩ := hlocus p'
  have hgq : g (p, OpenCone.apex) = ((g (p, OpenCone.apex)).1, OpenCone.apex) := Prod.ext rfl hgp
  have hq : ψ.map (g (p, OpenCone.apex)) = f (φ'.map (p', OpenCone.apex)) :=
    (hg hpW).trans (congrArg f hp)
  have hp₂ : ((g (p, OpenCone.apex)).1, OpenCone.apex) ∈ ψ.map ⁻¹' range ψ'.map := by
    rw [← hgq]
    exact ⟨_, hq'.trans hq.symm⟩
  have h₂ := smoothOn_transition Y.str hψ hψ' k₂ _ hk₂
  rw [ConicalLevel.SmoothOn.eq_1] at h₂
  obtain ⟨W₂, hW₂, hpW₂, hA₂⟩ := h₂.2.1 _ hp₂ (by
    rw [← hgq, hψ'e.injective ((hk₂ _ (hgq ▸ hp₂)).trans (hq.trans hq'.symm))])
  -- The three maps compose near the point.
  have hV : IsOpen (W ∩ g ⁻¹' (ψ.map ⁻¹' range ψ'.map ∩ W₂)) :=
    (hA 0).continuousOn.isOpen_inter_preimage hW
      ((hψ'e.isOpen_range.preimage (Y.str.isOpenEmbedding_map hψ).continuous).inter hW₂)
  refine ⟨_, (hc₁.isOpen_inter_preimage (hφe.isOpen_range.preimage hφ'e.continuous) hV).inter hW₁,
    ⟨⟨hp₁, ?_⟩, hpW₁⟩, ?_⟩
  · rw [mem_preimage, hkp]
    exact ⟨hpW, hgq ▸ hp₂, hgq ▸ hpW₂⟩
  · refine ((hA₂ k).comp (((hA k).mono inter_subset_left).comp
      ((hA₁ k).mono fun y hy => ⟨hy.2.1.1, hy.2.2⟩) fun y hy => hy.2.1.2)
      fun y hy => hy.2.1.2.2).congr fun y hy => hψ'e.injective ((hg' hy.1).trans ?_)
    show f (φ'.map y) = ψ'.map (k₂ (g (k₁ y)))
    rw [hk₂ _ hy.2.1.2.2.1, ← hk₁ y hy.2.1.1]
    exact (hg hy.2.1.2.1).symm

end Topology
