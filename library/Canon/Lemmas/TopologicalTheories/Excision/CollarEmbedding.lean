/-
The collar of a cylindrical end as an open embedding.
-/
import Canon.TopologicalTheories.Excision.CylindricalEnd

/-!
# The collar of a cylindrical end

The product charts of a cylindrical end force its collar to be an open embedding of the half
cylinder.

## Main results

* `GaugeAnalysis.Excision.continuousOn_collar`, `isOpen_image_collar`: the collar is continuous and
  open.
* `GaugeAnalysis.Excision.isOpenEmbedding_collar`: it is an open embedding on the end.
-/

noncomputable section

namespace GaugeAnalysis.Excision

open scoped Manifold ContDiff Topology
open Set Filter InstantonWeb
open FarTopology.Excision

variable {W : Type} [TopologicalSpace W] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) W] {S₄ : Set W}
  {A : BifoldAtlas 4 (𝓡 4) W S₄}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {S : Set M}
  {A₃ : BifoldAtlas 3 (𝓡 3) M S} {g : BifoldMetric A} {g₃ : BifoldMetric A₃}
  {collar : ℝ × M → W} {T : Set ℝ}

/-- The half line of an end is open. -/
theorem isOpen_halfLine (e : CylindricalEnd g g₃ collar T) : IsOpen T := by
  obtain ⟨r, rfl | rfl⟩ := e.isHalfLine
  exacts [isOpen_Iio, isOpen_Ioi]

/-- The collar is continuous on the end. -/
theorem continuousOn_collar (e : CylindricalEnd g g₃ collar T) :
    ContinuousOn collar (T ×ˢ univ) := by
  rw [continuousOn_open_iff ((isOpen_halfLine e).prod isOpen_univ)]
  intro V hV
  refine isOpen_iff_mem_nhds.2 ?_
  rintro ⟨t, y⟩ ⟨⟨ht, -⟩, hy⟩
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart y
  have hO : IsOpen (A.domain (e.index i) ∩ A.chart (e.index i) ⁻¹' V) :=
    (A.continuousOn_chart _).isOpen_inter_preimage (A.isOpen_domain _) hV
  have hc : Continuous fun q : ℝ × Coord 3 => timeCons q.1 q.2 := by
    unfold timeCons
    fun_prop
  have hmem : (t, x) ∈ (fun q : ℝ × Coord 3 => timeCons q.1 q.2) ⁻¹'
      (A.domain (e.index i) ∩ A.chart (e.index i) ⁻¹' V) := by
    refine ⟨?_, ?_⟩
    · rw [e.domain_index]
      exact ⟨ht, (show spacePart (timeCons t x) = x from PiLp.ext fun _ => rfl) ▸ hx⟩
    · show A.chart (e.index i) (timeCons t x) ∈ V
      rw [e.chart_index i t ht x hx]
      exact hy
  obtain ⟨O₁, O₂, hO₁, hO₂, ht₁, hx₂, hsub⟩ := isOpen_prod_iff.1 (hO.preimage hc) t x hmem
  refine mem_of_superset (prod_mem_nhds ((hO₁.inter (isOpen_halfLine e)).mem_nhds ⟨ht₁, ht⟩)
    ((A₃.isOpen_image i _ (hO₂.inter (A₃.isOpen_domain i)) inter_subset_right).mem_nhds
      ⟨x, ⟨hx₂, hx⟩, rfl⟩)) ?_
  rintro ⟨s, _⟩ ⟨⟨hs₁, hs⟩, u, ⟨hu₂, hu⟩, rfl⟩
  refine ⟨⟨hs, mem_univ _⟩, ?_⟩
  have h := (hsub (mk_mem_prod hs₁ hu₂)).2
  simp only [mem_preimage] at h ⊢
  rwa [e.chart_index i s hs u hu] at h

/-- The collar carries open subsets of the end to open sets. -/
theorem isOpen_image_collar (e : CylindricalEnd g g₃ collar T) {Q : Set (ℝ × M)} (hQ : IsOpen Q)
    (hQT : Q ⊆ T ×ˢ univ) : IsOpen (collar '' Q) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨⟨t, y⟩, hq, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := A₃.exists_chart y
  have ht : t ∈ T := (hQT hq).1
  have hsp : ContinuousOn (fun z : Coord 4 => (z 0, A₃.chart i (spacePart z)))
      (A.domain (e.index i)) := by
    refine ContinuousOn.prodMk (PiLp.continuous_apply 2 _ 0).continuousOn
      ((A₃.continuousOn_chart i).comp (by unfold spacePart; fun_prop) fun z hz => ?_)
    rw [e.domain_index] at hz
    exact hz.2
  have hO : IsOpen (A.domain (e.index i) ∩
      (fun z : Coord 4 => (z 0, A₃.chart i (spacePart z))) ⁻¹' Q) :=
    hsp.isOpen_inter_preimage (A.isOpen_domain _) hQ
  have hs : spacePart (timeCons t x) = x := PiLp.ext fun _ => rfl
  refine mem_of_superset ((A.isOpen_image _ _ hO inter_subset_left).mem_nhds
    ⟨timeCons t x, ⟨?_, ?_⟩, e.chart_index i t ht x hx⟩) ?_
  · rw [e.domain_index]
    exact ⟨ht, hs.symm ▸ hx⟩
  · show (t, A₃.chart i (spacePart (timeCons t x))) ∈ Q
    rw [hs]
    exact hq
  · rintro _ ⟨z, ⟨hz, hzQ⟩, rfl⟩
    rw [e.domain_index] at hz
    have h := e.chart_index i (z 0) hz.1 (spacePart z) hz.2
    rw [show timeCons (z 0) (spacePart z) = z from
      PiLp.ext fun k => by cases k using Fin.cases <;> rfl] at h
    exact ⟨_, hzQ, h.symm⟩

/-- **The collar embeds the end as an open piece.** -/
theorem isOpenEmbedding_collar (e : CylindricalEnd g g₃ collar T) :
    Topology.IsOpenEmbedding ((T ×ˢ (univ : Set M)).domRestrict collar) := by
  refine .of_continuous_injective_isOpenMap (continuousOn_collar e).domRestrict
    (injOn_iff_injective.1 e.injOn) fun Q hQ => ?_
  obtain ⟨Q', hQ', rfl⟩ := isOpen_induced_iff.1 hQ
  rw [show (T ×ˢ (univ : Set M)).domRestrict collar '' (Subtype.val ⁻¹' Q') =
      collar '' (Q' ∩ T ×ˢ univ) by
    rw [domRestrict_eq, image_comp, Subtype.image_preimage_coe, inter_comm]]
  exact isOpen_image_collar e (hQ'.inter ((isOpen_halfLine e).prod isOpen_univ)) inter_subset_right

/-- The image of the end is open. -/
theorem isOpen_end (e : CylindricalEnd g g₃ collar T) : IsOpen (collar '' (T ×ˢ univ)) :=
  isOpen_image_collar e ((isOpen_halfLine e).prod isOpen_univ) subset_rfl

end GaugeAnalysis.Excision

end
