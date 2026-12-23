/-
Charts at the points of a star stratum.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Charts.Model.NodeChart
import Canon.Lemmas.StableMappingClass.Moduli.Covers.Model.Components
import Canon.Lemmas.StableMappingClass.Moduli.Orbifold.IntegrationCycle
import Canon.Lemmas.StableMappingClass.Recon.Detection.StarGeometry

/-!
# Charts at a star stratum

In the chart with node parameters at a curve of a star stratum the stratum is the common zero set
of the parameters of the edges: where one of them is smoothed the component of the marked leg
has grown, so the curve lies in a stratum of larger centre.

## Main results

* `exists_chart`: the chart.
-/

open Function Set Topology ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {g n G : ℕ} {Γ : StableGraph g n} {q : Fin n}

/-- **The chart at a point of a star stratum.** -/
theorem exists_chart (hM : M.IsDeligneMumford) (hΓ : IsStarGraph Γ G q) {x : M.space g n}
    (hx : x ∈ range (starMap M Γ q)) :
    ∃ (c : OrbifoldChart (3 * g + n - 3) (M.space g n))
      (l : (Fin (3 * g + n - 3) → ℂ) →L[ℂ] (Fin Γ.numEdges → ℂ)),
      c.toFun 0 = x ∧ Surjective l ∧
      ∀ v ∈ c.source, (c.toFun v ∈ range (starMap M Γ q) ↔ l v = 0) ∧
        (l v ≠ 0 → ∃ Γ' : StableGraph g n, IsStarGraph Γ' G q ∧
          starDim Γ q < starDim Γ' q ∧ c.toFun v ∈ range (starMap M Γ' q)) := by
  classical
  have hs : 2 < 2 * g + n := by
    have := Γ.bounds
    have := Γ.numVertices_pos
    omega
  obtain ⟨e, he⟩ := exists_equiv_starMap hM
  obtain ⟨C, hC⟩ := exists_mk_eq (e g n x)
  have hxC : (e g n).symm (.mk C) = x := by rw [hC, Homeomorph.symm_apply_apply]
  obtain ⟨d, hd⟩ := ((he g n Γ q).2 C).1 (hxC.symm ▸ hx)
  obtain ⟨hfib, hgen, hdim⟩ := component_eq_center d hd
  obtain ⟨c, ℓ, hc0, -, -, -, hℓ, -, -, F, hN, w, -, -, hw⟩ := exists_nodeChart hs C
  choose κ hκ using fun k => d.cut_subset (mem_range_self k)
  have hκi : Injective κ := fun k k' h => by
    have h' : s(d.point (Sum.inr (k, false)), d.point (Sum.inr (k, true))) =
        s(d.point (Sum.inr (k', false)), d.point (Sum.inr (k', true))) := by
      rw [← hκ, ← hκ, h]
    rcases Sym2.eq_iff.1 h' with ⟨h', -⟩ | ⟨h', -⟩ <;>
      exact (Prod.mk.inj (Sum.inr_injective (d.injective_point h'))).1
  set l : (Fin (3 * g + n - 3) → ℂ) →L[ℂ] (Fin Γ.numEdges → ℂ) :=
    ContinuousLinearMap.pi fun k => ℓ (κ k)
  refine ⟨c.mapHomeomorph (e g n).symm, l, by simp [OrbifoldChart.mapHomeomorph, hc0, hxC],
    fun a => ?_, fun v hv => ?_⟩
  · obtain ⟨b, hb⟩ := hℓ (extend κ a 0)
    exact ⟨b, funext fun k => by simpa [l, hκi.extend_apply] using congrFun hb (κ k)⟩
  obtain ⟨hwv, hcv, hzero⟩ := hw v hv
  set D := F.curve (w v) hN hwv
  have hval : (c.mapHomeomorph (e g n).symm).toFun v = (e g n).symm (.mk D) := by
    simp [OrbifoldChart.mapHomeomorph, hcv, D]
  rw [hval]
  -- a smoothed edge gives a stratum of larger centre
  have hbig : l v ≠ 0 → ∃ Γ' : StableGraph g n, IsStarGraph Γ' G q ∧
      starDim Γ q < starDim Γ' q ∧ ∃ d' : GraphCut Γ' D, d'.inner (Γ'.legVertex q) = ∅ := by
    intro hne
    obtain ⟨k, hk⟩ : ∃ k, ℓ (κ k) v ≠ 0 := not_forall.1 fun h => hne (funext h)
    -- the star graph of the deformed curve
    obtain ⟨Γ₀, d₀, hΓ₀, hin₀⟩ := exists_starGraph D q (G := 0) (Nat.zero_le _)
    obtain ⟨d₁, hd₁⟩ := F.exists_graphCut_of_curve (w v) hwv hN d₀
    obtain ⟨hg₁, hdim₁⟩ := componentDim_le d₁ q
    have hmem : s((C.node (κ k)).1, (C.node (κ k)).2) ∈ d₁.inner (Γ₀.legVertex q) := by
      have h := hd₁ (κ k) fun h0 => hk ((hzero _).2 h0)
      obtain ⟨-, y, hy, hyK⟩ : s((C.node (κ k)).1, (C.node (κ k)).2) ∈ centralPairs C q := by
        rw [← cutPairs_eq_centralPairs hΓ d hd]
        exact ⟨k, (hκ k).symm⟩
      have hyv : d₁.vertex y = Γ₀.legVertex q :=
        (isPreconnected_connectedComponent.constant d₁.continuous_vertex.continuousOn hyK
          mem_connectedComponent).trans (d₁.vertex_mark q)
      rwa [← hyv, h.2 y hy]
    have hpos : 0 < (d₁.inner (Γ₀.legVertex q)).ncard :=
      (ncard_pos ((finite_range _).subset fun z hz => hz.1.1)).2 ⟨_, hmem⟩
    have hG : G ≤ Γ₀.genus (Γ₀.legVertex q) := (hΓ.genus_le.trans hgen.ge).trans hg₁
    exact ⟨Γ₀, ⟨hG, hΓ₀.endVertex_eq⟩, by omega, d₀, hin₀⟩
  refine ⟨⟨fun hv' => ?_, fun h0 => ?_⟩, fun hne => ?_⟩
  · by_contra hne
    obtain ⟨Γ', -, hlt, d', hd'⟩ := hbig hne
    obtain ⟨d₂, hd₂⟩ := ((he g n Γ q).2 D).1 hv'
    rw [← (component_eq_center d₂ hd₂).2.2, ← (component_eq_center d' hd').2.2] at hlt
    exact lt_irrefl _ hlt
  · obtain ⟨d', hd'⟩ := F.exists_graphCut_curve (w v) hwv hN d fun j ⟨k, hk⟩ => by
      obtain rfl : κ k = j := nodePair_injective C ((hκ k).trans hk)
      exact (hzero _).1 (congrFun h0 k)
    exact ((he g n Γ q).2 D).2 ⟨d', hd' _ hd⟩
  · obtain ⟨Γ', hΓ', hlt, d', hd'⟩ := hbig hne
    exact ⟨Γ', hΓ', hlt, ((he g n Γ' q).2 D).2 ⟨d', hd'⟩⟩

end StableMappingClass.Recon
