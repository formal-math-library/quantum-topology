import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.Position.Induction
import Canon.Other.Proofs.Lemmas.Manifold.Waldhausen.PushEdge

/-!
# Pushing a crossing position across a filled region

In a crossing position of a side a filled pinch in the side that meets the edge only in its rim is
pushed across by an isotopy relative to the edge: the new position has lost the common points of
the region off the edge, which are open and closed among all those off the edge, and gained none.

## Main results

* `Canon.Crossing.Pinch.IsFilling.exists_isEdgePosition`
-/

noncomputable section

open Set Function Topology

namespace Canon

variable {X : Type*} [TopologicalSpace X] [T2Space X] {h : X → ℝ}

/-- A position loses the common points of a filled region off the edge. -/
theorem Crossing.Pinch.IsFilling.exists_isEdgePosition {S T : Set {x // 0 ≤ h x}}
    {O S' T' : Set X} {C : Crossing S' T' O} {P : C.Pinch}
    {f : (S' ∩ O : Set X) × ℝ → X} (hf : P.IsFilling f) (hh : Continuous h) (hOo : IsOpen O)
    (hsub : {x | 0 ≤ h x} ⊆ O) (hS : Subtype.val ⁻¹' S' = S) (hT : Subtype.val ⁻¹' T' = T)
    (hY : HasPlaneCharts ↥(S' ∩ O)) (hYT : HasPlaneCharts ↥(T' ∩ O)) (hO : HasSpaceChartsOn O)
    (hC : C.IsEdgeAdapted h) (hcirc : ∀ p ∈ S' ∩ T' ∩ O,
      ∃ γ : C(Circle, X), Injective γ ∧ p ∈ range γ ∧ range γ ⊆ S' ∩ T' ∩ O)
    (hside : ∀ x ∈ f '' P.region, 0 ≤ h x)
    (hedge : ∀ x ∈ f '' P.region, h x = 0 → ∃ p ∈ P.rim, (p : X) = x)
    (hne : ∃ x ∈ f '' P.region, x ∈ S' ∩ T' ∧ 0 < h x) :
    ∃ φ : {x // 0 ≤ h x} ≃ₜ {x // 0 ≤ h x}, IsIsotopicToIdRel {x | h x.1 = 0} φ ∧
      IsEdgePosition h S (φ '' T) ∧ ∃ W : Set {x // 0 ≤ h x},
        IsClopen (Subtype.val ⁻¹' W : Set ↥((S ∩ T) \ {x | h x.1 = 0})) ∧
        (W ∩ ((S ∩ T) \ {x | h x.1 = 0})).Nonempty ∧
        (S ∩ φ '' T) \ {x | h x.1 = 0} = ((S ∩ T) \ {x | h x.1 = 0}) \ W := by
  obtain ⟨K, ψ, -, -, hψ, hmeet, T₁, C', hC', hY₁, hT₁, hmeet₁⟩ := hf.exists_push_edge hY hYT
    hOo hO hh hC hside hedge isOpen_univ (subset_univ _)
  obtain ⟨φ, hφ, hφψ⟩ := IsIsotopicToIdRel.exists_subtype hψ hh subset_union_right
  have hW : IsClosed (f '' P.region) :=
    (P.isCompact_region.image_of_continuousOn hf.continuousOn).isClosed
  have hT₁' : Subtype.val ⁻¹' T₁ = φ '' T := by
    ext x
    refine ⟨fun hx => ?_, ?_⟩
    · obtain ⟨y, ⟨hyT, hy⟩, e⟩ := hT₁.le ⟨hx, x.2⟩
      exact ⟨⟨y, hy⟩, hT.le hyT, Subtype.ext ((hφψ _).trans e)⟩
    · rintro ⟨y, hy, rfl⟩
      exact (hT₁.ge ⟨y, ⟨hT.ge hy, y.2⟩, (hφψ y).symm⟩).1
  refine ⟨φ, hφ.mono fun x hx => .inr hx,
    ⟨O, S', T₁, hOo, hsub, hS, hT₁', hY, hY₁, ?_, C', hC'⟩,
    Subtype.val ⁻¹' (f '' P.region), ⟨?_, ?_⟩, ?_, ?_⟩
  · refine exists_circle_of_isClopen hcirc (fun x hx => (hmeet₁.le hx).1)
      ⟨C'.isCompact_inter.isClosed.preimage continuous_subtype_val, ?_⟩
    rw [← isClosed_compl_iff]
    convert (hW.preimage continuous_subtype_val).inter hC.isClopen_edge.compl.isClosed using 1
    ext p
    simp only [mem_compl_iff, mem_preimage, mem_inter_iff, mem_ofPred_eq]
    exact ⟨fun hn => not_not.1 fun hb => hn (hmeet₁.ge ⟨p.2, fun hw =>
        by_contra fun h0 => hb ⟨hw, h0⟩⟩),
      fun ⟨hw, h0⟩ hp => h0 ((hmeet₁.le hp).2 hw)⟩
  · exact (hW.preimage continuous_subtype_val).preimage continuous_subtype_val
  · refine isClosed_compl_iff.1 ?_
    convert ((C'.isCompact_inter.isClosed.preimage continuous_subtype_val).preimage
      continuous_subtype_val) using 1
    ext x
    obtain ⟨x, ⟨hxS, hxT⟩, hx0⟩ := x
    refine ⟨fun hxW => hmeet₁.ge ⟨⟨⟨hS.ge hxS, hT.ge hxT⟩, hsub x.2⟩, fun hw => absurd hw hxW⟩,
      fun hx hxW => hx0 ((hmeet₁.le hx).2 hxW)⟩
  · obtain ⟨x, hxW, ⟨hxS, hxT⟩, hx⟩ := hne
    exact ⟨⟨x, hside x hxW⟩, hxW, ⟨hS.le hxS, hT.le hxT⟩, hx.ne'⟩
  · ext x
    have hpos : h x.1 ≠ 0 → 0 < h x.1 := fun hx => x.2.lt_of_ne (Ne.symm hx)
    refine ⟨fun ⟨⟨hxS, y, hy, e⟩, hx0⟩ => ?_, fun ⟨⟨⟨hxS, hxT⟩, hx0⟩, hxW⟩ => ?_⟩
    · obtain ⟨⟨⟨⟨h1, h2⟩, -⟩, -⟩, hxW⟩ := hmeet.le
        ⟨⟨⟨hS.ge hxS, y, hT.ge hy, by rw [← e, hφψ]⟩, hsub x.2⟩, hpos hx0⟩
      exact ⟨⟨⟨hxS, hT.le h2⟩, hx0⟩, hxW⟩
    · obtain ⟨⟨⟨h1, y, hy, e⟩, -⟩, -⟩ :=
        hmeet.ge ⟨⟨⟨⟨hS.ge hxS, hT.ge hxT⟩, hsub x.2⟩, hpos hx0⟩, hxW⟩
      have hy0 : 0 ≤ h y := (hψ.nonneg_iff hh subset_union_right y).1 (e.symm ▸ x.2)
      exact ⟨⟨hS.le h1, ⟨y, hy0⟩, hT.le hy, Subtype.ext ((hφψ _).trans e)⟩, hx0⟩

end Canon

end
