import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.MarkedDomain
import Canon.Other.Proofs.Lemmas.TQFT.Bordism.GluingInclusions

/-!
# A mark and the composite with the domain

A bordism glued to a domain is marked by the domain, and outside this mark it is the bordism. In
particular the complement of a domain in the sphere is what the standard mark of the sphere leaves.
A connected bordism glued to a domain is connected.

## Main results

* `Canon.Manifold.CollaredDomain.isOutside_of_diffeomorph`
* `Canon.Manifold.CollaredDomain.isOutside_filling`
* `Canon.Manifold.CollaredDomain.connectedSpace_comp_cofilling`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon

open Canon.Manifold

namespace Manifold.CollaredDomain

variable {S : ClosedOrientedManifold 2} (D : CollaredDomain 2 S.carrier)
  (hD : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
    (standardOrientation 3) D.collarMap)

/-- A closed manifold identified with a bordism glued to the domain, the mark going to the domain
and its collar to the seam, leaves that bordism outside the mark. -/
theorem isOutside_of_diffeomorph (x : Bordism (ClosedOrientedManifold.empty 2) S)
    {C : ClosedOrientedManifold 3} {f : EuclideanSpace ℝ (Fin 3) → C.carrier}
    (κ : C.carrier ≃ₘ^∞⟮𝓡 3, collarModel 2⟯ (x.comp (D.cofilling hD)).carrier)
    (hκ : IsOrientationPreserving C.orientation (x.comp (D.cofilling hD)).orientation κ)
    {V : Set (EuclideanSpace ℝ (Fin 3))} (hV : IsOpen V) (hDV : D.carrier ⊆ V)
    (hval : ∀ z, κ (f (D.val z)) = (x.gluing (D.cofilling hD)).inr z)
    (hseam : ∀ q, D.collarMap q ∈ V →
      κ (f (D.collarMap q)) = (x.gluing (D.cofilling hD)).seam q) :
    D.IsOutside x C f fun w => κ.symm ((x.gluing (D.cofilling hD)).inl w) where
  injective := κ.symm.injective.comp (x.gluing (D.cofilling hD)).inl_injective
  contMDiff := κ.symm.contMDiff.comp (x.contMDiff_gluing_inl _)
  isOrientationPreserving := hκ.symm_diffeomorph.comp (x.isOrientationPreserving_gluing_inl _)
    (κ.symm.mdifferentiable (by simp))
    ((x.contMDiff_gluing_inl (D.cofilling hD)).mdifferentiable (by simp))
  range_eq := by
    set G := x.gluing (D.cofilling hD)
    ext p
    refine ⟨?_, fun hp => ?_⟩
    · rintro ⟨w, rfl⟩ ⟨v, hv, e⟩
      have e' : G.inr ⟨v, hv.1⟩ = G.inl w :=
        (hval ⟨v, hv.1⟩).symm.trans ((congrArg κ e).trans (κ.apply_symm_apply _))
      obtain ⟨y, -, hy⟩ := G.inl_eq_inr_iff.1 e'.symm
      exact hv.2 (show D.val ⟨v, hv.1⟩ ∈ _ from
        D.val_mem_image_zero_iff.2 ⟨(y, 0), rfl, hy.symm⟩)
    · rcases G.exists_inl_or_inr (κ p) with ⟨w, hw⟩ | ⟨z, hz⟩
      · exact ⟨w, (congrArg κ.symm hw).trans (κ.symm_apply_apply p)⟩
      · have e : f (D.val z) = p := κ.injective ((hval z).trans hz)
        by_cases hb : D.val z ∈ D.collarMap '' {p | p.2 = 0}
        · obtain ⟨⟨y, s⟩, (rfl : s = 0), h0⟩ := D.val_mem_image_zero_iff.1 hb
          refine ⟨x.outCollar (y, 0), ?_⟩
          exact (congrArg κ.symm (((G.inl_collar_zero y).trans (congrArg G.inr h0)).trans hz)).trans
            (κ.symm_apply_apply p)
        · exact absurd ⟨D.val z, ⟨D.val_mem z, hb⟩, e⟩ hp
  comp_outCollar y := by
    have ht : Tendsto (fun p : S.Collar => D.collarMap (p.1, -halfLineCoord p.2)) (𝓝 (y, 0))
        (𝓝 (D.collarMap (y, 0))) :=
      (D.isLocalDiffeomorph_collarMap.contMDiff.continuous.comp (continuous_fst.prodMk
        (continuous_halfLineCoord.comp continuous_snd).neg)).tendsto' _ _
          (by simp [halfLineCoord_zero])
    filter_upwards [ht.eventually
      (hV.mem_nhds (hDV ((D.mem_carrier_iff (y, 0)).2 le_rfl)))] with p hp
    refine κ.injective ?_
    exact (κ.apply_symm_apply _).trans
      (((x.gluing (D.cofilling hD)).inl_collar₁ p.1 p.2).trans (hseam _ hp).symm)

variable (h0 : (0 : EuclideanSpace ℝ (Fin 3)) ∈ D.carrier)
  (h0' : (0 : EuclideanSpace ℝ (Fin 3)) ∉ range D.collarMap)

/-- The complement of the domain in the sphere is what the standard mark leaves. -/
theorem isOutside_filling :
    D.IsOutside (D.filling hD h0 h0') orientedSphereThree toSphereThree
      fun z => Tie.farPoint ((D.outside h0 h0').val z) := by
  obtain ⟨Ψ, hΨ, hΨo⟩ := D.exists_diffeomorph_sphere hD h0 h0'
  have h := D.isOutside_of_diffeomorph hD (D.filling hD h0 h0') (C := orientedSphereThree)
    (f := toSphereThree) Ψ.symm hΨo.symm_diffeomorph isOpen_univ (subset_univ _)
    (fun z => by rw [← D.glueMap_inr hD h0 h0' z, ← hΨ]; exact Ψ.symm_apply_apply _)
    fun q _ => by rw [← D.glueMap_seam hD h0 h0' q, ← hΨ]; exact Ψ.symm_apply_apply _
  have e : (fun z => Tie.farPoint ((D.outside h0 h0').val z)) =
      fun w => Ψ.symm.symm (((D.filling hD h0 h0').gluing (D.cofilling hD)).inl w) :=
    funext fun z => ((congrFun hΨ _).trans (D.glueMap_inl hD h0 h0' z)).symm
  exact e ▸ h

/-- A connected bordism glued to the domain is connected. -/
theorem connectedSpace_comp_cofilling (x : Bordism (ClosedOrientedManifold.empty 2) S)
    [ConnectedSpace x.carrier] : ConnectedSpace (x.comp (D.cofilling hD)).carrier := by
  set G := x.gluing (D.cofilling hD)
  have hne : Nonempty (x.comp (D.cofilling hD)).carrier := ⟨G.inl (Classical.arbitrary _)⟩
  have key : ∀ s : Set G.Space, IsClopen s → G.inl ⁻¹' s = ∅ → s = ∅ := fun s hs h1 => by
    have hsub : D.val '' (G.inr ⁻¹' s) ⊆ D.inside := by
      rintro _ ⟨z, hz, rfl⟩
      refine ⟨D.val_mem z, fun hb => ?_⟩
      obtain ⟨⟨y, t⟩, (rfl : t = 0), hy⟩ := D.val_mem_image_zero_iff.1 hb
      refine (h1 ▸ notMem_empty (x.outCollar (y, 0)) : x.outCollar (y, 0) ∉ G.inl ⁻¹' s) ?_
      show G.inl (x.outCollar (y, 0)) ∈ s
      rw [show G.inl (x.outCollar (y, 0)) = G.inr z from
        (G.inl_collar_zero y).trans (congrArg G.inr hy)]
      exact hz
    obtain ⟨O, hO, hOs⟩ := D.isEmbedding_val.isInducing.isOpen_iff.1
      (hs.isOpen.preimage G.continuous_inr)
    have heq : D.val '' (G.inr ⁻¹' s) = O ∩ D.inside :=
      Subset.antisymm (fun v hv => ⟨by
        obtain ⟨z, hz, rfl⟩ := hv
        exact hOs.ge hz, hsub hv⟩) fun v ⟨hv, hi⟩ => ⟨⟨v, hi.1⟩, hOs.subset hv, rfl⟩
    have hA : IsCompact (D.val '' (G.inr ⁻¹' s)) :=
      ((hs.isClosed.preimage G.continuous_inr).isCompact).image D.continuous_val
    rcases isClopen_iff.1 ⟨hA.isClosed, heq ▸ hO.inter D.isOpen_diff⟩ with h | h
    · refine eq_empty_of_forall_notMem fun q hq => ?_
      rcases G.exists_inl_or_inr q with ⟨w, rfl⟩ | ⟨z, rfl⟩
      · exact h1.subset (show w ∈ G.inl ⁻¹' s from hq)
      · exact h.subset ⟨z, hq, rfl⟩
    · exact absurd (h ▸ hA) (noncompact_univ _)
  have : PreconnectedSpace G.Space := preconnectedSpace_iff_clopen.2 fun s hs => by
    rcases isClopen_iff.1 (hs.preimage G.continuous_inl) with h | h
    · exact .inl (key s hs h)
    · exact .inr (compl_empty_iff.1 (key sᶜ hs.compl (by rw [preimage_compl, h, compl_univ])))
  exact { toPreconnectedSpace := this, toNonempty := hne }

end Manifold.CollaredDomain

end Canon
