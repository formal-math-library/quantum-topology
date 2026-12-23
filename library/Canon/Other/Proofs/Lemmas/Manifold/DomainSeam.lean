import Canon.Other.Proofs.Lemmas.Manifold.DomainComplement

/-!
# A domain of space read in a composite

A bordism into the boundary of a collared domain of space glued to the domain contains a copy of
an open set of space around the domain: the domain goes to itself and the whole collar to the
seam.

## Main results

* `Canon.Manifold.CollaredDomain.exists_spaceMap`
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.Manifold.CollaredDomain

variable {X S : ClosedOrientedManifold 2} (D : CollaredDomain 2 S.carrier)
  (hD : IsOrientationPreserving (S.orientation.prod ManifoldOrientation.real)
    (standardOrientation 3) D.collarMap)

/-- The domain with its whole collar is open. -/
theorem isOpen_carrier_union_range : IsOpen (D.carrier ∪ range D.collarMap) := by
  rw [show D.carrier ∪ range D.collarMap =
    (D.carrier \ D.collarMap '' {p | p.2 = 0}) ∪ range D.collarMap by
      refine subset_antisymm ?_ (union_subset_union_left _ sdiff_subset)
      rintro v (hv | hv)
      · by_cases h : v ∈ range D.collarMap
        · exact .inr h
        · exact .inl ⟨hv, fun hm => h (image_subset_range _ _ hm)⟩
      · exact .inr hv]
  exact D.isOpen_diff.union D.isLocalDiffeomorph_collarMap.isOpen_range

/-- The composite of a bordism with the domain has a map from space which is, around the domain,
an injective positive local diffeomorphism, the identity on the domain and the seam on the
collar. -/
theorem exists_spaceMap (x : Bordism X S) [Nonempty (x.comp (D.cofilling hD)).carrier] :
    ∃ f : EuclideanSpace ℝ (Fin 3) → (x.comp (D.cofilling hD)).carrier,
      (∀ z, f (D.val z) = (x.gluing (D.cofilling hD)).inr z) ∧
      (∀ p, f (D.collarMap p) = (x.gluing (D.cofilling hD)).seam p) ∧
      InjOn f (D.carrier ∪ range D.collarMap) ∧
      ∀ v ∈ D.carrier ∪ range D.collarMap,
        IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ f v ∧
        PreservesOrientationAt (standardOrientation 3) (x.comp (D.cofilling hD)).orientation f
          v := by
  classical
  set G := x.gluing (D.cofilling hD)
  set j : EuclideanSpace ℝ (Fin 3) → (x.comp (D.cofilling hD)).carrier :=
    extend D.val G.inr fun _ => Classical.arbitrary _
  set f := extend D.collarMap G.seam j
  have hfc : ∀ p, f (D.collarMap p) = G.seam p := fun p => D.injective_collarMap.extend_apply _ _ p
  have hfv : ∀ z, f (D.val z) = G.inr z := fun z => by
    by_cases hz : D.val z ∈ range D.collarMap
    · obtain ⟨⟨y, s⟩, hs⟩ := hz
      have h0 : 0 ≤ s := (D.mem_carrier_iff (y, s)).1 (hs ▸ D.val_mem z)
      rw [← hs, hfc, G.seam_of_nonneg h0]
      refine congrArg G.inr (D.val_injective ?_)
      rw [← hs]
      show D.collarMap (y, halfLineCoord (halfLineMk s)) = _
      rw [halfLineCoord_mk, max_eq_left h0]
    · exact (extend_apply' _ _ _ hz).trans (D.val_injective.extend_apply _ _ z)
  have hdom : ∀ v ∈ D.carrier ∪ range D.collarMap,
      (∃ z, D.val z = v ∧ D.val z ∉ range D.collarMap) ∨ ∃ p, D.collarMap p = v := fun v hv => by
    by_cases h : v ∈ range D.collarMap
    · exact .inr h
    · exact .inl ⟨⟨v, hv.resolve_right h⟩, rfl, h⟩
  have hcross : ∀ z p, D.val z ∉ range D.collarMap → G.inr z ≠ G.seam p := fun z p hz h => by
    have := G.seam_eq_inr h.symm
    exact hz ⟨_, (congrArg D.val this.2).trans rfl⟩
  refine ⟨f, hfv, hfc, fun u hu v hv huv => ?_, ?_⟩
  · rcases hdom u hu with ⟨z, rfl, hz⟩ | ⟨p, rfl⟩ <;>
      rcases hdom v hv with ⟨z', rfl, hz'⟩ | ⟨q, rfl⟩
    · rw [hfv, hfv] at huv
      rw [G.inr_injective huv]
    · rw [hfv, hfc] at huv
      exact absurd huv (hcross z q hz)
    · rw [hfv, hfc] at huv
      exact absurd huv.symm (hcross z' p hz')
    · rw [hfc, hfc] at huv
      rw [G.seam_injective huv]
  have haway : ∀ z, D.val z ∉ D.collarMap '' {p | p.2 = 0} → z ∈ G.away₂ := by
    rintro z hz ⟨y, hy⟩
    exact hz (D.val_mem_image_zero_iff.2 ⟨(y, 0), rfl, hy⟩)
  have hlv : ∀ z, D.val z ∉ D.collarMap '' {p | p.2 = 0} →
      IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ f (D.val z) := fun z hz =>
    (D.isLocalDiffeomorphAt_val (mt D.val_mem_image_zero_iff.2 hz)).of_comp_right
      ((G.isLocalDiffeomorphAt_inr (haway z hz)).congr_of_eventuallyEq (.of_forall hfv))
  have hlc : ∀ p, IsLocalDiffeomorphAt (𝓡 3) (collarModel 2) ∞ f (D.collarMap p) := fun p =>
    (D.isLocalDiffeomorph_collarMap p).of_comp_right
      ((G.isLocalDiffeomorph_seam p).congr_of_eventuallyEq (.of_forall hfc))
  have hov : ∀ z, D.val z ∉ D.collarMap '' {p | p.2 = 0} →
      PreservesOrientationAt (standardOrientation 3) (x.comp (D.cofilling hD)).orientation f
        (D.val z) := fun z hz =>
    PreservesOrientationAt.of_comp_right (D.isOrientationPreserving_val z)
      ((G.preservesOrientationAt_inr (hc₁ := x.isOrientationPreserving_gluing₁ _)
        (hc₂ := x.isOrientationReversing_gluing₂ _) (haway z hz)).congr (.of_forall hfv))
      ((hlv z hz).mdifferentiableAt (by simp)) ((D.contMDiff_val z).mdifferentiableAt (by simp))
  intro v hv
  rcases hdom v hv with ⟨z, rfl, hz⟩ | ⟨⟨y, s⟩, rfl⟩
  · have hz' : D.val z ∉ D.collarMap '' {p | p.2 = 0} := fun h => hz (image_subset_range _ _ h)
    exact ⟨hlv z hz', hov z hz'⟩
  refine ⟨hlc _, ?_⟩
  -- orientations along a line of the collar
  refine PreservesOrientationAt.of_isPreconnected
    (isPreconnected_range (f := fun r : ℝ => D.collarMap (y, r))
      (D.isLocalDiffeomorph_collarMap.contMDiff.continuous.comp
        (continuous_const.prodMk continuous_id)))
    (fun u ⟨r, hr⟩ => hr ▸ (hlc (y, r)).contMDiffAt.of_le (by simp))
    (fun u ⟨r, hr⟩ => hr ▸ bijective_differential (hlc (y, r)) (by simp))
    (mem_range_self (1 : ℝ)) ?_ (mem_range_self s)
  have hv1 : D.val (D.collar (y, halfLineMk 1)) = D.collarMap (y, 1) := by
    rw [D.val_collar, halfLineCoord_mk, max_eq_left zero_le_one]
  rw [← hv1]
  refine hov _ ?_
  rw [hv1, D.injective_collarMap.mem_set_image]
  exact one_ne_zero

end Canon.Manifold.CollaredDomain
