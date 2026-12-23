import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.AvoidingPath
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient
import Canon.Other.Proofs.Manifold.Hyperbolic.Deformation

/-!
# Completions of developed structures

A structure developed one-to-one onto the complement of countably many curves in a complete
hyperbolic manifold has that manifold as its metric completion: paths can be pushed off the
curves at arbitrarily small cost in length.

## Main results

* `Canon.isCompletedBy_of_curves`
-/

noncomputable section

open Set Topology
open scoped MatrixGroups unitInterval ENNReal

namespace Canon

open UpperHalfSpace3

variable {M N : Type*} [TopologicalSpace M] [TopologicalSpace N] {U : Set M}
  {Γ : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
  {φ : U ≃ₜ MulAction.orbitRel.Quotient Γ UpperHalfSpace3} {D : HyperbolicDevelopingPair Γ}

/-- An injective map given in the coordinates of a complete hyperbolic structure by a developing
map, whose image contains everything off countably many curves, is a metric completion. -/
theorem isCompletedBy_of_curves (k : C(U, N)) {Γ' : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3)}
    (φ' : manifoldInterior 3 N ≃ₜ MulAction.orbitRel.Quotient Γ' UpperHalfSpace3)
    (hΓ' : IsUniformizingGroup Γ' (manifoldInterior 3 N))
    (he : ∀ p, k (φ.symm (Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3) p)) =
      φ'.symm (Quotient.mk (MulAction.orbitRel Γ' UpperHalfSpace3) (D.developingMap p)))
    (hinj : Function.Injective k) {κ : Type*} [Countable κ] {ℓ : κ → ℝ → UpperHalfSpace3}
    (hℓ : ∀ i, LipschitzWith 1 (ℓ i))
    (hcov : ∀ y, (∀ i t, ℓ i t ≠ y) → ∃ p, Quotient.mk (MulAction.orbitRel Γ' UpperHalfSpace3)
      (D.developingMap p) = Quotient.mk (MulAction.orbitRel Γ' UpperHalfSpace3) y) :
    IsCompletedBy φ D k := by
  let pr : UpperHalfSpace3 → MulAction.orbitRel.Quotient Γ' UpperHalfSpace3 :=
    Quotient.mk (MulAction.orbitRel Γ' UpperHalfSpace3)
  let π : UpperHalfSpace3 → MulAction.orbitRel.Quotient Γ UpperHalfSpace3 :=
    Quotient.mk (MulAction.orbitRel Γ UpperHalfSpace3)
  have := hΓ'.properlyDiscontinuous
  have hpr : IsCoveringMap pr := by
    have : IsCancelSMul Γ' UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 hΓ'.eq_one_of_smul_eq
    exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ') (E := UpperHalfSpace3)).isCoveringMap
  have := D.isUniformizingGroup.properlyDiscontinuous
  have hπ : IsCoveringMap π := by
    have : IsCancelSMul Γ UpperHalfSpace3 :=
      isCancelSMul_iff_eq_one_of_smul_eq.2 D.isUniformizingGroup.eq_one_of_smul_eq
    exact (isQuotientCoveringMap_quotientMk_of_properlyDiscontinuousSMul
      (G := Γ) (E := UpperHalfSpace3)).isCoveringMap
  -- the map of quotients
  have hwd : ∀ p q, π p = π q → pr (D.developingMap p) = pr (D.developingMap q) := fun p q h =>
    φ'.symm.injective (Subtype.ext (by rw [← he, ← he]; exact congrArg k (congrArg φ.symm h)))
  let Ψ : MulAction.orbitRel.Quotient Γ UpperHalfSpace3 →
      MulAction.orbitRel.Quotient Γ' UpperHalfSpace3 :=
    Quotient.lift (fun p => pr (D.developingMap p)) fun p q h => hwd p q (Quotient.sound h)
  have hΨinj : Function.Injective Ψ := fun x y hxy => by
    obtain ⟨p, rfl⟩ := Quotient.mk_surjective x
    obtain ⟨q, rfl⟩ := Quotient.mk_surjective y
    refine φ.symm.injective (hinj ?_)
    rw [he, he]
    exact congrArg Subtype.val (congrArg φ'.symm hxy)
  have hΨ : IsOpenEmbedding Ψ := by
    have hl := hpr.isLocalHomeomorph.comp D.isLocalHomeomorph
    refine IsOpenEmbedding.of_continuous_injective_isOpenMap (hl.continuous.quotient_lift _)
      hΨinj fun O hO => ?_
    rw [← image_preimage_eq O Quotient.mk_surjective, ← image_comp]
    exact hl.isOpenMap _ (hO.preimage continuous_quotient_mk')
  refine ⟨Γ', φ', hΓ', he, fun x => ?_, fun p q => le_antisymm ?_ ?_⟩
  · -- the image is dense, as every point is joined to it outside the curves
    obtain ⟨y, rfl⟩ := Quotient.mk_surjective x
    set R : Set UpperHalfSpace3 := {z | pr z ∈ range fun p => pr (D.developingMap p)}
    suffices y ∈ closure R by
      exact map_mem_closure hpr.continuous this fun z hz => hz
    obtain ⟨c, hc, -⟩ := exists_path_avoiding hℓ y (D.developingMap default) one_pos
    by_contra hy
    have hcases : ∀ s, c s ∈ ({y} : Set UpperHalfSpace3) ∪ closure R := fun s => by
      rcases hc s with h | h | h
      · exact .inl h
      · exact .inr (subset_closure ⟨default, by rw [h]⟩)
      · obtain ⟨p, hp⟩ := hcov (c s) h
        exact .inr (subset_closure ⟨p, hp⟩)
    obtain ⟨z, -, rfl, hz⟩ := isPreconnected_closed_iff.1 (isPreconnected_range c.continuous)
      {y} (closure R) isClosed_singleton isClosed_closure
      (by rintro _ ⟨s, rfl⟩; exact hcases s) ⟨y, ⟨0, c.source⟩, rfl⟩
      ⟨D.developingMap default, ⟨1, c.target⟩, subset_closure ⟨default, rfl⟩⟩
    exact hy hz
  · -- short paths off the curves lift
    refine le_iInf fun γ => ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_
    obtain ⟨c, hc, hlen⟩ := exists_path_avoiding hℓ (D.developingMap p) (γ • D.developingMap q)
      (NNReal.coe_pos.2 hε)
    rw [ENNReal.ofReal_coe_nnreal] at hlen
    have hγq : pr (γ • D.developingMap q) = pr (D.developingMap q) := Quotient.sound ⟨γ, rfl⟩
    have hmem : ∀ s, pr (c s) ∈ range Ψ := fun s => by
      rcases hc s with h | h | h
      · exact ⟨π p, (congrArg pr h).symm⟩
      · exact ⟨π q, ((congrArg pr h).trans hγq).symm⟩
      · obtain ⟨r, hr⟩ := hcov (c s) h
        exact ⟨π r, hr⟩
    let cbar : C(I, MulAction.orbitRel.Quotient Γ UpperHalfSpace3) :=
      ⟨fun s => hΨ.isEmbedding.toHomeomorph.symm ⟨pr (c s), hmem s⟩,
        hΨ.isEmbedding.toHomeomorph.symm.continuous.comp
          ((hpr.continuous.comp c.continuous).subtype_mk _)⟩
    have hcbar : ∀ s, Ψ (cbar s) = pr (c s) := fun s =>
      congrArg Subtype.val (hΨ.isEmbedding.toHomeomorph.apply_symm_apply _)
    have h0 : cbar 0 = π p := hΨinj (by rw [hcbar, c.source]; rfl)
    let lift := hπ.liftPath cbar p h0
    have hlift : ∀ s, π (lift s) = cbar s := congrFun (hπ.liftPath_lifts cbar p h0)
    have hdev : (fun s => D.developingMap (lift s)) = c := by
      refine hpr.eq_of_comp_eq (D.isLocalHomeomorph.continuous.comp lift.continuous) c.continuous
        (funext fun s => ?_) 0 (by rw [c.source, hπ.liftPath_zero])
      show Ψ (π (lift s)) = pr (c s)
      rw [hlift, hcbar]
    have h1 : lift 1 ∈ MulAction.orbit Γ q := Quotient.exact (hΨinj (by
      show Ψ (π (lift 1)) = Ψ (π q)
      rw [hlift, hcbar, c.target, hγq]
      rfl))
    obtain ⟨δ, hδ⟩ := h1
    refine iInf₂_le_of_le δ ⟨lift, hπ.liftPath_zero cbar p h0, hδ.symm⟩ ?_
    show eVariationOn (fun s => D.developingMap (lift s)) univ ≤ _
    rw [hdev]
    exact hlen
  · -- developed paths are no shorter than the distance in the quotient
    refine le_iInf₂ fun δ c => ?_
    obtain ⟨γ, hγ⟩ := Quotient.exact (hwd (δ • q) q (Quotient.sound ⟨δ, rfl⟩))
    refine iInf_le_of_le γ ?_
    rw [show γ • D.developingMap q = D.developingMap (δ • q) from hγ]
    have := eVariationOn.edist_le (fun s => D.developingMap (c s)) (mem_univ (0 : I))
      (mem_univ (1 : I))
    rwa [c.source, c.target] at this

end Canon

end
