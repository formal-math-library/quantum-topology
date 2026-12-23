import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.SmallerFields
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.HeadedGenerators

/-!
# Direct images from points of a stack with headed generators

## Main results

* `SatakeTheory.MainEquivalence.AreHeadedGenerators.exists_iso_of_pointImages`: direct images from the
  image of a point under a map `q` are direct images along `q`.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial SSet InfinityCat DerivedGeometry DerivedGeometry.Prestack

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {F L B : Prestack k} {t : L ⟶ F} {I : Type u}
  {G : I → StableHomotopy (isStableCategory_qcoh F)} {d : I → ℤ}

/-- **Direct images from the image of a point** are direct images. -/
theorem AreHeadedGenerators.exists_iso_of_pointImages (h : AreHeadedGenerators t G d) {q : F ⟶ B}
    {Q} (a : inverseImage q ⊣ Q) (z : DiscretePoint F.proj) {N}
    (hN : pointImages B ((Hom.points q).app _ z.pt) N) : ∃ M, Nonempty (N ≅ Q.obj M) := by
  obtain ⟨-, v, -, -, hv, -, -, ⟨ε, ⟨hε⟩⟩, -⟩ := exists_resolved_edge (Edge.id z.pt)
  have hv' : (dgPoints.algebra B).app _ ((dgPointsMap q).app _ v) =
      algebraVertex (resolvedObj k z.R) := hv
  obtain ⟨G', b, M, ⟨i⟩⟩ := (pointImages_iff (ε.map (Hom.points q)) ⟨hε.map _⟩ hv').1 hN
  have : LocallySmall.{u}
      (StableHomotopy (isStableCategory_moduleCategory (resolvedObj k z.R))) := by
    obtain ⟨_, hp⟩ := exists_isPresentable_moduleCategory (resolvedObj k z.R)
    exact locallySmall_hoFunctor hp.2.1
  let V := StableHomotopy.map (isStableCategory_qcoh F)
    (isStableCategory_moduleCategory (resolvedObj k z.R)) (pointValue hv)
  have : V.IsLeftAdjoint := h.isLeftAdjoint _ (preservesSmallColimits_pointValue hv)
  have e : inverseImage q ⋙ V = StableHomotopy.map _ _ (pointValue hv') :=
    (StableHomotopy.map_comp _ _).symm.trans
      (congrArg _ (underlyingPullback_comp_pointValue q hv rfl hv'))
  exact ⟨_, ⟨i ≪≫ (b.rightAdjointUniq
    ((a.comp (Adjunction.ofIsLeftAdjoint V)).ofNatIsoLeft (eqToIso e))).app M⟩⟩

end SatakeTheory.MainEquivalence

end
