import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveBaseChange
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.Isomorphisms

/-!
# Pointwise equivalences and products of prestacks

The product of a pointwise equivalence with a prestack is a pointwise equivalence, and the
components of an equivalence with a product of three prestacks may be grouped in two ways.

## Main results

* `DerivedGeometry.Prestack.IsPointwiseEquivalence.prodMap`;
* `DerivedGeometry.Prestack.IsPointwiseEquivalence.lift_assoc`.
-/

universe u

open CategoryTheory SSet LanglandsSpectral

noncomputable section

namespace DerivedGeometry.Prestack

variable {k : Type u} [CommRing k] {B B' D W Y : Prestack k}

/-- The product of a pointwise equivalence with a prestack is one. -/
theorem IsPointwiseEquivalence.prodMap {f : B' ⟶ B} (hf : IsPointwiseEquivalence f)
    (D : Prestack k) : IsPointwiseEquivalence (prod.map f (𝟙 D)) := by
  -- a section of a trivial fibration followed by a trivial fibration
  let r : B' ⟶ fibreProduct f (𝟙 B) := fibreProduct.lift (𝟙 B') f
    ((Category.id_comp f).trans (Category.comp_id f).symm)
  have hσ := (isPointwiseEquivalence_id B).rlp_monomorphisms_fst f
  have hr : r ≫ fibreProduct.fst f (𝟙 B) = 𝟙 B' := fibreProduct.lift_fst _ _ _
  have hrπ : r ≫ fibreProduct.snd f (𝟙 B) = f := fibreProduct.lift_snd _ _ _
  have hπ := ((isPointwiseEquivalence_of_section hr hσ).of_comp_left
    (hrπ.symm ▸ hf :)).rlp_monomorphisms (fibreProduct.leftFibrations_snd f (𝟙 B))
  have key : ∀ {S T : Prestack k} {g : S ⟶ T},
      (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points g) →
        (MorphismProperty.monomorphisms SSet.{u + 1}).rlp (Hom.points (prod.map g (𝟙 D))) :=
    fun hg => MorphismProperty.of_isPullback (isPullback_prodMap_fst _ D).flip hg
  have hc : ∀ {S T V : Prestack k} (a : S ⟶ T) (b : T ⟶ V),
      prod.map a (𝟙 D) ≫ prod.map b (𝟙 D) = prod.map (a ≫ b) (𝟙 D) := fun a b =>
    prod.hom_ext (by rw [Category.assoc, prod.map_fst, prod.map_fst, ← Category.assoc,
      prod.map_fst, Category.assoc]) (by simp only [Category.assoc, prod.map_snd, Category.comp_id])
  have h := (isPointwiseEquivalence_of_section (by rw [hc, hr, prod.map_id_id]) (key hσ)).comp
    (isPointwiseEquivalence_of_rlp (key hπ))
  rwa [hc, hrπ] at h

/-- The components of an equivalence with a product of three prestacks may be grouped in the other
way. -/
theorem IsPointwiseEquivalence.lift_assoc {q : Y ⟶ prod B B'} {p : Y ⟶ D}
    (h : IsPointwiseEquivalence (prod.lift q p)) :
    IsPointwiseEquivalence
      (prod.lift (q ≫ prod.fst B B') (prod.lift (q ≫ prod.snd B B') p)) := by
  let P := prod B B'
  let a : prod P D ⟶ prod B (prod B' D) := prod.lift (prod.fst P D ≫ prod.fst B B')
    (prod.lift (prod.fst P D ≫ prod.snd B B') (prod.snd P D))
  have : IsIso a := ⟨prod.lift
    (prod.lift (prod.fst B _) (prod.snd B _ ≫ prod.fst B' D)) (prod.snd B _ ≫ prod.snd B' D), by
      refine prod.hom_ext (prod.hom_ext ?_ ?_) ?_ <;>
        simp [a, P, prod.lift_fst, prod.lift_snd, reassoc_of% @prod.lift_snd], by
      refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;>
        simp [a, P, prod.lift_fst, prod.lift_snd, reassoc_of% @prod.lift_fst]⟩
  have e : prod.lift (q ≫ prod.fst B B') (prod.lift (q ≫ prod.snd B B') p) =
      prod.lift q p ≫ a := by
    refine prod.hom_ext ?_ (prod.hom_ext ?_ ?_) <;>
      simp [a, P, prod.lift_fst, prod.lift_snd, reassoc_of% @prod.lift_fst]
  exact e ▸ h.comp (isPointwiseEquivalence_of_isIso a)

end DerivedGeometry.Prestack

end
