import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.PairedCharacters

/-!
# The centre of a product

The centre of a product of two pinned groups is the product of their centres.

## Main results

* `SatakeTheory.MainEquivalence.exists_pointsHom`: maps of points of diagonalisable groups.
* `SatakeTheory.MainEquivalence.exists_centrePoints_hom`: the centre of a product.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement MonoidalCategory
  HopfAlgebra TensorProduct
open _root_.MainEquivalence (IsProduct)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

section Points

variable {k A B : Type u} [Field k] [AddCommGroup A] [AddCommGroup B]

/-- Points of a diagonalisable group at which all characters agree. -/
theorem eq_of_forall_pointCharacter
    {z z' : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)}
    (h : ∀ χ : A, pointCharacter χ z = pointCharacter χ z') : z = z' :=
  mul_inv_eq_one.1 (eq_one_of_forall_pointCharacter fun χ => by
    rw [map_mul, map_inv, h, mul_inv_cancel])

/-- A map of characters gives a homomorphism of the points. -/
theorem exists_pointsHom (g : B →+ A) :
    ∃ c : (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)) →*
      (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k B)),
        ∀ χ z, pointCharacter χ (c z) = pointCharacter (g χ) z :=
  ⟨.mk' (· ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k g)) fun _ _ => MonObj.mul_comp _ _ _,
    fun χ z => pointCharacter_comp g χ z⟩

end Points

variable {k H₁ H₂ Λ₁ Λ₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)}
  (hQ : IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))

include hQ

/-- **The centre of a product** is the product of the centres. -/
theorem exists_centrePoints_hom [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂] :
    ∃ (c₁ : CentrePoints P₁ →* CentrePoints Q) (c₂ : CentrePoints P₂ →* CentrePoints Q),
      (∀ z, c₁ z ≫ centreMap Q ≫ isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂) =
        z ≫ centreMap P₁) ∧
      (∀ z, c₁ z ≫ centreMap Q ≫ isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) = 1) ∧
      (∀ z, c₂ z ≫ centreMap Q ≫ isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂) = 1) ∧
      (∀ z, c₂ z ≫ centreMap Q ≫ isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) =
        z ≫ centreMap P₂) ∧
      (∀ z, ∃ z₁ z₂, c₁ z₁ * c₂ z₂ = z) ∧
      ∀ (x : Λ₁ × Λ₂) z₁ z₂, centreCharacter Q x (c₁ z₁ * c₂ z₂) =
        centreCharacter P₁ x.1 z₁ * centreCharacter P₂ x.2 z₂ := by
  have h (x : Λ₁ × Λ₂) (hx : x ∈ Q.simpleRoots) : x.1 ∈ AddSubgroup.closure P₁.simpleRoots ∧
      x.2 ∈ AddSubgroup.closure P₂.simpleRoots := by
    obtain ⟨α, hα, rfl⟩ | ⟨α, hα, rfl⟩ := hQ.simpleRoots_eq.le hx
    · exact ⟨AddSubgroup.subset_closure hα, zero_mem _⟩
    · exact ⟨zero_mem _, AddSubgroup.subset_closure hα⟩
  obtain ⟨c₁, h₁⟩ := exists_pointsHom (k := k) (QuotientAddGroup.map
    (AddSubgroup.closure Q.simpleRoots) (AddSubgroup.closure P₁.simpleRoots) (AddMonoidHom.fst _ _)
      ((AddSubgroup.closure_le _).2 fun x hx => (h x hx).1))
  obtain ⟨c₂, h₂⟩ := exists_pointsHom (k := k) (QuotientAddGroup.map
    (AddSubgroup.closure Q.simpleRoots) (AddSubgroup.closure P₂.simpleRoots) (AddMonoidHom.snd _ _)
      ((AddSubgroup.closure_le _).2 fun x hx => (h x hx).2))
  have hc (x : Λ₁ × Λ₂) (z₁ : CentrePoints P₁) (z₂ : CentrePoints P₂) :
      centreCharacter Q x (c₁ z₁ * c₂ z₂) =
        centreCharacter P₁ x.1 z₁ * centreCharacter P₂ x.2 z₂ :=
    (map_mul _ _ _).trans (congrArg₂ (· * ·) (h₁ _ _) (h₂ _ _))
  have h₀ {A : Type u} [AddCommGroup A]
      (z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ hopfGroup k (AddMonoidAlgebra k A)) :
      pointCharacter (0 : A) z = 1 :=
    Units.ext (by rw [val_pointCharacter, ← AddMonoidAlgebra.one_def, map_one, Units.val_one])
  have h₁' (z : CentrePoints P₁) : centreCharacter P₁ 0 z = 1 := h₀ z
  have h₂' (z : CentrePoints P₂) : centreCharacter P₂ 0 z = 1 := h₀ z
  have key (z₁ : CentrePoints P₁) (z₂ : CentrePoints P₂) :
      (c₁ z₁ * c₂ z₂) ≫ centreMap Q ≫ isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂) =
        z₁ ≫ centreMap P₁ ∧
      (c₁ z₁ * c₂ z₂) ≫ centreMap Q ≫ isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) =
        z₂ ≫ centreMap P₂ := by
    obtain ⟨w₁, w₂, hw₁, hw₂, hw⟩ := exists_centrePoints_product hQ (c₁ z₁ * c₂ z₂)
    have e₁ : w₁ = z₁ := eq_of_forall_pointCharacter fun χ => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective χ
      simpa only [h₂', mul_one] using (hw (x, 0)).symm.trans (hc (x, 0) z₁ z₂)
    have e₂ : w₂ = z₂ := eq_of_forall_pointCharacter fun χ => by
      obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective χ
      simpa only [h₁', one_mul] using (hw (0, x)).symm.trans (hc (0, x) z₁ z₂)
    exact ⟨e₁ ▸ hw₁.symm, e₂ ▸ hw₂.symm⟩
  refine ⟨c₁, c₂, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, fun z => ?_, hc⟩
  · simpa using (key z 1).1
  · simpa using (key z 1).2
  · simpa using (key 1 z).1
  · simpa using (key 1 z).2
  · obtain ⟨z₁, z₂, -, -, hz⟩ := exists_centrePoints_product hQ z
    refine ⟨z₁, z₂, eq_of_forall_pointCharacter fun χ => ?_⟩
    obtain ⟨x, rfl⟩ := QuotientAddGroup.mk_surjective χ
    exact (hc x z₁ z₂).trans (hz x).symm

end SatakeTheory.MainEquivalence
