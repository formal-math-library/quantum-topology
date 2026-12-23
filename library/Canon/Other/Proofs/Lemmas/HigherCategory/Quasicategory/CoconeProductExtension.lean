import Canon.Other.Proofs.Lemmas.HigherCategory.Quasicategory.ColimitInvariance

/-!
# Extending families of cocones componentwise

Along a map to a product which lifts up to invertible homotopy, a family of cocones extends as
soon as its components do, and the cone points of the extension are the prescribed ones up to an
invertible homotopy.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace SSet.coconeSpace_o

variable {K T X : SSet.{u}} {F : K ⟶ X}

/-- A family of cocones extends when its components do. -/
theorem exists_extension_of_pi {ι : Type*} {P : ι → SSet.{u}} [HasProduct P] {e : X ⟶ ∏ᶜ P}
    (he : HasHomotopyLifts e) {F' : ∀ i, K ⟶ P i} (hF : ∀ i, F ≫ e ≫ Pi.π P i = F' i)
    {C : T.Subcomplex} (a : (C : SSet.{u}) ⟶ coconeSpace_o F) (b : ∀ i, T ⟶ coconeSpace_o (F' i))
    (hb : ∀ i, C.ι ≫ b i ≫ apex (F' i) = a ≫ apex F ≫ e ≫ Pi.π P i)
    (hbc : ∀ i, cylinderOf (C.ι ≫ b i) = cylinderOf a ≫ e ≫ Pi.π P i) :
    ∃ G : T ⟶ coconeSpace_o F, C.ι ≫ G = a ∧
      ∃ L : Homotopy (G ≫ apex F ≫ e) (Pi.lift fun i ↦ b i ≫ apex _), L.IsInvertible := by
  let cyl : (K ⊗ T) ⊗ Δ[1] ⟶ ∏ᶜ P := Pi.lift fun i ↦ cylinderOf (b i)
  let top : T ⟶ ∏ᶜ P := Pi.lift fun i ↦ b i ≫ apex _
  have h₀ : ι₀ ≫ cyl = fst _ _ ≫ F ≫ e := Pi.hom_ext _ _ fun i ↦ by
    simp only [cyl, Category.assoc, Pi.lift_π, ι₀_cylinderOf, hF]
  have h₁ : ι₁ ≫ cyl = snd _ _ ≫ top := Pi.hom_ext _ _ fun i ↦ by
    simp only [cyl, top, Category.assoc, Pi.lift_π, ι₁_cylinderOf]
  let ψ : T ⟶ coconeSpace_o (F ≫ e) := ofCylinder top cyl h₀ h₁
  have ha : a ≫ apex F ≫ e = (C.ι ≫ ψ) ≫ apex _ := by
    rw [Category.assoc, ofCylinder_apex]
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [top, Category.assoc, Pi.lift_π, hb]
  have hc : cylinderOf a ≫ e = cylinderOf (C.ι ≫ ψ) := by
    rw [cylinderOf_comp, cylinderOf_ofCylinder]
    refine Pi.hom_ext _ _ fun i ↦ ?_
    simp only [cyl, Category.assoc, Pi.lift_π]
    rw [← cylinderOf_comp, hbc]
  obtain ⟨G, hG, L, -, hL, -, -⟩ := IsJoinedBy.exists_lift (μ := Homotopy.constant (F ≫ e))
    (Homotopy.isInvertible_constant _) he C.ι (φ := a) (ψ := ψ)
    ⟨Homotopy.ofCylinder (fst _ _ ≫ a ≫ apex F ≫ e) (ι₀_fst_assoc _ _)
        ((ι₁_fst_assoc _ _).trans ha),
      Homotopy.ofCylinder (fst _ _ ≫ cylinderOf a ≫ e) (ι₀_fst_assoc _ _)
        ((ι₁_fst_assoc _ _).trans hc),
      fun x ↦ isEquivalenceEdge_of_edge_eq (e := (Homotopy.constant (a ≫ apex F ≫ e)).track x) rfl
        (Homotopy.isInvertible_constant _ x),
      by
        show ι₀ ▷ Δ[1] ≫ fst _ _ ≫ cylinderOf a ≫ e = fst _ _ ▷ Δ[1] ≫ fst _ _ ≫ F ≫ e
        rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, reassoc_of% (ι₀_cylinderOf a)],
      by
        show ι₁ ▷ Δ[1] ≫ fst _ _ ≫ cylinderOf a ≫ e =
          snd _ _ ▷ Δ[1] ≫ fst _ _ ≫ a ≫ apex F ≫ e
        rw [whiskerRight_fst_assoc, whiskerRight_fst_assoc, reassoc_of% (ι₁_cylinderOf a)]⟩
  exact ⟨G, hG, Homotopy.ofCylinder L.h L.h₀ (L.h₁.trans (ofCylinder_apex _ _ _ _)),
    fun x ↦ isEquivalenceEdge_of_edge_eq (e := L.track x) rfl (hL x)⟩

end SSet.coconeSpace_o
