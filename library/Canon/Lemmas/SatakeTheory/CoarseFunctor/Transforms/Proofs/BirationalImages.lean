import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.Isomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ModifiedCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemePoints

/-!
# Direct images along maps that are isomorphisms over an open set

The direct image of the structure sheaf along a proper map that is an isomorphism over an open set
differs from the structure sheaf by a crystal that vanishes on this set.

## Main results

* `SatakeTheory.Transforms.exists_triangle_of_isIso`: the statement.
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory
  Pretriangulated
open scoped AlgebraicGeometry
open AlgebraicGeometry (Spec IsProper IsSeparated LocallyOfFiniteType QuasiCompact
  isPullback_morphismRestrict)

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] {S Γ : Over (Spec (.of k))}

/-- Isomorphisms of schemes give isomorphisms of prestacks. -/
theorem isIso_pointsMap_schemeMap (φ : S ⟶ Γ) [IsIso φ] : IsIso (pointsMap (schemeMap φ)) := by
  have h {S Γ : Over (Spec (.of k))} {φ : S ⟶ Γ} {ψ : Γ ⟶ S} (h : φ ≫ ψ = 𝟙 S) :
      pointsMap (schemeMap φ) ≫ pointsMap (schemeMap ψ) = 𝟙 _ := by
    have h' := (schemeMap_comp φ ψ).trans ((congrArg schemeMap h).trans (schemeMap_id S))
    exact congrArg ClassicalPrestack.pointsMap h'
  exact ⟨pointsMap (schemeMap (inv φ)), h (IsIso.hom_inv_id φ), h (IsIso.inv_hom_id φ)⟩

variable [CharZero k]

/-- **Direct images of the structure sheaf** along maps that are isomorphisms over an open set. -/
theorem exists_triangle_of_isIso (g : S ⟶ Γ) [IsProper g.left] [IsSeparated Γ.hom]
    [LocallyOfFiniteType Γ.hom] [QuasiCompact Γ.hom] (O : Γ.left.Opens) [IsIso (g.left ∣_ O)] :
    ∃ (N K : Crystals (schemePoints Γ)) (a : N ⟶ K) (b : K ⟶ 𝟙_ _) (c : 𝟙_ _ ⟶ N⟦(1 : ℤ)⟧),
      Triangle.mk a b c ∈ distTriang _ ∧ IsDirectImage (schemeMap g) (𝟙_ _) K ∧
        IsZero ((openPull O).obj N) := by
  have h := isPullback_morphismRestrict g.left O
  let φ : openPart (g.left ⁻¹ᵁ O) ⟶ openPart O := Over.homMk (g.left ∣_ O)
    ((h.w_assoc Γ.hom).trans (congrArg (_ ≫ ·) (Over.w g)))
  have : IsIso ((Over.forget _).map φ) := ‹_›
  have := isIso_of_reflects_iso φ (Over.forget _)
  have := isIso_pointsMap_schemeMap φ
  have := Crystals.isEquivalence_pull (schemeMap φ)
  have sq : IsPullback (openPartι (g.left ⁻¹ᵁ O)) φ g (openPartι O) :=
    .of_map (Over.forget _) (Over.OverMorphism.ext h.w.symm) h.flip
  have hg := hasDirectImages_schemeMap g
  obtain ⟨K, -, η, hη, -⟩ := hg.exists_isPushed (Algebra.ofId k (End (𝟙_ (Crystals _))))
  obtain ⟨e, he⟩ := hg.exists_iso (isCartesian_schemeMap sq)
  obtain ⟨b, hb⟩ := (hη (𝟙_ _)).2 (Functor.Monoidal.εIso (Crystals.pull (schemeMap g))).hom
  obtain ⟨N, a, c, hT⟩ := distinguished_cocone_triangle₁ b
  refine ⟨N, K, a, b, c, hT, ⟨η, hη⟩, Triangle.isZero₁_of_isIso₂ _
    ((openPull O).map_distinguished _ hT) ?_⟩
  have := (he hη).isIso
  have h₁ : ((Crystals.pull _).map η ≫ e.hom.app K) ≫
      (Crystals.pull (schemeMap φ)).map ((openPull O).map b) =
        (Crystals.pull (schemeMap (openPartι (g.left ⁻¹ᵁ O)))).map
          (Functor.Monoidal.εIso (Crystals.pull (schemeMap g))).hom ≫ e.hom.app (𝟙_ _) := by
    rw [← hb, Functor.map_comp, Category.assoc, Category.assoc]
    exact congrArg (_ ≫ ·) (e.hom.naturality b).symm
  have := IsIso.of_isIso_fac_left h₁
  exact isIso_of_reflects_iso ((openPull O).map b) (Crystals.pull (schemeMap φ))

end SatakeTheory.Transforms

end
