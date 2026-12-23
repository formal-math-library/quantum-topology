import Mathlib.CategoryTheory.Functor.FullyFaithful
import Mathlib.CategoryTheory.Whiskering

/-!
# Functors that contract

Let `G : C ⥤ D` have a retraction `S`, and let `H` be a homotopy from the composite of `S` and `G`
to the identity: a functor to a category `E` over `D` with two evaluations. If the functor from `D`
to `E` is full, then `G` is fully faithful. For inverse images of crystals `E` belongs to the line
over `D`.

## Main results

* `CategoryTheory.Functor.full_and_faithful_of_homotopy`
-/

namespace CategoryTheory.Functor

variable {C D E : Type*} [Category* C] [Category* D] [Category* E] {G : C ⥤ D} {S : D ⥤ C}
  {H P : D ⥤ E}

/-- **A functor that contracts** is fully faithful. -/
theorem full_and_faithful_of_homotopy [P.Full] (r : G ⋙ S ≅ 𝟭 C) (e : G ⋙ H ≅ G ⋙ P)
    {E₀ E₁ : E ⥤ D} (h₀ : H ⋙ E₀ ≅ S ⋙ G) (p₀ : P ⋙ E₀ ≅ 𝟭 D) (h₁ : H ⋙ E₁ ≅ 𝟭 D)
    (p₁ : P ⋙ E₁ ≅ 𝟭 D) : G.Full ∧ G.Faithful := by
  have nat {U : D ⥤ D} {T : E ⥤ D} (α : H ⋙ T ≅ U) (β : P ⋙ T ≅ 𝟭 D) {X Y : C}
      {φ φ' : G.obj X ⟶ G.obj Y} (h : H.map φ ≫ e.hom.app Y = e.hom.app X ≫ P.map φ') :
      U.map φ ≫ α.inv.app (G.obj Y) ≫ T.map (e.hom.app Y) ≫ β.hom.app (G.obj Y) =
        (α.inv.app (G.obj X) ≫ T.map (e.hom.app X) ≫ β.hom.app (G.obj X)) ≫ φ' := by
    have h₁ : U.map φ ≫ α.inv.app (G.obj Y) = α.inv.app (G.obj X) ≫ T.map (H.map φ) :=
      α.inv.naturality φ
    have h₂ : T.map (P.map φ') ≫ β.hom.app (G.obj Y) = β.hom.app (G.obj X) ≫ φ' :=
      β.hom.naturality φ'
    rw [reassoc_of% h₁, ← T.map_comp_assoc, h, T.map_comp_assoc, h₂, Category.assoc, Category.assoc]
  refine ⟨⟨fun {X Y} φ => ⟨r.inv.app X ≫ S.map φ ≫ r.hom.app Y, ?_⟩⟩, Faithful.of_comp_iso r⟩
  set ψ := r.inv.app X ≫ S.map φ ≫ r.hom.app Y
  obtain ⟨φ', hφ'⟩ := P.map_surjective (e.inv.app X ≫ H.map φ ≫ e.hom.app Y)
  have h : H.map φ ≫ e.hom.app Y = e.hom.app X ≫ P.map φ' := by simp [hφ']
  have hψ : H.map (G.map ψ) ≫ e.hom.app Y = e.hom.app X ≫ P.map (G.map ψ) := e.hom.naturality ψ
  have hS : S.map (G.map ψ) = S.map φ := by
    have : S.map (G.map ψ) ≫ r.hom.app Y = r.hom.app X ≫ ψ := r.hom.naturality ψ
    rw [← cancel_mono (r.hom.app Y), this]
    simp [ψ]
  have h' : φ' = G.map ψ := (cancel_epi _).1 ((nat h₀ p₀ h).symm.trans
    ((congrArg (G.map · ≫ _) hS.symm).trans (nat h₀ p₀ hψ)))
  exact (cancel_mono _).1 ((nat h₁ p₁ hψ).trans
    ((congrArg (_ ≫ ·) h'.symm).trans (nat h₁ p₁ h).symm))

end CategoryTheory.Functor
