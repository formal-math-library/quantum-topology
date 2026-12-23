import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.Descent

/-!
# Descent of isomorphisms of crystals

Let elements of a functor of sets on the points of a prestack in groupoids exist smooth locally.  An
isomorphism between the pullbacks of two crystals to the elements whose pullbacks to pairs agree
comes from an isomorphism of the crystals, if mapping spaces over families of elements are discrete.

## Main results

* `SatakeTheory.nonempty_iso_of_elements`.
-/

universe u

open CategoryTheory SSet Simplicial Opposite InfinityCat
open DerivedGeometry DerivedGeometry.ClassicalPrestack

noncomputable section

namespace SatakeTheory

/-- The inverses of isomorphisms that are one arrow are one arrow. -/
theorem arrowMk_inv_eq {C : Type*} [Category* C] {X Y X' Y' : C} {a : X ≅ Y} {b : X' ≅ Y'}
    (h : Arrow.mk a.hom = Arrow.mk b.hom) : Arrow.mk a.inv = Arrow.mk b.inv := by
  obtain rfl : X = X' := congrArg Comma.left h
  obtain rfl : Y = Y' := congrArg Comma.right h
  rw [Iso.ext (Arrow.mk_injective _ _ h)]

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k} (F : P.obj ⥤ Type u)

/-- **Isomorphisms of crystals descend along elements that exist smooth locally**, when the mapping
spaces over families of elements are discrete. -/
theorem nonempty_iso_of_elements
    (hF : ∀ x : P.obj, IsReduced (P.p.obj x) → ∀ p : PrimeSpectrum (P.p.obj x),
      ∃ (y : P.obj) (m : x ⟶ y), Nonempty (F.obj y) ∧ (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom))
    {M N : (Prestack.QCoh (deRham P) : SSet.{u + 1}) _⦋0⦌}
    (hfill : ∀ A ∈ ({M, N} : Set _), ∀ B ∈ ({M, N} : Set _), ∀ (m n : ℕ)
      (β : (∂Δ[n + 2] : SSet.{u + 1}) ⟶ SSet.mapSpace _
        ((dmodPullback (elementsProj P (families F (Fin (m + 1))))).app _ A)
        ((dmodPullback (elementsProj P (families F (Fin (m + 1))))).app _ B)),
        ∃ σ : Δ[n + 2] ⟶ _, ∂Δ[n + 2].ι ≫ σ = β)
    (φ : (hoPullback (elementsProj P F)).obj (hoObj M) ≅
      (hoPullback (elementsProj P F)).obj (hoObj N))
    (hφ : Arrow.mk ((hoPullback (member F (0 : Fin 2))).map φ.hom) =
      Arrow.mk ((hoPullback (member F (1 : Fin 2))).map φ.hom)) :
    Nonempty (hoObj M ≅ hoObj N) := by
  have h := fun A hA B hB => exists_descended_map F hF (M := A) (N := B) (hfill A hA B hB)
  have hM : M ∈ ({M, N} : Set _) := Or.inl rfl
  have hN : N ∈ ({M, N} : Set _) := Or.inr rfl
  obtain ⟨ψ, hψ⟩ := (h M hM N hN).2.2 φ.hom hφ
  obtain ⟨ψ', hψ'⟩ := (h N hN M hM).2.2 φ.inv (arrowMk_inv_eq (a := (hoPullback _).mapIso φ)
    (b := (hoPullback _).mapIso φ) hφ)
  refine ⟨⟨ψ, ψ', (h M hM M hM).2.1 ?_, (h N hN N hN).2.1 ?_⟩⟩
  · rw [Functor.map_comp, hψ, hψ', φ.hom_inv_id]
    exact ((hoPullback _).map_id _).symm
  · rw [Functor.map_comp, hψ, hψ', φ.inv_hom_id]
    exact ((hoPullback _).map_id _).symm

end SatakeTheory
