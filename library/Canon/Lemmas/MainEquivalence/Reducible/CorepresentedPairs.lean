import Canon.Lemmas.MainEquivalence.Reducible.DualPairs
import Mathlib.CategoryTheory.Yoneda

/-!
# Dual pairs from corepresented functors

Let `G` and `G'` be functors to sets that are corepresented by `F` and `Y`.  If `G` is the composite
of `P` and `G'` on a class of objects, then `F` and `Y` are a dual pair for this class.

## Main result

* `SatakeTheory.MainEquivalence.exists_isDualPair_of_corepresentableBy`
-/

open CategoryTheory Function Limits

universe w

namespace SatakeTheory.MainEquivalence

/-- Corepresented functors that agree on a class of objects give a **dual pair**. -/
theorem exists_isDualPair_of_corepresentableBy {𝒞 ℰ : Type*} [Category* 𝒞] [Category* ℰ]
    [HasZeroMorphisms ℰ] {𝒪 : ObjectProperty 𝒞} {P : 𝒞 ⥤ ℰ} {F : 𝒞} {Y : ℰ} {G : 𝒞 ⥤ Type w}
    {G' : ℰ ⥤ Type w} (h : G.CorepresentableBy F) (h' : G'.CorepresentableBy Y)
    (i : 𝒪.ι ⋙ G ≅ 𝒪.ι ⋙ P ⋙ G') :
    ∃ c : ∀ {T : 𝒞}, (F ⟶ T) → (Y ⟶ P.obj T), IsDualPair 𝒪 P c := by
  classical
  let d {T : 𝒞} (hT : 𝒪 T) : (F ⟶ T) ≃ (Y ⟶ P.obj T) :=
    h.homEquiv.trans ((i.app ⟨T, hT⟩).toEquiv.trans h'.homEquiv.symm)
  have hd {T : 𝒞} (hT : 𝒪 T) (r : F ⟶ T) :
      h'.homEquiv (d hT r) = i.hom.app ⟨T, hT⟩ (h.homEquiv r) := h'.homEquiv.apply_symm_apply _
  refine ⟨fun {T} r => if hT : 𝒪 T then d hT r else 0, fun {T} hT => ?_,
    fun {T T'} hT hT' r f => ?_⟩
  · simpa only [hT, dite_true] using (d hT).bijective
  · simp only [hT, hT', dite_true]
    refine h'.homEquiv.injective ((hd hT' _).trans ?_)
    rw [h'.homEquiv_comp, hd, h.homEquiv_comp]
    exact ConcreteCategory.congr_hom (i.hom.naturality (X := ⟨T, hT⟩) (Y := ⟨T', hT'⟩)
      (ObjectProperty.homMk f)) (h.homEquiv r)

end SatakeTheory.MainEquivalence
