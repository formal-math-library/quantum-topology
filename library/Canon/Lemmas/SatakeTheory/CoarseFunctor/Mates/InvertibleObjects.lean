import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Automorphisms at invertible objects

Let `q : T ⥤ E` be a monoidal functor and `Z` an invertible object of `T`.  An automorphism of
`q Z ⊗ K` is the value at `Z` of one of the functor `q - ⊗ K`.

## Main results

* `SatakeTheory.CoarseFunctor.exists_iso_app_eq`
-/

open CategoryTheory MonoidalCategory Functor

namespace SatakeTheory.CoarseFunctor

/-- **Automorphisms at an invertible object extend** to the functor of tensor products. -/
theorem exists_iso_app_eq {T E : Type*} [Category* T] [MonoidalCategory T] [Category* E]
    [MonoidalCategory E] (q : T ⥤ E) [q.Monoidal] (K : E) {Z Z' : T} (i : Z ⊗ Z' ≅ 𝟙_ T)
    (i' : Z' ⊗ Z ≅ 𝟙_ T) (w : q.obj Z ⊗ K ≅ q.obj Z ⊗ K) :
    ∃ ω : q ⋙ tensorRight K ≅ q ⋙ tensorRight K, ω.hom.app Z = w.hom := by
  let e : T ≌ T := .mk (tensorRight Z) (tensorRight Z')
    ((rightUnitorNatIso T).symm ≪≫ (tensoringRight T).mapIso i.symm ≪≫ tensorRightTensor Z Z')
    ((tensorRightTensor Z' Z).symm ≪≫ (tensoringRight T).mapIso i' ≪≫ rightUnitorNatIso T)
  let β : tensorRight Z ⋙ q ⋙ tensorRight K ≅ q ⋙ tensorRight (q.obj Z ⊗ K) :=
    isoWhiskerRight (Monoidal.commTensorRight q Z).symm (tensorRight K) ≪≫
      isoWhiskerLeft q (tensorRightTensor (q.obj Z) K).symm
  let α := β ≪≫ isoWhiskerLeft q ((tensoringRight E).mapIso w) ≪≫ β.symm
  let ω : q ⋙ tensorRight K ≅ q ⋙ tensorRight K := e.symm.congrLeft.functor.preimageIso α
  have h : ω.hom.app (𝟙_ T ⊗ Z) = α.hom.app (𝟙_ T) :=
    congr_app (e.symm.congrLeft.functor.map_preimage α.hom) (𝟙_ T)
  have hn := ω.hom.naturality (λ_ Z).hom
  rw [h] at hn
  refine ⟨ω, (cancel_epi ((q ⋙ tensorRight K).map (λ_ Z).hom)).1 (hn.trans ?_)⟩
  have hu : q.map (λ_ Z).hom ▷ K = OplaxMonoidal.δ q (𝟙_ T) Z ▷ K ≫
      (α_ (q.obj (𝟙_ T)) (q.obj Z) K).hom ≫ OplaxMonoidal.η q ▷ (q.obj Z ⊗ K) ≫ (λ_ _).hom := by
    simp only [Monoidal.map_leftUnitor, comp_whiskerRight, whiskerRight_tensor, Category.assoc,
      Iso.hom_inv_id_assoc, leftUnitor_whiskerRight]
  simp [α, β, hu, whisker_exchange_assoc, -whiskerRight_tensor]

end SatakeTheory.CoarseFunctor
