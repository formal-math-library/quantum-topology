import Canon.Lemmas.SatakeTheory.HeckeSlices.Proofs.ModificationClass

/-!
# Frames of modifications with constant class
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.SchemeTorsor ClassicalLanglands LanglandsStatement SatakeTheory.CoarseFunctor
open scoped MonObj

namespace SatakeTheory.HeckeSlices

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]

/-- Torsors on discs whose classes correspond have corresponding frames. -/
theorem exists_frame_of_map_onDisc {Y Y' : Over (Spec (CommRingCat.of k))} {A B : CommAlgCat.{u} k}
    {g : A ⟶ B} {Q : SchemeTorsor (hopfGroup k H) Y} {Q' : SchemeTorsor (hopfGroup k H) Y'}
    {d : discOver k A ⟶ Y} {d' : discOver k B ⟶ Y'} {t : puncturedDiscOver k A ⟶ Q.tot}
    {t' : puncturedDiscOver k B ⟶ Q'.tot} (ht : t ≫ Q.proj = puncturedDiscInclusion k A ≫ d)
    (ht' : t' ≫ Q'.proj = puncturedDiscInclusion k B ≫ d')
    (h : (torsorGrassmannian (hopfGroup k H)).map g (onDisc Q d t ht).toClass =
      (onDisc Q' d' t' ht').toClass) {ν : discOver k A ⟶ Q.tot} (hν : ν ≫ Q.proj = d)
    {c : puncturedDiscOver k A ⟶ hopfGroup k H}
    (hc : lift (puncturedDiscInclusion k A ≫ ν) c ≫ Q.act = t) :
    ∃ ν' : discOver k B ⟶ Q'.tot, ν' ≫ Q'.proj = d' ∧
      lift (puncturedDiscInclusion k B ≫ ν') (puncturedDiscOverMap g ≫ c) ≫ Q'.act = t' := by
  obtain ⟨m, hm⟩ := exists_mapOver_of_map_onDisc ht ht' h
  let ν₀ : discOver k B ⟶ (Q'.pullback d').tot := m.isPullback.lift (discOverMap g ≫ ν) (𝟙 _)
    (by rw [Category.assoc, hν, Category.id_comp])
  have h₁ : ν₀ ≫ m.hom = discOverMap g ≫ ν := IsPullback.lift_fst _ _ _ _
  have h₂ : ν₀ ≫ (Q'.pullback d').proj = 𝟙 _ := IsPullback.lift_snd _ _ _ _
  have h₃ : lift (puncturedDiscInclusion k B ≫ ν₀) (puncturedDiscOverMap g ≫ c) ≫
      (Q'.pullback d').act = (onDisc Q' d' t' ht').triv := by
    refine m.isPullback.hom_ext ?_ ?_
    · rw [hm, act_lift_mapOver, Category.assoc, h₁, ← hc, ← Category.assoc,
        ← puncturedDiscOverMap_comp, comp_lift_assoc, Category.assoc]
    · rw [act_lift_proj, Category.assoc, h₂, Category.comp_id]
      exact (TrivialisedTorsor.triv_proj _).symm
  refine ⟨ν₀ ≫ Q'.pullbackFst d', ?_, ?_⟩
  · rw [Category.assoc, (Q'.isPullback_pullbackFst d').w, ← Category.assoc, h₂, Category.id_comp]
  · have h₄ : (onDisc Q' d' t' ht').triv ≫ Q'.pullbackFst d' = t' := IsPullback.lift_fst _ _ _ _
    rw [← h₄, ← h₃]
    refine Eq.trans ?_ (act_lift_mapOver (MapOver.ofPullback Q' d') _ _).symm
    rw [Category.assoc]
    rfl

end SatakeTheory.HeckeSlices

end
