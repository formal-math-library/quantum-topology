import Canon.Lemmas.LanglandsTheory.Sections.PositionValues

/-!
# Points moved to all operations, for two spaces

Let one space over operations map to another.  Points of the first, moved to the operations under a
given one, are the restriction of points of the second along any monomorphism of parameters that
extends them at the given operation.  The values of a pulled-back section are then the pullbacks of
the values of the section.

## Main results

* `SatakeTheory.exists_underFamily_extending`: compatible points.
* `SatakeTheory.values_comp_map`: values of pulled-back sections.
-/

universe w

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat LanglandsSpectral
open LanglandsTheory.Sections

noncomputable section

namespace SatakeTheory

variable {O : Type w} [Category.{0} O] {π : O ⥤ FinPtd.{w}} {n : ℕ} {σ : ComposableArrows O n}
  {B E W W' K K' : SSet.{w}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ B}
  {ω' : W' ⟶ nerve (Operation π)} {β' : W' ⟶ B} {p : E ⟶ B ⊗ NFin.{w}} {a : K ⟶ B} {a' : K' ⟶ B}
  {ρ : Operation π} {g : W ⟶ W'} {z : K ⟶ K'}

/-- **Points moved to all operations extend** along a monomorphism of parameters. -/
theorem exists_underFamily_extending (hW' : leftFibrations (lift ω' β')) (hgω : g ≫ ω' = ω)
    (hgβ : g ≫ β' = β) (P : UnderFamily ω β a ρ) [Mono z] (hz : z ≫ a' = a) {h : K' ⟶ W'}
    (hω : h ≫ ω' = SSet.const (nerveEquiv.symm ρ)) (hβ : h ≫ β' = a')
    (hh : z ≫ h = P.pointsAt (𝟙 ρ) ≫ g) :
    ∃ P' : UnderFamily ω' β' a' ρ, P.path ≫ g = z ▷ _ ≫ P'.path ∧ P'.pointsAt (𝟙 ρ) = h := by
  let i : (Δ[0] : SSet.{w}) ⟶ nerve (Under ρ) := wholeVertex ρ
  have hi : leftAnodyne i :=
    (congrArg (fun f : (Δ[0] : SSet.{w}) ⟶ nerve (Under ρ) => leftAnodyne f)
      (SSet.yonedaEquiv_symm_zero (nerveEquiv.symm (Under.mk (𝟙 ρ))))).mp
      (sectionArrows.leftAnodyne_vertex_of_isInitial Under.mkIdInitial)
  have hi' : ∀ K : SSet.{w}, i ▷ K ≫ (β_ _ K).hom = snd _ K ≫ lift (𝟙 K) (wholeVertex ρ) :=
    fun K => by
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, braiding_hom_fst, whiskerRight_snd, lift_fst, Category.comp_id]
      · simp only [Category.assoc, braiding_hom_snd, whiskerRight_fst, lift_snd, i]
        exact (SSet.comp_const _ _).trans (SSet.comp_const _ _).symm
  have hu : (snd _ K' ≫ h) ≫ lift ω' β' =
      i ▷ K' ≫ lift (fst _ K' ≫ nerveMap (Under.forget ρ)) (snd _ K' ≫ a') := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, hω, whiskerRight_fst_assoc, i]
      refine (SSet.comp_const _ _).trans (Eq.trans ?_ (congrArg (fst _ _ ≫ ·)
        (SSet.const_comp _ _)).symm)
      exact (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.comp_const _ _).symm
    · simp only [Category.assoc, lift_snd, hβ, whiskerRight_snd_assoc]
  have hv : ((β_ _ K).hom ≫ P.path ≫ g) ≫ lift ω' β' =
      _ ◁ z ≫ lift (fst _ K' ≫ nerveMap (Under.forget ρ)) (snd _ K' ≫ a') := by
    refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
    · simp only [Category.assoc, lift_fst, hgω, P.path_toOperation, braiding_hom_snd_assoc,
        whiskerLeft_fst_assoc]
    · simp only [Category.assoc, lift_snd, hgβ, P.path_base, braiding_hom_fst_assoc,
        whiskerLeft_snd_assoc, hz]
  obtain ⟨L, hL, hLu, hLv⟩ := hW'.exists_lift_pushoutProduct i z (leftAnodyne_pushoutObjObjι' _ hi)
    _ _ _ hu hv (by rw [reassoc_of% hi' K, whiskerLeft_snd_assoc, hh, Category.assoc])
  have hLω := congrArg (· ≫ fst _ _) hL
  have hLβ := congrArg (· ≫ snd _ _) hL
  simp only [Category.assoc, lift_fst, lift_snd] at hLω hLβ
  refine ⟨⟨(β_ K' _).hom ≫ L, ?_, ?_⟩, ?_, ?_⟩
  · rw [Category.assoc, hLω, braiding_hom_fst_assoc]
  · rw [Category.assoc, hLβ, braiding_hom_snd_assoc]
  · rw [BraidedCategory.braiding_naturality_left_assoc, hLv, SymmetricCategory.symmetry_assoc]
  · have e : lift (𝟙 K') (wholeVertex ρ) ≫ (β_ K' _).hom =
        lift (stdSimplex.isTerminalObj₀.from K') (𝟙 K') ≫ i ▷ K' := by
      rw [lift_whiskerRight]
      refine CartesianMonoidalCategory.hom_ext _ _ ?_ ?_
      · simp only [Category.assoc, braiding_hom_fst, lift_snd, lift_fst, i]
        exact (SSet.comp_const _ _).symm
      · simp only [Category.assoc, braiding_hom_snd, lift_fst, lift_snd]
    change lift (𝟙 K') (wholeVertex ρ) ≫ (β_ K' _).hom ≫ L = h
    rw [reassoc_of% e, hLu, lift_snd_assoc, Category.id_comp]

/-- The values of a pulled-back section are the pullbacks of the values of the section. -/
theorem values_comp_map (hgω : g ≫ ω' = ω) (hgβ : g ≫ β' = β) (P : UnderFamily ω β a ρ)
    (P' : UnderFamily ω' β' a' ρ) (hz : z ≫ a' = a) (hP : P.path ≫ g = z ▷ _ ≫ P'.path)
    {s : partPoints ω' σ ⟶ E} (hs : IsCorrespondenceSection ω' β' p σ s) {x : SubOperation π σ}
    (u : ρ ⟶ (SubOperation.toOperation σ).obj x) :
    P.values (hs.comp_map p g hgω hgβ) u = P'.values hs u ⋙ sectionsFunctor p z hz := by
  have hP' : P.partPath u ≫ g = z ▷ nerve (Under x) ≫ P'.partPath u := by
    rw [Category.assoc, hP, whisker_exchange_assoc]
  rw [UnderFamily.values, valuesAlong_map hs (Under.forget x) _
    (by rw [Category.assoc, hgω, P.partPath_toOperation])
    (by rw [Category.assoc, hgβ, P.partPath_base]) g hgω hgβ (P.partPath_toOperation u)
    (P.partPath_base u) rfl]
  exact valuesAlong_whiskerRight hs _ _ _ _ z hz hP'.symm _ _

end SatakeTheory

end
