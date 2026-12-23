import Canon.Lemmas.SatakeTheory.Tori.Orbit.Transport
import Canon.Lemmas.SatakeTheory.Tori.Scalars.AddLabel
import Canon.Lemmas.SatakeTheory.Tori.Scalars.RationalPoint
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadSelf

/-!
# Sheaves with an added label at a rational point

Sheaves on the spectral spaces of an operator without scalars pull back along the projection that
forgets an added label of the module.  Their restriction to a rational point at this label gives
them back.

## Main results

* `SatakeTheory.IsTransportOf.of_isPullback`: transports in a base change.
* `SatakeTheory.exists_transport_atRationalPoint`: adding a label and putting it at a rational point
  does nothing.
-/

universe u

open CategoryTheory SSet Simplicial Opposite MonoidalCategory CartesianMonoidalCategory InfinityCat
  Limits AlgebraicGeometry DerivedGeometry LanglandsStatement

noncomputable section

namespace SatakeTheory

section Transport

variable {O O' D : Type u} [Category.{0} O] [Category.{0} O'] [Category.{0} D]
  {K Y Y' : SSet.{u}} {q : Y ⟶ nerve O} {q' : Y' ⟶ nerve O'} {F G : D ⥤ O'} {α : F ⟶ G}
  {t : K ⟶ nerve D} {s e : K ⟶ Y'} {A : O' ⥤ O} {a : Y' ⟶ Y}

/-- **Transports in a base change** are those whose values are transports. -/
theorem IsTransportOf.of_isPullback (sq : IsPullback a q' q (nerveMap A))
    (h : IsTransportOf q (Functor.whiskerRight α A) t (s ≫ a) (e ≫ a))
    (hs : s ≫ q' = t ≫ nerveMap F) (he : e ≫ q' = t ≫ nerveMap G) : IsTransportOf q' α t s e := by
  obtain ⟨H, hH, hs', he', hc⟩ := h
  have hw : H ≫ q = (t ▷ Δ[1] ≫ nerveHomotopy α) ≫ nerveMap A := by
    rw [hH, Category.assoc, nerveHomotopy_comp_nerveMap_eq_whiskerRight]
  refine ⟨sq.lift H _ hw, sq.lift_snd _ _ _, sq.hom_ext ?_ ?_, sq.hom_ext ?_ ?_, fun k => ?_⟩
  · rw [Category.assoc, sq.lift_fst, hs']
  · rw [Category.assoc, sq.lift_snd, ι₀_comp_assoc, ι₀_nerveHomotopy, hs]
  · rw [Category.assoc, sq.lift_fst, he']
  · rw [Category.assoc, sq.lift_snd, ι₁_comp_assoc, ι₁_nerveHomotopy, he]
  · refine .of_isPullback sq ?_
    rw [← SSet.yonedaEquiv_comp, Category.assoc, sq.lift_fst]
    exact hc k

/-- **Transport along an identity does nothing.** -/
theorem IsTransportOf.equivalent_of_id {F : D ⥤ O} {s e : K ⟶ Y} (hq : IsCoCartesianFibration q)
    (h : IsTransportOf q (𝟙 F) t s e) : AreNaturallyEquivalentOver q s e := by
  obtain ⟨H, hH, rfl, rfl, hc⟩ := h
  refine (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).2
    ⟨H, ⟨?_, hc⟩, rfl, rfl⟩
  rw [Category.assoc, hH, nerveHomotopy_id, whiskerRight_fst_assoc]
  rfl

end Transport

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k} {B' B₁ : SSet.{u + 1}}
  {a' : B' ⟶ spectralFamily X W} {qB : B' ⟶ nerve PlainOperator.{u + 1}} {b' : B₁ ⟶ B'}
  {q₁ : B₁ ⟶ nerve HeckeActionOperad.{u + 1}}
  (sB : IsPullback a' qB (spectralFamily.proj X W) (nerveMap PlainOperator.toHecke))
  (s₁ : IsPullback b' q₁ qB (nerveMap scalarsAsColours))

/-- **Adding a label and putting it at a rational point does nothing.** -/
theorem exists_transport_atRationalPoint : ∃ T : B' ⟶ B₁,
    T ≫ q₁ = qB ≫ nerveMap PlainOperator.toHecke ∧
      IsTransportOf qB addLabel qB (𝟙 B') (T ≫ b') ∧
      AreNaturallyEquivalentOver (spectralFamily.proj X W)
        (T ≫ atRationalPoint x₀ sB.w s₁.w) a' := by
  have hq := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hqB : IsCoCartesianFibration qB := .of_isPullback sB hq
  obtain ⟨e, he⟩ := exists_isTransportOf hqB addLabel (𝟙 B') qB
    ((Category.id_comp _).trans (Category.comp_id _).symm)
  let T := s₁.lift e (qB ≫ nerveMap PlainOperator.toHecke)  he.comp_eq
  have hT : T ≫ b' = e := s₁.lift_fst _ _ _
  have hT' : T ≫ q₁ = qB ≫ nerveMap PlainOperator.toHecke := s₁.lift_snd _ _ _
  refine ⟨T, hT', hT ▸ he, ?_⟩
  have h₁ : IsTransportOf (spectralFamily.proj X W)
      (Functor.whiskerRight addLabel PlainOperator.toHecke) qB (𝟙 B' ≫ a') (e ≫ a') :=
    he.comp_right sB.w fun _ => hq.isCoCartesianEdge_app_of_isPullback sB
  have h₂ : IsTransportOf (pullback.fst (nerveMap RationalReading.source.{u})
      (spectralFamily.proj X W)) addLabelReading qB (a' ≫ readInSelf X W)
        (T ≫ toReadings sB.w s₁.w) := by
    have e₁ : (a' ≫ readInSelf X W) ≫ pullback.snd _ _ = 𝟙 B' ≫ a' := by
      rw [Category.assoc, readInSelf, pullback.lift_snd, Category.comp_id, Category.id_comp]
    have e₂ : (T ≫ toReadings sB.w s₁.w) ≫ pullback.snd _ _ = e ≫ a' := by
      rw [Category.assoc, toReadings, pullback.lift_snd, reassoc_of% hT]
    refine .of_isPullback (IsPullback.of_hasPullback _ _).flip ?_ ?_ ?_
    · rw [e₁, e₂]
      exact h₁
    · rw [Category.assoc, readInSelf, pullback.lift_fst, reassoc_of% sB.w]
      rfl
    · rw [Category.assoc, toReadings, pullback.lift_fst, reassoc_of% hT']
      rfl
  have h₃ := h₂.comp_right (readSheaves_proj x₀ W) fun _ => isCoCartesianEdge_readSheaves x₀
  have h₄ : AreNaturallyEquivalentOver (spectralFamily.proj X W)
      ((a' ≫ readInSelf X W) ≫ readSheaves x₀ W) ((T ≫ toReadings sB.w s₁.w) ≫ readSheaves x₀ W) :=
    IsTransportOf.equivalent_of_id (F := PlainOperator.toHecke) hq h₃
  have h₅ := CatTransfer.areNaturallyEquivalentOver_comp_left a'
    (areNaturallyEquivalentOver_readSelf x₀ W)
  rw [Category.assoc, Category.assoc] at h₄
  rw [Category.comp_id] at h₅
  exact CatTransfer.areNaturallyEquivalentOver_trans hq
    (CatTransfer.areNaturallyEquivalentOver_symm hq h₄) h₅

end SatakeTheory
