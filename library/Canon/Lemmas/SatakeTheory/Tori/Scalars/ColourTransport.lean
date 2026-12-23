import Canon.Lemmas.SatakeTheory.Tori.Scalars.ReadColours

/-!
# The colours that are read are the transport of all colours

A tuple of base colours that is read in a tuple of colours of Hecke actions is reached from the
tuple of all colours, where the others are forgotten.  The colours that are read of sheaves on
spectral spaces are the transport of all their colours along this map.

## Main results

* `SatakeTheory.IsTransportOf.of_equivalent`: equivalent objects are ends of a transport along an
  identity.
* `SatakeTheory.isTransportOf_readColours`: the colours that are read are the transport of all
  colours.
* `SatakeTheory.IsTransportOf.equivalent_readColours`: they are every such transport, up to natural
  equivalence.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral SSet

noncomputable section

namespace SatakeTheory

/-- Equivalent objects are ends of a transport along an identity. -/
theorem IsTransportOf.of_equivalent {O D : Type u} [Category.{0} O] [Category.{0} D]
    {K Y : SSet.{u}} {q : Y ⟶ nerve O} {F : D ⥤ O} {t : K ⟶ nerve D} {s e : K ⟶ Y}
    (hq : IsCoCartesianFibration q) (hs : s ≫ q = t ≫ nerveMap F)
    (h : AreNaturallyEquivalentOver q s e) : IsTransportOf q (𝟙 F) t s e := by
  obtain ⟨H, ⟨hH, hc⟩, rfl, rfl⟩ :=
    (CatTransfer.areNaturallyEquivalentOver_iff_isVerticalHomotopy hq).1 h
  refine ⟨H, hH.trans ?_, rfl, rfl, hc⟩
  rw [nerveHomotopy_id, whiskerRight_fst_assoc, ← hs]

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) {W : Prestack k}
  {O : Type (u + 1)} [Category.{0} O] {F : O ⥤ ColourReading.{u + 1}}
  {θ : (F ⋙ ColourReading.source) ⋙ ColourReading.self ⟶ F}
  (hθ : ∀ c, (θ.app c).whole = 𝟙 _) {K : SSet.{u + 1}} {t : K ⟶ nerve O}
  {r : K ⟶ pullback (nerveMap ColourReading.source.{u + 1}) (spectralFamily.proj X W)}
  (hr : r ≫ pullback.fst _ _ = t ≫ nerveMap F)

include hθ hr

/-- **The colours that are read are the transport of all colours**, all of which are read. -/
theorem isTransportOf_readColours :
    IsTransportOf (representationFamily.proj X W) (Functor.whiskerRight θ ColourReading.target) t
      (((r ≫ pullback.snd _ _) ≫ allColours X W) ≫ readColours x₀ W) (r ≫ readColours x₀ W) := by
  have hq := LanglandsTheory.SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have := hq.1
  have hw : Functor.whiskerRight θ ColourReading.source = 𝟙 (F ⋙ ColourReading.source) :=
    NatTrans.ext (funext hθ)
  have hs : (r ≫ pullback.snd _ _) ≫ spectralFamily.proj X W =
      t ≫ nerveMap (F ⋙ ColourReading.source) := by
    rw [Category.assoc, ← pullback.condition, reassoc_of% hr]
    rfl
  have e : ((r ≫ pullback.snd _ _) ≫ allColours X W) ≫ pullback.snd _ _ =
      r ≫ pullback.snd _ _ := by
    rw [Category.assoc, allColours, pullback.lift_snd, Category.comp_id]
  have h : IsTransportOf (pullback.fst (nerveMap ColourReading.source.{u + 1})
      (spectralFamily.proj X W)) θ t ((r ≫ pullback.snd _ _) ≫ allColours X W) r := by
    refine .of_isPullback (IsPullback.of_hasPullback _ _).flip ?_ ?_ hr
    · rw [e]
      exact hw ▸ .of_equivalent hq hs (CatTransfer.areNaturallyEquivalentOver_rfl _)
    · rw [Category.assoc, allColours, pullback.lift_fst, ← Category.assoc, hs]
      rfl
  exact h.comp_right (readColours_proj x₀ W) fun _ => isCoCartesianEdge_readColours x₀

/-- **Every transport of the colours that are kept** is that of the colours that are read, up to
natural equivalence over the operators. -/
theorem IsTransportOf.equivalent_readColours {e : K ⟶ representationFamily X W}
    (he : IsTransportOf (representationFamily.proj X W)
      (Functor.whiskerRight θ ColourReading.target) t
        ((r ≫ pullback.snd _ _) ≫ spectralFamily.keepColours X W) e) :
    AreNaturallyEquivalentOver (representationFamily.proj X W) e (r ≫ readColours x₀ W) := by
  have hq := isCoCartesianFibration_representationFamily X W
  refine he.equivalent hq (isTransportOf_readColours x₀ hθ hr)
    (CatTransfer.areNaturallyEquivalentOver_symm hq ?_)
  rw [Category.assoc (r ≫ _)]
  exact CatTransfer.areNaturallyEquivalentOver_comp_left _
    (areNaturallyEquivalentOver_allColours x₀ W)

end SatakeTheory
