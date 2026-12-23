import Canon.Lemmas.CategoryTheory.NaturalUniversalArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.VacuumSheaves
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ColourIntegral
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CommutingIntegrals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ExchangedColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.ZeroMaps
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.TensorNilpotence

/-!
# Integrals of colours commute

The value of a colour on a half-twisted crystal is a crystal on bundles with a tuple of points, and
its integral over the points is a half-twisted crystal on bundles.  These integrals commute for any
two colours, naturally in one of them, as the colours act at different labels.  So a map of colours
whose iterates are killed by the action on one half-twisted crystal gives zero maps of the sheaves
over the tuples of points that this crystal defines.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.4–1.6.

## Main results

* `SatakeTheory.CoarseFunctor.IsColourValue.nonempty_iso_integral_comp`: integrals of colours commute.
* `SatakeTheory.CoarseFunctor.IsColourAdjoint.map_iterateMap_colour_eq_zero`: iterates of maps between
  right adjoints of colours give the zero map over the tuples of points.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet ClassicalLanglands
  LanglandsTheory LanglandsSpectral DerivedGeometry.Prestack SatakeTheory.ModuleFibre
  LanglandsStatement.HeckeActionOperad
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {BG : Prestack k} {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  {hS : PreservesValuesAndColimits (representationFamily.proj X BG)
    (automorphicFamily.proj k H X) S}
  {hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ))} {r m : ℕ}
  (hH : HopfAlgebra.IsReductive k H) (hI : IsIdentityOnTuples S) {Hd : Type u} [CommRing Hd]
  [HopfAlgebra k Hd] {η₀ : classifyingPoints k Hd ⟶ BG.obj}
  (hU : IsUnitalAt (satakeFamily.proj hχ S)
    (pullback.snd (globalAutomorphicFamily.keepColours χ hχ) S) (IsTrivialColour X η₀))
  {b : (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} r))}
  (hb : IsColourValue hS hG b)
  {T : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} r))) ⥤
    HoHalfTwisted L ⥤ HoHalfTwisted L}
  {η : StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b ⟶
    T ⋙ (Functor.whiskeringRight _ _ _).obj (hoHalfTwistedFst L _)}
  (hη : ∀ A F, (hoHalfTwistedFst L _).IsUniversalArrowTo ((η.app A).app F))

include hH hI hU hb hη

section

variable {b' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
      (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
  (hb' : IsColourValue hS hG b')
  {Z : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m)))}
  {J : HoHalfTwisted L ⥤ HoHalfTwisted L}
  {ζ : (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
      (isStableCategory_halfTwistedProd L _) b').obj Z ⟶ J ⋙ hoHalfTwistedFst L _}
  (hζ : ∀ F, (hoHalfTwistedFst L _).IsUniversalArrowTo (ζ.app F))

include hb' hζ

/-- **Integrals of values of colours commute**, naturally in one of the colours. -/
theorem IsColourValue.nonempty_iso_integral_comp :
    Nonempty (T ⋙ (Functor.whiskeringRight _ _ _).obj J ≅
      T ⋙ (Functor.whiskeringLeft _ _ _).obj J) := by
  have hL := (leftFibrations_chains (X := X) hH).1
  have hA := Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ
  obtain ⟨Z, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective Z
  let φ : Fin (r + 1) → Fin (r + m + 1 + 1) := leftLabel r m
  let ψ : Fin (m + 1) → Fin (r + m + 1 + 1) := rightLabel r m
  have hl : Sum.elim φ ψ = unionLabels r m := funext fun x => by
    cases x
    · exact (unionLabels_inl r m _).symm
    · exact (unionLabels_inr r m _).symm
  have hl' : Sum.elim ψ φ = unionLabels r m ∘ Sum.swap := hl ▸ (by ext x; cases x <;> rfl)
  obtain ⟨a, ha⟩ := exists_crystalAction hG hL hA ψ (SSet.const Z ≫ fromSpreadSheaves X BG m ≫
    fibreMap S hS.choose _) (labelPullback L φ)
  obtain ⟨a', ha'⟩ := exists_crystalAction hG hL hA φ (fst _ _ ≫ fromSpreadSheaves X BG r ≫
    fibreMap S hS.choose _) (snd (QCoh (spreadPrestack X BG (Labels.{u} r)) : SSet.{u + 1}) _ ≫
      labelPullback L ψ)
  obtain ⟨e₁, e₂, e₃⟩ := hb.exchange hL hA (hb'.isAction Z) ha ha'
  have hQ := isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} r))
  have h := isStableCategory_halfTwisted L
  have hD (n : ℕ) := isStableCategory_halfTwistedProd L (pointsStack X (Labels.{u} n))
  obtain ⟨ζ, hζ⟩ : ∃ ζ : StableHomotopy.map h (hD m) (lift (SSet.const Z) (𝟙 _) ≫ b') ⟶
      J ⋙ hoHalfTwistedFst L _, ∀ F, (hoHalfTwistedFst L _).IsUniversalArrowTo (ζ.app F) :=
    StableHomotopy.map₂_obj b' Z ▸ ⟨ζ, hζ⟩
  obtain ⟨α⟩ := StableHomotopy.nonempty_iso (hC := h) (hD := hD _) e₁
  rw [StableHomotopy.map_comp (hD := hD r), StableHomotopy.map_comp (hD := hD m)] at α
  obtain ⟨α'⟩ := StableHomotopy.nonempty_map₂_iso (hA := hQ) (hC := h) (hD := hD _) e₂
  rw [StableHomotopy.map₂_whiskerLeft (hC := hD m), StableHomotopy.map₂_comp (hD := hD r)] at α'
  obtain ⟨w⟩ := StableHomotopy.nonempty_map₂_iso (hA := hQ) (hC := h) (hD := hD _) e₃
  rw [StableHomotopy.map₂_whiskerLeft (hC := hD m), StableHomotopy.map₂_comp (hD := hD r)] at w
  have i : hoHalfTwistedFst L (pointsStack X (Labels.{u} r)) ⋙
      StableHomotopy.map (hD r) (hD _) (labelPullback L φ) ≅
        hoHalfTwistedFst L _ ⋙ StableHomotopy.map (hD m) (hD _) (labelPullback L ψ) :=
    eqToIso ((StableHomotopy.map_comp _ _).symm.trans ((congrArg (StableHomotopy.map h (hD _))
      ((halfTwistedFst_comp_labelPullback L φ).trans
        (halfTwistedFst_comp_labelPullback L ψ).symm)).trans (StableHomotopy.map_comp _ _)))
  refine Functor.IsUniversalArrowTo.nonempty_iso_comp hη hζ i α α' w (fun hξ =>
    isUniversalArrowTo_map_action hS hH hI hU (hl ▸ (unionLabels r m).bijective) ha
      (hb'.isAction Z) α hξ) fun c N M ξ hξ => ?_
  obtain ⟨C, rfl⟩ := SSet.Truncated.HomotopyCategory.mk_surjective c
  have hC := isAction_comp ha' (lift (SSet.const C) (𝟙 _)) (lift_fst_assoc _ _ _)
    ((lift_snd_assoc _ _ _).trans (Category.id_comp _))
  have key {A : HoHalfTwistedProd L (pointsStack X (Labels.{u} m)) ⥤ _} {B : HoHalfTwisted L ⥤ _}
      (hA : A = StableHomotopy.map (hD m) (hD _) (lift (SSet.const C) (𝟙 _) ≫ a'))
      (hB : B = StableHomotopy.map h (hD r) (lift (SSet.const C) (𝟙 _) ≫ b))
      (β : hoHalfTwistedFst L _ ⋙ A ≅
        B ⋙ StableHomotopy.map (hD r) (hD _) (labelPullback L φ)) :
      (StableHomotopy.map (hD r) (hD _) (labelPullback L φ)).IsUniversalArrowTo
        (A.map ξ ≫ β.hom.app M) := by
    subst hA hB
    exact isUniversalArrowTo_map_action hS hH hI hU (φ := ψ) (ψ := φ)
      (hl' ▸ (unionLabels r m).bijective.comp (Equiv.sumComm _ _).bijective) hC (hb.isAction C) β hξ
  exact key (StableHomotopy.map₂_obj a' C) (StableHomotopy.map₂_obj b C) (α'.app _)

end

variable {R : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} r))) →
    HoHalfTwisted L ⥤ HoHalfTwisted L} (adj : ∀ C, T.obj C ⊣ R C)
  {C C' : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} r)))} (α : C' ⟶ C)

/-- **Integrals of values of colours commute** with the maps between the actions of colours. -/
theorem IsColourValue.commutesWith_unitMap
    {b' : (QCoh (spreadPrestack X BG (Labels.{u} m)) : SSet.{u + 1}) ⊗
        (halfTwisted L : SSet.{u + 1}) ⟶ halfTwistedProd L (pointsStack X (Labels.{u} m))}
    (hb' : IsColourValue hS hG b')
    {Z : StableHomotopy (isStableCategory_qcoh (spreadPrestack X BG (Labels.{u} m)))}
    {J : HoHalfTwisted L ⥤ HoHalfTwisted L}
    {ζ : (StableHomotopy.map₂ (isStableCategory_qcoh _) (isStableCategory_halfTwisted L)
        (isStableCategory_halfTwistedProd L _) b').obj Z ⟶ J ⋙ hoHalfTwistedFst L _}
    (hζ : ∀ F, (hoHalfTwistedFst L _).IsUniversalArrowTo (ζ.app F)) :
    CommutesWith (unitMap adj α) J := by
  obtain ⟨i⟩ := hb.nonempty_iso_integral_comp hH hI hU hη hb' hζ
  exact CommutesWith.of_iso (adj C') (i.inv.app C') (i.app C).symm (i.inv.naturality α)

/-- **Iterates of the maps between right adjoints of colours** give the zero map of sheaves over the
tuples of points if the iterates of the action vanish on `A`. -/
theorem IsColourAdjoint.map_iterateMap_colour_eq_zero {A : (halfTwisted L : SSet.{u + 1}) _⦋0⦌}
    {μ : (halfTwisted L : SSet.{u + 1}) ⟶ QCoh (ranSpread X BG)} (hμ : IsColourAdjoint hS hG A μ)
    {y : HoHalfTwisted L} (hA : hoObj A = y) {n : ℕ} (hy : toIterate (unitMap adj α) y n = 0)
    (m : ℕ) (F : HoHalfTwisted L) :
    (StableHomotopy.map (isStableCategory_qcoh _) (isStableCategory_qcoh _)
      (underlyingPullback (spreadRange X BG (Labels.{u} m)))).map
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (isStableCategory_qcoh _) μ).map
          (iterateMap (conjugateEquiv (adj C) (adj C') (T.map α)) F n)) = 0 := by
  obtain ⟨b', hb'⟩ := exists_isColourValue hS hG (L := L) (leftFibrations_chains (X := X) hH).1
    (Hecke.isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ) m
  obtain ⟨T', η', hT', hη'⟩ := exists_colourIntegral hH hb'
  refine hμ.map_iterateMap_eq_zero hb' (adj C) (adj C')
    (hb.commutesWith_unitMap hH hI hU hη adj α hb (hη C)) hA hy (fun K => ?_) F
  obtain ⟨_, _⟩ := StableHomotopy.exists_isTriangulated_map₂_obj (hA := isStableCategory_qcoh _)
    (hC := isStableCategory_halfTwisted L) (hD := isStableCategory_halfTwisted L) hT' K
  exact ⟨_, inferInstance, (η'.app K).app _, hη' K _,
    hb.commutesWith_unitMap hH hI hU hη adj α hb' (hη' K)⟩

end SatakeTheory.CoarseFunctor
