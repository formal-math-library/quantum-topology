import Canon.Lemmas.CategoryTheory.Triangulated.IdempotentSplitting
import Canon.Lemmas.LanglandsStatement.Whittaker.GerbeStable
import Canon.Lemmas.MainEquivalence.Top.StableSubcategory
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Joint.Proofs.Main
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CompactObjects
import Canon.Lemmas.SatakeTheory.MainEquivalence.Proofs.OfCompactObjects

/-!
# The Langlands equivalence from the Langlands functor on compact objects

A functor that preserves small colimits restricts to an equivalence between the compact objects and
a full subcategory as soon as it is fully faithful on them and reaches that subcategory up to
retracts.  So a Langlands functor that does this for the coherent sheaves with nilpotent singular
support gives an equivalence between half-twisted crystals and ind-coherent sheaves.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, Section 1.6.

## Main results

* `SatakeTheory.MainEquivalence.exists_isEquivalence_compactObjects`
* `SatakeTheory.MainEquivalence.exists_langlandsEquivalence`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite SSet InfinityCat DerivedGeometry
  LanglandsStatement LanglandsTheory ClassicalLanglands Triangulated.CompactThick
open scoped Cardinal

noncomputable section

namespace SatakeTheory.MainEquivalence

/-- A functor that is bijective on the endomorphisms of `X` reaches the retracts of its value. -/
theorem exists_retract_iso {C D : Type*} [Category* C] [Category* D] [IsIdempotentComplete C]
    (F : C ⥤ D) {X : C} (hF : Function.Bijective (F.map : (X ⟶ X) → _)) {M : D}
    (r : Retract M (F.obj X)) : ∃ (Y : C) (_ : Retract Y X), Nonempty (F.obj Y ≅ M) := by
  obtain ⟨e, he⟩ := hF.2 (r.r ≫ r.i)
  obtain ⟨Y, i, p, hip, hpi⟩ := IsIdempotentComplete.idempotents_split X e (hF.1 (by simp [he]))
  refine ⟨Y, ⟨i, p, hip⟩, ⟨⟨F.map i ≫ r.r, r.i ≫ F.map p, ?_, ?_⟩⟩⟩
  · rw [Category.assoc, ← Category.assoc r.r, ← he, ← F.map_comp, ← F.map_comp, ← hpi]
    simp [hip]
  · rw [Category.assoc, ← Category.assoc (F.map p), ← F.map_comp, hpi, he]
    simp

/-- A functor that preserves small colimits restricts to an equivalence between the compact objects
and a full subcategory `R` as soon as it sends compact objects to `R`, is bijective on maps between
compact objects, and each object of `R` is a retract of the value of a compact object. -/
theorem exists_isEquivalence_compactObjects {C D : SSet.{u + 1}} {hC : IsStableCategory C}
    {hD : IsStableCategory D} (hCc : SSet.IsCocomplete.{u} C) {c : C ⟶ D}
    (hc : SSet.PreservesSmallColimits.{u} c) {R : Set (D _⦋0⦌)}
    (h₁ : ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x → c.app _ x ∈ R)
    (h₂ : ∀ x y : C _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x → SSet.IsCardinalCompact.{u} ℵ₀ y →
      Function.Bijective ((StableHomotopy.map hC hD c).map :
        ((hoObj x : StableHomotopy hC) ⟶ hoObj y) → _))
    (h₃ : ∀ r ∈ R, ∃ x, SSet.IsCardinalCompact.{u} ℵ₀ x ∧
      Nonempty (Retract (hoObj r : StableHomotopy hD) (hoObj (c.app _ x)))) :
    ∃ f : (InfinityCat.fullSubcomplex C {x | SSet.IsCardinalCompact.{u} ℵ₀ x} : SSet.{u + 1}) ⟶
        (InfinityCat.fullSubcomplex D R : SSet.{u + 1}),
      f ≫ (InfinityCat.fullSubcomplex D R).ι =
          (InfinityCat.fullSubcomplex C {x | SSet.IsCardinalCompact.{u} ℵ₀ x}).ι ≫ c ∧
        InfinityCat.IsEquivalence f := by
  have := hC.quasicategory
  have := hD.quasicategory
  have := FurtherTheory.StableHomotopy.hasCoproducts (hC := hC) hCc
  refine StableHomotopy.exists_isEquivalence_fullSubcomplex
    (factorsFiniteSums.{u} (StableHomotopy hC))
    ((isRightExact_iff_isColimitCocone _).2 fun K _ h x hh =>
      (preservesSmallColimits_iff _).1 hc K (fun _ => inferInstance) h x hh)
    (fun x => StableHomotopy.isCardinalCompact_iff hCc x) h₁
    (fun x hx y hy => h₂ x y hx hy) fun r hr => ?_
  obtain ⟨x, hx, ⟨i⟩⟩ := h₃ r hr
  have : Limits.HasCoproductsOfShape ℕ (StableHomotopy hC) :=
    Limits.hasColimitsOfShape_of_equivalence (Discrete.equivalence Equiv.ulift.{u})
  have := Triangulated.IdempotentSplitting.isIdempotentComplete_of_hasCoproducts
    (C := StableHomotopy hC)
  obtain ⟨y, j, e⟩ := exists_retract_iso (StableHomotopy.map hC hD c) (h₂ x x hx hx) i
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
  exact ⟨y, isCardinalCompact_of_retract j hx, e⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {Hd : Type u} [CommRing Hd] [HopfAlgebra k Hd] {BG : Prestack k}
  {η : classifyingPoints k Hd ⟶ BG.obj} {L : StackLine (bunStack X (hopfGroup k H))}

/-- **The geometric Langlands equivalence from compact objects.**  Let the Langlands functor `c`
send compact half-twisted crystals to coherent sheaves with nilpotent singular support and be
bijective on maps between compact crystals, and let each such sheaf be a retract of the value of a
compact crystal.  Then `c` lifts to an equivalence with ind-coherent sheaves. -/
theorem exists_langlandsEquivalence [ConnectedSpace (PrimeSpectrum H)]
    [ConnectedSpace (PrimeSpectrum Hd)] (hG : HopfAlgebra.IsReductive k H)
    (hGd : HopfAlgebra.IsReductive k Hd) (hη : IsClassifyingStack k Hd η) (hL : IsDetLine L)
    {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
    {coeff : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (Prestack.point k)}
    {c : (halfTwisted L : SSet.{u + 1}) ⟶ Prestack.QCoh (localSystems X BG)}
    (hc : SSet.PreservesSmallColimits.{u} c) (hcL : HasLanglandsLaws η S coeff c)
    (h₁ : ∀ x, SSet.IsCardinalCompact.{u} ℵ₀ x →
      c.app _ x ∈ (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η)).obj _)
    (h₂ : ∀ x y : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x →
      SSet.IsCardinalCompact.{u} ℵ₀ y → Function.Bijective
        ((StableHomotopy.map (isStableCategory_halfTwisted L) (Prestack.isStableCategory_qcoh _)
          c).map : (hoObj x ⟶ hoObj y) → _))
    (h₃ : ∀ M ∈ (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η)).obj _,
      ∃ x, SSet.IsCardinalCompact.{u} ℵ₀ x ∧ Nonempty (Retract
        (hoObj M : StableHomotopy (Prestack.isStableCategory_qcoh _)) (hoObj (c.app _ x)))) :
    ∃ (I : SSet.{u + 1})
      (j : (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η) :
        SSet.{u + 1}) ⟶ I)
      (Ψ : I ⟶ Prestack.QCoh (localSystems X BG)) (E : (halfTwisted L : SSet.{u + 1}) ⟶ I),
      IsIndCompletion.{u} j ∧ SSet.PreservesSmallColimits.{u} Ψ ∧
        AreEquivalentFunctors (j ≫ Ψ)
          (Prestack.supportedCoherent (localSystems X BG) (nilpotentSupport X Hd η)).ι ∧
        InfinityCat.IsEquivalence E ∧ HasLanglandsLaws η S coeff (E ≫ Ψ :) := by
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨f, hf, hfe⟩ := exists_isEquivalence_compactObjects
    (hC := isStableCategory_halfTwisted L) (hD := Prestack.isStableCategory_qcoh _)
    (isCocomplete_halfTwisted L) hc (fun x hx => (vertex_mem_fullSubcomplex_iff _).1 (h₁ x hx)) h₂
    fun M hM => h₃ M ((vertex_mem_fullSubcomplex_iff _).2 hM)
  have := (SpectralFibration.isCoCartesianFibration_spectralFamily X BG).1
  exact exists_langlandsEquivalence_of_compactObjects
    (LanglandsSpectral.isArtinStack_localSystems X hGd BG η hη)
    (LanglandsSpectral.isQuasiSmoothStack_and_atlas_localSystems X hGd BG η hη).1.2.1
    (nilpotentSupport X Hd η) (quasicategory_fibre _ _)
    (CoarseFunctor.Joint.isCompactlyGenerated_halfTwisted hG L hL) hc hcL (fun _ => Iff.rfl) hf hfe

end SatakeTheory.MainEquivalence

end
