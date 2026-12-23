import Canon.Lemmas.LanglandsTheory.Family.AdjointPush
import Canon.Lemmas.MainEquivalence.Commutators.Proofs.UnitCommutators
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Proofs.Colimits.SheafSums
import Canon.Lemmas.SatakeTheory.Tori.Scalars.Automorphic.Proofs.FibreColimits
import Canon.Lemmas.SatakeTheory.Unique.KeptValues
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedPowers

/-!
# Joins of Hecke colours are additive

Crystals on the local Hecke spaces are joined by tensor products and pushes, which keep sums.
Half-twisted crystals are closed under joins and sums, so their joins are additive in each colour.

## Main results

* `SatakeTheory.MainEquivalence.MemberJoin.keepsMemberSums_sheafFamily`: sheaves on spaces over the
  operations.
* `SatakeTheory.MainEquivalence.hasAdditiveJoins_automorphicFamily`: Hecke colours.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry Simplicial SSet DerivedGeometry InfinityCat
  LanglandsStatement LanglandsSpectral LanglandsTheory FactorisationOperad
open InfinityCat.SegalFibration (mapHo mapHo_comp_indexFunctor)

noncomputable section

namespace SatakeTheory.MainEquivalence

section Sums

variable {𝒳 : Type*} [Category* 𝒳] {P : 𝒳 ⥤ FactorisationOperad.{u + 1}}
  {Y Z : FactorisationOperad.{u + 1}}

/-- Sums along an arrow are sums at the ends of universal arrows over it. -/
theorem isFiberSum_of_isSumAlong {f : Y ⟶ Z} {Λ : Type*} {F O : Λ → 𝒳} {x o : 𝒳} {i : ∀ l, F l ⟶ x}
    (h : IsSumAlong P f i) {e : ∀ l, F l ⟶ O l} (he : ∀ l, P.IsStronglyCocartesian f (e l))
    {e' : x ⟶ o} (he' : P.IsStronglyCocartesian f e') {κ : ∀ l, O l ⟶ o}
    (hκ : ∀ l, P.IsHomLift (𝟙 Z) (κ l)) (hi : ∀ l, e l ≫ κ l = i l ≫ e') :
    IsFiberSum P Z κ := by
  intro D hD φ hφ
  obtain ⟨ψ, ⟨hψ, hi'⟩, hu⟩ := h hD (fun l => e l ≫ φ l) fun l =>
    isHomLift_comp (he l).toIsHomLift (hφ l) (Category.comp_id f).symm
  obtain ⟨χ, hχ, e₀⟩ := exists_fac he' hψ (Category.comp_id f).symm
  refine ⟨χ, ⟨hχ, fun l => eq_of_fac (he l) (isHomLift_comp (hκ l) hχ (Category.comp_id _).symm)
    (hφ l) ?_⟩, fun χ' ⟨hχ', h'⟩ => eq_of_fac he' hχ' hχ ?_⟩
  · rw [reassoc_of% hi l, e₀, hi']
  · refine (hu _ ⟨isHomLift_comp he'.toIsHomLift hχ' (Category.comp_id f).symm, fun l => ?_⟩).trans
      e₀.symm
    rw [← Category.assoc, ← hi, Category.assoc, h']

namespace MemberJoin

variable {𝒳' : Type*} [Category* 𝒳'] {Q : 𝒳' ⥤ FactorisationOperad.{u + 1}} {I : 𝒳 ⥤ 𝒳'}
  {r : Y ⟶ Z} {b : Fin Y.index.card} {M : ∀ b', b' ≠ b → 𝒳}
  {J J' : P.Fiber (single (Y.colour b))} {O O' : P.Fiber Z}

/-- The image of an object over a tuple. -/
abbrev mapFiber (hI : KeepsOperations P Q I) {Y : FactorisationOperad.{u + 1}} (x : P.Fiber Y) :
    Q.Fiber Y :=
  ⟨I.obj x.1, (Functor.congr_obj hI.comp_eq x.1).trans x.2⟩

/-- The image of a join. -/
@[simps]
def map (E : MemberJoin P r b M J O) (hI : KeepsOperations P Q I) :
    MemberJoin Q r b (fun b' h => I.obj (M b' h)) (mapFiber hI J) (mapFiber hI O) where
  tuple := I.obj E.tuple
  member := I.map E.member
  isStronglyCocartesian_member := hI.keepsAt _ _ _ E.isStronglyCocartesian_member
  others b' h := I.map (E.others b' h)
  isStronglyCocartesian_others b' h := hI.keepsAt _ _ _ (E.isStronglyCocartesian_others b' h)
  arrow := I.map E.arrow
  isStronglyCocartesian_arrow := hI.keepsAt _ _ _ E.isStronglyCocartesian_arrow

/-- The image of a map of joins. -/
theorem IsMap.map (hI : KeepsOperations P Q I) {E : MemberJoin P r b M J O}
    {E' : MemberJoin P r b M J' O'} {g : J ⟶ J'} {f : O ⟶ O'} (h : E.IsMap E' g f) :
    (E.map hI).IsMap (E'.map hI) ⟨I.map g.1, hI.isHomLift g.2⟩ ⟨I.map f.1, hI.isHomLift f.2⟩ := by
  obtain ⟨u, ⟨hu, h₁, h₂⟩, e⟩ := h
  exact ⟨I.map u, ⟨hI.isHomLift hu, (I.map_comp _ _).symm.trans ((congrArg I.map h₁).trans
    (I.map_comp _ _)), fun b' h => (I.map_comp _ _).symm.trans (congrArg I.map (h₂ b' h))⟩,
      (I.map_comp _ _).symm.trans ((congrArg I.map e).trans (I.map_comp _ _))⟩

/-- **Joins in a full subcategory that is closed under joins** keep sums, if all joins do. -/
theorem KeepsMemberSums.of_full [I.Full] [I.Faithful] (hI : KeepsOperations P Q I)
    (hs : ∀ {Λ : Type} [Finite Λ] {x : Λ → 𝒳} {y : 𝒳} (i : ∀ l, x l ⟶ y),
      P.obj y = single (Y.colour b) → (∀ l, P.IsHomLift (𝟙 (single (Y.colour b))) (i l)) →
        IsFiberSum P (single (Y.colour b)) i →
          IsFiberSum Q (single (Y.colour b)) fun l => I.map (i l))
    (h : KeepsMemberSums Q r b) : KeepsMemberSums P r b := by
  intro M Λ _ J J' O O' E E' g f hf hg D hD φ hφ
  obtain ⟨ψ, ⟨hψ, h₁⟩, hu⟩ := h (fun l => (E l).map hI) (E'.map hI) _ _ (fun l => (hf l).map hI)
    (hs _ J'.2 (fun l => (g l).2) hg) ((Functor.congr_obj hI.comp_eq D).trans hD)
    (fun l => I.map (φ l)) fun l => hI.isHomLift (hφ l)
  obtain ⟨ψ, rfl⟩ := I.map_surjective ψ
  exact ⟨ψ, ⟨isHomLift_of_map hI.comp_eq hψ, fun l => I.map_injective ((I.map_comp _ _).trans
    (h₁ l))⟩, fun ψ' ⟨hψ', h'⟩ => I.map_injective (hu _ ⟨hI.isHomLift hψ', fun l =>
      (I.map_comp _ _).symm.trans (congrArg I.map (h' l))⟩)⟩

/-- **Joins of sheaves keep sums** in each member. -/
theorem keepsMemberSums_sheafFamily {k : Type u} [Field k] [CharZero k] {V : SSet.{u + 1}}
    {ω : V ⟶ nerve FactorisationOperation.{u + 1}} {a : V ⟶ animatedAlgebras k}
    (h : HasSheafTuples ω a) (hM : ∀ {Y Z : FactorisationOperad.{u + 1}} (f : Y ⟶ Z) c,
      HasAdjointablePush h.leftFibrations (toOutputPosition (π := toFinPtd) f c))
    {c : FactorisationColour.{u + 1}} {r : Y ⟶ single c} {b : Fin Y.index.card}
    (hb : r.index b ≠ none) : KeepsMemberSums (indexFunctor (sheafFamily.proj ω a)) r b := by
  intro M Λ _ J J' O O' E E' g f hf hg
  choose u hu e using hf
  refine isFiberSum_of_isSumAlong (h.isSumAlong hb (hM r) E'.obj_tuple (fun l => (hu l).1)
    (IsSumAlong.of_isStronglyCocartesian (isSumAlong_id_iff.2 hg) (fun l => (g l).2)
      E'.isStronglyCocartesian_member (fun l => (E l).isStronglyCocartesian_member)
        fun l => (hu l).2.1) fun b' hb' => ⟨_, E'.others b' hb',
          E'.isStronglyCocartesian_others b' hb', fun l => ?_⟩)
    (fun l => (E l).isStronglyCocartesian_arrow) E'.isStronglyCocartesian_arrow (fun l => (f l).2) e
  rw [(hu l).2.2 b' hb']
  exact (E l).isStronglyCocartesian_others b' hb'

end MemberJoin

end Sums

/-- **Functors that preserve values** keep operations of objects. -/
theorem keepsOperations_of_preservesValuesAndColimits {A B : SSet.{u + 1}} [Quasicategory A]
    [Quasicategory B] {p : A ⟶ nerve FactorisationOperad.{u + 1}}
    {q : B ⟶ nerve FactorisationOperad.{u + 1}} (hp : IsCoCartesianFibration p)
    (hq : IsCoCartesianFibration q) {S : A ⟶ B} (hS : PreservesValuesAndColimits p q S) :
    KeepsOperations (indexFunctor p) (indexFunctor q) (mapHo S) where
  comp_eq := (mapHo_comp_indexFunctor _ _).trans (congrArg indexFunctor hS.choose)
  keepsAt := keepsAt_of_preservesValuesAndColimits hp hq hS

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Joins of Hecke colours are additive** in each of them. -/
theorem hasAdditiveJoins_automorphicFamily (hH : HopfAlgebra.IsReductive k H) :
    HasAdditiveJoins (indexFunctor (automorphicFamily.proj k H X)) := by
  intro r s n φ ψ h b
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have hc := isPushforwardClosed_isHalfTwisted (X := X) hH
  have hA : IsCoCartesianFibration (automorphicFamily.proj k H X) :=
    isCoCartesianFibration_fullSubfamily hq hc
  have := hq.1
  have := hA.1
  have := quasicategory_localHeckeSheaves (X := X) hH
  have := quasicategory_of_innerFibration (automorphicFamily.proj k H X)
  obtain ⟨hι, hι'⟩ := OneLabel.full_faithful_fullSubcomplex_ι
    {x : (localHeckeSheaves k H X) _⦋0⦌ | IsHalfTwisted x}
  have hΦ : PreservesValuesAndColimits (automorphicFamily.proj k H X) (sheafFamily.proj _ _)
      (automorphicFamily k H X).ι :=
    ⟨rfl, fun e he => (isCoCartesianEdge_iff_isLocallyCoCartesianEdge hq _).1
      (isCoCartesianEdge_of_fullSubfamily hq hc
        ((isCoCartesianEdge_iff_isLocallyCoCartesianEdge hA _).2 he)),
      preservesSmallColimits_automorphicFamily_ι hH⟩
  have : (mapHo (automorphicFamily k H X).ι).Full := hι
  have : (mapHo (automorphicFamily k H X).ι).Faithful := hι'
  refine MemberJoin.KeepsMemberSums.of_full
    (keepsOperations_of_preservesValuesAndColimits hA hq hΦ) (fun {Λ _ _ _} i hy hi hs => ?_)
    (MemberJoin.keepsMemberSums_sheafFamily (hasSheafTuples_localHeckeSheaves hH)
      (fun f c => hasAdjointablePush_of_reductive hH (ComposableArrows.mk₁ f) c) ?_)
  · refine (IsFiberSum.comp_equiv (i := fun l : ULift.{u} Λ => _)
      (isFiberSum_map_of_preservesValuesAndColimits hΦ (fun s => ?_) hy (fun l => hi l.down)
        (hs.comp_equiv Equiv.ulift)) Equiv.ulift.symm)
    have := innerFibration_localProjection (X := X) hH
    exact isCocomplete_fibre_fullSubfamily (q := localProjection k H X)
      (isCocomplete_tupleFibre _ _ s)
      (isClosedUnderSmallColimits_isHalfTwisted (leftFibrations_chains hH).1 s)
  · match b with
    | 0 => exact fun h => nomatch h
    | 1 => exact fun h => nomatch h

end SatakeTheory.MainEquivalence
