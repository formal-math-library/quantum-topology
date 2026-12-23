import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.DeltaPullback
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedCrystals
import Canon.Lemmas.MainEquivalence.SupportedCrystals.Proofs.EmbeddedExtension
import Canon.Lemmas.SatakeTheory.CrystalMaps.Proofs.TwoParts
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenPerverse

/-!
# Perverse crystals along embeddings

Let a morphism of prestacks in groupoids be an embedding on reduced points along which points over
domains lift generically or not at all.  Crystals without values at the points that do not lift have
the supports, and the bounds at charts, of their pullbacks, and they are all the crystals on the
source.  So their pullbacks are perverse with them.

## Main results

* `MainEquivalence.hasChartBound_of_pullback`: bounds at charts are seen after pullback.
* `MainEquivalence.isSupportedIn_pullback_iff`: supports of pullbacks.
* `MainEquivalence.exists_isShift_isPerverse_pullback`: shifts of perverse crystals pull back.
-/

universe u

open CategoryTheory Limits Pretriangulated Simplicial Opposite SSet DerivedGeometry
  DerivedGeometry.Prestack InfinityCat LanglandsStatement LanglandsTheory
open SatakeTheory hiding hoPullback
open DerivedGeometry.ClassicalPrestack (deRhamMap dmodPullback)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)
open SatakeTheory.Tori (AcyclicOver)

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- Perverse crystals are the crystals with the bound zero at charts that have no maps to crystals
with the next bound. -/
theorem isPerverse_iff [IsAlgClosed k] {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} : IsPerverse P M ↔
    HasChartBound P 0 M ∧ ∀ K, HasChartBound P (-1) K → Subsingleton (hoObj M ⟶ hoObj K) :=
  Iff.trans ⟨fun h => ⟨M, ⟨Iso.refl _⟩, h⟩, fun ⟨_, ⟨i⟩, h⟩ =>
    isPerverse_of_retract (Retract.ofIso i) h⟩ (exists_isShift_isPerverse_iff (s := 0))

section

variable (hg : LiftsGenerically Φ) {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
  (hM : M ∈ zeroCrystals P (pointsOff Φ))

include hg hM

/-- A crystal without values at the points that do not lift has no values at the fields over the
field of fractions of a domain, or the domain lifts generically. -/
theorem homologyVanishes_or_exists_lift {a : P.obj} (hdom : IsDomain (P.p.obj a))
    (hft : Algebra.FiniteType k (P.p.obj a)) (hfin : HasFiniteRationalFibres P a) :
    (∀ (w : CrystalPoint P) (φ : a ⟶ w.pt), IsField w.alg → Function.Injective (P.p.map φ).hom →
      ∀ n i, ((valueTuple P.deRham M w.dgPoint).obj i).toDGModule.HomologyVanishes n) ∨
    ∃ (c : E.obj) (n : a ⟶ Φ.obj c), IsDomain (E.p.obj c) ∧ Algebra.FiniteType k (E.p.obj c) ∧
      HasFiniteRationalFibres E c ∧ ringKrullDim (E.p.obj c) = ringKrullDim (P.p.obj a) ∧
      Function.Injective (P.p.map n).hom :=
  (hg a hdom hft hfin).imp_left fun h w φ hw hφ n =>
    let _ : Field w.alg := hw.toField
    homologyVanishes_of_mem_zeroCrystals hM (by
      rw [classicalPointAt_dgPoint]
      exact h w.pt φ ((CommAlgCat.algEquivOfIso (eqToIso w.p_pt ≪≫
        resolvedReductionOfReduced (k := k) w.alg)).toMulEquiv.isField hw) hφ) n

/-- **Bounds at charts are seen after pullback** for crystals without values at the points that do
not lift. -/
theorem hasChartBound_of_pullback [IsAlgClosed k] {s : ℤ}
    (h : HasChartBound E s ((dmodPullback Φ).app _ M)) :
    HasChartBound P s M :=
  fun _ _ hz _ hn => valueVanishes_of_lifts M s (fun _ hdom hft hfin =>
    (homologyVanishes_or_exists_lift hg hM hdom hft hfin).imp_right
      fun ⟨c, n, h₁, h₂, h₃, h₄, h₅⟩ => ⟨E, Φ, c, n, h₁, h₂, h₃, h₄, h₅, h⟩) hz hn

end

variable (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
  Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))

include hff

/-- **Supports of pullbacks** along an embedding, for crystals without values at the points that do
not lift. -/
theorem isSupportedIn_pullback_iff [IsAlgClosed k] (hg : LiftsGenerically Φ)
    {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hM : M ∈ zeroCrystals P (pointsOff Φ))
    {Z : Set P.obj} {Z' : Set E.obj} (hZ : ∀ (a : E.obj) (b : P.obj),
      Nonempty (P.p.obj b ≅ CommAlgCat.of k k) → Nonempty (Φ.obj a ≅ b) → (a ∈ Z' ↔ b ∈ Z)) :
    IsSupportedIn E ((dmodPullback Φ).app _ M) Z' ↔ IsSupportedIn P M Z := by
  refine ⟨fun h => isSupportedIn_of_lifts M fun _ hdom hft hfin hav =>
    (homologyVanishes_or_exists_lift hg hM hdom hft hfin).imp_right
      fun ⟨c, n, h₁, h₂, h₃, _, h₅⟩ => ⟨E, Φ, Z', c, n, h₁, h₂, h₃, fun b hb ⟨e⟩ => ⟨fun ψ => ?_⟩,
        h₅, h⟩, fun h => isSupportedIn_pullback Φ (fun _ => hasFiniteRationalFibres_obj Φ
          fun _ _ hb ⟨i⟩ => nonempty_iso_of_iso_obj hff hb i) (fun b' b hb he i =>
            (hZ b' b he i).2 hb) h⟩
  have e' : Nonempty (P.p.obj (Φ.obj b) ≅ CommAlgCat.of k k) := ⟨eqToIso (Φ.w_obj b) ≪≫ e⟩
  exact (hav (Φ.obj b) ((hZ b _ e' ⟨Iso.refl _⟩).1 hb) e').false (n ≫ Φ.map ψ)

variable (hΦ : IsUniversallyLeftAdjointable (deRhamMap Φ)) (hP : IsSeenAtFields P)

include hΦ hP

/-- **Shifts of perverse crystals pull back to such** along an embedding, for crystals without
values at the points that do not lift. -/
theorem exists_isShift_isPerverse_pullback [IsAlgClosed k] (hg : LiftsGenerically Φ) {s : ℤ}
    {M : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hM : M ∈ zeroCrystals P (pointsOff Φ))
    (h : ∃ N, IsShift _ (-s) M N ∧ IsPerverse P N) :
    ∃ N, IsShift _ (-s) ((dmodPullback Φ).app _ M) N ∧ IsPerverse E N := by
  refine exists_isPerverse_pullback Φ (fun _ _ hb ⟨i⟩ => nonempty_iso_of_iso_obj hff hb i)
    (fun K hK => ?_) h
  obtain ⟨N, hN, ⟨i⟩⟩ := exists_hoPullback_iso_of_pointsOff hff hΦ (hoObj K)
  refine ⟨N.as.as, hasChartBound_of_pullback hg hN (hK.of_retract (Retract.ofIso i)), fun hs => ?_⟩
  exact @Equiv.subsingleton _ _ ((i.homToEquiv).symm.trans (Equiv.ofBijective _
    (bijective_hoPullback_map_of_pointsOff hff hΦ hP (M := hoObj M) (N := N) hM)).symm) hs

end MainEquivalence
