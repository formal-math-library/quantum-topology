import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ClopenCover
import Canon.Lemmas.LanglandsTheory.Tori.Proofs.RootBaseChange
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SmoothLocal
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusBounds

/-!
# Supported crystals on smooth covers of their support

Let a morphism of prestacks in groupoids, bijective on maps into points over reduced algebras, cover
a cut-out locus smooth locally.  Pullback of crystals is bijective on maps out of the crystals
supported in the locus, and every crystal on the source comes from a supported one.

## Main results

* `SatakeTheory.isEquivalence_dmodPullback_of_smooth`: the case of the whole target.
* `SatakeTheory.CoversLocus.bijective_hoPullback_map`, `SatakeTheory.CoversLocus.exists_hoPullback_iso`:
  Kashiwara's theorem for covers.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  DerivedGeometry.ClassicalPrestack LanglandsTheory
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

noncomputable section

namespace SatakeTheory

section

variable {A B C : Type*} [Category* A] [Category* B] [Category* C] {F : A ⥤ C} {r : A ⥤ B}
  {e : B ⥤ C} [e.IsEquivalence] (h : F = r ⋙ e)

include h

/-- A functor followed by an equivalence is bijective on the same morphisms. -/
theorem bijective_map_of_eq_comp {M N : A} (hr : Function.Bijective (r.map : (M ⟶ N) → _)) :
    Function.Bijective (F.map : (M ⟶ N) → _) := by
  subst h
  exact ((Functor.FullyFaithful.ofFullyFaithful e).map_bijective _ _).comp hr

/-- A functor followed by an equivalence reaches all objects from the same ones. -/
theorem exists_obj_iso_of_eq_comp {Z : ObjectProperty A}
    (hr : ∀ N, ∃ M, Z M ∧ Nonempty (r.obj M ≅ N)) (K : C) : ∃ M, Z M ∧ Nonempty (F.obj M ≅ K) := by
  subst h
  obtain ⟨M, hM, ⟨i⟩⟩ := hr (e.objPreimage K)
  exact ⟨M, hM, ⟨e.mapIso i ≪≫ e.objObjPreimageIso K⟩⟩

end

variable {k : Type u} [Field k] [CharZero k] {E P : ClassicalPrestack k}
  {Φ : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
    Function.Bijective (Φ.map : (a ⟶ b) → (Φ.obj a ⟶ Φ.obj b)))

include hff

omit [CharZero k] in
/-- A morphism to a part of the points is bijective on the same maps. -/
theorem bijective_map_restrictPointsLift {R : ObjectProperty P.obj}
    {hR : ∀ {a b : P.obj}, (a ⟶ b) → R a → R b} (hΦ : ∀ b, R (Φ.obj b)) (a b : E.obj)
    (hb : IsReduced (E.p.obj b)) :
    Function.Bijective ((restrictPointsLift (hP := hR) Φ hΦ).map : (a ⟶ b) → _) :=
  ⟨fun _ _ h => (hff a b hb).1 (congrArg (·.hom) h), fun φ =>
    ((hff a b hb).2 φ.hom).imp fun _ h => R.hom_ext h⟩

/-- **Crystals are those on smooth covers with the same maps.** -/
theorem isEquivalence_dmodPullback_of_smooth
    (h : ∀ a : P.obj, IsReduced (P.p.obj a) → ∀ p : PrimeSpectrum (P.p.obj a),
      ∃ (b : E.obj) (m : a ⟶ Φ.obj b), (P.p.map m).hom.toRingHom.Smooth ∧
        p ∈ Set.range (PrimeSpectrum.comap (P.p.map m).hom.toRingHom)) :
    InfinityCat.IsEquivalence (dmodPullback Φ) := by
  let R : ObjectProperty P.obj := fun a => ∃ b, Nonempty (Φ.obj b ⟶ a)
  have hR : ∀ {a a' : P.obj}, (a ⟶ a') → R a → R a' := fun m ⟨b, ⟨n⟩⟩ => ⟨b, ⟨n ≫ m⟩⟩
  have h₁ : InfinityCat.IsEquivalence (dmodPullback (restrictPointsι P R hR)) :=
    OneLabel.isEquivalence_dmodPullback_restrictPointsι_of_isReduced hR fun a ha p => by
      obtain ⟨b, m, hm⟩ := h a ha p
      exact ⟨Φ.obj b, m, ⟨b, ⟨𝟙 _⟩⟩, hm⟩
  let Ψ : E.toBasedCategory ⥤ᵇ (restrictPoints P R hR).toBasedCategory :=
    restrictPointsLift Φ fun b => ⟨b, ⟨𝟙 _⟩⟩
  have h₂ : InfinityCat.IsEquivalence (dmodPullback Ψ) :=
    isEquivalence_dmodPullback_of_clopen Ψ
      (fun a b hb _ => bijective_map_restrictPointsLift hff _ a b hb) fun _ _ =>
        ⟨1, fun _ => 1, CompleteOrthogonalIdempotents.unique_iff.2 rfl, fun _ b _ _ _ =>
          b.property.imp fun b' hb' => hb'.map R.homMk⟩
  exact dmodPullback_comp_eq Ψ (restrictPointsι P R hR) ▸ h₁.comp h₂

namespace CoversLocus

variable {S O : Set P.obj} (hcut : CutOut P S O) (hΦ : CoversLocus Φ S)

/-- Crystals on the locus are those on a smooth cover. -/
theorem isEquivalence_dmodPullback_toLocusPoints :
    InfinityCat.IsEquivalence (dmodPullback (hcut.toLocusPoints Φ hΦ.mem)) :=
  isEquivalence_dmodPullback_of_smooth
    (fun a b hb => bijective_map_restrictPointsLift hff _ a b hb) fun a ha p =>
      (hΦ.exists_smooth a.obj (a.property _ (𝟙 _) ha) ha p).imp fun _ ⟨m, hm⟩ =>
        ⟨ObjectProperty.homMk m, hm⟩

include hcut

omit hff in
/-- Kashiwara's theorem for the points of the locus. -/
theorem exists_isLeftAdjoint_locusPoints :
    ∃ L : (QCoh (restrictPoints P (Kashiwara.locusPoints S)
        Kashiwara.locusPoints_of_hom).deRham : SSet.{u + 1}) ⟶ QCoh P.deRham,
      IsLeftAdjoint L (dmodPullback (restrictPointsι P (Kashiwara.locusPoints S)
        Kashiwara.locusPoints_of_hom)) ∧ InfinityCat.IsFullyFaithful L ∧
        ∀ N, N ∈ (essentialImage L).obj (op ⦋0⦌) ↔ N ∈ zeroCrystals P O :=
  hcut.exists_isLeftAdjoint_dmodPullback _ (fun z hz => z.property _ (𝟙 _) hz)
    (fun _ _ _ => ⟨fun _ _ h => ObjectProperty.hom_ext _ h, fun f => ⟨ObjectProperty.homMk f, rfl⟩⟩)
    fun b hb hred => ⟨⟨b, (hcut.locusPoints_iff hred).2 hb⟩, ⟨𝟙 b⟩⟩

omit hff in
/-- Pullback is restriction to the locus followed by pullback from there. -/
theorem hoPullback_eq_comp :
    hoPullback Φ = hoPullback (restrictPointsι P _ Kashiwara.locusPoints_of_hom) ⋙
      hoPullback (hcut.toLocusPoints Φ hΦ.mem) := by
  have h : Φ = (hcut.toLocusPoints Φ hΦ.mem).comp
    (restrictPointsι P _ Kashiwara.locusPoints_of_hom) := rfl
  exact (congrArg hoPullback h).trans (hoPullback_comp _ _).symm

include hΦ

/-- **Maps out of supported crystals are seen on smooth covers of the locus.** -/
theorem bijective_hoPullback_map {M N : HoCrystals P} (hM : M.as.as ∈ zeroCrystals P O) :
    Function.Bijective ((hoPullback Φ).map : (M ⟶ N) → _) := by
  have := quasicategory_qcoh P.deRham
  have := quasicategory_qcoh E.deRham
  have := quasicategory_qcoh (restrictPoints P (Kashiwara.locusPoints S)
    Kashiwara.locusPoints_of_hom).deRham
  obtain ⟨L, hL, hLff, himg⟩ := exists_isLeftAdjoint_locusPoints hcut
  have := isEquivalence_hoFunctor_map (hΦ.isEquivalence_dmodPullback_toLocusPoints hff hcut)
  exact bijective_map_of_eq_comp (hΦ.hoPullback_eq_comp hcut)
    (hL.bijective_map_of_mem_essentialImage hLff ((himg _).2 hM) N)

/-- **Every crystal on a smooth cover of the locus comes from a supported one.** -/
theorem exists_hoPullback_iso (K : HoCrystals E) :
    ∃ M : HoCrystals P, M.as.as ∈ zeroCrystals P O ∧ Nonempty ((hoPullback Φ).obj M ≅ K) := by
  have := quasicategory_qcoh P.deRham
  have := quasicategory_qcoh E.deRham
  have := quasicategory_qcoh (restrictPoints P (Kashiwara.locusPoints S)
    Kashiwara.locusPoints_of_hom).deRham
  obtain ⟨L, hL, hLff, himg⟩ := exists_isLeftAdjoint_locusPoints hcut
  have := isEquivalence_hoFunctor_map (hΦ.isEquivalence_dmodPullback_toLocusPoints hff hcut)
  exact exists_obj_iso_of_eq_comp (hΦ.hoPullback_eq_comp hcut)
    (Z := fun M => M.as.as ∈ zeroCrystals P O) (fun N => by
      obtain ⟨M, hM, i⟩ := hL.exists_app_iso hLff N.as.as
      exact ⟨hoObj M, (himg M).1 hM, i⟩) K

end CoversLocus

end SatakeTheory

end
