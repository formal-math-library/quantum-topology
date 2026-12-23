import Canon.Lemmas.SatakeTheory.DerivedFoundations.Shifts
import Canon.Lemmas.SatakeTheory.Existence.PureObjects
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.SmoothCharts
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.LocusCrystals
import Canon.Lemmas.SatakeTheory.Existence.Values.Proofs.PrestackWindow
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Devissage

/-!
# Maps from pure crystals to supported ones

Let a prestack in groupoids cover a cut-out locus of another one, and let a crystal `J` be pure
along the locus with a shift by two.  Its maps to the crystals supported in the locus are those from
the second shift of its pullback.

## Main results

* `SatakeTheory.exists_supportedCrystal`: the part of a crystal supported in a locus.
* `SatakeTheory.CoversLocus.isIso_hoPullback_map`: its pullback is that of the crystal.
* `SatakeTheory.CoversLocus.subsingleton_hom_of_isPure`: maps to supported crystals with a bound.
-/

universe u

open CategoryTheory Simplicial Opposite SSet DerivedGeometry DerivedGeometry.Prestack InfinityCat
  LanglandsStatement LanglandsTheory
open DerivedGeometry.ClassicalPrestack (dmodPullback)
open LanglandsTheory.Kashiwara (CutOut zeroCrystals)

noncomputable section

namespace SatakeTheory

section

variable {A B : Type*} [Category* A] [Category* B] {Φ : A ⥤ B} {Z : ObjectProperty A}

/-- A map through which all maps from certain objects factor uniquely becomes invertible under a
functor that only sees these objects. -/
theorem isIso_map_of_bijective (hex : ∀ Y, ∃ M, Z M ∧ Nonempty (Φ.obj M ≅ Y))
    (hb : ∀ {M} (X : A), Z M → Function.Bijective (Φ.map : (M ⟶ X) → _)) {N X : A} {ν : N ⟶ X}
    (h : ∀ M, Z M → Function.Bijective fun g : M ⟶ N => g ≫ ν) : IsIso (Φ.map ν) := by
  refine (isIso_iff_yoneda_map_bijective (Φ.map ν)).2 fun Y => ?_
  obtain ⟨M, hM, ⟨i⟩⟩ := hex Y
  refine (Function.Bijective.of_comp_iff' i.homFromEquiv.symm.bijective _).1 ?_
  have h₁ : (i.homFromEquiv.symm ∘ fun g : Y ⟶ Φ.obj N => g ≫ Φ.map ν) =
      (fun g => g ≫ Φ.map ν) ∘ i.homFromEquiv.symm := by
    funext g
    simp [Iso.homFromEquiv]
  rw [h₁]
  refine Function.Bijective.comp ?_ i.homFromEquiv.symm.bijective
  refine (Function.Bijective.of_comp_iff _ (hb N hM)).1 ?_
  have h₂ : (fun g : Φ.obj M ⟶ Φ.obj N => g ≫ Φ.map ν) ∘ Φ.map =
      Φ.map ∘ fun g : M ⟶ N => g ≫ ν := by
    funext g
    simp
  rw [h₂]
  exact (hb X hM).comp (h M hM)

end

/-- There is one map between objects as soon as there is one between their shifts. -/
theorem subsingleton_hom_of_isShift {C : SSet.{u}} (hC : IsStableCategory C) {n : ℤ}
    {x x' y y' : C _⦋0⦌} (h : IsShift C n x x') (h' : IsShift C n y y')
    (hs : Subsingleton (hoObj x ⟶ hoObj y)) : Subsingleton (hoObj x' ⟶ hoObj y') := by
  let := suspensionHasShift hC
  obtain ⟨a⟩ := (isShift_iff (suspensionShiftIso hC) hC n x x').1 h
  obtain ⟨a'⟩ := (isShift_iff (suspensionShiftIso hC) hC n y y').1 h'
  refine ⟨fun f g => ?_⟩
  obtain ⟨f', hf⟩ := (shiftFunctor _ n).map_surjective (a.hom ≫ f ≫ a'.inv)
  obtain ⟨g', hg⟩ := (shiftFunctor _ n).map_surjective (a.hom ≫ g ≫ a'.inv)
  rw [hs.elim f' g', hg, cancel_epi, cancel_mono] at hf
  exact hf.symm

variable {k : Type u} [Field k] [CharZero k] {P : ClassicalPrestack k}

/-- Shifts move bounds at charts. -/
theorem HasChartBound.of_isShift [IsAlgClosed k] {s n : ℤ}
    {F G : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hF : HasChartBound P s F) (h : IsShift _ n F G) :
    HasChartBound P (s + n) G :=
  fun d z hz m hm => (valueVanishes_iff_of_isShift P n h z m).2 (hF d z hz _ (by omega))

variable {S O : Set P.obj} (hcut : CutOut P S O)

include hcut

/-- **The part of a crystal supported in a locus.** -/
theorem exists_supportedCrystal (J : HoCrystals P) : ∃ (N : HoCrystals P) (ν : N ⟶ J),
    N.as.as ∈ zeroCrystals P O ∧ ∀ M : HoCrystals P, M.as.as ∈ zeroCrystals P O →
      Function.Bijective fun g : M ⟶ N => g ≫ ν := by
  obtain ⟨N, ν, hN, hν, -⟩ := Tori.exists_part (𝟙 P.deRham) hcut J
  refine ⟨N, ν, Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n => hN y hy n,
    fun M hM => ?_⟩
  have hM' : Tori.AcyclicOver (𝟙 P.deRham) O M := fun y hy n =>
    homologyVanishes_of_mem_zeroCrystals hM hy n
  refine (Function.Bijective.of_comp_iff' (hM'.bijective_map hcut J) _).1 ?_
  have h : ((fun f : M ⟶ J => (Tori.restrictTo (𝟙 P.deRham) hcut).map f) ∘ fun g : M ⟶ N => g ≫ ν) =
      (fun g => g ≫ (Tori.restrictTo (𝟙 P.deRham) hcut).map ν) ∘
        fun g : M ⟶ N => (Tori.restrictTo (𝟙 P.deRham) hcut).map g := by
    funext g
    exact (Tori.restrictTo (𝟙 P.deRham) hcut).map_comp g ν
  exact (congrArg Function.Bijective h).mpr
    (((isIso_iff_yoneda_map_bijective _).1 hν _).comp (hM'.bijective_map hcut N))

variable {E : ClassicalPrestack k} {D : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
  (hff : ∀ a b : E.obj, IsReduced (E.p.obj b) →
    Function.Bijective (D.map : (a ⟶ b) → (D.obj a ⟶ D.obj b)))
  (hD : CoversLocus D S)

include hff hD in
/-- **The pullback of the supported part** to a cover of the locus is that of the crystal. -/
theorem CoversLocus.isIso_hoPullback_map {N J : HoCrystals P} {ν : N ⟶ J}
    (h : ∀ M : HoCrystals P, M.as.as ∈ zeroCrystals P O →
      Function.Bijective fun g : M ⟶ N => g ≫ ν) : IsIso ((hoPullback D).map ν) :=
  isIso_map_of_bijective (A := HoCrystals P) (B := HoCrystals E) (Φ := hoPullback D)
    (Z := fun M => M.as.as ∈ zeroCrystals P O) (N := N) (X := J) (ν := ν)
    (hD.exists_hoPullback_iso hff hcut)
    (fun _ hM => hD.bijective_hoPullback_map hff hcut hM) h

attribute [local instance] preadditiveCrystals

variable {c : CatCenter (HoCrystals P)} (hc : c * c = 1)
  {J : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hJc : negatedCrystals c (hoObj J))

include hff hD hJc in
/-- A part of a negated crystal through which maps from negated supported crystals factor uniquely
has the same pullback to a cover of the locus. -/
theorem CoversLocus.nonempty_iso_of_bijective {G : HoCrystals P} (hG : negatedCrystalsOff c O G)
    {γ : G ⟶ hoObj J} (hin : ∀ M, negatedCrystalsOff c O M →
      Function.Bijective fun g : M ⟶ G => g ≫ γ) :
    Nonempty ((hoPullback D).obj G ≅ (hoPullback D).obj (hoObj J)) := by
  obtain ⟨N, ν, hN, hν⟩ := exists_supportedCrystal hcut (hoObj J)
  have hNc : negatedCrystals c N := (hν N hN).1 (by
    have h₁ : c.app N ≫ ν = ν ≫ c.app (hoObj J) := (c.naturality ν).symm
    have h₂ : c.app (hoObj J) = -𝟙 _ := hJc
    simp only [h₁, h₂, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
      Category.id_comp])
  obtain ⟨a, ha⟩ := (hν G hG.2).2 γ
  obtain ⟨b, hb⟩ := (hin N ⟨hNc, hN⟩).2 ν
  simp only at ha hb
  let e : G ≅ N := ⟨a, b, (hin G hG).1 (by simp [hb, ha]), (hν N hN).1 (by simp [ha, hb])⟩
  have := hD.isIso_hoPullback_map hcut hff hν
  exact ⟨(hoPullback D).mapIso e ≪≫ asIso ((hoPullback D).map ν)⟩

include hff hD hc hJc in
/-- **Maps from a pure crystal to supported ones** with a bound at charts vanish when they do so on
a cover of the locus, for a lower bound. -/
theorem CoversLocus.subsingleton_hom_of_isPure [IsAlgClosed k] {n : ℤ}
    (hJ : IsPure (negatedCrystalsOff c O)
      (fun G G' => IsShift (QCoh P.deRham : SSet.{u + 1}) n G.as.as G'.as.as) (hoObj J)) {s : ℤ}
    (hE : ∀ N, HasChartBound E (s - n) N →
      Subsingleton (hoObj ((dmodPullback D).app _ J) ⟶ hoObj N))
    {K : (QCoh P.deRham : SSet.{u + 1}) _⦋0⦌} (hK : HasChartBound P s K)
    (hKO : K ∈ zeroCrystals P O) : Subsingleton (hoObj J ⟶ hoObj K) := by
  have hst := isStableCategory_qcoh P.deRham
  have hstE := isStableCategory_qcoh E.deRham
  have : IsIdempotentComplete (HoCrystals P) :=
    isIdempotentComplete_of_stable.{u, u + 1} hst (isCocomplete_qcoh P.deRham)
  refine subsingleton_hom_of_negatedParts (t := fun X => c.app X) (fun f => c.naturality f)
    (fun X => (CatCenter.mul_app _ _ X).symm.trans (congrArg (fun z : CatCenter _ => z.app X) hc))
    (isIso_id_add_id P.deRham) hJc fun M i r hir hM => ?_
  have hMK : HasChartBound P s M.as.as := hK.of_retract ⟨i, r, hir⟩
  have hMO : M.as.as ∈ zeroCrystals P O :=
    Kashiwara.mem_zeroCrystals_of_forall_homologyVanishes _ fun y hy n =>
      forall_valueTuple_of_retract (F := M.as.as) (F' := K) ⟨i, r, hir⟩ y
        (fun M => M.HomologyVanishes n) (fun g g' hg hN => hN.of_maps g g' hg)
          (homologyVanishes_of_mem_zeroCrystals hKO hy n)
  obtain ⟨G, G', γ, τ, hG, hG', hGG, hin, hout⟩ := hJ
  suffices h : Subsingleton (G' ⟶ M) from ⟨fun f g => by
    obtain ⟨f', rfl⟩ := hout M ⟨hM, hMO⟩ f
    obtain ⟨g', rfl⟩ := hout M ⟨hM, hMO⟩ g
    exact congrArg (τ ≫ ·) (h.elim f' g')⟩
  suffices h : Subsingleton ((hoPullback D).obj G' ⟶ (hoPullback D).obj M) from
    ⟨fun f g => (hD.bijective_hoPullback_map hff hcut hG'.2).1 (h.elim _ _)⟩
  obtain ⟨e⟩ := hD.nonempty_iso_of_bijective hcut hff hJc hG hin
  have h₁ : IsShift _ n ((dmodPullback D).app _ J) ((dmodPullback D).app _ G'.as.as) :=
    (hGG.map fun _ _ => isSuspension_underlyingPullback _).of_iso hstE e
      (Iso.refl _)
  obtain ⟨y, hy⟩ := DerivedFoundations.exists_isShift hstE (-n) ((dmodPullback D).app _ M.as.as)
  have hy' := (hy y).2 ⟨Iso.refl _⟩
  refine subsingleton_hom_of_isShift hstE h₁ ((isShift_neg_iff n).1 hy') (hE y ?_)
  have := (hMK.pullback D fun b b' hb hi => nonempty_iso_of_obj hb hi hff).of_isShift hy'
  rwa [← sub_eq_add_neg] at this

end SatakeTheory

end
