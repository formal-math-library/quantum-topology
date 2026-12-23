import Canon.Lemmas.DerivedGeometry.ClassicalPrestack.ReachedComonadic
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.LocalisationTorsion
import Canon.Lemmas.LanglandsTheory.Kashiwara.OfScheme
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClassCovers
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Convolution.Proofs.ClopenCrystals
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.SupportedProducts
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue

/-!
# Crystals that vanish at the points that a map reaches

A crystal on a prestack vanishes at the points that receive a map from an image as soon as its
pullback vanishes.  It vanishes over a finite union of locally closed sets of points when it does
over each of them.

## Main results

* `SatakeTheory.MainEquivalence.zeroOver_biUnion`: finite unions.
* `SatakeTheory.MainEquivalence.zeroOver_reached`, `SatakeTheory.MainEquivalence.zeroColours_reached`:
  points that a map reaches.
-/

universe u

open CategoryTheory Limits Simplicial Opposite AlgebraicGeometry DerivedGeometry LanglandsTheory
  LanglandsSpectral InfinityCat.Operators SatakeTheory.OneLabel
open DerivedGeometry.ClassicalPrestack (deRhamMap classicalPointAt ofFunctor restrictPointsι)
open DerivedGeometry.Prestack (dgPoints dgPointsMap)
open LanglandsTheory.Kashiwara (pointsLandingIn cutOut_pointsLandingIn deRhamSet)

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {W Z : ClassicalPrestack k} {M : Crystals W}

section Unions

attribute [local instance] DivisionRing.toRatAlgebra

/-- Crystals vanish over the points over the zero algebra. -/
theorem zeroOver_subsingleton : ZeroOver {a | Subsingleton (W.p.obj a)} M := by
  intro y hy n
  have hy' : Subsingleton (W.p.obj (classicalPointAt y)) := hy
  have h1 := Kashiwara.isNilpotent_of_homologyClassicalValue_eq_zero y 1 (Subsingleton.elim _ _)
  obtain ⟨R, hR⟩ : ∃ R, (dgPoints.algebra W.deRham).app _ y = algebraVertex R :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  rw [hR] at h1
  have h2 : Subsingleton R.1.zeroHomology :=
    not_nontrivial_iff_subsingleton.1 fun h => @not_isNilpotent_one _ _ h h1
  obtain ⟨N, hN⟩ := Prestack.exists_valueTuple_eq M.as.as hR
  rw [hN]
  exact fun _ => (DGModule.homologyVanishes_iff_subsingleton n).2
    (Module.subsingleton R.1.zeroHomology _)

/-- Crystals vanish over a set of points when they do over its parts in a closed set and in the
complement. -/
theorem zeroOver_of_cutOut {S O A : Set W.obj} (h : Kashiwara.CutOut W S O)
    (hA : ∀ {a b : W.obj}, (a ⟶ b) → a ∈ A → b ∈ A) (hS : ZeroOver (A ∩ S) M)
    (hO : ZeroOver (A ∩ O) M) : ZeroOver A M := fun _ hy n =>
  h.homologyVanishes_of_subset (𝟙 W.deRham) M.as.as (Q := deRhamSet W A)
    (fun _ _ g ha => hA (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints W))) ha)
    (fun z hz hzS => hS z ⟨hz, hzS⟩) (fun z hz hzO => hO z ⟨hz, hzO⟩) hy n

variable {X₀ : Over (Spec (CommRingCat.of k))} [IsSeparated X₀.hom] [LocallyOfFiniteType X₀.hom]
  [QuasiCompact X₀.hom] (q : W.toBasedCategory ⥤ᵇ
    (ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X₀)).toBasedCategory)

/-- **A crystal vanishes over the points of a finite union of locally closed sets** when it does
over those of each. -/
theorem zeroOver_biUnion {Λ : Type*} {C : Λ → Set X₀.left} (hC : ∀ a, IsLocallyClosed (C a))
    (h : ∀ a, ZeroOver (pointsLandingIn q (C a)) M) (s : Finset Λ) :
    ZeroOver (pointsLandingIn q (⋃ a ∈ s, C a)) M := by
  classical
  have hq {T : Set X₀.left} {a b : W.obj} (f : a ⟶ b) (ha : a ∈ pointsLandingIn q T) :
      b ∈ pointsLandingIn q T := (ClosedSupport.pointRange_subset (q.map f)).trans ha
  induction s using Finset.induction_on with
  | empty =>
    refine fun y hy => zeroOver_subsingleton y (not_nontrivial_iff_subsingleton.1 fun h => ?_)
    have e : (q.obj (classicalPointAt y)).1 = W.p.obj (classicalPointAt y) := q.w_obj _
    have : Nontrivial (q.obj (classicalPointAt y)).1 := e.symm ▸ h
    obtain ⟨p⟩ := (inferInstance : Nonempty (PrimeSpectrum (q.obj (classicalPointAt y)).1))
    simpa using hy ⟨p, rfl⟩
  | insert a s _ ih =>
    obtain ⟨U, K, hU, hK, e⟩ := hC a
    rw [Finset.set_biUnion_insert]
    refine zeroOver_of_cutOut (cutOut_pointsLandingIn q hU) hq (fun y hy => ih y ?_)
      (zeroOver_of_cutOut (cutOut_pointsLandingIn q hK.isOpen_compl)
        (fun f ha => ⟨hq f ha.1, hq f ha.2⟩) (fun y hy => h a y ?_) fun y hy => ih y ?_)
    · exact fun x hx => (hy.1 hx).resolve_left fun hxa => hy.2 hx (e ▸ hxa).1
    · exact fun x hx => e ▸ ⟨hy.1.2 hx, not_not.1 (hy.2 hx)⟩
    · exact fun x hx => (hy.1.1 hx).resolve_left fun hxa => hy.2 hx (e ▸ hxa).2

end Unions

/-- A crystal vanishes where its sheaf does. -/
theorem zeroOver_of_zeroColours {M' : sheafColours W.deRham}
    (e : (toSheafColours W.deRham).obj M ≅ M') {O : Set W.obj} (h : zeroColours O M') :
    ZeroOver O M := by
  have : (toSheafColours W.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor W.deRham)
  obtain ⟨N, hN, ⟨i⟩⟩ := h
  exact hN.of_iso ((toSheafColours W.deRham).preimageIso (i ≪≫ e.symm))

variable {M' : sheafColours W.deRham}

/-- The zero sheaf vanishes over all points. -/
theorem zeroColours_of_isZero (hM : IsZero M') (O : Set W.obj) : zeroColours O M' := by
  have : (toSheafColours W.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor W.deRham)
  let i := (toSheafColours W.deRham).objObjPreimageIso M'
  exact ⟨_, fun y _ => (LanglandsTheory.isZero_iff_forall_homologyVanishes _).1
    (IsZero.of_full_of_faithful_of_isZero (toSheafColours W.deRham) _ (hM.of_iso i)) y, ⟨i⟩⟩

/-- Sheaves that vanish over a set of points vanish over smaller ones. -/
theorem zeroColours_anti {O O' : Set W.obj} (hO : O' ⊆ O) (hM : zeroColours O M') :
    zeroColours O' M' :=
  hM.imp fun _ hN => ⟨fun y hy => hN.1 y (hO hy), hN.2⟩

variable (G : Z.toBasedCategory ⥤ᵇ W.toBasedCategory)

/-- Pullbacks of sheaves vanish over points with images where these do. -/
theorem zeroColours_pullback {O : Set W.obj} {O' : Set Z.obj} (hO : ∀ z ∈ O', G.obj z ∈ O)
    (hM : zeroColours O M') : zeroColours O' ((colourPullback (deRhamMap G)).obj M') := by
  obtain ⟨N, hN, ⟨e⟩⟩ := hM
  exact ⟨_, zeroOver_crystalPullback hO hN, ⟨(underlyingToColoursIso
    (isSymmetricMonoidalFunctor_pullback (deRhamMap G))).symm.app N ≪≫
      (colourPullback (deRhamMap G)).mapIso e⟩⟩

/-- Crystals with pullback zero vanish at the points that are reached. -/
private theorem zeroOver_reached_of_isZero (hM : IsZero ((crystalPullback G).obj M)) :
    ZeroOver {a | ∃ z, Nonempty (G.obj z ⟶ a)} M := by
  rintro y ⟨z, ⟨g⟩⟩ n
  obtain ⟨z₀, ⟨e⟩⟩ := ClassicalPrestack.exists_edge_dgPointsMap G y g
  refine PerfectStacks.homologyVanishes_of_edge M.as.as e (fun n a => ?_) n
  exact zeroOver_of_isZero_crystalPullback hM _ ⟨_, (classicalPointAt_dgPointsMap _ _).symm⟩ n a

/-- **Crystals vanish at the points that are reached** from points where their pullbacks do. -/
theorem zeroOver_reached {O : Set Z.obj} (hO : ∀ {a b : Z.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    (hM : ZeroOver O ((crystalPullback G).obj M)) :
    ZeroOver {a | ∃ z ∈ O, Nonempty (G.obj z ⟶ a)} M := by
  let ι := restrictPointsι Z (fun z => z ∈ O) hO
  have h : IsZero ((crystalPullback (ι.comp G)).obj M) := by
    refine (LanglandsTheory.isZero_iff_forall_homologyVanishes _).2 fun y n => ?_
    rw [homologyVanishes_crystalPullback_iff]
    have e : (dgPointsMap (deRhamMap (ι.comp G))).app _ y =
        (dgPointsMap (deRhamMap G)).app _ ((dgPointsMap (deRhamMap ι)).app _ y) := rfl
    rw [e, ← homologyVanishes_crystalPullback_iff]
    refine hM _ ?_ n
    rw [classicalPointAt_dgPointsMap]
    exact (classicalPointAt y).2
  exact fun y ⟨z, hz, hzy⟩ => zeroOver_reached_of_isZero (ι.comp G) h y ⟨⟨z, hz⟩, hzy⟩

/-- The same for sheaves. -/
theorem zeroColours_reached {O : Set Z.obj} (hO : ∀ {a b : Z.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    (hM : zeroColours O ((colourPullback (deRhamMap G)).obj M')) :
    zeroColours {a | ∃ z ∈ O, Nonempty (G.obj z ⟶ a)} M' := by
  have : (toSheafColours W.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor W.deRham)
  let i := (toSheafColours W.deRham).objObjPreimageIso M'
  exact ⟨_, zeroOver_reached G hO (zeroOver_of_zeroColours
    ((underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback (deRhamMap G))).symm.app _ ≪≫
      (colourPullback (deRhamMap G)).mapIso i) hM), ⟨i⟩⟩

end SatakeTheory.MainEquivalence
