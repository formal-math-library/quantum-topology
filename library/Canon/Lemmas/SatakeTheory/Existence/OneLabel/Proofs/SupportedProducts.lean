import Canon.Lemmas.LanglandsTheory.HeckeAction.Unit.Proofs.ZeroProducts
import Canon.Lemmas.LanglandsStatement.RankOne.Proofs.SheafClass
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.UnitValue
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Proofs.WindowValues
import Canon.Lemmas.SatakeTheory.Existence.SquareMaps

/-!
# Products with a crystal that vanishes off the points of one level

Let the points of a prestack `T` have chains of loops. In the monoidal homotopy category of crystals
on `T` a product vanishes off the points of level `N` as soon as one of its factors does, and by
Kashiwara's theorem the maps from it to any crystal are the maps over the points of level `N`.

## Main definitions and results

* `SatakeTheory.OneLabel.supportedColours`: the crystals that vanish off the points of level `N`
* `SatakeTheory.OneLabel.supportedColours_tensor_left`,
  `SatakeTheory.OneLabel.supportedColours_tensor_right`: products
* `SatakeTheory.OneLabel.bijective_colourPullback_ofLevel`: maps out of them
-/

noncomputable section

universe u v

open CategoryTheory Limits Opposite MonoidalCategory AlgebraicGeometry LanglandsStatement
  LanglandsTheory DerivedGeometry SSet Simplicial InfinityCat InfinityCat.Operators
open DerivedGeometry.ClassicalPrestack (restrictPoints restrictPointsι deRhamMap classicalPointAt)
open DerivedGeometry.Prestack
open LanglandsSpectral (sheafColours toSheafColours colourPullback sheafTensor
  isSymmetricMonoidalFunctor_pullback)

namespace SatakeTheory.OneLabel

variable {k : Type u} [Field k] [CharZero k] {T : ClassicalPrestack k}

/-- A crystal is zero over a set of points that is closed under maps when its pullback to the
prestack of these points is zero. -/
theorem exists_zeroOver_iff {O : Set T.obj} (hO : ∀ {a b : T.obj}, (a ⟶ b) → a ∈ O → b ∈ O) :
    ∃ (Z : Prestack k) (c : Z ⟶ T.deRham), ∀ M : Crystals T,
      ZeroOver O M ↔ IsZero ((sheafPullback c).obj M) := by
  let Q := Kashiwara.deRhamSet T O
  have hQ : ∀ a b, SSet.Edge a b → a ∈ Q → b ∈ Q := fun a b g ha =>
    hO (nerve.homEquiv (g.map (ClassicalPrestack.deRhamPoints T))) ha
  let c := subprestackMap _ hQ
  refine ⟨_, c, fun M => ⟨fun h => (isZero_iff_forall_homologyVanishes _).2 fun w j => ?_,
    fun h y hy n => ?_⟩⟩
  · have hw : classicalPointAt ((dgPointsMap c).app _ w) ∈ O := by
      show (dgPointsMap c).app _ w ∈ dgPointsIn Q
      rw [← subprestack.dgPointsIso_hom_ι hQ]
      exact (vertex_mem_fullSubcomplex_iff _).1 ((subprestack.dgPointsIso hQ).hom.app _ w).2
    have h := h _ hw j
    rw [← valueTuple_pullback c M.as.as w] at h
    exact h
  · let y' : (InfinityCat.fullSubcomplex (dgPoints T.deRham : SSet.{u + 1})
        (dgPointsIn Q) : SSet.{u + 1}) _⦋0⦌ := ⟨y, (vertex_mem_fullSubcomplex_iff _).2 hy⟩
    let z := (subprestack.dgPointsIso hQ).inv.app _ y'
    have hz : (dgPointsMap c).app _ z = y := by
      rw [← subprestack.dgPointsIso_hom_ι hQ]
      exact congrArg Subtype.val (Iso.inv_hom_id_app_apply (subprestack.dgPointsIso hQ) _ y')
    have h := (isZero_iff_forall_homologyVanishes _).1 h z n
    rw [← hz, ← valueTuple_pullback c M.as.as z]
    exact h

/-- The sheaves in the monoidal category that come from crystals which are zero over a set. -/
def zeroColours (O : Set T.obj) : ObjectProperty (sheafColours T.deRham) :=
  ObjectProperty.map (ZeroOver O) (toSheafColours T.deRham)

instance (O : Set T.obj) : (zeroColours O).IsClosedUnderIsomorphisms :=
  inferInstanceAs (ObjectProperty.map _ _).IsClosedUnderIsomorphisms

theorem exists_zeroColours_iff {O : Set T.obj} (hO : ∀ {a b : T.obj}, (a ⟶ b) → a ∈ O → b ∈ O) :
    ∃ (Z : Prestack k) (c : Z ⟶ T.deRham), ∀ M : sheafColours T.deRham,
      zeroColours O M ↔ IsZero ((colourPullback c).obj M) := by
  obtain ⟨Z, c, h⟩ := exists_zeroOver_iff hO
  have : (toSheafColours T.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor T.deRham)
  have : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Z)
  have key (M : Crystals T) :
      ZeroOver O M ↔ IsZero ((colourPullback c).obj ((toSheafColours T.deRham).obj M)) := by
    have e := (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback c)).app M
    exact (h M).trans ⟨fun h => (isZero_obj_of_isEquivalence (toSheafColours Z) h).of_iso e,
      fun h => IsZero.of_full_of_faithful_of_isZero (toSheafColours Z) _ (h.of_iso e.symm)⟩
  refine ⟨Z, c, fun M => ⟨?_, fun hM => ?_⟩⟩
  · rintro ⟨N, hN, ⟨e⟩⟩
    exact ((key N).1 hN).of_iso ((colourPullback c).mapIso e.symm)
  · exact ⟨(toSheafColours T.deRham).objPreimage M, (key _).2 (hM.of_iso
      ((colourPullback c).mapIso ((toSheafColours T.deRham).objObjPreimageIso M))),
      ⟨(toSheafColours T.deRham).objObjPreimageIso M⟩⟩

/-- **A product is zero over a set when its first factor is.** -/
theorem zeroColours_tensor_left {O : Set T.obj} (hO : ∀ {a b : T.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    {M : sheafColours T.deRham} (hM : zeroColours O M) (K : sheafColours T.deRham) :
    zeroColours O (M ⊗ K) := by
  obtain ⟨Z, c, h⟩ := exists_zeroColours_iff hO
  have := quasicategory_dgAlgebra k
  have hc := isCoCartesianFamily_moduleFamilyProj k
  let _ : Preadditive (sheafColours Z) := Hecke.preadditiveSheafColours hc Z
  have : MonoidalPreadditive (sheafColours Z) := Hecke.monoidalPreadditive_sheafColours hc Z
  exact (h _).2 (((tensorRight ((colourPullback c).obj K)).map_isZero ((h M).1 hM)).of_iso
    (Functor.Monoidal.μIso (colourPullback c) M K).symm)

/-- **A product is zero over a set when its second factor is.** -/
theorem zeroColours_tensor_right {O : Set T.obj} (hO : ∀ {a b : T.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    {M : sheafColours T.deRham} (hM : zeroColours O M) (K : sheafColours T.deRham) :
    zeroColours O (K ⊗ M) :=
  ObjectProperty.prop_of_iso _ (β_ M K) (zeroColours_tensor_left hO hM K)

/-- **Kashiwara's theorem for products**: a map out of a sheaf that is zero over the complement of a
cut-out set of points is a map over these points. -/
theorem bijective_colourPullback_map {P : ObjectProperty T.obj} {O : Set T.obj}
    (h : Kashiwara.CutOut T {b | P b} O) (hP : ∀ {a b : T.obj}, (a ⟶ b) → P a → P b)
    {M : sheafColours T.deRham} (hM : zeroColours O M) (X : sheafColours T.deRham) :
    Function.Bijective
      ((colourPullback (deRhamMap (restrictPointsι T P hP))).map : (M ⟶ X) → _) := by
  obtain ⟨N, hN, ⟨e⟩⟩ := hM
  obtain ⟨L, hL, hff, himg⟩ := h.exists_isLeftAdjoint_dmodPullback (restrictPointsι T P hP)
    (fun z _ => z.property) (fun _ _ _ => ⟨fun _ _ e => P.hom_ext e, fun f => ⟨P.homMk f, rfl⟩⟩)
    fun b hb _ => ⟨⟨b, hb⟩, ⟨𝟙 b⟩⟩
  have := quasicategory_qcoh (ClassicalPrestack.deRham T)
  have := quasicategory_qcoh (ClassicalPrestack.deRham (restrictPoints T P hP))
  have : (toSheafColours T.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor T.deRham)
  have : (toSheafColours (restrictPoints T P hP).deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor (restrictPoints T P hP).deRham)
  exact bijective_map_of_square (F := toSheafColours T.deRham)
    (F' := toSheafColours (restrictPoints T P hP).deRham) (T := crystalPullback _)
    (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback _))
    (hL.bijective_map_of_mem_essentialImage hff ((himg N.as.as).2 (mem_zeroCrystals_iff.2 hN)) _)
    e.symm ((toSheafColours T.deRham).objObjPreimageIso X).symm

omit [CharZero k] in
/-- The points that avoid a set pass to targets of maps. -/
theorem mem_avoiding_of_hom {S : Set T.obj} {a b : T.obj} (f : a ⟶ b)
    (h : a ∈ Kashiwara.avoiding T S) : b ∈ Kashiwara.avoiding T S :=
  fun c g => h c (f ≫ g)

section Levels

variable {H : Type u} [CommRing H] [HopfAlgebra k H] (ρ : MatrixRealisation k H) {I : Type v}
  (ℓ : T.toBasedCategory ⥤ᵇ LoopChain.overAlgebras k H I) (i j : I) (N : ℕ)

/-- The sheaves in the monoidal category of crystals that vanish off the points of level `N`. -/
def supportedColours : ObjectProperty (sheafColours T.deRham) :=
  zeroColours (Kashiwara.avoiding T {b | ofLevel ℓ ρ N i j b})

variable {ρ ℓ i j N}

theorem supportedColours_toSheafColours {M : Crystals T} (hM : supportedAt ρ ℓ i j N M) :
    supportedColours ρ ℓ i j N ((toSheafColours T.deRham).obj M) :=
  ⟨M, mem_zeroCrystals_iff.1 hM, ⟨Iso.refl _⟩⟩

variable {M : sheafColours T.deRham} (hM : supportedColours ρ ℓ i j N M)

include hM

theorem supportedColours_tensor_left (K : sheafColours T.deRham) :
    supportedColours ρ ℓ i j N (M ⊗ K) :=
  zeroColours_tensor_left mem_avoiding_of_hom hM K

theorem supportedColours_tensor_right (K : sheafColours T.deRham) :
    supportedColours ρ ℓ i j N (K ⊗ M) :=
  zeroColours_tensor_right mem_avoiding_of_hom hM K

/-- **Maps out of a sheaf that vanishes off the points of level `N`** are maps over these points. -/
theorem bijective_colourPullback_ofLevel (X : sheafColours T.deRham) : Function.Bijective
    ((colourPullback (deRhamMap (restrictPointsι T (ofLevel ℓ ρ N i j) ofLevel_of_hom))).map :
      (M ⟶ X) → _) :=
  bijective_colourPullback_map (cutOut_ofLevel ℓ ρ N i j) ofLevel_of_hom hM X

end Levels

/-- **A product of sheaves is zero over a set when a factor is.** -/
theorem _root_.SatakeTheory.zeroOver_of_sheafClass_eq_mul {O : Set T.obj}
    (hO : ∀ {a b : T.obj}, (a ⟶ b) → a ∈ O → b ∈ O)
    {D E : (QCoh T.deRham : SSet.{u + 1}) _⦋0⦌} {c : SheafClasses T.deRham}
    (h : sheafClass E = sheafClass D * c) (hD : ZeroOver O (hoObj D)) : ZeroOver O (hoObj E) := by
  obtain ⟨K, rfl⟩ := exists_sheafClass_eq c
  obtain ⟨i⟩ := sheafClass_eq_mul_iff.1 h
  have hD' : zeroColours O ((toSheafColours T.deRham).obj (hoObj D)) := ⟨_, hD, ⟨Iso.refl _⟩⟩
  obtain ⟨N, hN, ⟨e⟩⟩ := (zeroColours O).prop_of_iso i.symm
    (OneLabel.zeroColours_tensor_left hO hD' ((toSheafColours T.deRham).obj (hoObj K)))
  have : (toSheafColours T.deRham).IsEquivalence :=
    isEquivalence_underlyingToColours (sheafTensor T.deRham)
  exact ZeroOver.of_iso hN ((toSheafColours T.deRham).preimageIso e)

end SatakeTheory.OneLabel

end
