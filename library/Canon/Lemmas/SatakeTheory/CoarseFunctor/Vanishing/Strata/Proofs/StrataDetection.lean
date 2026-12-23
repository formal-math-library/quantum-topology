import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.DistinctSums
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.SplitStrata
import Canon.Lemmas.SatakeTheory.Tori.DiscreteLines.Proofs.ConnectiveClasses

/-!
# Connective crystals detect sheaves that are connective on the strata

Let `B` be a stack for which invariants split off, as the classifying stack of a reductive group.  A
sheaf on `B_{X^J}` is zero if it is connective on all strata and its restrictions to the diagonals
receive no arrows from `O(V) ⊗ p^* N`, for `V` in a family of weights of `B` with connective duals,
as the irreducible representations, and `N` a connective sheaf on the tuples of points.

## Main definition and results

* `SatakeTheory.CoarseFunctor.codualClasses Y`: the classes of the sheaves with a connective dual.
* `SatakeTheory.CoarseFunctor.subsingleton_distinctFunctor`: tuples of distinct points.
* `SatakeTheory.CoarseFunctor.isZero_of_connective_strata`: the spread prestack.
-/

universe u

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry MonoidalCategory Simplicial
open DerivedGeometry DerivedGeometry.Prestack DerivedGeometry.ClassicalPrestack
open InfinityCat InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory
open LanglandsStatement LanglandsSpectral LanglandsTheory.Kashiwara SatakeTheory.Tori SSet

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k]

section Classes

variable [CharZero k] {Y Z : Prestack k}

/-- The classes of the sheaves with a connective dual. -/
def codualClasses (Y : Prestack k) : Submonoid (SheafClasses Y) where
  carrier := {c | ∃ o o' : sheafColours Y, Nonempty (ExactPairing o o') ∧
    toSkeleton o' ∈ connectiveClasses Y ∧ toSkeleton o = c}
  one_mem' := ⟨𝟙_ _, 𝟙_ _, ⟨exactPairingUnit⟩, one_mem _, rfl⟩
  mul_mem' := by
    rintro _ _ ⟨o, o', ⟨_⟩, h, rfl⟩ ⟨p, p', ⟨_⟩, h', rfl⟩
    exact ⟨o ⊗ p, p' ⊗ o', ⟨ExactPairing.tensor⟩,
      (Skeleton.toSkeleton_tensorObj p' o').symm ▸ mul_mem h' h, Skeleton.toSkeleton_tensorObj o p⟩

/-- Pullbacks of classes of sheaves with a connective dual. -/
theorem pullbackClass_mem_codualClasses (f : Y ⟶ Z) {c : SheafClasses Z}
    (hc : c ∈ codualClasses Z) : pullbackClass f c ∈ codualClasses Y := by
  obtain ⟨o, o', ⟨_⟩, h, rfl⟩ := hc
  exact ⟨_, _, ⟨Functor.Monoidal.mapExactPairing (LanglandsSpectral.colourPullback f) o o'⟩,
    toSkeleton_colourPullback f o' ▸ pullbackClass_mem_connectiveClasses f h,
    toSkeleton_colourPullback f o⟩

/-- **Tensoring with a sheaf with a connective dual** has a right adjoint that keeps connective
sheaves connective. -/
theorem exists_adjunction_tensorClass_connectiveHo {c : SheafClasses Y} (hc : c ∈ codualClasses Y) :
    ∃ R : qcohHo.obj (op Y) ⥤ qcohHo.obj (op Y), Nonempty (tensorClass c ⊣ R) ∧
      ∀ N, connectiveHo Y N → connectiveHo Y (R.obj N) := by
  obtain ⟨o, o', ⟨_⟩, h, rfl⟩ := hc
  exact ⟨_, nonempty_adjunction_tensorClass o o', fun _ => connectiveHo_tensorClass h⟩

end Classes

variable (X : Over (Spec (CommRingCat.of k))) {B : Prestack k} {J : Type u}

variable {X} in
/-- A section of the spread prestack restricts to one over the tuples of distinct points. -/
theorem exists_section_distinctSpreadProj {s : tuplesDeRham X J ⟶ spreadPrestack X B J}
    (hs : s ≫ spreadProj X B J = 𝟙 _) :
    ∃ s' : distinctTuples X J ⟶ distinctSpread X B J, s' ≫ distinctSpreadProj X B J = 𝟙 _ := by
  let P := subprestack.preimage_closed distinctPoints_closed (spreadProj X B J)
  have h (x) (hx : x ∈ distinctPoints X J) : (Hom.points s).app _ x ∈
      (Hom.points (spreadProj X B J)).app _ ⁻¹' distinctPoints X J :=
    Set.mem_preimage.2 (Set.mem_of_eq_of_mem (ConcreteCategory.congr_hom
      (NatTrans.congr_app (congrArg Hom.points hs) (op ⦋0⦌)) x) hx)
  let s' := subprestack.map P s distinctPoints_closed h
  have e : (s' ≫ distinctSpreadProj X B J) ≫ distinctInclusion X J =
      𝟙 _ ≫ distinctInclusion X J := by
    rw [Category.assoc, subprestack.map_ι, subprestack.map_ι_assoc, hs, Category.comp_id,
      Category.id_comp]
  refine ⟨s', ObjectProperty.hom_ext _ (Over.OverMorphism.ext
    ((cancel_mono (InfinityCat.fullSubcomplex _ _).ι).1 ?_))⟩
  exact congrArg (fun φ => φ.hom.left) e

variable [CharZero k] [Fintype J] [SmoothOfRelativeDimension 1 X.hom]

/-- **Connective crystals over the tuples of distinct points**: a connective sheaf that receives no
arrows from `O(V) ⊗ p^* N` for connective sheaves `N` on all tuples receives none for any `N`. -/
theorem subsingleton_distinctFunctor [IsSeparated X.hom] (hB : IsDerivedStack B.obj)
    (hI : SplitsInvariants B) {s : tuplesDeRham X J ⟶ spreadPrestack X B J}
    (hs : s ≫ spreadProj X B J = 𝟙 _) {c : J → SheafClasses B} (hc : ∀ i, c i ∈ codualClasses B)
    {G : qcohHo.obj (op (distinctSpread X B J))} (hG : connectiveHo _ G)
    (h : ∀ N, connectiveHo _ N → Subsingleton
      ((sheafPullback (distinctSpreadInclusion X B J)).obj ((spreadFunctor X c).obj N) ⟶ G))
    (N : qcohHo.obj (op (distinctTuples X J))) :
    Subsingleton ((distinctFunctor X c).obj N ⟶ G) := by
  obtain ⟨s', hs'⟩ := exists_section_distinctSpreadProj hs
  let j := distinctSpreadInclusion X B J
  let p := distinctSpreadProj X B J
  obtain ⟨R, ⟨A⟩, hR⟩ := exists_adjunction_tensorClass_connectiveHo
    (pullbackClass_mem_codualClasses j ((codualClasses (spreadPrestack X B J)).prod_mem
      (t := Finset.univ) fun i _ => pullbackClass_mem_codualClasses (entryValue X B i) (hc i)))
  have hp := isSplitEmbedding_distinctSpreadProj X hB hI J
  have := hp.isLeftAdjoint
  let a := Adjunction.ofIsLeftAdjoint (sheafPullback p)
  let P := (sheafPullback p).rightAdjoint.obj (R.obj G)
  have hP : connectiveHo _ P := by
    have := hp.isSplitMono (a.counit.app (R.obj G)) fun Z => (a.homEquiv Z _).symm.bijective
    have h₁ := (connectiveHo _).prop_of_retract (Retract.mk (a.counit.app (R.obj G))
      (retraction (a.counit.app (R.obj G))) (IsSplitMono.id _)) (hR G hG)
    have e : sheafPullback p ⋙ sheafPullback s' = 𝟭 _ :=
      (sheafPullback_comp _ _).symm.trans ((congrArg sheafPullback hs').trans (sheafPullback_id _))
    exact (congrArg (fun F : _ ⥤ _ => connectiveHo _ (F.obj P)) e).mp (connectiveHo_pullback s' h₁)
  have haff := isAffineMorphism_dgPointsMap_distinctInclusion X J
  obtain ⟨S, -, b, hS, hS'⟩ := exists_pushforward_subprestackMap distinctPoints_closed haff
  have := @Adjunction.counit_isIso_of_R_fully_faithful _ _ _ _ _ _ b hS hS'
  have hE := connectiveHo_of_couniversal (leftFibrations_dgPointsMap_subprestackMap _ _) haff
    (a := b.counit.app P) (fun Z => (b.homEquiv Z P).symm.bijective) hP
  obtain ⟨θ⟩ := nonempty_line_comp_sheafPullback_iso
    (subprestack.map_ι distinctPoints_closed (spreadProj X B J)
      (subprestack.preimage_closed distinctPoints_closed (spreadProj X B J)) fun _ h => h).symm
    (spreadClass X c)
  let i := (distinctFunctor X c).mapIso (asIso (b.counit.app P)).symm ≪≫ (θ.app _).symm
  have hPP : Subsingleton (P ⟶ P) := ((a.homEquiv P _).symm.trans ((A.homEquiv _ G).symm.trans
    i.homFromEquiv)).subsingleton_congr.2 (h _ hE)
  have hD := isStableCategory_qcoh (distinctTuples X J)
  have := hD.quasicategory
  have : HasZeroObject (qcohHo.obj (op (distinctTuples X J))) :=
    hasZeroObject_hoFunctor (C := (QCoh (distinctTuples X J) : SSet.{u + 1})) hD.exists_zero
  have hz := isZero_zero (qcohHo.obj (op (distinctTuples X J)))
  have h₀ : IsZero P := hz.of_iso ⟨hz.from_ P, hz.to_ P, Subsingleton.elim _ _, hz.eq_of_src _ _⟩
  exact ((A.homEquiv _ G).trans (a.homEquiv N _)).subsingleton_congr.2 ⟨fun f g => h₀.eq_of_tgt f g⟩

/-- **Connective crystals detect sheaves that are connective on the strata**: such a sheaf is zero
if its restrictions to the diagonals receive no arrows from `O(V) ⊗ p^* N` for connective `N`. -/
theorem isZero_of_connective_strata [IsProper X.hom] (hB : IsDerivedStack B.obj)
    (hI : SplitsInvariants B) (w : point k ⟶ localSystems X B) {L : Type u} {c : L → SheafClasses B}
    (hc : HasWeights B c) (hc' : ∀ l, c l ∈ codualClasses B)
    {Z : qcohHo.obj (op (spreadPrestack X B J))}
    (hZ : ∀ (K : Type u) [Finite K] (f : J → K), Function.Surjective f → connectiveHo _
      ((sheafPullback (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f)).obj Z))
    (h : ∀ (K : Type u) [Fintype K] (f : J → K), Function.Surjective f → ∀ (l : K → L) N,
      connectiveHo _ N → Subsingleton ((spreadFunctor X (c ∘ l)).obj N ⟶
        (sheafPullback (spreadDiagonal X B f)).obj Z)) : IsZero Z := by
  induction hn : Fintype.card J using Nat.strong_induction_on generalizing J with | h n ih => ?_
  have hS : ∀ r : Setoid J, ⊥ < r → IsZero ((restrictTo (spreadProj X B J ≫ tuplesToPower X J)
      (cutOut_constantOn r)).obj Z) := fun r hr => by
    have := Fintype.ofFinite (Quotient r)
    obtain ⟨E, hE, e⟩ := exists_sheafPullback_spreadDiagonal_eq (X := X) B r
    refine IsZero.of_full_of_faithful_of_isZero E _ ?_
    refine (congrArg (fun F : _ ⥤ _ => IsZero (F.obj Z)) e).mp
      (ih _ ?_ (fun K _ f hf => ?_) (fun K _ f hf l N hN => ?_) rfl)
    · exact hn ▸ Fintype.card_lt_of_surjective_not_injective _ Quotient.mk_surjective fun hinj =>
        hr.not_ge fun _ _ hij => hinj (Quotient.sound hij)
    · have e' : sheafPullback (distinctSpreadInclusion X B K ≫
          spreadDiagonal X B (f ∘ Quotient.mk r)) =
            sheafPullback (spreadDiagonal X B (Quotient.mk r)) ⋙
              sheafPullback (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f) := by
        rw [← sheafPullback_comp, Category.assoc, ← spreadDiagonal_comp]
      exact (congrArg (fun F : _ ⥤ _ => connectiveHo _ (F.obj Z)) e').mp
        (hZ K _ (hf.comp Quotient.mk_surjective))
    · have e' : sheafPullback (spreadDiagonal X B (f ∘ Quotient.mk r)) =
          sheafPullback (spreadDiagonal X B (Quotient.mk r)) ⋙
            sheafPullback (spreadDiagonal X B f) := by
        rw [← sheafPullback_comp, ← spreadDiagonal_comp]
      exact (congrArg (fun F : _ ⥤ _ => Subsingleton (_ ⟶ F.obj Z)) e').mp
        (h K _ (hf.comp Quotient.mk_surjective) l N hN)
  obtain ⟨_, _, _, _, _, _, -, _, -, -, hψ⟩ := exists_triangulated_qcohHo (k := k)
  obtain ⟨R, -, adj, hR, hR'⟩ := exists_pushforward_distinct_preimage (spreadProj X B J)
  have h₁ := @isIso_unit_of_eq_zero _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ adj hR hR' _ _ Z
    fun K f hK => eq_zero_of_isZero_distinct X hψ hS hK f
  have hG : connectiveHo _ ((sheafPullback (distinctSpreadInclusion X B J)).obj Z) :=
    (congrArg (fun g => connectiveHo _ ((sheafPullback g).obj Z)) (by
      rw [spreadDiagonal_id, Category.comp_id])).mp (hZ J id Function.surjective_id)
  have e : sheafPullback (spreadDiagonal X B (id : J → J)) = 𝟭 _ :=
    (congrArg sheafPullback (spreadDiagonal_id X B)).trans (sheafPullback_id _)
  have h₂ : IsZero ((sheafPullback (distinctSpreadInclusion X B J)).obj Z) :=
    isZero_of_distinctWeights X hB hc fun l => subsingleton_distinctFunctor X hB hI
      (s := Prestack.prod.lift (toPoint _ ≫ w) (𝟙 _) ≫ restrictToTuple X B J)
      ((Category.assoc _ _ _).trans ((congrArg _ (restrictToTuple_comp_spreadProj X B J)).trans
        (Prestack.prod.lift_snd _ _))) (fun i => hc' (l i)) hG fun N hN =>
      ((adj.homEquiv _ _).trans (asIso (adj.unit.app Z)).homToEquiv.symm).subsingleton_congr.2
        ((congrArg (fun F : _ ⥤ _ => Subsingleton (_ ⟶ F.obj Z)) e).mp
          (h J id Function.surjective_id l N hN))
  exact (IsZero.iff_id_eq_zero Z).2 ((asIso (adj.unit.app Z)).homToEquiv.injective
    ((adj.homEquiv _ _).symm.injective (h₂.eq_of_src _ _)))

end SatakeTheory.CoarseFunctor

end
