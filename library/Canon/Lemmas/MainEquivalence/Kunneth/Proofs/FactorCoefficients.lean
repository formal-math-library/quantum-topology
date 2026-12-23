import Canon.Lemmas.LanglandsStatement.Whittaker.Proofs.TensorTransformation
import Canon.Lemmas.MainEquivalence.Kunneth.ArrowAdjoints
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.PairSigns
import Canon.Lemmas.MainEquivalence.Kunneth.Proofs.TensoredArrows
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.PointCoefficient
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.Proofs.CorepresentingEdge

/-!
# Coefficients in one factor and exterior products

Let `G₀` be the gerbe of square roots of a line whose pullback to a product is the exterior product
of two lines, with gerbes `G` and `G'`.  A sheaf `ε` on a space over `G'` gives coefficients of
half-twisted crystals on `G₀` with values in half-twisted crystals on `G`: the maps from `ε` along
the second factor.  If `ε` has a universal arrow to a crystal on `G'`, they have a left adjoint,
which is the exterior product with a half-twisted crystal `y` on `G'`, the one that corepresents the
maps from `ε`.

## Main results

* `SatakeTheory.MainEquivalence.nonempty_toColours_iso_of_isTensorWith`: tensor products of pullbacks
  with a sheaf in the monoidal homotopy categories.
* `SatakeTheory.MainEquivalence.exists_bijective_map_of_isRightAdjointOn`: values of a right adjoint.
* `SatakeTheory.MainEquivalence.exists_leftAdjoint_factorCoefficient`: the left adjoint.
-/

noncomputable section

universe u

open CategoryTheory Simplicial Opposite MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry LanglandsSpectral LanglandsStatement LanglandsTheory.Hecke
  LanglandsSpectral.RankOne
open DerivedGeometry.Prestack hiding deRhamMap
open DerivedGeometry.ClassicalPrestack (deRhamMap)
open InfinityCat.SymmetricMonoidalInfinityCategory
open SatakeTheory.CoarseFunctor
open SatakeTheory.OneLabel (mapTimes)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- A tensor product of pullbacks with a sheaf, in the monoidal homotopy categories. -/
theorem nonempty_toColours_iso_of_isTensorWith {Y Z : Prestack k} {f : Z ⟶ Y}
    {x : (QCoh Z : SSet.{u + 1}) _⦋0⦌} {Ψ : (QCoh Y : SSet.{u + 1}) ⟶ QCoh Z}
    (h : IsTensorWith x (underlyingPullback f) Ψ) :
    Nonempty (StableHomotopy.map (isStableCategory_qcoh Y) (isStableCategory_qcoh Z) Ψ ⋙
      CoarseFunctor.toColours hm Z ≅ CoarseFunctor.toColours hm Y ⋙ pullbackColourMap hm f ⋙
        tensorRight ((sheafToColours hm Z).obj (hoObj x))) := by
  obtain ⟨m, hm'⟩ := InfinityCat.Operators.exists_tensorProduct (qcohMonoidal hm Z)
  have e := h.areNaturallyEquivalent_lift (isSymmetricMonoidal_qcohProj hm Z) hm'
  have e' : AreNaturallyEquivalent (Ψ ≫ 𝟙 _) (Tori.twistedPullback hm f m x).hom := by
    refine (congrArg₂ AreNaturallyEquivalent (Category.comp_id Ψ).symm ?_).mp e
    exact congrArg (· ≫ m) ((CartesianMonoidalCategory.comp_lift _ _ _).trans
      (congrArg₂ CartesianMonoidalCategory.lift (Category.comp_id _) (comp_const _ _))).symm
  have i := nonempty_iso_of_twistedPullback hm' e'
  rw [hoFunctor.map_id] at i
  exact i

/-- Values of a right adjoint in the homotopy categories. -/
theorem exists_bijective_map_of_isRightAdjointOn {A C D : SSet.{u + 1}} (hA : IsStableCategory A)
    (hC : IsStableCategory C) (hD : IsStableCategory D) {π : C ⟶ D} {T : A ⟶ D} {R : A ⟶ C}
    (h : IsRightAdjointOn π T R) :
    ∃ ε : StableHomotopy.map hA hC R ⋙ StableHomotopy.map hC hD π ⟶ StableHomotopy.map hA hD T,
      ∀ v z, Function.Bijective fun g : v ⟶ (StableHomotopy.map hA hC R).obj z =>
        (StableHomotopy.map hC hD π).map g ≫ ε.app z :=
  have := hC.quasicategory
  have := hD.quasicategory
  exists_bijective_of_isRightAdjointOn h

variable {X Y W Z : ClassicalPrestack k} {L : StackLine X} {M : StackLine Y} {L₀ : StackLine W}
  {x : ((squareRootGerbe L).prod (squareRootGerbe M)).toBasedCategory ⥤ᵇ
    (squareRootGerbe L₀).toBasedCategory} (h : IsRootProduct hm x)
  {ρ : Z.toBasedCategory ⥤ᵇ (squareRootGerbe M).toBasedCategory}
  {ε : (QCoh Z.deRham : SSet.{u + 1}) _⦋0⦌}

include h

/-- **Coefficients in the second factor have a left adjoint**, the exterior product with the
half-twisted crystal `y` that corepresents the maps from `ε`. -/
theorem exists_leftAdjoint_factorCoefficient
    {B : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌}
    {η : hoObj ε ⟶ (sheafPullback (deRhamMap ρ)).obj (hoObj B)}
    (hη : (sheafPullback (deRhamMap ρ)).IsUniversalArrowTo η)
    {κ : (halfTwisted L₀ : SSet.{u + 1}) ⟶ halfTwisted L}
    {Ψ : (QCoh (squareRootGerbe L).deRham : SSet.{u + 1}) ⟶
      QCoh ((squareRootGerbe L).prod Z).deRham}
    (hΨ : IsTensorWith ((underlyingPullback (deRhamMap (prodSnd (squareRootGerbe L) Z))).app _ ε)
      (underlyingPullback (deRhamMap (prodFst (squareRootGerbe L) Z))) Ψ)
    (hκ : IsRightAdjointOn Ψ ((halfTwisted L₀).ι ≫ underlyingPullback
      (deRhamMap ((mapTimes (squareRootGerbe L) ρ).comp x))) (κ ≫ (halfTwisted L).ι)) :
    ∃ y : (QCoh (squareRootGerbe M).deRham : SSet.{u + 1}) _⦋0⦌,
      y ∈ (halfTwisted M).obj (op ⦋0⦌) ∧
      (∃ η' : hoObj ε ⟶ (sheafPullback (deRhamMap ρ)).obj (hoObj y),
        ∀ N ∈ (halfTwisted M).obj (op ⦋0⦌), Function.Bijective
          fun f : hoObj y ⟶ hoObj N => η' ≫ (sheafPullback (deRhamMap ρ)).map f) ∧
      ∃ l : StableHomotopy (isStableCategory_halfTwisted L) ⥤
          StableHomotopy (isStableCategory_halfTwisted L₀),
        Nonempty (l ⊣ StableHomotopy.map _ _ κ) ∧
        Nonempty (l ⋙ onRootPairs hm x ≅ (ofHalfTwisted L ⋙ CoarseFunctor.toColours hm _ ⋙
          pullbackColourMap hm (deRhamMap (prodFst _ _))) ⋙ MonoidalCategory.tensorLeft
            ((pullbackColourMap hm (deRhamMap (prodSnd _ _))).obj
              ((sheafToColours hm _).obj (hoObj y)))) := by
  obtain ⟨y, r, hy, hr⟩ := exists_halfTwisted_summand M B
  have hy' (N) (hN : N ∈ (halfTwisted M).obj (op ⦋0⦌)) : Function.Bijective
      fun f : hoObj y ⟶ hoObj N => r.r ≫ f :=
    ⟨fun f g e => by
      have h := congrArg (r.i ≫ ·) e
      simpa using h, fun g => ⟨r.i ≫ g, (hr N hN).2 g⟩⟩
  refine ⟨y, hy, ⟨η ≫ (sheafPullback (deRhamMap ρ)).map r.r, fun N hN => ?_⟩, ?_⟩
  · refine (congrArg Function.Bijective (funext fun f => ?_)).mpr
      ((hη (hoObj N)).comp (hy' N hN))
    exact (Category.assoc _ _ _).trans
      (congrArg (η ≫ ·) ((sheafPullback (deRhamMap ρ)).map_comp _ _).symm)
  let G := squareRootGerbe L
  let G' := squareRootGerbe M
  let p₁ : (G.prod G').deRham ⟶ G.deRham := deRhamMap (prodFst G G')
  let p₂ : (G.prod G').deRham ⟶ G'.deRham := deRhamMap (prodSnd G G')
  let m : (G.prod Z).deRham ⟶ (G.prod G').deRham := deRhamMap (mapTimes G ρ)
  have hu := (isUniversalArrowTo_colourPullback_iff (deRhamMap ρ) η).2 hη
  obtain ⟨θ, hθ⟩ := exists_isUniversalArrowTo_mapTimes G ρ hu
  have := h.full
  have := h.faithful
  obtain ⟨i⟩ := nonempty_toColours_iso_of_isTensorWith hm hΨ
  let J : StableHomotopy (isStableCategory_halfTwisted L) ⥤ ColoursQCoh hm (G.prod G').deRham :=
    ofHalfTwisted L ⋙ CoarseFunctor.toColours hm _ ⋙ pullbackColourMap hm p₁
  let β := pullbackColourMap hm m
  let a := (pullbackColourMap hm (deRhamMap (prodSnd G Z))).obj
    ((sheafToColours hm _).obj (hoObj ε))
  let θ' : a ⟶ β.obj ((pullbackColourMap hm p₂).obj ((sheafToColours hm _).obj (hoObj y))) :=
    θ ≫ β.map ((pullbackColourMap hm p₂).map ((sheafToColours hm _).map r.r))
  let T : StableHomotopy (isStableCategory_halfTwisted L) ⥤ ColoursQCoh hm (G.prod Z).deRham :=
    ofHalfTwisted L ⋙ StableHomotopy.map _ _ Ψ ⋙ CoarseFunctor.toColours hm _
  let t : T ≅ J ⋙ β ⋙ MonoidalCategory.tensorLeft a := Functor.isoWhiskerLeft (ofHalfTwisted L)
    (i ≪≫ Functor.isoWhiskerLeft (CoarseFunctor.toColours hm _) (
      (Functor.isoWhiskerRight (pullbackColourMapOfEq hm
        (LanglandsTheory.deRhamMap_comp_eq (mapTimes G ρ) (prodFst G G'))) _) ≪≫
      Functor.isoWhiskerLeft (pullbackColourMap hm p₁ ⋙ β)
        ((tensoringRight _).mapIso ((toColoursPull hm (deRhamMap (prodSnd G Z))).app (hoObj ε)) ≪≫
          (BraidedCategory.tensorLeftIsoTensorRight a).symm)))
  have h₀ := exists_bijective_map_of_isRightAdjointOn (isStableCategory_halfTwisted L₀)
    (isStableCategory_qcoh G.deRham) (isStableCategory_qcoh (G.prod Z).deRham) hκ
  rw [StableHomotopy.map_comp (hD := isStableCategory_halfTwisted L) κ,
    StableHomotopy.map_comp (hD := isStableCategory_qcoh _) (halfTwisted L₀).ι] at h₀
  obtain ⟨ε₀, hε₀⟩ := h₀
  have w : m ≫ deRhamMap x = deRhamMap ((mapTimes G ρ).comp x) :=
    LanglandsTheory.deRhamMap_comp_eq _ _
  let e : (ofHalfTwisted L₀ ⋙ hoPull (deRhamMap ((mapTimes G ρ).comp x))) ⋙
      CoarseFunctor.toColours hm _ ≅ onRootPairs hm x ⋙ β :=
    Functor.isoWhiskerLeft (ofHalfTwisted L₀)
      (toColoursPull hm (deRhamMap ((mapTimes G ρ).comp x)) ≪≫
        Functor.isoWhiskerLeft (CoarseFunctor.toColours hm _) (pullbackColourMapOfEq hm w))
  let ε' : StableHomotopy.map _ _ κ ⋙ T ⟶ onRootPairs hm x ⋙ β :=
    Functor.whiskerRight ε₀ (CoarseFunctor.toColours hm _) ≫ e.hom
  refine _root_.MainEquivalence.exists_leftAdjoint_of_tensor (I := onRootPairs hm x) (J := J)
    (β := β) θ' t (fun N => ?_) (fun N M' => ?_) ε' fun N M' => ?_
  · obtain ⟨N, rfl⟩ : ∃ x : (halfTwisted L : SSet.{u + 1}) _⦋0⦌, hoObj x = N := ⟨N.as.as, rfl⟩
    exact h.essImage N.2 hy
  · have h₁ := h.bijective_comp_onRootPairs r (fun H hH f => (hr H hH).1 f)
      ((CoarseFunctor.toColours hm _).obj ((ofHalfTwisted L).obj N)) M'
    have h₂ := (hθ ((CoarseFunctor.toColours hm _).obj ((ofHalfTwisted L).obj N))
      ((onRootPairs hm x).obj M')).comp h₁
    convert h₂ using 1
    funext f
    let q := (pullbackColourMap hm p₂).map ((sheafToColours hm _).map r.r)
    change ((θ ≫ β.map q) ▷ β.obj (J.obj N) ≫ Functor.LaxMonoidal.μ β _ _) ≫ β.map f =
      (θ ▷ β.obj (J.obj N) ≫ Functor.LaxMonoidal.μ β _ _) ≫ β.map (q ▷ J.obj N ≫ f)
    rw [comp_whiskerRight, Functor.map_comp, Category.assoc, Category.assoc, Category.assoc,
      Functor.LaxMonoidal.μ_natural_left_assoc]
  · have h₁ := (hε₀ ((ofHalfTwisted L).obj N) M').comp
      ((Functor.FullyFaithful.ofFullyFaithful (ofHalfTwisted L)).map_bijective N
        ((StableHomotopy.map _ _ κ).obj M'))
    have h₂ := (Iso.homToEquiv (e.app M')).bijective.comp
      (((Functor.FullyFaithful.ofFullyFaithful (CoarseFunctor.toColours hm (G.prod Z).deRham)
        ).map_bijective _ _).comp h₁)
    convert h₂ using 1
    funext g
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ e.hom.app M')
      ((CoarseFunctor.toColours hm (G.prod Z).deRham).map_comp _ _).symm)

end SatakeTheory.MainEquivalence

end
