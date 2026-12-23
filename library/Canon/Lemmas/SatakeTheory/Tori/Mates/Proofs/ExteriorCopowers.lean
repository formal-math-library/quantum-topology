import Canon.Lemmas.LanglandsSpectral.RK1.DerivedPointClass.Proofs.ColourClasses
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorInvariants
import Canon.Lemmas.SatakeTheory.Tori.Mates.Copowers
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.AffineSections
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.FieldSections
import Canon.Lemmas.SatakeTheory.Tori.Mates.TensorFamilies

/-!
# Exterior products with sheaves whose global sections are in degree zero

Let `W` be a perfect stack and `K` a sheaf on it with global sections in degree zero.  By base
change and the projection formula `K` acts as a copower of the structure sheaf on exterior products
with sheaves on any other prestack.

See more: Ben-Zvi, Francis and Nadler, *Integral transforms and Drinfeld centers*,
Proposition 3.10.

## Main results

* `SatakeTheory.exists_actsAsCopower_exterior`
* `SatakeTheory.exists_actsAsCopower_exterior_pushforward`: pushforwards of structure sheaves of
  affine schemes.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite SSet MonoidalCategory CartesianMonoidalCategory
  DerivedGeometry DerivedGeometry.Prestack InfinityCat InfinityCat.Operators
  InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral LanglandsSpectral.RankOne
open SSet.Truncated (mapHomotopyCategory)

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hq : IsCoCartesianFamily (moduleFamilyProj k)} {W : Prestack k}

attribute [local instance] hasShiftColours

/-- **Exterior products with a sheaf whose global sections are in degree zero** are couniversal
copowers. -/
theorem exists_actsAsCopower_exterior (hW : IsPerfectArtinStack W)
    {K : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    (hK : ∀ n : ℤ, n ≠ 0 →
      Subsingleton ((𝟙_ (ColoursQCoh hq W))⟦n⟧ ⟶ (hoToColours hq W).obj K)) :
    ∃ (B : Type u) (q : B → (hoObj (structureSheaf W) ⟶ K)), ∀ {D : Prestack k}
      {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
        (QCoh (prod W D) : SSet.{u + 1})}, (qcohMonoidal hq (prod W D)).IsTensorProduct T →
      ActsAsCopower (hoPair (QCoh D : SSet.{u + 1}) (QCoh W : SSet.{u + 1}) ⋙
        mapHomotopyCategory ((truncation 2).map
          (lift (fst _ _ ≫ underlyingPullback (prod.snd W D))
            (snd _ _ ≫ underlyingPullback (prod.fst W D)) ≫ T))) q := by
  have hE (Z : Prestack k) : (hoToColours hq Z).IsEquivalence :=
    isEquivalence_underlyingToColours (qcohMonoidal hq Z)
  obtain ⟨S, a, -⟩ := exists_pushforward_toPoint hq W hW.2.1 hW.2.2
  have := isLeftAdjoint_colourFunctor (C := qcohMonoidal hq (point k)) (D := qcohMonoidal hq W)
    (isSymMonFunctor_pullback hq (toPoint W)) a
  let adj := CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (toPoint W))
  obtain ⟨B, v, hv⟩ := exists_isColimit_sections adj hK
  choose q hq' using fun b => (hoToColours hq W).map_surjective ((colourUnit hq W).inv ≫ v b)
  refine ⟨B, q, fun {D T} hT => ?_⟩
  have := isLeftAdjoint_pullback_prodSnd (hq := hq) hW D
  have h := (actsAsCopower_tensor (CategoryTheory.Adjunction.ofIsLeftAdjoint _) fun N =>
    Tori.nonempty_isColimit_exteriorSections hW adj
      (CategoryTheory.Adjunction.ofIsLeftAdjoint (pullbackColourMap hq (prod.snd W D)))
        hv N).of_unit_iso (colourUnit hq W).symm
  obtain ⟨i⟩ := nonempty_hoPair_tensor_iso (C := qcohMonoidal hq (prod W D)) hT
    (underlyingPullback (prod.snd W D)) (underlyingPullback (prod.fst W D))
  have e (Z : Prestack k) (f : prod W D ⟶ Z) : hoToColours hq Z ⋙ pullbackColourMap hq f ≅
      mapHomotopyCategory ((truncation 2).map (underlyingPullback f)) ⋙ hoToColours hq _ :=
    underlyingToColoursIso (C := qcohMonoidal hq Z) (D := qcohMonoidal hq (prod W D))
      (isSymMonFunctor_pullback hq f)
  have j : (hoToColours hq D).prod (hoToColours hq W) ⋙
      (pullbackColourMap hq (prod.snd W D)).prod (pullbackColourMap hq (prod.fst W D)) ⋙
        tensor _ ≅ _ :=
    Functor.isoWhiskerRight (NatIso.prod (e D (prod.snd W D)) (e W (prod.fst W D))) (tensor _)
  have h' := ActsAsCopower.prod_comp (P := hoToColours hq D) (P' := hoToColours hq W) (q := q)
    ((congrArg (ActsAsCopower _) (funext hq')).mpr h)
  exact (ActsAsCopower.comp_iff (hoToColours hq (prod W D))).1 (h'.of_iso (j ≪≫ i))

/-- **Exterior products with the pushforward of the structure sheaf of an affine scheme** are
couniversal copowers. -/
theorem exists_actsAsCopower_exterior_pushforward (hW : IsPerfectArtinStack W)
    {A : CommAlgCat.{u} k} {f : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ A)) ⟶ W} {S : ColoursQCoh hq _ ⥤ ColoursQCoh hq W}
    (adj : pullbackColourMap hq f ⊣ S) {K : hoFunctor.obj (QCoh W : SSet.{u + 1})}
    (i : (hoToColours hq W).obj K ≅ S.obj (𝟙_ _)) :
    ∃ (B : Type u) (q : B → (hoObj (structureSheaf W) ⟶ K)), ∀ {D : Prestack k}
      {T : (QCoh (prod W D) : SSet.{u + 1}) ⊗ (QCoh (prod W D) : SSet.{u + 1}) ⟶
        (QCoh (prod W D) : SSet.{u + 1})}, (qcohMonoidal hq (prod W D)).IsTensorProduct T →
      ActsAsCopower (hoPair (QCoh D : SSet.{u + 1}) (QCoh W : SSet.{u + 1}) ⋙
        mapHomotopyCategory ((truncation 2).map
          (lift (fst _ _ ≫ underlyingPullback (prod.snd W D))
            (snd _ _ ≫ underlyingPullback (prod.fst W D)) ≫ T))) q :=
  exists_actsAsCopower_exterior hW fun _ hn =>
    have := subsingleton_unit_shift_hom_pushforward
      (AffineOpenPoints.isStronglyInitial_identityPoint _) (Prestack.Spec.proj_identityPoint _)
      adj hn
    i.homToEquiv.subsingleton

end SatakeTheory

end
