import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CurveDuality
import Canon.Lemmas.SatakeTheory.Existence.Invariants.Proofs.ExteriorInvariants

/-!
# Direct images along a perfect cover

Let `q : Y ⟶ T` be a perfect cover and let `N` be the sheaf on `T` induced from a dualisable sheaf
on `Y`.  For every product `Z` of a prestack `W` with `T` the functor that tensors pullbacks from
`W` with `N` has a right adjoint.

See more: Gaitsgory and Rozenblyum, *Crystals and D-modules*, 2.2.

## Main results

* `SatakeTheory.CoarseFunctor.Vanishing.exists_couniversal_of_isPerfectCover`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory SSet InfinityCat InfinityCat.Operators
  DerivedGeometry DerivedGeometry.Prestack LanglandsSpectral LanglandsSpectral.RankOne
  LanglandsStatement Functor.LaxMonoidal
open InfinityCat.SymmetricMonoidalInfinityCategory

noncomputable section

namespace SatakeTheory.CoarseFunctor.Vanishing

section Square

variable {T Y Z V W : Type*} [Category* T] [Category* Y] [Category* Z] [Category* V] [Category* W]
  [MonoidalCategory Y] [MonoidalCategory Z] [BraidedCategory Z] [MonoidalCategory V] {q : T ⥤ Y}
  {p : T ⥤ Z} {a : Z ⥤ V} {b : Y ⥤ V} [a.Monoidal] [b.Monoidal]
  {w : W ⥤ Z} {f : W ⥤ V} (c : w ⋙ a ≅ f) (s : q ⋙ b ≅ p ⋙ a)
  (hu : ∀ (K : Z) {P : Y} {R : T} {η : P ⟶ q.obj R}, q.IsUniversalArrowTo η →
    a.IsUniversalArrowTo (b.map η ▷ a.obj K ≫ (squareTensor s K).hom.app R))

include c hu in
/-- Direct images descend along a square that keeps universal arrows. -/
theorem exists_couniversal_of_square [f.IsLeftAdjoint] {P P' : Y} [ExactPairing P' P] {N : T}
    {η : P ⟶ q.obj N} (hη : q.IsUniversalArrowTo η) (E : Z) :
    ∃ (A : W) (θ : w.obj A ⊗ p.obj N ⟶ E),
      ∀ B, Function.Bijective fun φ : B ⟶ A => w.map φ ▷ p.obj N ≫ θ := by
  let _ := Functor.Monoidal.mapExactPairing b P' P
  let u (K : Z) := b.map η ▷ a.obj K ≫ (squareTensor s K).hom.app N
  have hu' {K K' : Z} (κ : K ⟶ K') :
      b.obj P ◁ a.map κ ≫ u K' = u K ≫ a.map (p.obj N ◁ κ) := by
    simp only [u, squareTensor_hom_app, Category.assoc]
    rw [whisker_exchange_assoc, whisker_exchange_assoc]
    exact congrArg (_ ≫ _ ≫ ·) (μ_natural_right (F := a) _ κ)
  let M := b.obj P' ⊗ a.obj E
  let L (B : W) := tensorLeftHomEquiv (a.obj (w.obj B)) (b.obj P') (b.obj P) (a.obj E)
  let t (B : W) (x : w.obj B ⊗ p.obj N ⟶ E) := u (w.obj B) ≫ a.map ((β_ _ _).hom ≫ x)
  let adj := Adjunction.ofIsLeftAdjoint f
  have ht (B : W) : Function.Bijective (t B) :=
    (hu (w.obj B) hη E).comp (β_ (p.obj N) (w.obj B)).symm.homFromEquiv.bijective
  let e (B : W) : (w.obj B ⊗ p.obj N ⟶ E) ≃ (B ⟶ f.rightAdjoint.obj M) :=
    (Equiv.ofBijective _ (ht B)).trans ((L B).trans
      ((c.app B).homFromEquiv.trans (adj.homEquiv B M)))
  have he {A B : W} (φ : B ⟶ A) (x : w.obj A ⊗ p.obj N ⟶ E) :
      e B (w.map φ ▷ p.obj N ≫ x) = φ ≫ e A x := by
    have h : L B (t B (w.map φ ▷ p.obj N ≫ x)) = a.map (w.map φ) ≫ L A (t A x) := by
      refine (L B).symm.injective ?_
      rw [Equiv.symm_apply_apply, tensorLeftHomEquiv_symm_naturality, Equiv.symm_apply_apply]
      dsimp only [t]
      rw [← BraidedCategory.braiding_naturality_right_assoc, a.map_comp, reassoc_of% hu']
    refine (congrArg (adj.homEquiv B M) ((congrArg (c.inv.app B ≫ ·) h).trans
      (c.inv.naturality_assoc φ _).symm)).trans (adj.homEquiv_naturality_left φ _)
  refine ⟨f.rightAdjoint.obj M, (e _).symm (𝟙 _), fun B => ?_⟩
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp (e B).symm.bijective
  rw [Equiv.symm_apply_eq, he, Equiv.apply_symm_apply, Category.comp_id]

end Square

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {Y T W Z : Prestack k}

/-- **Direct images along the projection from a product** with the target of a perfect cover: the
functor that tensors pullbacks with an induced sheaf has a right adjoint. -/
theorem exists_couniversal_of_isPerfectCover {q : Y ⟶ T} (hq : IsPerfectCover q)
    {P P' : ColoursQCoh hm Y} [ExactPairing P' P] {N : ColoursQCoh hm T}
    {η : P ⟶ (pullbackColourMap hm q).obj N} (hη : (pullbackColourMap hm q).IsUniversalArrowTo η)
    {w : Z ⟶ W} {p : Z ⟶ T} (hZ : IsIso (prod.lift w p)) (E : ColoursQCoh hm Z) :
    ∃ (A : ColoursQCoh hm W)
      (θ : (pullbackColourMap hm w).obj A ⊗ (pullbackColourMap hm p).obj N ⟶ E),
        ∀ B, Function.Bijective fun φ : B ⟶ A =>
          (pullbackColourMap hm w).map φ ▷ (pullbackColourMap hm p).obj N ≫ θ := by
  obtain ⟨a, s, -, ha, hu⟩ :=
    exists_coverSquare hm hZ hq.isUniversallyLeftAdjointable hq.leftFibrations
  have h : (prodSwap W Y).hom ≫ prod.snd Y W = a ≫ w := (prod.lift_snd _ _).trans ha.symm
  have := isLeftAdjoint_pullback_prodSnd (hq := hm) hq.isPerfectArtinStack W
  have : (pullbackColourMap hm (prodSwap W Y).hom).IsEquivalence :=
    isEquivalence_pullbackColourMap hm _ (isEquivalence_points_of_isPointwiseEquivalence
      (isPointwiseEquivalence_of_isIso _))
  have : (pullbackColourMap hm (a ≫ w)).IsLeftAdjoint := by
    rw [← h]
    exact Functor.isLeftAdjoint_of_iso (pullbackColourMapComp hm (prodSwap W Y).hom (prod.snd Y W))
  exact exists_couniversal_of_square (P' := P') (pullbackColourMapComp hm a w) s hu hη E

end SatakeTheory.CoarseFunctor.Vanishing

end
