import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.CocontinuousPush
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.SheafWeights

/-!
# Sheaves from a part of a prestack

Let pullback of sheaves along `p : P ⟶ S` have left adjoints universally, and let `E` be a value of
this left adjoint.  The arrows out of tensor products with pullbacks of `E` to prestacks over `S`
only see the part over `P`.  If `p` is injective on points, `E` restricts to the sheaf that it comes
from.

See more: Gaitsgory and Rozenblyum, *A study in derived algebraic geometry*, I.3, Section 2.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_comp_of_isIso_sheafPullback`: arrows out of tensor products.
* `SatakeTheory.CoarseFunctor.isIso_map_counit_of_mono`: restriction to a part.
-/

universe u

open CategoryTheory MonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat Opposite
open InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral

noncomputable section

/-- An arrow that a functor inverts is not seen by the arrows out of the end of a universal arrow
to its values. -/
theorem CategoryTheory.Functor.IsUniversalArrowTo.bijective_comp {C D : Type*} [Category* C]
    [Category* D] {G : D ⥤ C} {M : C} {N : D} {η : M ⟶ G.obj N} (h : G.IsUniversalArrowTo η)
    {W W' : D} (w : W ⟶ W') [IsIso (G.map w)] : Function.Bijective fun g : N ⟶ W => g ≫ w := by
  have e : (fun g : N ⟶ W' => η ≫ G.map g) ∘ (fun g : N ⟶ W => g ≫ w) =
      (asIso (G.map w)).homToEquiv ∘ fun g : N ⟶ W => η ≫ G.map g :=
    funext fun g => by simp
  exact (Function.Bijective.of_comp_iff' (h W') _).1 (e ▸ (Equiv.bijective _).comp (h W))

/-- Fully faithful functors do not change whether composition with an arrow is bijective. -/
theorem CategoryTheory.Functor.FullyFaithful.bijective_comp_iff {C D : Type*} [Category* C]
    [Category* D] {G : C ⥤ D} (hG : G.FullyFaithful) {T W W' : C} {t : D} (i : t ≅ G.obj T)
    (w : W ⟶ W') : (Function.Bijective fun g : t ⟶ G.obj W => g ≫ G.map w) ↔
      Function.Bijective fun g : T ⟶ W => g ≫ w := by
  have h (W : C) : Function.Bijective fun g : T ⟶ W => i.hom ≫ G.map g :=
    i.symm.homFromEquiv.bijective.comp (hG.map_bijective _ _)
  have e : (fun g : t ⟶ G.obj W => g ≫ G.map w) ∘ (fun g : T ⟶ W => i.hom ≫ G.map g) =
      (fun g : T ⟶ W' => i.hom ≫ G.map g) ∘ fun g : T ⟶ W => g ≫ w :=
    funext fun g => by simp
  rw [← Function.Bijective.of_comp_iff _ (h W), e, Function.Bijective.of_comp_iff' (h W')]

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {P S B Q : Prestack k} {p : P ⟶ S} {q : Q ⟶ P}
  {b : Q ⟶ B} {r : B ⟶ S}

/-- **Arrows out of tensor products with a sheaf from a part** only see the restrictions to it. -/
theorem bijective_comp_of_isIso_sheafPullback (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations p.hom.left)
    (sq : IsPullback q.hom.left b.hom.left p.hom.left r.hom.left) {F : sheafColours P}
    {E : sheafColours S} {η : F ⟶ (colourPullback p).obj E}
    (hη : (colourPullback p).IsUniversalArrowTo η) {T : qcohHo.obj (op B)} {n : SheafClasses B}
    (hT : toSkeleton ((toSheafColours B).obj T) = n * pullbackClass r (toSkeleton E))
    {G G' : qcohHo.obj (op B)} (w : G ⟶ G') [IsIso ((sheafPullback b).map w)] :
    Function.Bijective fun g : T ⟶ G => g ≫ w := by
  have : (toSheafColours B).IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨K, rfl⟩ := Quotient.exists_rep n
  obtain ⟨e, -, he⟩ := exists_colourPullback_square
    (show q ≫ p = b ≫ r from ObjectProperty.hom_ext _ (Over.OverMorphism.ext sq.w))
  have hu := isUniversalArrowTo_pullback_tensor hp hp' sq (fun A => ⟨_, he A⟩) hη K
  obtain ⟨i⟩ : Nonempty ((toSheafColours B).obj T ≅ (colourPullback r).obj E ⊗ K) :=
    CategoryTheory.toSkeleton_eq_toSkeleton_iff.1 (by
      rw [Skeleton.toSkeleton_tensorObj, Tori.toSkeleton_colourPullback, hT, mul_comm])
  have : IsIso ((colourPullback b).map ((toSheafColours B).map w)) :=
    (NatIso.isIso_map_iff (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback b)) w).2
      (inferInstanceAs (IsIso ((toSheafColours Q).map ((sheafPullback b).map w))))
  exact ((Functor.FullyFaithful.ofFullyFaithful (toSheafColours B)).bijective_comp_iff i.symm w).1
    (hu.bijective_comp ((toSheafColours B).map w))

/-- **Sheaves from a part** restrict to the sheaves they come from. -/
theorem isIso_map_counit_of_mono (hp : IsUniversallyLeftAdjointable p)
    (hp' : SSet.leftFibrations p.hom.left) [Mono p.hom.left]
    {L : qcohHo.obj (op P) ⥤ qcohHo.obj (op S)} (adj : L ⊣ sheafPullback p)
    (M : qcohHo.obj (op S)) : IsIso ((sheafPullback p).map (adj.counit.app M)) := by
  have := quasicategory_dgAlgebra k
  have : SSet.InnerFibration (moduleFamilyProj k) := (isCoCartesianFamily_moduleFamilyProj k).1.1
  have := quasicategory_moduleFamily k
  have h₁ : sheafPullback (𝟙 P) = 𝟭 _ := sheafPullback_id _
  have : (sheafPullback (𝟙 P)).IsEquivalence := h₁ ▸ inferInstance
  have h (N) : IsIso (adj.unit.app N) := by
    have w : 𝟙 P ≫ p = 𝟙 P ≫ p := rfl
    have h := ((hp.isLeftAdjointableAt_field (𝟙 _)).isKeptUniversal_of_isPullback hp'
      (IsKernelPair.id_of_mono p.hom.left) w (adj.isUniversalArrowTo_unit N)).isIso_of_isEquivalence
    have := @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ inferInstance h
    exact isIso_of_reflects_iso _ (sheafPullback (𝟙 P))
  exact IsIso.of_isIso_fac_left (adj.right_triangle_components M)

end SatakeTheory.CoarseFunctor

end
