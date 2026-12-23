import Canon.Lemmas.IntegralTransform.KernelMap.Basic
import Canon.Lemmas.LanglandsTheory.PushAmplitude.Proofs.PushCounit
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.VanishingProducts

/-!
# Direct images on modifications

A crystal on a product that lives over a piece of one factor has the same direct image on the other
factor as its pullback to a modification that does not change the piece.

## Main results

* `LanglandsTheory.vanishesOff_of_sheafClass_eq_mul`: products live where a factor does.
* `LanglandsTheory.isUniversalArrowTo_map_of_isPullback`: the direct image on a modification.
* `LanglandsTheory.exists_isPullback_whiskerRight`: modifications of products.
-/

universe u

open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory Opposite
open DerivedGeometry DerivedGeometry.Prestack SSet Simplicial InfinityCat SatakeTheory

noncomputable section

namespace LanglandsTheory

variable {k : Type u} [Field k]

section Support

variable [CharZero k] {X : Over (Spec (CommRingCat.of k))} {U : Set X.left}
  {F M : (QCoh ((schemeDeRham k).obj X) : SSet.{u + 1}) _⦋0⦌}

/-- **Products of crystals have no values where a factor has none.** -/
theorem vanishesOff_of_sheafClass_eq_mul {c : SheafClasses ((schemeDeRham k).obj X)}
    (h : sheafClass F = c * sheafClass M) (hM : vanishesOff X U (SSet.hoObj M)) :
    vanishesOff X U (SSet.hoObj F) :=
  (vanishesOff_hoObj_iff F).2 fun R p hp hR hU n =>
    valueVanishes_of_sheafClass_eq_mul
      (P := ClassicalPrestack.ofFunctor ((Scheme.schemePoints (CommRingCat.of k)).obj X)) h
      (fun m => (vanishesOff_hoObj_iff M).1 hM R p hp hR hU m) n

end Support

section Modification

variable [CharZero k] {X' X : Over (Spec (CommRingCat.of k))} (π : X' ⟶ X) [IsProper π.left]
  (hX : IsSeparatedFiniteType X) {U : Scheme.{u}} {j : U ⟶ X'.left} {i : U ⟶ X.left}
  [IsImmersion i] (hpb : IsPullback j (𝟙 U) π.left i)

include hX hpb in
/-- **The direct image of a crystal may be computed on a modification** that changes nothing where
the crystal has values. -/
theorem isUniversalArrowTo_map_of_isPullback {B : Prestack k} {p : (schemeDeRham k).obj X ⟶ B}
    {p' : (schemeDeRham k).obj X' ⟶ B} (hp : (schemeDeRham k).map π ≫ p = p')
    {F : qcohHo.obj (op ((schemeDeRham k).obj X))} (hF : vanishesOff X (Set.range i) F)
    {N : qcohHo.obj (op B)} {η : F ⟶ (sheafPullback p).obj N}
    (hη : (sheafPullback p).IsUniversalArrowTo η) :
    (sheafPullback p').IsUniversalArrowTo ((sheafPullback ((schemeDeRham k).map π)).map η ≫
      eqToHom (CategoryTheory.Functor.congr_obj
        (hp ▸ sheafPullback_comp ((schemeDeRham k).map π) p) N).symm) := by
  have h := Functor.IsUniversalArrowTo.of_comp (hp ▸ sheafPullback_comp ((schemeDeRham k).map π) p)
    (isUniversalArrowTo_id_of_isPullback π hX j i hpb F hF) hη
  rwa [Category.id_comp] at h

end Modification

section Products

variable (Z : Over (Spec (CommRingCat.of k))) {T T' : Over (Spec (CommRingCat.of k))} (a : T' ⟶ T)
  {U : Scheme.{u}} {j : U ⟶ T'.left} {i : U ⟶ T.left} [IsImmersion i]

/-- **Products with a modification** that does not change a piece. -/
theorem exists_isPullback_whiskerRight (h : IsPullback j (𝟙 U) a.left i) :
    ∃ (V : Scheme.{u}) (j' : V ⟶ (T' ⊗ Z).left) (i' : V ⟶ (T ⊗ Z).left), IsImmersion i' ∧
      Set.range i' = (fst T Z).left ⁻¹' Set.range i ∧ IsPullback j' (𝟙 V) (a ▷ Z).left i' := by
  have h₁ : IsPullback (fst T' Z).left (a ▷ Z).left a.left (fst T Z).left :=
    (IntegralTransform.PushPull.isPullback_fst_whiskerRight a Z).map (Over.forget _)
  have h₂ := (IsPullback.of_vert_isIso ⟨by simp⟩ : IsPullback (pullback.snd (fst T Z).left i)
    (𝟙 _) (𝟙 U) (pullback.snd (fst T Z).left i)).paste_horiz h
  rw [← pullback.condition] at h₂
  exact ⟨_, _, pullback.fst (fst T Z).left i, inferInstance, Scheme.Pullback.range_fst _ _,
    .of_right' h₂ h₁⟩

end Products

end LanglandsTheory

end
