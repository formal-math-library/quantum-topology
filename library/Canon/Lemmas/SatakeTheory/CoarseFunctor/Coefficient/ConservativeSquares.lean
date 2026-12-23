import Canon.Lemmas.CategoryTheory.Triangulated.ConservativeLocalizing
import Canon.Lemmas.CategoryTheory.Triangulated.RightAdjointExistence
import Canon.Lemmas.CategoryTheory.UniversalArrowShift

/-!
# Couniversal arrows detected by conservative functors

An arrow `Ψ V ⟶ A` is couniversal if every arrow from a value of `Ψ` to `A` factors through it in
one way.  Let `Q` and `Q'` be the sides of a square from `Ψ` to `Ψ'` that carries universal arrows
of `Q` to universal arrows of `Q'`, where `Ψ` and `Q` are exact functors of triangulated categories
that preserve coproducts.  If `Q` has a left adjoint and detects zero objects, then an arrow
`Ψ V ⟶ A` is couniversal as soon as its image is: the objects from which it is bijective are closed
under triangles and coproducts and contain the values of the left adjoint.

See more: Lurie, *Higher algebra*, Definition 4.7.4.13.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_of_conservative`: the statement.
-/

universe w

open CategoryTheory Limits Pretriangulated Triangulated
open scoped ZeroObject

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [HasShift C ℤ] [HasZeroObject C]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [Preadditive D] [HasShift D ℤ]
  [HasZeroObject D] [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] {Ψ : C ⥤ D}
  [Ψ.CommShift ℤ] [Ψ.IsTriangulated] {V : C} {A : D} (θ : Ψ.obj V ⟶ A)

/-- The objects from all of whose translates an arrow is bijective. -/
def shiftBijectiveFrom : ObjectProperty C := fun Z => ∀ n : ℤ, bijectiveFrom Ψ θ (Z⟦n⟧)

instance : (shiftBijectiveFrom θ).IsClosedUnderIsomorphisms :=
  ⟨fun e hX n => (bijectiveFrom Ψ θ).prop_of_iso ((shiftFunctor C n).mapIso e) (hX n)⟩

instance : (shiftBijectiveFrom θ).IsStableUnderShift ℤ where
  isStableUnderShiftBy m := ⟨fun X hX n =>
    (bijectiveFrom Ψ θ).prop_of_iso ((shiftFunctorAdd C m n).app X) (hX (m + n))⟩

instance : (shiftBijectiveFrom θ).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n => by
    have hz := (shiftFunctor C n).map_isZero (isZero_zero C)
    exact ⟨fun f g _ => hz.eq_of_src f g, fun k => ⟨0, (Ψ.map_isZero hz).eq_of_src _ _⟩⟩⟩
  toIsTriangulatedClosed₂ := .mk' fun T hT h₁ h₃ n =>
    bijectiveFrom_obj₂ θ (Triangle.shift_distinguished T hT n) (h₁ n)
      ((bijectiveFrom Ψ θ).prop_of_iso ((shiftFunctorAdd C n 1).app T.obj₁) (h₁ _)) (h₃ n)
      ((bijectiveFrom Ψ θ).prop_of_iso ((shiftFunctorAdd C n (-1)).app T.obj₃) (h₃ _))

variable [∀ J : Type w, PreservesColimitsOfShape (Discrete J) Ψ]

instance (J : Type w) : (shiftBijectiveFrom θ).IsClosedUnderColimitsOfShape (Discrete J) :=
  ⟨fun _ ⟨p⟩ n => (bijectiveFrom_isClosedUnderColimitsOfShape θ (Discrete J)).colimitsOfShape_le
    _ ⟨⟨p.toColimitPresentation.map (shiftFunctor C n), fun j => p.prop_diag_obj j n⟩⟩⟩

variable {θ} {C' D' : Type*} [Category* C'] [Category* D'] {Ψ' : C' ⥤ D'} {Q : C ⥤ C'}
  {Q' : D ⥤ D'} [CategoryTheory.IsTriangulated C] [HasCoproducts.{w} C] [Preadditive C']
  [HasShift C' ℤ] [HasZeroObject C'] [∀ n : ℤ, (shiftFunctor C' n).Additive] [Pretriangulated C']
  [Q.CommShift ℤ] [Q.IsTriangulated] [PreservesColimitsOfShape (Discrete (ULift.{w} ℕ)) Q]
  [Q.IsRightAdjoint] (s : Q ⋙ Ψ' ≅ Ψ ⋙ Q')

/-- **Couniversal arrows are detected** by a conservative functor in a square that keeps universal
arrows. -/
theorem bijective_of_conservative (hQ : ∀ X : C, IsZero (Q.obj X) → IsZero X)
    (hs : ∀ {P : C'} {R : C} {η : P ⟶ Q.obj R}, Q.IsUniversalArrowTo η →
      Q'.IsUniversalArrowTo (Ψ'.map η ≫ s.hom.app R))
    (hθ : ∀ P, Function.Bijective fun φ : P ⟶ Q.obj V => Ψ'.map φ ≫ s.hom.app V ≫ Q'.map θ)
    (Z : C) : Function.Bijective fun φ : Z ⟶ V => Ψ.map φ ≫ θ := by
  have key {P : C'} {R : C} {η : P ⟶ Q.obj R} (hη : Q.IsUniversalArrowTo η) :
      bijectiveFrom Ψ θ R := by
    refine (Function.Bijective.of_comp_iff' (hs hη A) _).1 ?_
    refine (congrArg Function.Bijective (funext fun f => ?_)).mp ((hθ P).comp (hη V))
    have hn := s.hom.naturality f
    dsimp at hn
    simp [reassoc_of% hn]
  exact (bijectiveFrom Ψ θ).prop_of_iso ((shiftFunctorZero C ℤ).app Z)
    (CompactLocalizing.prop_of_conservative.{w} (A := PUnit.{w + 1}) (fun _ => Q)
      (shiftBijectiveFrom θ) (fun _ => Adjunction.ofIsRightAdjoint Q) (fun X hX => hQ X (hX ⟨⟩))
      (fun _ X n => key (((Adjunction.ofIsRightAdjoint Q).isUniversalArrowTo_unit _).shift n)) Z 0)

end SatakeTheory.CoarseFunctor
