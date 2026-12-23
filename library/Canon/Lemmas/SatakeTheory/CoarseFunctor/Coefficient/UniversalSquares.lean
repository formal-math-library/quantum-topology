import Canon.Lemmas.CategoryTheory.UniversalArrowSquare

/-!
# Couniversal arrows in squares of functors

An arrow `Ψ V ⟶ A` is couniversal if every arrow from a value of `Ψ` to `A` factors through it in
one way.  Let `Q` and `Q'` be the sides of a square from `Ψ` to `Ψ'`, and let the square carry
universal arrows of `Q` to universal arrows of `Q'`.  If `Q` has a left adjoint, the square carries
couniversal arrows of `Ψ` to couniversal arrows of `Ψ'`.

See more: Lurie, *Higher algebra*, Definition 4.7.4.13.

## Main results

* `SatakeTheory.CoarseFunctor.bijective_map_of_universal`: the statement.
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D'] {Ψ : C ⥤ D}
  {Ψ' : C' ⥤ D'} {Q : C ⥤ C'} {Q' : D ⥤ D'} [Q.IsRightAdjoint] (s : Q ⋙ Ψ' ≅ Ψ ⋙ Q')
  (hs : ∀ {P : C'} {R : C} {η : P ⟶ Q.obj R}, Q.IsUniversalArrowTo η →
    Q'.IsUniversalArrowTo (Ψ'.map η ≫ s.hom.app R))

include hs in
/-- **Couniversal arrows are kept** by a square that keeps the universal arrows of its sides. -/
theorem bijective_map_of_universal {V : C} {A : D} {θ : Ψ.obj V ⟶ A}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ V => Ψ.map φ ≫ θ) (P : C') :
    Function.Bijective fun φ : P ⟶ Q.obj V => Ψ'.map φ ≫ s.hom.app V ≫ Q'.map θ := by
  have hη := (Adjunction.ofIsRightAdjoint Q).isUniversalArrowTo_unit P
  refine (Function.Bijective.of_comp_iff _ (hη V)).1 ?_
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp ((hs hη A).comp (hθ _))
  have hn := s.hom.naturality f
  dsimp at hn
  simp [reassoc_of% hn]

end SatakeTheory.CoarseFunctor
