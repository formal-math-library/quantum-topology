import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.TensorArrow
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.UniversalSquares

/-!
# Descent of the projection formula

Let `s` be a monoidal square from the sides `Q` and `Q'` to monoidal functors `F` and `F'`, and let
`K` be an object of the target of `F`.  Then `F` followed by the tensor product with `K` goes to
`F'` followed by the tensor product with `Q' K`.  If this square keeps the universal arrows of its
sides and couniversal arrows for `F'` and `Q' K` may be tensored with the images of objects, then
the images of the couniversal arrows `F V ⊗ K ⟶ A`, tensored with those of objects, are couniversal.

See more: Lurie, *Higher algebra*, Definition 4.7.4.13.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.squareTensor`: the square with a tensor product.
* `SatakeTheory.CoarseFunctor.bijective_map_tensorArrow`: images of couniversal arrows.
-/

open CategoryTheory Limits MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.CoarseFunctor

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [MonoidalCategory C] [MonoidalCategory D] [MonoidalCategory C'] [MonoidalCategory D'] {F : C ⥤ D}
  {F' : C' ⥤ D'} {Q : C ⥤ C'} {Q' : D ⥤ D'} [F.Monoidal] [F'.Monoidal] [Q.Monoidal] [Q'.Monoidal]
  (s : Q ⋙ F' ≅ F ⋙ Q') (K : D)

/-- The tensor products with an object and its image, in a square. -/
def squareTensor : Q ⋙ F' ⋙ tensorRight (Q'.obj K) ≅ (F ⋙ tensorRight K) ⋙ Q' :=
  Functor.isoWhiskerRight s (tensorRight (Q'.obj K)) ≪≫
    NatIso.ofComponents (fun V => Functor.Monoidal.μIso Q' (F.obj V) K) fun f =>
      μ_natural_left (F := Q') (F.map f) K

omit [MonoidalCategory C] [MonoidalCategory C'] [F.Monoidal] [F'.Monoidal] [Q.Monoidal] in
/-- The components of the square with a tensor product. -/
theorem squareTensor_hom_app (V : C) :
    (squareTensor s K).hom.app V = s.hom.app V ▷ Q'.obj K ≫ μ Q' (F.obj V) K :=
  rfl

variable [NatTrans.IsMonoidal s.hom] {K}

/-- The image of an arrow tensored with the image of an object. -/
theorem squareTensor_tensorArrow (N : C) {V : C} {A : D} (θ : F.obj V ⊗ K ⟶ A) :
    F'.map (μ Q N V) ▷ Q'.obj K ≫ (squareTensor s K).hom.app (N ⊗ V) ≫
        Q'.map (tensorArrow F N θ) =
      tensorArrow F' (Q.obj N) ((squareTensor s K).hom.app V ≫ Q'.map θ) ≫
        s.hom.app N ▷ Q'.obj A ≫ μ Q' (F.obj N) A := by
  have h := NatTrans.IsMonoidal.tensor (τ := s.hom) N V
  simp only [Functor.LaxMonoidal.comp_μ] at h
  have h' : F'.map (μ Q N V) ≫ s.hom.app (N ⊗ V) ≫ Q'.map (δ F N V) =
      δ F' (Q.obj N) (Q.obj V) ≫ (s.hom.app N ⊗ₘ s.hom.app V) ≫ μ Q' (F.obj N) (F.obj V) := by
    rw [← cancel_epi (μ F' (Q.obj N) (Q.obj V)), ← cancel_mono (Q'.map (μ F N V))]
    simpa [← Q'.map_comp] using h
  calc _ = (F'.map (μ Q N V) ≫ s.hom.app (N ⊗ V) ≫ Q'.map (δ F N V)) ▷ Q'.obj K ≫
        μ Q' (F.obj N ⊗ F.obj V) K ≫ Q'.map (α_ (F.obj N) (F.obj V) K).hom ≫
          Q'.map (F.obj N ◁ θ) := by
        simp [squareTensor_hom_app, tensorArrow]
    _ = _ := by
        rw [h']
        simp only [squareTensor_hom_app, tensorArrow, comp_whiskerRight, Category.assoc,
          MonoidalCategory.whiskerLeft_comp, Functor.LaxMonoidal.associativity_assoc,
          ← μ_natural_right, tensorHom_def']
        simp [whisker_exchange_assoc]

variable [Q.IsRightAdjoint]
  (hs : ∀ {P : C'} {R : C} {η : P ⟶ Q.obj R}, Q.IsUniversalArrowTo η →
    Q'.IsUniversalArrowTo (F'.map η ▷ Q'.obj K ≫ (squareTensor s K).hom.app R))

include hs in
/-- **The image of a couniversal arrow tensored with the image of an object** is couniversal if
tensoring keeps couniversal arrows after `Q` and `Q'`. -/
theorem bijective_map_tensorArrow {N : C}
    (h : ∀ {V : C'} {A : D'} {θ : F'.obj V ⊗ Q'.obj K ⟶ A},
      (∀ P, Function.Bijective fun φ : P ⟶ V => F'.map φ ▷ Q'.obj K ≫ θ) → ∀ P,
        Function.Bijective fun φ : P ⟶ Q.obj N ⊗ V =>
          F'.map φ ▷ Q'.obj K ≫ tensorArrow F' (Q.obj N) θ)
    {V : C} {A : D} {θ : F.obj V ⊗ K ⟶ A}
    (hθ : ∀ Z, Function.Bijective fun φ : Z ⟶ V => F.map φ ▷ K ≫ θ) (P : C') :
    Function.Bijective fun φ : P ⟶ Q.obj (N ⊗ V) => F'.map φ ▷ Q'.obj K ≫
      (squareTensor s K).hom.app (N ⊗ V) ≫ Q'.map (tensorArrow F N θ) := by
  have hV := h (bijective_map_of_universal (Ψ := F ⋙ tensorRight K) (squareTensor s K) hs hθ) P
  refine (congrArg Function.Bijective (funext fun f => ?_)).mp
    ((((asIso (s.hom.app N ▷ Q'.obj A ≫ μ Q' (F.obj N) A)).homToEquiv.bijective).comp hV).comp
      (Functor.Monoidal.μIso Q N V).symm.homToEquiv.bijective)
  have hf : F'.map (f ≫ δ Q N V) ▷ Q'.obj K ≫ F'.map (μ Q N V) ▷ Q'.obj K =
      F'.map f ▷ Q'.obj K := by
    rw [← comp_whiskerRight, ← F'.map_comp, Category.assoc, Functor.Monoidal.δ_μ, Category.comp_id]
  exact (Category.assoc _ _ _).trans ((congrArg (F'.map (f ≫ δ Q N V) ▷ Q'.obj K ≫ ·)
    (squareTensor_tensorArrow s N θ).symm).trans ((reassoc_of% hf) _))

end SatakeTheory.CoarseFunctor
