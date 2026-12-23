/-
A braided functor of two variables is the tensor product of its restrictions, monoidally.
-/
import Canon.Lemmas.PrTensor.CentralFunctor

/-!
# The tensor product of the restrictions of a braided functor of two variables

A monoidal functor `T : C × D ⥤ E` of two variables is the tensor product of its
restrictions to the two factors, `T (X, 𝟙) ⊗ T (𝟙, Y) ≅ T (X, Y)`
(`PrTensorLemmas.prodSectIso`). When `T` is braided for the direct product braiding this
isomorphism is monoidal, for the monoidal structure of `(X, Y) ↦ T (X, 𝟙) ⊗ T (𝟙, Y)` given
by the braiding of `E`: `PrTensorLemmas.isMonoidal_prodSectIso`.
-/

universe v₁ v₂ v₃ u₁ u₂ u₃

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section

variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [BraidedCategory C]
  {D : Type u₂} [Category.{v₂} D] [MonoidalCategory D] [BraidedCategory D]
  {E : Type u₃} [Category.{v₃} E] [MonoidalCategory E] [BraidedCategory E]
  (T : C × D ⥤ E) [T.Monoidal]

section ProductBraiding

/-- The direct product braiding of `C × D`: the braiding of `(X, Y)` with `(X', Y')` is the
pair of the braiding of `X` with `X'` and the braiding of `Y` with `Y'`. -/
@[instance_reducible]
private def prodBraiding : BraidedCategory (C × D) where
  braiding p q := (β_ p.1 q.1).prod (β_ p.2 q.2)
  braiding_naturality_right p _ _ f :=
    Prod.ext (BraidedCategory.braiding_naturality_right p.1 f.1)
      (BraidedCategory.braiding_naturality_right p.2 f.2)
  braiding_naturality_left f r :=
    Prod.ext (BraidedCategory.braiding_naturality_left f.1 r.1)
      (BraidedCategory.braiding_naturality_left f.2 r.2)
  hexagon_forward p q r :=
    Prod.ext (BraidedCategory.hexagon_forward p.1 q.1 r.1)
      (BraidedCategory.hexagon_forward p.2 q.2 r.2)
  hexagon_reverse p q r :=
    Prod.ext (BraidedCategory.hexagon_reverse p.1 q.1 r.1)
      (BraidedCategory.hexagon_reverse p.2 q.2 r.2)

attribute [local instance] prodBraiding

/-- A monoidal functor of two variables that is braided for the direct product braiding is
compatible with the exchange of the two middle factors of a fourfold tensor product. -/
private theorem tensorμ_μ_of_isProdBraided (hT : TensorCat.IsProdBraided T) (p q r s : C × D) :
    tensorμ (T.obj p) (T.obj q) (T.obj r) (T.obj s) ≫
        (μ T p r ⊗ₘ μ T q s) ≫ μ T (p ⊗ r) (q ⊗ s) =
      (μ T p q ⊗ₘ μ T r s) ≫ μ T (p ⊗ q) (r ⊗ s) ≫
        T.map (Prod.mkHom (tensorμ p.1 q.1 r.1 s.1) (tensorμ p.2 q.2 r.2 s.2)) := by
  let _ : T.LaxBraided := { braided := fun p q => hT p.1 q.1 p.2 q.2 }
  exact tensorμ_comp_μ_tensorHom_μ_comp_μ T p q r s

end ProductBraiding

/-- The isomorphism `T (X, 𝟙) ⊗ T (𝟙, Y) ≅ T (X, Y)` of a monoidal functor of two variables
that is braided for the direct product braiding is monoidal, for monoidal structures on
`X ↦ (X, 𝟙)` and `Y ↦ (𝟙, Y)` whose unit constraints are identities and whose tensor
constraints are the left unitor of the unit object in the other component. -/
theorem isMonoidal_prodSectIso [(Prod.sectL C (𝟙_ D)).Monoidal]
    [(Prod.sectR (𝟙_ C) D).Monoidal]
    (hεL : ε (Prod.sectL C (𝟙_ D)) = 𝟙 _)
    (hμL : ∀ X Y : C, μ (Prod.sectL C (𝟙_ D)) X Y = Prod.mkHom (𝟙 (X ⊗ Y)) (λ_ (𝟙_ D)).hom)
    (hεR : ε (Prod.sectR (𝟙_ C) D) = 𝟙 _)
    (hμR : ∀ X Y : D, μ (Prod.sectR (𝟙_ C) D) X Y = Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (X ⊗ Y)))
    (hT : TensorCat.IsProdBraided T) :
    NatTrans.IsMonoidal (prodSectIso T).hom where
  unit := by
    have hF : ε (Prod.sectL C (𝟙_ D) ⋙ T) = ε T := by
      rw [Functor.LaxMonoidal.comp_ε, hεL]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    have hG : ε (Prod.sectR (𝟙_ C) D ⋙ T) = ε T := by
      rw [Functor.LaxMonoidal.comp_ε, hεR]
      erw [CategoryTheory.Functor.map_id, Category.comp_id]
    have e1 : ε ((Prod.sectL C (𝟙_ D) ⋙ T).prod (Prod.sectR (𝟙_ C) D ⋙ T) ⋙ tensor E) =
        (λ_ (𝟙_ E)).inv ≫ (ε T ⊗ₘ ε T) := by
      rw [Functor.LaxMonoidal.comp_ε]
      change (λ_ (𝟙_ E)).inv ≫
        (ε (Prod.sectL C (𝟙_ D) ⋙ T) ⊗ₘ ε (Prod.sectR (𝟙_ C) D ⋙ T)) = _
      rw [hF, hG]
      rfl
    have h1 : (Prod.mkHom (ρ_ (𝟙_ C)).hom (λ_ (𝟙_ D)).hom :
        𝟙_ (C × D) ⊗ 𝟙_ (C × D) ⟶ 𝟙_ (C × D)) = (ρ_ (𝟙_ (C × D))).hom :=
      Prod.ext rfl unitors_equal
    rw [e1]
    change ((λ_ (𝟙_ E)).inv ≫ (ε T ⊗ₘ ε T)) ≫ μ T (𝟙_ (C × D)) (𝟙_ (C × D)) ≫
      T.map (Prod.mkHom (ρ_ (𝟙_ C)).hom (λ_ (𝟙_ D)).hom :
        𝟙_ (C × D) ⊗ 𝟙_ (C × D) ⟶ 𝟙_ (C × D)) = ε T
    rw [h1, Category.assoc, tensorHom_def, Category.assoc,
      ← Functor.LaxMonoidal.right_unitality T (𝟙_ (C × D))]
    have h2 : ε T ▷ 𝟙_ E ≫ (ρ_ (T.obj (𝟙_ (C × D)))).hom = (ρ_ (𝟙_ E)).hom ≫ ε T :=
      rightUnitor_naturality (ε T)
    rw [h2, ← unitors_equal, Iso.inv_hom_id_assoc]
  tensor p p' := by
    obtain ⟨X, Y⟩ := p
    obtain ⟨X', Y'⟩ := p'
    have hF : μ (Prod.sectL C (𝟙_ D) ⋙ T) X X' =
        μ T (X, 𝟙_ D) (X', 𝟙_ D) ≫ T.map (Prod.mkHom (𝟙 (X ⊗ X')) (λ_ (𝟙_ D)).hom) := by
      rw [Functor.LaxMonoidal.comp_μ, hμL]
      rfl
    have hG : μ (Prod.sectR (𝟙_ C) D ⋙ T) Y Y' =
        μ T (𝟙_ C, Y) (𝟙_ C, Y') ≫ T.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y ⊗ Y'))) := by
      rw [Functor.LaxMonoidal.comp_μ, hμR]
      rfl
    have e1 : μ ((Prod.sectL C (𝟙_ D) ⋙ T).prod (Prod.sectR (𝟙_ C) D ⋙ T) ⋙ tensor E)
        (X, Y) (X', Y') =
        tensorμ (T.obj (X, 𝟙_ D)) (T.obj (𝟙_ C, Y)) (T.obj (X', 𝟙_ D)) (T.obj (𝟙_ C, Y')) ≫
          ((μ T (X, 𝟙_ D) (X', 𝟙_ D) ≫ T.map (Prod.mkHom (𝟙 (X ⊗ X')) (λ_ (𝟙_ D)).hom)) ⊗ₘ
            (μ T (𝟙_ C, Y) (𝟙_ C, Y') ≫ T.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y ⊗ Y'))))) := by
      rw [Functor.LaxMonoidal.comp_μ, ← hF, ← hG]
      rfl
    have key := tensorμ_μ_of_isProdBraided T hT (X, 𝟙_ D) (𝟙_ C, Y) (X', 𝟙_ D) (𝟙_ C, Y')
    rw [e1]
    change (tensorμ (T.obj (X, 𝟙_ D)) (T.obj (𝟙_ C, Y)) (T.obj (X', 𝟙_ D)) (T.obj (𝟙_ C, Y')) ≫
        ((μ T (X, 𝟙_ D) (X', 𝟙_ D) ≫ T.map (Prod.mkHom (𝟙 (X ⊗ X')) (λ_ (𝟙_ D)).hom)) ⊗ₘ
          (μ T (𝟙_ C, Y) (𝟙_ C, Y') ≫ T.map (Prod.mkHom (λ_ (𝟙_ C)).hom (𝟙 (Y ⊗ Y')))))) ≫
        μ T (X ⊗ X', 𝟙_ D) (𝟙_ C, Y ⊗ Y') ≫
          T.map (Prod.mkHom (ρ_ (X ⊗ X')).hom (λ_ (Y ⊗ Y')).hom) =
      ((μ T (X, 𝟙_ D) (𝟙_ C, Y) ≫ T.map (Prod.mkHom (ρ_ X).hom (λ_ Y).hom)) ⊗ₘ
        (μ T (X', 𝟙_ D) (𝟙_ C, Y') ≫ T.map (Prod.mkHom (ρ_ X').hom (λ_ Y').hom))) ≫
          μ T (X, Y) (X', Y')
    rw [← tensorHom_comp_tensorHom, ← tensorHom_comp_tensorHom, Category.assoc, Category.assoc,
      Category.assoc, Functor.LaxMonoidal.μ_natural_assoc, Functor.LaxMonoidal.μ_natural]
    rw [reassoc_of% key, ← T.map_comp, ← T.map_comp]
    congr 3
    refine Prod.ext ?_ ?_
    · change tensorμ X (𝟙_ C) X' (𝟙_ C) ≫ (𝟙 (X ⊗ X') ⊗ₘ (λ_ (𝟙_ C)).hom) ≫
        (ρ_ (X ⊗ X')).hom = (ρ_ X).hom ⊗ₘ (ρ_ X').hom
      rw [id_tensorHom]
      exact (rightUnitor_monoidal X X').symm
    · change tensorμ (𝟙_ D) Y (𝟙_ D) Y' ≫ ((λ_ (𝟙_ D)).hom ⊗ₘ 𝟙 (Y ⊗ Y')) ≫
        (λ_ (Y ⊗ Y')).hom = (λ_ Y).hom ⊗ₘ (λ_ Y').hom
      rw [tensorHom_id]
      exact (leftUnitor_monoidal Y Y').symm

end

end PrTensorLemmas
