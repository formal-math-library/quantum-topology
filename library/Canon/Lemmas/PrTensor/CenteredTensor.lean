/-
The composite of two centered structures of a centered bimodule category in which the two
central objects cross each other, compared with the centered structure of their tensor
product.
-/
import Canon.PrTensor.Centered

/-!
# Crossing composites of centered structures

Let `M` be a centered bimodule category between `A`–`B`-central algebras `C` and `D`, with
centered structure `η_{p,m} : F_C (p) ⊙ₗ m ≅ m ⊙ᵣ F_D (p)`. Axiom (3) of `CenteredBimod`
computes `η_{p ⊗ q, m}` by moving first `F (q)` and then `F (p)` across `m`. One can instead
move `F_C (p)` across `F_C (q) ⊙ₗ m` and then `F_C (q)` across `m ⊙ᵣ F_D (p)`:

`F_C (p ⊗ q) ⊙ₗ m ⟶ (F_C (q) ⊙ₗ m) ⊙ᵣ F_D (p) ⟶ m ⊙ᵣ F_D (p ⊗ q)`,

the composite `η_{q, m ⊙ᵣ F_D (p)} ∘ η_{p, F_C (q) ⊙ₗ m}`. In it `p` and `q` cross each other
twice, once in `C` and once in `D`, and it equals `η_{p ⊗ q, m}` followed by the action of
the image under `F_D` of the double braiding of `p` and `q`. The two composites agree
exactly when this double braiding acts on `m` by the identity.

## Main results

* `PrTensor.CentralAlg.delta_halfBraiding_mu`: the central functor carries the braiding of
  `A × Bᵇᵒᵖ` to the half-braiding, on underlying morphisms.
* `PrTensor.CenteredBimod.centering_comp_centering`: the crossing composite is `η_{p ⊗ q, m}`
  followed by the double braiding.
* `PrTensor.CenteredBimod.centering_comp_centering_eq_iff`: when the two agree.
-/

namespace PrTensorLemmas

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe v₁ u₁

variable {C D M : Type u₁} [Category.{v₁} C] [MonoidalCategory C] [Category.{v₁} D]
  [MonoidalCategory D] [Category.{v₁} M] [MonoidalLeftAction C M] [MonoidalRightAction D M]
  [TensorCat.BimoduleCategory C D M]

/-- In a bimodule category, a composite of two morphisms `E₁` and `E₂` that are given, as in
axioms (1) and (2) of a centered structure, by morphisms `e₁ : x₁ ⊙ₗ m ⟶ m ⊙ᵣ y₁` and
`e₂ : x₂ ⊙ₗ m ⟶ m ⊙ᵣ y₂` and crossings `bC : x₁ ⊗ x₂ ⟶ x₂ ⊗ x₁` and
`bD : y₂ ⊗ y₁ ⟶ y₁ ⊗ y₂`, is expressed through a morphism `e₂₁` that is given, as in axiom
(3), by `e₁` and `e₂` alone: if `e₂₁` is natural with respect to `fC = dC ≫ bC ≫ mC'` and
`gD`, the composite is `e₁₂` followed by the action of `gD ≫ dD' ≫ bD ≫ mD`. -/
theorem crossed_composite_eq {x₁ x₂ x₁₂ x₂₁ : C} {y₁ y₂ y₁₂ y₂₁ : D} {m : M}
    (dC : x₁₂ ⟶ x₁ ⊗ x₂) (mD : y₁ ⊗ y₂ ⟶ y₁₂)
    (dC' : x₂₁ ⟶ x₂ ⊗ x₁) (mC' : x₂ ⊗ x₁ ⟶ x₂₁) (hC' : mC' ≫ dC' = 𝟙 _)
    (mD' : y₂ ⊗ y₁ ⟶ y₂₁) (dD' : y₂₁ ⟶ y₂ ⊗ y₁) (hD' : mD' ≫ dD' = 𝟙 _)
    (bC : x₁ ⊗ x₂ ⟶ x₂ ⊗ x₁) (bD : y₂ ⊗ y₁ ⟶ y₁ ⊗ y₂)
    (e₁ : x₁ ⊙ₗ m ⟶ m ⊙ᵣ y₁) (e₂ : x₂ ⊙ₗ m ⟶ m ⊙ᵣ y₂)
    (E₁ : x₁ ⊙ₗ (x₂ ⊙ₗ m) ⟶ (x₂ ⊙ₗ m) ⊙ᵣ y₁)
    (hE₁ : E₁ = (αₗ x₁ x₂ m).inv ≫ (bC ⊵ₗ m) ≫ (αₗ x₂ x₁ m).hom ≫ (x₂ ⊴ₗ e₁) ≫
      (TensorCat.BimoduleCategory.middleAssocIso x₂ m y₁).inv)
    (E₂ : x₂ ⊙ₗ (m ⊙ᵣ y₁) ⟶ (m ⊙ᵣ y₁) ⊙ᵣ y₂)
    (hE₂ : E₂ = (TensorCat.BimoduleCategory.middleAssocIso x₂ m y₁).inv ≫ (e₂ ⊵ᵣ y₁) ≫
      (αᵣ m y₂ y₁).inv ≫ (m ⊴ᵣ bD) ≫ (αᵣ m y₁ y₂).hom)
    (e₂₁ : x₂₁ ⊙ₗ m ⟶ m ⊙ᵣ y₂₁)
    (h₃ : e₂₁ = (dC' ⊵ₗ m) ≫ (αₗ x₂ x₁ m).hom ≫ (x₂ ⊴ₗ e₁) ≫
      (TensorCat.BimoduleCategory.middleAssocIso x₂ m y₁).inv ≫ (e₂ ⊵ᵣ y₁) ≫
        (αᵣ m y₂ y₁).inv ≫ (m ⊴ᵣ mD'))
    (fC : x₁₂ ⟶ x₂₁) (hfC : dC ≫ bC ≫ mC' = fC) (fD : y₂₁ ⟶ y₁₂) (hfD : dD' ≫ bD ≫ mD = fD)
    (e₁₂ : x₁₂ ⊙ₗ m ⟶ m ⊙ᵣ y₁₂) (gD : y₁₂ ⟶ y₂₁) (hn : (fC ⊵ₗ m) ≫ e₂₁ = e₁₂ ≫ (m ⊴ᵣ gD)) :
    (dC ⊵ₗ m) ≫ (αₗ x₁ x₂ m).hom ≫ E₁ ≫
        (TensorCat.BimoduleCategory.middleAssocIso x₂ m y₁).hom ≫ E₂ ≫ (αᵣ m y₁ y₂).inv ≫
          (m ⊴ᵣ mD) =
      e₁₂ ≫ (m ⊴ᵣ (gD ≫ fD)) := by
  rw [MonoidalRightAction.actionHomRight_comp, ← reassoc_of% hn, ← hfC, ← hfD]
  subst hE₁ hE₂ h₃
  simp only [Category.assoc, Iso.hom_inv_id_assoc,
    MonoidalLeftAction.comp_actionHomLeft, MonoidalRightAction.actionHomRight_comp]
  rw [← MonoidalLeftAction.comp_actionHomLeft_assoc mC' dC', hC',
    ← MonoidalRightAction.actionHomRight_comp_assoc m mD' dD', hD']
  simp

end PrTensorLemmas

namespace PrTensor

open CategoryTheory MonoidalCategory

open Functor.LaxMonoidal Functor.OplaxMonoidal

open scoped MonoidalLeftAction MonoidalRightAction

universe u

variable {k : Type u} [Field k] {A B : BrTensCat k} {C D : CentralAlg A B}

namespace CentralAlg

/-- The central functor of a central algebra carries the braiding of `A × Bᵇᵒᵖ` at `p`, `q`
to the half-braiding of `F (p)` with `F (q)`, up to its monoidal structure: on underlying
morphisms, `δ_{p,q} ≫ β_{F p, F q} ≫ μ_{q,p} = F (β_{p,q})`. -/
theorem delta_halfBraiding_mu (C : CentralAlg A B) (p q : A.carrier × B.bop.carrier) :
    (δ C.functor p q).f ≫ ((C.functor.obj p).2.β (C.functor.obj q).1).hom ≫
        (μ C.functor q p).f =
      (C.functor.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f := by
  have h := congrArg Center.Hom.f (C.isProdBraided p.1 q.1 p.2 q.2)
  have h' : (μ C.functor p q).f ≫
      (C.functor.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f =
      ((C.functor.obj p).2.β (C.functor.obj q).1).hom ≫ (μ C.functor q p).f := h
  have hδμ : (δ C.functor p q).f ≫ (μ C.functor p q).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.δ_μ]
    rfl
  exact (congrArg ((δ C.functor p q).f ≫ ·) h'.symm).trans
    ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ (C.functor.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom :
        p ⊗ q ⟶ q ⊗ p)).f) hδμ).trans (Category.id_comp _)))

end CentralAlg

namespace CenteredBimod

/-- In a centered bimodule category, moving `F_C (p)` across `F_C (q) ⊙ₗ m` and then
`F_C (q)` across `m ⊙ᵣ F_D (p)` is `η_{p ⊗ q, m}` followed by the action on `m` of the image
under `F_D` of the double braiding `β_{q,p} ∘ β_{p,q}` of `A × Bᵇᵒᵖ`. -/
theorem centering_comp_centering (M : CenteredBimod C D) (p q : A.carrier × B.bop.carrier)
    (m : M.carrier) :
    ((δ C.functor p q).f ⊵ₗ m) ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        (M.centering p ((C.functor.obj q).1 ⊙ₗ m)).hom ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj q).1 m
            (D.functor.obj p).1).hom ≫
            (M.centering q (m ⊙ᵣ (D.functor.obj p).1)).hom ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                (m ⊴ᵣ (μ D.functor p q).f) =
      (M.centering (p ⊗ q) m).hom ≫
        (m ⊴ᵣ (D.functor.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p) ≫
          D.functor.map (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q)).f) := by
  have hC' : (μ C.functor q p).f ≫ (δ C.functor q p).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.μ_δ]
    rfl
  have hD' : (μ D.functor q p).f ≫ (δ D.functor q p).f = 𝟙 _ := by
    rw [← Center.comp_f, Functor.Monoidal.μ_δ]
    rfl
  have hn : ((C.functor.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom :
      p ⊗ q ⟶ q ⊗ p)).f ⊵ₗ m) ≫ (M.centering (q ⊗ p) m).hom =
      (M.centering (p ⊗ q) m).hom ≫ (m ⊴ᵣ (D.functor.map (Prod.mkHom (β_ p.1 q.1).hom
        (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p)).f) := by
    simpa using M.centering_naturality
      (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p) (𝟙 m)
  exact PrTensorLemmas.crossed_composite_eq (δ C.functor p q).f (μ D.functor p q).f
    (δ C.functor q p).f (μ C.functor q p).f hC' (μ D.functor q p).f (δ D.functor q p).f hD'
    ((C.functor.obj p).2.β (C.functor.obj q).1).hom
    ((D.functor.obj q).2.β (D.functor.obj p).1).hom (M.centering p m).hom
    (M.centering q m).hom _ (M.centering_left p _ m) _ (M.centering_right q m _) _
    (M.centering_tensor q p m) _ (C.delta_halfBraiding_mu p q) _ (D.delta_halfBraiding_mu q p)
    _ _ hn

/-- The crossing composite `η_{q, m ⊙ᵣ F_D (p)} ∘ η_{p, F_C (q) ⊙ₗ m}` agrees with
`η_{p ⊗ q, m}` exactly when the image under `F_D` of the double braiding of `p` and `q`
acts on `m` by the identity. -/
theorem centering_comp_centering_eq_iff (M : CenteredBimod C D)
    (p q : A.carrier × B.bop.carrier) (m : M.carrier) :
    ((δ C.functor p q).f ⊵ₗ m) ≫ (αₗ (C.functor.obj p).1 (C.functor.obj q).1 m).hom ≫
        (M.centering p ((C.functor.obj q).1 ⊙ₗ m)).hom ≫
          (TensorCat.BimoduleCategory.middleAssocIso (C.functor.obj q).1 m
            (D.functor.obj p).1).hom ≫
            (M.centering q (m ⊙ᵣ (D.functor.obj p).1)).hom ≫
              (αᵣ m (D.functor.obj p).1 (D.functor.obj q).1).inv ≫
                (m ⊴ᵣ (μ D.functor p q).f) =
        (M.centering (p ⊗ q) m).hom ↔
      m ⊴ᵣ (D.functor.map (Prod.mkHom (β_ p.1 q.1).hom (β_ p.2 q.2).hom : p ⊗ q ⟶ q ⊗ p) ≫
          D.functor.map (Prod.mkHom (β_ q.1 p.1).hom (β_ q.2 p.2).hom : q ⊗ p ⟶ p ⊗ q)).f =
        𝟙 (m ⊙ᵣ (D.functor.obj (p ⊗ q)).1) := by
  rw [centering_comp_centering]
  constructor
  · intro h
    exact (cancel_epi (M.centering (p ⊗ q) m).hom).1 (h.trans (Category.comp_id _).symm)
  · intro h
    rw [h]
    exact Category.comp_id _

end CenteredBimod

end PrTensor
