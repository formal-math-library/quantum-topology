/-
The exchange of the two factors in products of finite tensor categories and of finite bimodule
categories.
-/
import Canon.Lemmas.TensorCat.DeligneFlip
import Canon.TensorCat.TC.Product

/-!
# Exchanging the factors of a product

A presentation of `E` as a product `C ⊠ D` is one as `D ⊠ C`
(`TensorCat.FinTensorCat.Product.swap`), and the same holds for external products of finite
bimodule categories (`TensorCat.FinBimodCat.ExternalProduct.swap`). The associativity and the
unit constraints are compatible with the exchange
(`TensorCat.FinTensorCat.Product.IsAssociative.swap`,
`TensorCat.FinTensorCat.Product.IsRightUnit.swap`,
`TensorCat.FinTensorCat.Product.IsLeftUnit.swap`).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory

open scoped MonoidalLeftAction MonoidalRightAction

universe w v u

variable {k : Type w} [Field k]

/-- The exchange of the factors of a product of monoidal categories is monoidal, with
identities as structure morphisms. -/
@[instance_reducible]
def monoidalProdSwap (C : Type u) [Category.{v} C] [MonoidalCategory C] (D : Type u)
    [Category.{v} D] [MonoidalCategory D] : (CategoryTheory.Prod.swap C D).Monoidal :=
  Functor.CoreMonoidal.toMonoidal { εIso := Iso.refl _, μIso := fun _ _ => Iso.refl _ }

namespace FinTensorCat.Product

open Functor.LaxMonoidal

/-- A product `C ⊠ D` presented as a product `D ⊠ C`, by `(d, c) ↦ c ⊠ d`. -/
def swap {C D E : FinTensorCat.{w, v, u} k} (T : Product C D E) : Product D C E where
  functor := CategoryTheory.Prod.swap D.carrier C.carrier ⋙ T.functor
  monoidal :=
    letI := monoidalProdSwap D.carrier C.carrier
    inferInstance
  isDeligneTensorProduct := T.isDeligneTensorProduct.flip

/-- The unit of the exchanged product is that of the product. -/
theorem swap_ε {C D E : FinTensorCat.{w, v, u} k} (T : Product C D E) :
    ε T.swap.functor = ε T.functor :=
  (congrArg (fun t => ε T.functor ≫ t) (T.functor.map_id _)).trans (Category.comp_id _)

/-- The tensorator of the exchanged product is that of the product. -/
theorem swap_μ {C D E : FinTensorCat.{w, v, u} k} (T : Product C D E)
    (c c' : C.carrier) (d d' : D.carrier) :
    μ T.swap.functor (d, c) (d', c') = μ T.functor (c, d) (c', d') :=
  (congrArg (fun t => μ T.functor (c, d) (c', d') ≫ t) (T.functor.map_id _)).trans
    (Category.comp_id _)

/-- The associativity constraint is compatible with the exchange of factors. -/
theorem IsAssociative.swap {C₁ C₂ C₃ E₁₂ E₂₃ W : FinTensorCat.{w, v, u} k}
    {T₁₂ : Product C₁ C₂ E₁₂} {T₂₃ : Product C₂ C₃ E₂₃} {T : Product C₁ E₂₃ W}
    {T' : Product E₁₂ C₃ W} (h : IsAssociative T₁₂ T₂₃ T T') :
    IsAssociative T₂₃.swap T₁₂.swap T'.swap T.swap := by
  obtain ⟨φ, hφ, hμ, hε⟩ := h
  refine ⟨fun c₃ c₂ c₁ => (φ c₁ c₂ c₃).symm, fun {c₃ c₃' c₂ c₂' c₁ c₁'} f₃ f₂ f₁ => ?_,
    fun c₃ c₃' c₂ c₂' c₁ c₁' => ?_, ?_⟩
  · exact (Iso.comp_inv_eq _).2 (((congrArg (fun t => (φ c₁ c₂ c₃).inv ≫ t) (hφ f₁ f₂ f₃)).trans
      (Iso.inv_hom_id_assoc _ _)).symm.trans (Category.assoc _ _ _).symm)
  · have h := hμ c₁ c₁' c₂ c₂' c₃ c₃'
    have e₁ := T'.swap_μ (T₁₂.functor.obj (c₁, c₂)) (T₁₂.functor.obj (c₁', c₂')) c₃ c₃'
    have e₂ := T₁₂.swap_μ c₁ c₁' c₂ c₂'
    have e₃ := T.swap_μ c₁ c₁' (T₂₃.functor.obj (c₂, c₃)) (T₂₃.functor.obj (c₂', c₃'))
    have e₄ := T₂₃.swap_μ c₂ c₂' c₃ c₃'
    have key : ∀ {X X' Y Z Y' Z' : W.carrier} {i : X ≅ X'} {a : X ⟶ Y} {b : Y ⟶ Z}
        {a' : X' ⟶ Y'} {b' : Y' ⟶ Z'} {j : Z ≅ Z'}, a ≫ b ≫ j.hom = i.hom ≫ a' ≫ b' →
        a' ≫ b' ≫ j.inv = i.inv ≫ a ≫ b := fun {_ _ _ _ _ _ i _ _ _ _ j} h => by
      rw [Iso.eq_inv_comp, ← reassoc_of% h, Iso.hom_inv_id, Category.comp_id]
    refine Eq.trans ?_ ((key (i := tensorIso (φ c₁ c₂ c₃) (φ c₁' c₂' c₃'))
      (j := φ (c₁ ⊗ c₁') (c₂ ⊗ c₂') (c₃ ⊗ c₃')) h).trans ?_)
    · exact congrArg₂ (fun a b => a ≫ T'.functor.map b ≫ _) e₁
        (congrArg (fun b => Prod.mkHom b (𝟙 (c₃ ⊗ c₃'))) e₂)
    · exact congrArg₂ (fun a b => _ ≫ a ≫ T.functor.map b) e₃.symm
        (congrArg (fun b => Prod.mkHom (𝟙 (c₁ ⊗ c₁')) b) e₄.symm)
  · refine Eq.trans (congrArg₂ (fun a b => a ≫ T'.functor.map b ≫
      (φ (𝟙_ C₁.carrier) (𝟙_ C₂.carrier) (𝟙_ C₃.carrier)).inv) T'.swap_ε
      (congrArg (fun b => Prod.mkHom b (𝟙 (𝟙_ C₃.carrier))) T₁₂.swap_ε)) ?_
    refine Eq.trans ?_ (congrArg₂ (fun a b => a ≫ T.functor.map b) T.swap_ε.symm
      (congrArg (fun b => Prod.mkHom (𝟙 (𝟙_ C₁.carrier)) b) T₂₃.swap_ε.symm))
    exact (Category.assoc _ _ _).symm.trans ((Iso.comp_inv_eq _).2
      (hε.symm.trans (Category.assoc _ _ _).symm))

/-- The right unit constraint becomes the left one under the exchange of factors. -/
theorem IsRightUnit.swap {C : FinTensorCat.{w, w, w + 1} k}
    {T : Product C (FinTensorCat.vect k) C} (h : T.IsRightUnit) : T.swap.IsLeftUnit := by
  obtain ⟨ψ, hψ, hμ, hε⟩ := h
  refine ⟨ψ, hψ, fun c c' => ?_, ?_⟩
  · exact (congrArg (fun a => a ≫ _) (T.swap_μ c c' _ _)).trans (hμ c c')
  · exact (congrArg (fun a => a ≫ _) T.swap_ε).trans hε

/-- The left unit constraint becomes the right one under the exchange of factors. -/
theorem IsLeftUnit.swap {C : FinTensorCat.{w, w, w + 1} k}
    {T : Product (FinTensorCat.vect k) C C} (h : T.IsLeftUnit) : T.swap.IsRightUnit := by
  obtain ⟨ψ, hψ, hμ, hε⟩ := h
  refine ⟨ψ, hψ, fun c c' => ?_, ?_⟩
  · exact (congrArg (fun a => a ≫ _) (T.swap_μ _ _ c c')).trans (hμ c c')
  · exact (congrArg (fun a => a ≫ _) T.swap_ε).trans hε

end FinTensorCat.Product

namespace FinBimodCat.ExternalProduct

open Functor.OplaxMonoidal

variable {A₁ A₂ A B₁ B₂ B : FinTensorCat.{w, v, u} k} {M : FinBimodCat k A₁ B₁}
  {N : FinBimodCat k A₂ B₂} {TA : FinTensorCat.Product A₁ A₂ A}
  {TB : FinTensorCat.Product B₁ B₂ B} {P : FinBimodCat k A B}

/-- An external product `M ⊠ N` presented as an external product `N ⊠ M`. -/
def swap (e : ExternalProduct M N TA TB P) : ExternalProduct N M TA.swap TB.swap P where
  functor := e.functor.flip
  isDeligneTensorProduct := e.isDeligneTensorProduct.flip
  leftIso a₂ a₁ n m := e.leftIso a₁ a₂ m n
  rightIso n m b₂ b₁ := e.rightIso m n b₁ b₂
  leftIso_naturality {a₂ a₂' a₁ a₁' n n' m m'} f₂ f₁ h g := by
    have h₀ := e.leftIso_naturality f₁ f₂ g h
    have h₁ := (e.functor.map (f₁ ⊙ₗₘ g)).naturality (f₂ ⊙ₗₘ h)
    have h₂ := (e.functor.map g).naturality h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (h₀.trans (congrArg
        (fun t => _ ≫ (TA.functor.map (Prod.mkHom f₁ f₂) ⊙ₗₘ t)) h₂.symm))))
  rightIso_naturality {n n' m m' b₂ b₂' b₁ b₁'} h g f₂ f₁ := by
    have h₀ := e.rightIso_naturality g h f₁ f₂
    have h₁ := (e.functor.map (g ⊙ᵣₘ f₁)).naturality (h ⊙ᵣₘ f₂)
    have h₂ := (e.functor.map g).naturality h
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (h₀.trans (congrArg
        (fun t => _ ≫ (t ⊙ᵣₘ TB.functor.map (Prod.mkHom f₁ f₂))) h₂.symm))))
  leftIso_associativity a₂ a₂' a₁ a₁' n m := by
    have h₁ := (e.functor.map (αₗ a₁ a₁' m).hom).naturality (αₗ a₂ a₂' n).hom
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((e.leftIso_associativity a₁ a₁' a₂ a₂' m n).trans ?_)))
    exact congrArg (fun d => _ ≫ (d ⊵ₗ (e.functor.obj m).obj n) ≫ _)
      ((congrArg (fun t => t ≫ δ TA.functor (a₁, a₂) (a₁', a₂')) (TA.functor.map_id _)).trans
        (Category.id_comp _)).symm
  leftIso_unitality n m := by
    refine Eq.trans ?_ ((e.leftIso_unitality m n).trans
      ((e.functor.map (λₗ m).hom).naturality (λₗ n).hom).symm)
    exact congrArg (fun d => _ ≫ (d ⊵ₗ (e.functor.obj m).obj n) ≫ _)
      ((congrArg (fun t => t ≫ η TA.functor) (TA.functor.map_id _)).trans (Category.id_comp _))
  rightIso_associativity n m b₂ b₂' b₁ b₁' := by
    have h₁ := (e.functor.map (αᵣ m b₁ b₁').hom).naturality (αᵣ n b₂ b₂').hom
    refine (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans ((e.rightIso_associativity m n b₁ b₁' b₂ b₂').trans ?_)))
    exact congrArg (fun d => _ ≫ ((e.functor.obj m).obj n ⊴ᵣ d) ≫ _)
      ((congrArg (fun t => t ≫ δ TB.functor (b₁, b₂) (b₁', b₂')) (TB.functor.map_id _)).trans
        (Category.id_comp _)).symm
  rightIso_unitality n m := by
    refine Eq.trans ?_ ((e.rightIso_unitality m n).trans
      ((e.functor.map (ρᵣ m).hom).naturality (ρᵣ n).hom).symm)
    exact congrArg (fun d => _ ≫ ((e.functor.obj m).obj n ⊴ᵣ d) ≫ _)
      ((congrArg (fun t => t ≫ η TB.functor) (TB.functor.map_id _)).trans (Category.id_comp _))
  middle a₂ a₁ n m b₂ b₁ := by
    have h₁ := (e.functor.map (BimoduleCategory.middleAssocIso a₁ m b₁).hom).naturality
      (BimoduleCategory.middleAssocIso a₂ n b₂).hom
    exact (Category.assoc _ _ _).symm.trans ((congrArg (fun t => t ≫ _) h₁).trans
      ((Category.assoc _ _ _).trans (e.middle a₁ a₂ m n b₁ b₂)))

end FinBimodCat.ExternalProduct

end TensorCat
