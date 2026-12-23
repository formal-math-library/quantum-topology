/-
The generators of `id_C ⊠ coev` are linear over the generators of the triple product
`C ⊠ (Cᵐᵒᵖ ⊠ C)`.
-/
import Canon.Lemmas.TensorCat.Dual.Evaluation
import Canon.Lemmas.TensorCat.Dual.ExternalProductLinear
import Canon.Lemmas.TensorCat.Dual.LinearOverComp
import Canon.Lemmas.TensorCat.Dual.ZigzagGenerators

/-!
# The first factor of the zigzag on generators

Let `C` be a finite tensor category, `E'` a product `Cᵐᵒᵖ ⊠ C`, `W` a triple product
`C ⊠ (Cᵐᵒᵖ ⊠ C)`, and `I` a product `id_C ⊠ coev` of the identity bimodule category of `C`
and the coevaluation, a bimodule category from `C`, presented as `C ⊠ Vect`, to `W`. The
generators `x ⊠ y` of `I` form a functor `C × C ⥤ I`
(`TensorCat.FinTensorCat.zigzagSource`).

* `TensorCat.FinTensorCat.exists_linearOver_zigzagSource`: this functor commutes with the
  left action `c ⊙ₗ (x, y) = (c ⊗ x, y)` of `C`, and with the zigzag right action
  `(x, y) ⊙ᵣ (c₁, d, c₂) = (x ⊗ c₁, (d ⊗ y) ⊗ c₂)` through the generators `c₁ ⊠ (d ⊠ c₂)` of
  `W`, by compatible isomorphisms.

The right structure is the composite of two comparisons: of the two-sided action on `C`
with the action of `E'` on the coevaluation
(`TensorCat.FinTensorCat.Product.coevaluationRightLinearOver`), and of the external product
with the componentwise actions. The left structure is the composite of the unit isomorphism
of the action of vector spaces on the coevaluation
(`TensorCat.FinTensorCat.Product.coevaluationLeftLinearOver`), of the external product, and
of the unit constraint `c ⊠ k ≅ c`.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory MonoidalOpposite

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxMonoidal Functor.OplaxMonoidal

universe w

namespace FinTensorCat

/-- The functor `a ↦ (a, 𝟙)` is monoidal. -/
@[reducible]
private def sectLUnitMonoidal (A B : Type*) [Category A] [MonoidalCategory A] [Category B]
    [MonoidalCategory B] : (Prod.sectL A (𝟙_ B)).Monoidal :=
  Functor.CoreMonoidal.toMonoidal
    { εIso := Iso.refl (𝟙_ (A × B))
      μIso := fun a a' => (Iso.refl (a ⊗ a')).prod (λ_ (𝟙_ B))
      μIso_hom_natural_left := fun f a => by
        refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
        change 𝟙 (𝟙_ B) ▷ 𝟙_ B ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ 𝟙 _
        simp
      μIso_hom_natural_right := fun a f => by
        refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
        change 𝟙_ B ◁ 𝟙 (𝟙_ B) ≫ (λ_ (𝟙_ B)).hom = (λ_ (𝟙_ B)).hom ≫ 𝟙 _
        simp
      associativity := fun a b c => by
        refine Prod.ext ?_ ?_
        · change 𝟙 (a ⊗ b) ▷ c ≫ 𝟙 _ ≫ (α_ a b c).hom = (α_ a b c).hom ≫ a ◁ 𝟙 (b ⊗ c) ≫ 𝟙 _
          simp
        · change (λ_ (𝟙_ B)).hom ▷ 𝟙_ B ≫ (λ_ (𝟙_ B)).hom ≫ 𝟙 _ =
            (α_ (𝟙_ B) (𝟙_ B) (𝟙_ B)).hom ≫ 𝟙_ B ◁ (λ_ (𝟙_ B)).hom ≫ (λ_ (𝟙_ B)).hom
          rw [Category.comp_id, MonoidalCategory.triangle_assoc, unitors_equal]
      left_unitality := fun a => by
        refine Prod.ext ?_ ?_
        · change (λ_ a).hom = 𝟙 (𝟙_ A) ▷ a ≫ 𝟙 _ ≫ (λ_ a).hom
          simp
        · change (λ_ (𝟙_ B)).hom = 𝟙 (𝟙_ B) ▷ 𝟙_ B ≫ (λ_ (𝟙_ B)).hom ≫ 𝟙 _
          simp
      right_unitality := fun a => by
        refine Prod.ext ?_ ?_
        · change (ρ_ a).hom = a ◁ 𝟙 (𝟙_ A) ≫ 𝟙 _ ≫ (ρ_ a).hom
          simp
        · change (ρ_ (𝟙_ B)).hom = 𝟙_ B ◁ 𝟙 (𝟙_ B) ≫ (λ_ (𝟙_ B)).hom ≫ 𝟙 _
          simp [unitors_equal] }

/-- A commutative square with two opposite sides invertible, read with their inverses. -/
private theorem comp_inv_eq_inv_comp {D : Type*} [Category D] {X Y X' Y' : D} (e : X ≅ Y)
    (e' : X' ≅ Y') {f : X ⟶ X'} {g : Y ⟶ Y'} (h : f ≫ e'.hom = e.hom ≫ g) :
    g ≫ e'.inv = e.inv ≫ f := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

/-- The associativity of a comparison of right actions, read with the inverses. -/
private theorem rightComparison_inv_associativity {B D : Type*} [Category B]
    [MonoidalCategory B] [Category D] [MonoidalRightAction B D] {m N P Q : D} {x y z : B}
    (μ' : x ⊗ y ⟶ z) (δ' : z ⟶ x ⊗ y) (hδ : δ' ≫ μ' = 𝟙 z)
    (κ₁ : m ⊙ᵣ z ≅ N) (κ₂ : m ⊙ᵣ x ≅ P) (κ₃ : P ⊙ᵣ y ≅ Q) (a : N ⟶ Q)
    (h : m ⊴ᵣ μ' ≫ κ₁.hom ≫ a = (αᵣ m x y).hom ≫ κ₂.hom ⊵ᵣ y ≫ κ₃.hom) :
    κ₁.inv ≫ m ⊴ᵣ δ' ≫ (αᵣ m x y).hom = a ≫ κ₃.inv ≫ κ₂.inv ⊵ᵣ y := by
  have key : ∀ {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X →
      f ⊵ᵣ y ≫ g ⊵ᵣ y = 𝟙 (X ⊙ᵣ y) := fun f g hfg => by
    simpa using congrArg (fun t => t ⊵ᵣ y) hfg
  have hμ : m ⊴ᵣ δ' ≫ m ⊴ᵣ μ' = 𝟙 (m ⊙ᵣ z) := by
    simpa using congrArg (fun t => m ⊴ᵣ t) hδ
  have h' : (αᵣ m x y).hom = (m ⊴ᵣ μ' ≫ κ₁.hom ≫ a) ≫ κ₃.inv ≫ κ₂.inv ⊵ᵣ y := by
    rw [h]
    simp only [Category.assoc, Iso.hom_inv_id_assoc, key κ₂.hom κ₂.inv κ₂.hom_inv_id,
      Category.comp_id]
  rw [h']
  simp only [Category.assoc]
  rw [reassoc_of% hμ, Iso.inv_hom_id_assoc]

/-- The unitality of a comparison of right actions, read with the inverses. -/
private theorem rightComparison_inv_unitality {B D : Type*} [Category B]
    [MonoidalCategory B] [Category D] [MonoidalRightAction B D] {m N : D} {z : B}
    (ε' : 𝟙_ B ⟶ z) (η' : z ⟶ 𝟙_ B) (hη : η' ≫ ε' = 𝟙 z) (κ : m ⊙ᵣ z ≅ N) (u : N ⟶ m)
    (h : m ⊴ᵣ ε' ≫ κ.hom ≫ u = (ρᵣ[B] m).hom) :
    κ.inv ≫ m ⊴ᵣ η' ≫ (ρᵣ[B] m).hom = u := by
  have hε : m ⊴ᵣ η' ≫ m ⊴ᵣ ε' = 𝟙 (m ⊙ᵣ z) := by
    simpa using congrArg (fun t => m ⊴ᵣ t) hη
  rw [← h, reassoc_of% hε, Iso.inv_hom_id_assoc]

/-- A triangle of a right action with two sides invertible, read with their inverses. -/
private theorem inv_eq_inv_actionHom_comp {B D : Type*} [Category B]
    [MonoidalCategory B] [Category D] [MonoidalRightAction B D] {m m' n : D} (b : B)
    (u : m' ≅ m) (v : n ≅ m ⊙ᵣ b) {t : m' ⊙ᵣ b ⟶ n} (h : t ≫ v.hom = u.hom ⊵ᵣ b) :
    v.inv = u.inv ⊵ᵣ b ≫ t := by
  have key : ∀ {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X →
      f ⊵ᵣ b ≫ g ⊵ᵣ b = 𝟙 (X ⊙ᵣ b) := fun f g hfg => by
    simpa using congrArg (fun t => t ⊵ᵣ b) hfg
  rw [← cancel_mono v.hom, Iso.inv_hom_id, Category.assoc, h, key _ _ u.inv_hom_id]

/-- The compatibility of the middle associativity of a bimodule category with the unit
isomorphism of the left action. -/
private theorem middleAssocIso_hom_comp_leftUnitIso.{v, u} {A B D : Type u} [Category.{v} A]
    [MonoidalCategory A] [Category.{v} B] [MonoidalCategory B] [Category.{v} D]
    [MonoidalLeftAction A D] [MonoidalRightAction B D] [BimoduleCategory A B D]
    (m : D) (b : B) :
    (BimoduleCategory.middleAssocIso (𝟙_ A) m b).hom ≫ (λₗ[A] (m ⊙ᵣ b)).hom =
      (λₗ[A] m).hom ⊵ᵣ b := by
  cases ‹BimoduleCategory A B D›
  simp [*]

/-- The associativity of the inverse of the unit isomorphism of a left action. -/
private theorem leftUnitIso_inv_associativity {A D : Type*} [Category A]
    [MonoidalCategory A] [Category D] [MonoidalLeftAction A D] (m : D) :
    (λₗ[A] m).inv ≫ (λ_ (𝟙_ A)).inv ⊵ₗ m ≫ (αₗ (𝟙_ A) (𝟙_ A) m).hom =
      𝟙 m ≫ (λₗ[A] m).inv ≫ 𝟙_ A ⊴ₗ (λₗ[A] m).inv := by
  have keyL : ∀ {X Y : A} (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X →
      f ⊵ₗ m ≫ g ⊵ₗ m = 𝟙 (X ⊙ₗ m) := fun f g hfg => by
    simpa using congrArg (fun t => t ⊵ₗ m) hfg
  have keyR : ∀ {X Y : D} (f : X ⟶ Y) (g : Y ⟶ X), f ≫ g = 𝟙 X →
      𝟙_ A ⊴ₗ f ≫ 𝟙_ A ⊴ₗ g = 𝟙 (𝟙_ A ⊙ₗ X) := fun f g hfg => by
    simpa using congrArg (fun t => 𝟙_ A ⊴ₗ t) hfg
  have tri := MonoidalLeftAction.rightUnitor_actionHom (𝟙_ A) m
  rw [← unitors_equal] at tri
  have e := keyL _ _ (λ_ (𝟙_ A)).inv_hom_id
  have h : (αₗ (𝟙_ A) (𝟙_ A) m).hom =
      (λ_ (𝟙_ A)).hom ⊵ₗ m ≫ 𝟙_ A ⊴ₗ (λₗ[A] m).inv := by
    rw [tri, Category.assoc, keyR _ _ (λₗ[A] m).hom_inv_id, Category.comp_id]
  rw [h, reassoc_of% e, Category.id_comp]

variable {k : Type w} [Field k] {C E' W : FinTensorCat.{w, w, w + 1} k}
  {P' : Product C.mop C E'} {T : Product C E' W} {U : Product C (vect k) C}
  {I : FinBimodCat k C W}

attribute [local instance] zigzagRightAction zigzagOuterLeftAction zigzagRightBimodule

attribute [local instance] prodLeftAction prodRightAction prodBimoduleCategory sectLUnitMonoidal

namespace Product

/-- The identity functor of `C × C`, with values in the product of the underlying
categories of the identity bimodule category of `C` and of the coevaluation. -/
def toCoevaluationProd (P' : Product C.mop C E') :
    C.carrier × C.carrier ⥤ (FinBimodCat.regular C).carrier × P'.coevaluation.carrier :=
  𝟭 (C.carrier × C.carrier)

/-- The zigzag right action of `C × (Cᵐᵒᵖ × C)` on `C × C` is the componentwise action of
`C × E'` on `C` and on the coevaluation, through the functor `(c₁, d, c₂) ↦ (c₁, d ⊠ c₂)`. -/
noncomputable def coevaluationRightLinearOver (P' : Product C.mop C E') :
    RightLinearOver ((𝟭 C.carrier).prod P'.functor) P'.toCoevaluationProd where
  iso i ξ := (Iso.refl (i.1 ⊗ ξ.1)).prod (P'.coevaluationIso i.2 ξ.2).symm
  naturality_left {i i'} g ξ :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (comp_inv_eq_inv_comp (P'.coevaluationIso i.2 ξ.2) (P'.coevaluationIso i'.2 ξ.2)
        (P'.coevaluationIso_naturality_left g.2 ξ.2))
  naturality_right i {ξ ξ'} f :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (comp_inv_eq_inv_comp (P'.coevaluationIso i.2 ξ.2) (P'.coevaluationIso i.2 ξ'.2)
        (P'.coevaluationIso_naturality_right i.2 f.2))
  associativity i ξ ξ' := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ i.1 ◁ 𝟙 _ ≫ (α_ i.1 ξ.1 ξ'.1).inv = (α_ i.1 ξ.1 ξ'.1).inv ≫ 𝟙 _ ≫ 𝟙 _ ▷ ξ'.1
      simp
    · exact rightComparison_inv_associativity (μ P'.functor ξ.2 ξ'.2) (δ P'.functor ξ.2 ξ'.2)
        (Functor.Monoidal.δ_μ _ _ _) _ _ _ _
        (P'.coevaluationIso_associativity i.2 ξ.2 ξ'.2).symm
  unitality i := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ i.1 ◁ 𝟙 _ ≫ (ρ_ i.1).hom = (ρ_ i.1).hom
      simp
    · exact rightComparison_inv_unitality (ε P'.functor) (η P'.functor) (Functor.Monoidal.η_ε _) _ _
        (P'.coevaluationIso_unitality i.2).symm

/-- The outer left action of `C` on `C × C` is the componentwise action of `C × Vect` on `C`
and on the coevaluation, through the functor `c ↦ (c, k)`. -/
noncomputable def coevaluationLeftLinearOver (P' : Product C.mop C E') :
    LeftLinearOver (Prod.sectL C.carrier (𝟙_ (vect k).carrier)) P'.toCoevaluationProd where
  iso c i := (Iso.refl (c ⊗ i.1)).prod (λₗ[(vect k).carrier] (P'.toCoevaluationProd.obj i).2).symm
  naturality_left {c c'} f i := by
    refine Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm) ?_
    change 𝟙 _ ≫ (λₗ[(vect k).carrier] (P'.toCoevaluationProd.obj i).2).inv =
      (λₗ[(vect k).carrier] (P'.toCoevaluationProd.obj i).2).inv ≫
        𝟙 (𝟙_ (vect k).carrier) ⊵ₗ (P'.toCoevaluationProd.obj i).2
    simp
  naturality_right c {i i'} g :=
    Prod.ext ((Category.comp_id _).trans (Category.id_comp _).symm)
      (MonoidalLeftAction.actionUnitIso_inv_naturality (C := (vect k).carrier)
        (D := P'.coevaluation.carrier) g.2).symm
  associativity c c' i := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.1 ≫ (α_ c c' i.1).hom = (α_ c c' i.1).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _
      simp
    · exact leftUnitIso_inv_associativity (A := (vect k).carrier) (P'.toCoevaluationProd.obj i).2
  unitality i := by
    refine Prod.ext ?_ ?_
    · change 𝟙 _ ≫ 𝟙 _ ▷ i.1 ≫ (λ_ i.1).hom = (λ_ i.1).hom
      simp
    · change (λₗ[(vect k).carrier] (P'.toCoevaluationProd.obj i).2).inv ≫
        𝟙 (𝟙_ (vect k).carrier) ⊵ₗ (P'.toCoevaluationProd.obj i).2 ≫
          (λₗ[(vect k).carrier] (P'.toCoevaluationProd.obj i).2).hom = 𝟙 _
      simp

/-- The two linear structures of the identity functor of `C × C` are compatible. -/
theorem isBilinearOver_coevaluation (P' : Product C.mop C E') :
    IsBilinearOver P'.coevaluationLeftLinearOver P'.coevaluationRightLinearOver := by
  intro c i ξ
  refine Prod.ext ?_ ?_
  · change (α_ c i.1 ξ.1).hom ≫ 𝟙 _ ≫ c ◁ 𝟙 _ = 𝟙 _ ≫ 𝟙 _ ▷ ξ.1 ≫ (α_ c i.1 ξ.1).hom
    simp
  · refine (Category.id_comp _).trans
      ((MonoidalLeftAction.actionUnitIso_inv_naturality (C := (vect k).carrier)
        (D := P'.coevaluation.carrier) (P'.coevaluationIso i.2 ξ.2).inv).trans
        (congrArg ((P'.coevaluationIso i.2 ξ.2).inv ≫ ·) ?_))
    have h : (BimoduleCategory.middleAssocIso (𝟙_ (vect k).carrier)
          (P'.toCoevaluationProd.obj i).2 (P'.functor.obj ξ.2)).hom ≫
        (λₗ[(vect k).carrier] ((P'.toCoevaluationProd.obj i).2 ⊙ᵣ P'.functor.obj ξ.2)).hom =
        (λₗ[(vect k).carrier] (P'.toCoevaluationProd.obj i).2).hom ⊵ᵣ P'.functor.obj ξ.2 :=
      middleAssocIso_hom_comp_leftUnitIso (A := (vect k).carrier)
        (P'.toCoevaluationProd.obj i).2 (P'.functor.obj ξ.2)
    have h' := inv_eq_inv_actionHom_comp (P'.functor.obj ξ.2)
      (λₗ[(vect k).carrier] (P'.toCoevaluationProd.obj i).2)
      (λₗ[(vect k).carrier] ((P'.toCoevaluationProd.obj i).2 ⊙ᵣ P'.functor.obj ξ.2)) h
    exact h'

end Product

/-- The generators `x ⊠ y` of `id_C ⊠ coev` commute with the left action of `C`, and with
the zigzag right action of `C × (Cᵐᵒᵖ × C)` through the generators `c₁ ⊠ (d ⊠ c₂)` of the
triple product; the two structures are compatible. -/
theorem exists_linearOver_zigzagSource (hU : U.IsRightUnit)
    (eI : FinBimodCat.ExternalProduct (FinBimodCat.regular C) P'.coevaluation U T I) :
    ∃ (lo : LeftLinearOver (𝟭 C.carrier) (zigzagSource eI))
      (r : RightLinearOver (P'.zigzagGenerators T) (zigzagSource eI)), IsBilinearOver lo r := by
  obtain ⟨ψ, hψ₁, hψ₂, hψ₃⟩ := hU
  let eψ : Prod.sectL C.carrier (𝟙_ (vect k).carrier) ⋙ U.functor ≅ 𝟭 C.carrier :=
    NatIso.ofComponents ψ (fun f => hψ₁ f)
  have : NatTrans.IsMonoidal eψ.hom :=
    { unit := by
        have h : ε (Prod.sectL C.carrier (𝟙_ (vect k).carrier) ⋙ U.functor) = ε U.functor :=
          (congrArg (ε U.functor ≫ ·) (U.functor.map_id _)).trans (Category.comp_id _)
        exact (congrArg (· ≫ (ψ (𝟙_ C.carrier)).hom) h).trans hψ₃
      tensor := fun c c' =>
        ((Category.assoc _ _ _).trans (hψ₂ c c')).trans (Category.comp_id _).symm }
  let eT : (𝟭 C.carrier).prod P'.functor ⋙ T.functor ≅ P'.zigzagGenerators T := Iso.refl _
  have : NatTrans.IsMonoidal eT.hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (P'.zigzagGenerators T)))
  exact ⟨(P'.coevaluationLeftLinearOver.comp eI.leftLinearOver).ofIso eψ,
    (P'.coevaluationRightLinearOver.comp eI.rightLinearOver).ofIso eT,
    (P'.isBilinearOver_coevaluation.comp eI.isBilinearOver).ofIso eψ eT⟩

end FinTensorCat

end TensorCat
