/-
Related pairs at tensor products of objects and along 1-morphisms.
-/
import Canon.Lemmas.Bicategory.OverCubes
import Canon.Lemmas.Bicategory.WhiskerInverse
import Canon.Lemmas.TopologicalTheories.Fusion.LiftHom.CellRelated
import Canon.Lemmas.HigherFusion.FusionTwo.Reduction.PointwiseSplit.Equivalence

/-!
# Conjugation is an action

Conjugation by `x` followed by conjugation by `y` is conjugation by `x ⊗ y`, by the monoidality of
the cells, and conjugation is natural in the object, by the naturality of the cells.

* `FarTopology.Fusion.Related.tensorObj`: the action law.
* `FarTopology.Fusion.Related.whiskerLeft_of_map`: naturality along a 1-morphism.
* `FarTopology.Fusion.Related.of_equivalence`: invariance under equivalences.
-/

universe w v u

open CategoryTheory Bicategory
open scoped CategoryTheory.Prod Pseudofunctor.StrongTrans

noncomputable section

namespace FarTopology.Fusion

open HigherFusion

variable {M : Type u} [Bicategory.{w, v} M]

section Plain

variable {a b c a' b' c' : M}

/-- Commuting 2-morphisms of legs cancel a square on the right. -/
theorem legsComm_cancel_right_pasteNat {x₁ : a ⟶ b} {x₂ : b ⟶ c} {y₁ : a' ⟶ b'} {y₂ : b' ⟶ c'}
    (hy : ∀ {f g : a ⟶ b'} {i j : f ⟶ g}, i ▷ y₂ = j ▷ y₂ → i = j)
    {u₀ u₀' : a ⟶ a'} {u₁ u₁' : b ⟶ b'} {u₂ u₂' : c ⟶ c'} {n₁ : u₀ ≫ y₁ ≅ x₁ ≫ u₁}
    {m₁ : u₀' ≫ y₁ ≅ x₁ ≫ u₁'} {n₂ : u₁ ≫ y₂ ≅ x₂ ≫ u₂} {m₂ : u₁' ≫ y₂ ≅ x₂ ≫ u₂'}
    {s : u₀ ⟶ u₀'} {t : u₁ ⟶ u₁'} {r : u₂ ⟶ u₂'} (h₂ : LegsComm n₂ m₂ t r)
    (h : LegsComm (pasteNat n₁ n₂) (pasteNat m₁ m₂) s r) : LegsComm n₁ m₁ s t := by
  unfold LegsComm at *
  simp only [pasteNat, Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom, whiskerLeftIso_hom] at h
  refine hy ?_
  rw [← cancel_mono ((α_ x₁ u₁' y₂).hom ≫ x₁ ◁ m₂.hom ≫ (α_ x₁ x₂ u₂').inv),
    ← cancel_epi (α_ u₀ y₁ y₂).inv]
  calc _ = s ▷ (y₁ ≫ y₂) ≫ (α_ _ _ _).inv ≫ m₁.hom ▷ y₂ ≫ (α_ _ _ _).hom ≫ x₁ ◁ m₂.hom ≫
        (α_ _ _ _).inv := by bicategory
    _ = 𝟙 _ ⊗≫ n₁.hom ▷ y₂ ⊗≫ x₁ ◁ (n₂.hom ≫ x₂ ◁ r) ⊗≫ 𝟙 _ := by rw [h]; bicategory
    _ = _ := by rw [← h₂]; bicategory

/-- A cube over commuting pairs of legs pushes a relation between the legs forward. -/
theorem legsComm_forward_of_cubes {a₀ a₁ b₀ b₁ c₀ c₁ d₀ d₁ : M} {a f : a₀ ⟶ a₁}
    {n g : b₀ ⟶ b₁} {a' f' : c₀ ⟶ c₁} {n' g' : d₀ ⟶ d₁} {x : a₀ ⟶ b₀} {y : a₁ ⟶ b₁}
    {x' : c₀ ⟶ d₀} {y' : c₁ ⟶ d₁} {m₀ : a₀ ⟶ c₀} {m₁ : a₁ ⟶ c₁} {k₀ : b₀ ⟶ d₀} {k₁ : b₁ ⟶ d₁}
    {A : m₀ ≫ a' ≅ a ≫ m₁} {A₀ : m₀ ≫ f' ≅ f ≫ m₁} {N : k₀ ≫ n' ≅ n ≫ k₁}
    {N₀ : k₀ ≫ g' ≅ g ≫ k₁} {X : m₀ ≫ x' ≅ x ≫ k₀} {Y : m₁ ≫ y' ≅ y ≫ k₁}
    {W : a ≫ y ≅ x ≫ n} {V : f ≫ y ≅ x ≫ g} {W' : a' ≫ y' ≅ x' ≫ n'} {V' : f' ≫ y' ≅ x' ≫ g'}
    {s : a ⟶ f} {t : n ⟶ g} {s' : a' ⟶ f'} {t' : n' ⟶ g'}
    (hW : SquareComm (Bicategory.pasteNat A Y) (Bicategory.pasteNat X N) W.hom W'.hom)
    (hV : SquareComm (Bicategory.pasteNat A₀ Y) (Bicategory.pasteNat X N₀) V.hom V'.hom)
    (hA : SquareComm A A₀ s s') (hN : SquareComm N N₀ t t') (h : LegsComm W V s t) :
    m₀ ◁ (s' ▷ y' ≫ V'.hom) = m₀ ◁ (W'.hom ≫ x' ◁ t') := by
  have h₁ := (hA.whiskerRight Y).comp hV
  have h₂ := hW.comp (hN.whiskerLeft X)
  unfold SquareComm LegsComm at *
  rw [← cancel_mono (Bicategory.pasteNat X N₀).hom, h₁, h₂, h]

end Plain

variable {S : TensorAssociator M} {a a' : M} {h : BraidFamily S a} {h' : BraidFamily S a'}
  {f g : a ⟶ a'} {γ : CellOver S h h' f} {δ : CellOver S h h' g}

/-- The interchange cells are natural in the 1-morphism that is passed. -/
theorem tensorInterchange_squareComm {x x' : M} (e : x ⟶ x') (η : f ⟶ g) :
    SquareComm (S.tensorInterchange f e).symm (S.tensorInterchange g e).symm
      (rightMap₂ η x) (rightMap₂ η x') := by
  have he : ∀ f : a ⟶ a',
      (S.tensorInterchange f e).symm = S.tensorNat (idNat f).symm (idNat e) := fun f => by
    ext
    simp [TensorAssociator.tensorInterchange, TensorAssociator.tensorNat,
      TensorAssociator.tensorHomIso, idNat]
  rw [he, he]
  refine S.tensorNat_squareComm (p := η) (p' := η) ?_ (SquareComm.refl _)
  simp [SquareComm, idNat]

/-- The interchange cells are natural in the 1-morphism that passes. -/
theorem tensorInterchange_squareComm' {x x' : M} (e : x ⟶ x') (η : f ⟶ g) :
    SquareComm (S.tensorInterchange e f) (S.tensorInterchange e g)
      (leftMap₂ x η) (leftMap₂ x' η) := by
  have he : ∀ f : a ⟶ a',
      S.tensorInterchange e f = S.tensorNat (idNat e) (idNat f).symm := fun f => by
    ext
    simp [TensorAssociator.tensorInterchange, TensorAssociator.tensorNat,
      TensorAssociator.tensorHomIso, idNat]
  rw [he, he]
  refine S.tensorNat_squareComm (q := η) (q' := η) (SquareComm.refl _) ?_
  simp [SquareComm, idNat]

/-- A relation at `x` passes to `x'` after precomposing with a 1-morphism `x ⟶ x'`. -/
theorem Related.whiskerLeft_of_map {n : FamilySquares S h} {n' : FamilySquares S h'}
    (hγ : CellNatural n n' γ) (hδ : CellNatural n n' δ) {x x' : M} (e : x ⟶ x')
    {η η' : f ⟶ g} (hx : Related γ δ x η η') :
    S.tensorHom (𝟙 a) e ◁ (rightMap₂ η x' ▷ h' x' ≫ (δ x').hom) =
      S.tensorHom (𝟙 a) e ◁ ((γ x').hom ≫ h x' ◁ leftMap₂ x' η') :=
  legsComm_forward_of_cubes (hγ e) (hδ e) (tensorInterchange_squareComm e η)
    (tensorInterchange_squareComm' e η') hx

/-- A relation at `x` holds at `x'` when precomposing with `x ⟶ x'` is faithful. -/
theorem Related.of_map {n : FamilySquares S h} {n' : FamilySquares S h'}
    (hγ : CellNatural n n' γ) (hδ : CellNatural n n' δ) {x x' : M} (e : x ⟶ x')
    (he : ∀ {p q : S.tensorObj a x' ⟶ S.tensorObj x' a'} {i j : p ⟶ q},
      S.tensorHom (𝟙 a) e ◁ i = S.tensorHom (𝟙 a) e ◁ j → i = j)
    {η η' : f ⟶ g} (hx : Related γ δ x η η') : Related γ δ x' η η' :=
  he (hx.whiskerLeft_of_map hγ hδ e)

/-- Relations are invariant under equivalences of the object. -/
theorem Related.of_equivalence {n : FamilySquares S h} {n' : FamilySquares S h'}
    (hγ : CellNatural n n' γ) (hδ : CellNatural n n' δ) {x x' : M}
    (e : Bicategory.Equivalence x x') {η η' : f ⟶ g} (hx : Related γ δ x η η') :
    Related γ δ x' η η' :=
  hx.of_map hγ hδ e.hom fun hij => eq_of_whiskerLeft_eq
    (((tensorLeftBy S a).mapComp e.inv e.hom).symm ≪≫ (tensorLeftBy S a).map₂Iso e.counit ≪≫
      (tensorLeftBy S a).mapId x') hij

/-- The component of the associator is faithful for left whiskering. -/
theorem assocApp_whiskerLeft_inj (X Y Z : M) {W : M} {f g : S.tensorObj X (S.tensorObj Y Z) ⟶ W}
    {i j : f ⟶ g} (hij : S.assocApp X Y Z ◁ i = S.assocApp X Y Z ◁ j) : i = j :=
  eq_of_whiskerLeft_eq (S.assocCounitIso X Y Z) hij

/-- The component of the associator is faithful for right whiskering. -/
theorem assocApp_whiskerRight_inj (X Y Z : M) {W : M} {f g : W ⟶ S.tensorObj (S.tensorObj X Y) Z}
    {i j : f ⟶ g} (hij : i ▷ S.assocApp X Y Z = j ▷ S.assocApp X Y Z) : i = j :=
  eq_of_whiskerRight_eq (S.assocUnitIso X Y Z).symm hij

/-- **Conjugation is an action**: for monoidal cells, related pairs at `x` and at `y` give one at
`x ⊗ y`. -/
theorem Related.tensorObj {R : ∀ x y, MonoidalityCell S h x y}
    {R' : ∀ x y, MonoidalityCell S h' x y} (hγ : CellMonoidal R R' γ)
    (hδ : CellMonoidal R R' δ) {x y : M} {η η' η'' : f ⟶ g} (hx : Related γ δ x η η')
    (hy : Related γ δ y η' η'') : Related γ δ (S.tensorObj x y) η η'' := by
  let τ : S.tensorHom (𝟙 x) (𝟙 y) ⟶ S.tensorHom (𝟙 x) (𝟙 y) := S.tensor.map₂ (𝟙 (𝟙 x) ×ₘ 𝟙 (𝟙 y))
  have h₂ := LegsComm.pasteNat (S.tensorNat_legs hx (LegsComm.idNat (𝟙 (𝟙 y))))
    (LegsComm.pasteNat (S.assocNat_legsComm (𝟙 (𝟙 x)) η' (𝟙 (𝟙 y)))
      (S.tensorNat_legs (LegsComm.idNat (𝟙 (𝟙 x))) hy))
  have h₃ := h₂.congr_ends (R x y).symm (R' x y).symm
    (SquareComm.inv (R x y) (R' x y) (hγ x y)) (SquareComm.inv (R x y) (R' x y) (hδ x y))
  have hA := S.assocNat_legsComm η (𝟙 (𝟙 x)) (𝟙 (𝟙 y))
  have h₄ := LegsComm.cancel_left_pasteNat (assocApp_whiskerLeft_inj _ _ _) hA h₃
  have h₅ : LegsComm (cellAtTensor γ x y) (cellAtTensor δ x y) (S.tensor.map₂ (η ×ₘ τ))
      (S.tensor.map₂ (τ ×ₘ η'')) :=
    legsComm_cancel_right_pasteNat (assocApp_whiskerRight_inj _ _ _)
      (S.assocNat_legsComm (𝟙 (𝟙 x)) (𝟙 (𝟙 y)) η'') h₄
  have h₆ := ((legsComm_cellAtTensor γ x y).comp h₅).comp (LegsComm.inv
    (S.tensorHomIso (Iso.refl g) (S.tensorIdIso x y).symm)
    (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl g)) (legsComm_cellAtTensor δ x y))
  have e : (S.tensorIdIso x y).inv ≫ τ ≫ (S.tensorIdIso x y).hom = 𝟙 _ := by
    have : τ = 𝟙 _ := S.tensor.map₂_id _
    rw [this, Category.id_comp, Iso.inv_hom_id]
  have e₁ : ∀ t : f ⟶ g, (S.tensor.map₂ (𝟙 f ×ₘ (S.tensorIdIso x y).inv) ≫
      S.tensor.map₂ (t ×ₘ τ)) ≫ (S.tensorHomIso (Iso.refl g) (S.tensorIdIso x y).symm).inv =
        rightMap₂ t (S.tensorObj x y) := fun t => by
    refine ((congrArg (· ≫ _) (PrelaxFunctor.map₂_comp _ _ _).symm).trans
      (PrelaxFunctor.map₂_comp _ _ _).symm).trans ?_
    exact congrArg S.tensor.map₂ (Prod.ext (show (𝟙 f ≫ t) ≫ 𝟙 g = t by simp)
      ((Category.assoc _ _ _).trans e))
  have e₂ : ∀ t : f ⟶ g, (S.tensor.map₂ ((S.tensorIdIso x y).inv ×ₘ 𝟙 f) ≫
      S.tensor.map₂ (τ ×ₘ t)) ≫ (S.tensorHomIso (S.tensorIdIso x y).symm (Iso.refl g)).inv =
        leftMap₂ (S.tensorObj x y) t := fun t => by
    refine ((congrArg (· ≫ _) (PrelaxFunctor.map₂_comp _ _ _).symm).trans
      (PrelaxFunctor.map₂_comp _ _ _).symm).trans ?_
    exact congrArg S.tensor.map₂ (Prod.ext ((Category.assoc _ _ _).trans e)
      (show (𝟙 f ≫ t) ≫ 𝟙 g = t by simp))
  rw [e₁, e₂] at h₆
  exact h₆

end FarTopology.Fusion

end
