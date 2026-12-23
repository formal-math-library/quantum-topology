/-
The averaging datum of a product of two monoidal categories, formed componentwise, and its
universality for functors that are additive in each variable.
-/
import Canon.Lemmas.TensorCat.Dual.CenterCoend
import Mathlib.CategoryTheory.Products.Basic

/-!
# Averaging data of a product category

Let `C₁` and `C₂` be monoidal categories. An exact pairing of `C₁ × C₂` is a pair of exact
pairings, one in each factor, and mates, coevaluations and evaluations of the product are formed
componentwise. Hence averaging data `D₁` of `C₁` and `D₂` of `C₂` (a coend of `Z ↦ Z' ⊗ Z` with
its half-braiding, its counit and a central section of the counit) give an averaging datum of
`C₁ × C₂`, whose point is the pair of the two points.

* `TensorCat.exactPairingFst`, `TensorCat.exactPairingSnd`: the components of an exact pairing of
  `C₁ × C₂`; `TensorCat.exactPairingProd`: the exact pairing with given components.
* `TensorCat.AveragingDatum.prod D₁ D₂`: the componentwise averaging datum of `C₁ × C₂`.
* `TensorCat.AveragingDatum.prod_isUniversalFor`: if `D₁` and `D₂` are additively presented,
  then `D₁.prod D₂` is universal after applying any functor on `C₁ × C₂` that is additive in
  each variable. A dinatural family in the pair is dinatural in each variable, the other being
  fixed, so that the universality of `D₁` and that of `D₂` apply one after the other.
* `TensorCat.AveragingDatum.exists_prod`: the existence statement used to average over a
  Deligne product of two separable tensor categories (Douglas, Schommer-Pries and Snyder,
  Section 2.5).
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Pivotal

open scoped CategoryTheory.Prod

universe v u v' u'

variable {C₁ : Type u} [Category.{v} C₁] [MonoidalCategory C₁]
  {C₂ : Type u} [Category.{v} C₂] [MonoidalCategory C₂]

/-- The first components of an exact pairing of a product category form an exact pairing. -/
@[reducible]
def exactPairingFst (Z Z' : C₁ × C₂) [ExactPairing Z Z'] : ExactPairing Z.1 Z'.1 where
  coevaluation' := (η_ Z Z').1
  evaluation' := (ε_ Z Z').1
  coevaluation_evaluation' := congrArg Prod.fst (ExactPairing.coevaluation_evaluation Z Z')
  evaluation_coevaluation' := congrArg Prod.fst (ExactPairing.evaluation_coevaluation Z Z')

/-- The second components of an exact pairing of a product category form an exact pairing. -/
@[reducible]
def exactPairingSnd (Z Z' : C₁ × C₂) [ExactPairing Z Z'] : ExactPairing Z.2 Z'.2 where
  coevaluation' := (η_ Z Z').2
  evaluation' := (ε_ Z Z').2
  coevaluation_evaluation' := congrArg Prod.snd (ExactPairing.coevaluation_evaluation Z Z')
  evaluation_coevaluation' := congrArg Prod.snd (ExactPairing.evaluation_coevaluation Z Z')

/-- The exact pairing of a product category made of an exact pairing in each factor. -/
@[reducible]
def exactPairingProd (X₁ Y₁ : C₁) (X₂ Y₂ : C₂) [ExactPairing X₁ Y₁] [ExactPairing X₂ Y₂] :
    ExactPairing (X₁, X₂) (Y₁, Y₂) where
  coevaluation' := η_ X₁ Y₁ ×ₘ η_ X₂ Y₂
  evaluation' := ε_ X₁ Y₁ ×ₘ ε_ X₂ Y₂
  coevaluation_evaluation' := Prod.ext (ExactPairing.coevaluation_evaluation X₁ Y₁)
    (ExactPairing.coevaluation_evaluation X₂ Y₂)
  evaluation_coevaluation' := Prod.ext (ExactPairing.evaluation_coevaluation X₁ Y₁)
    (ExactPairing.evaluation_coevaluation X₂ Y₂)

/-- The averaging datum of a product category made of averaging data of the two factors: the
point, the structure morphisms, the generator with its section, the half-braiding, the counit
and its central section are all formed componentwise. The structure morphism of an exact pairing
of the product is the pair of the structure morphisms of its two components. -/
def AveragingDatum.prod (D₁ : AveragingDatum C₁) (D₂ : AveragingDatum C₂) :
    AveragingDatum (C₁ × C₂) where
  pt := (D₁.pt, D₂.pt)
  ι Z Z' _ := (letI := exactPairingFst Z Z'; D₁.ι Z.1 Z'.1) ×ₘ
    (letI := exactPairingSnd Z Z'; D₂.ι Z.2 Z'.2)
  ι_dinatural Z Z' W W' _ _ f :=
    Prod.ext
      (@DinaturalCoend.ι_dinatural _ _ _ D₁.toDinaturalCoend Z.1 Z'.1 W.1 W'.1
        (exactPairingFst Z Z') (exactPairingFst W W') f.1)
      (@DinaturalCoend.ι_dinatural _ _ _ D₂.toDinaturalCoend Z.2 Z'.2 W.2 W'.2
        (exactPairingSnd Z Z') (exactPairingSnd W W') f.2)
  gen := (D₁.gen, D₂.gen)
  gen' := (D₁.gen', D₂.gen')
  pairing := exactPairingProd D₁.gen D₁.gen' D₂.gen D₂.gen'
  π := D₁.π ×ₘ D₂.π
  π_ι := Prod.ext D₁.π_ι D₂.π_ι
  β :=
    { β := fun U => (D₁.β.β U.1).prod (D₂.β.β U.2)
      monoidal := fun U U' => Prod.ext (D₁.β.monoidal U.1 U'.1) (D₂.β.monoidal U.2 U'.2)
      naturality := fun f => Prod.ext (D₁.β.naturality f.1) (D₂.β.naturality f.2) }
  ι_β U U' Z Z' _ _ :=
    Prod.ext
      (@CentralCoend.ι_β _ _ _ D₁.toCentralCoend U.1 U'.1 Z.1 Z'.1 (exactPairingFst U U')
        (exactPairingFst Z Z'))
      (@CentralCoend.ι_β _ _ _ D₂.toCentralCoend U.2 U'.2 Z.2 Z'.2 (exactPairingSnd U U')
        (exactPairingSnd Z Z'))
  ε := D₁.ε ×ₘ D₂.ε
  ι_ε Z Z' _ :=
    Prod.ext (@CentralCoend.ι_ε _ _ _ D₁.toCentralCoend Z.1 Z'.1 (exactPairingFst Z Z'))
      (@CentralCoend.ι_ε _ _ _ D₂.toCentralCoend Z.2 Z'.2 (exactPairingSnd Z Z'))
  s := D₁.s ×ₘ D₂.s
  s_ε := Prod.ext D₁.s_ε D₂.s_ε
  s_β U := Prod.ext (D₁.s_β U.1) (D₂.s_β U.2)

/-- The product of two additively presented averaging data is universal after applying any
functor that is additive in each variable. -/
theorem AveragingDatum.prod_isUniversalFor [Preadditive C₁] [MonoidalPreadditive C₁]
    [Preadditive C₂] [MonoidalPreadditive C₂] {D₁ : AveragingDatum C₁}
    (h₁ : D₁.IsAdditivelyPresented) {D₂ : AveragingDatum C₂} (h₂ : D₂.IsAdditivelyPresented)
    {L : Type u'} [Category.{v'} L] [Preadditive L] (G : C₁ × C₂ ⥤ L)
    (hL : ∀ c₂ : C₂, (Prod.sectL C₁ c₂ ⋙ G).Additive)
    (hR : ∀ c₁ : C₁, (Prod.sectR c₁ C₂ ⋙ G).Additive) : (D₁.prod D₂).IsUniversalFor G := by
  intro T φ hφ Z Z' P
  let P₁ := exactPairingFst Z Z'
  let P₂ := exactPairingSnd Z Z'
  have := hL (Z'.2 ⊗ Z.2)
  have := hR (D₁.gen' ⊗ D₁.gen)
  -- the first variable, the pairing of the second components being fixed
  have key₁ := h₁.isUniversalFor (Prod.sectL C₁ (Z'.2 ⊗ Z.2) ⋙ G) T
    (fun W₁ W₁' _ => @φ (W₁, Z.2) (W₁', Z'.2) (exactPairingProd W₁ W₁' Z.2 Z'.2)) (by
      intro V₁ V₁' W₁ W₁' _ _ f
      have h := @hφ (V₁, Z.2) (V₁', Z'.2) (W₁, Z.2) (W₁', Z'.2)
        (exactPairingProd V₁ V₁' Z.2 Z'.2) (exactPairingProd W₁ W₁' Z.2 Z'.2) (f ×ₘ 𝟙 Z.2)
      have e₁ : @rightMate _ _ _ (V₁, Z.2) (V₁', Z'.2) (W₁, Z.2) (W₁', Z'.2)
          (exactPairingProd V₁ V₁' Z.2 Z'.2) (exactPairingProd W₁ W₁' Z.2 Z'.2)
          (f ×ₘ 𝟙 Z.2) ▷ (V₁, Z.2) =
          (rightMate V₁ V₁' W₁ W₁' f ▷ V₁) ×ₘ 𝟙 (Z'.2 ⊗ Z.2) :=
        Prod.ext rfl (by
          show rightMate Z.2 Z'.2 Z.2 Z'.2 (𝟙 Z.2) ▷ Z.2 = 𝟙 (Z'.2 ⊗ Z.2)
          rw [CenterInduction.rightMate_id, id_whiskerRight])
      have e₂ : (W₁', Z'.2) ◁ (f ×ₘ 𝟙 Z.2) = (W₁' ◁ f) ×ₘ 𝟙 (Z'.2 ⊗ Z.2) :=
        Prod.ext rfl (whiskerLeft_id Z'.2 Z.2)
      rw [e₁, e₂] at h
      exact h) Z.1 Z'.1
  -- the second variable, the first components being the generator of `D₁` and its dual
  have key₂ := h₂.isUniversalFor (Prod.sectR (D₁.gen' ⊗ D₁.gen) C₂ ⋙ G) T
    (fun W₂ W₂' _ => @φ (D₁.gen, W₂) (D₁.gen', W₂') (exactPairingProd D₁.gen D₁.gen' W₂ W₂')) (by
      intro V₂ V₂' W₂ W₂' _ _ f
      have h := @hφ (D₁.gen, V₂) (D₁.gen', V₂') (D₁.gen, W₂) (D₁.gen', W₂')
        (exactPairingProd D₁.gen D₁.gen' V₂ V₂') (exactPairingProd D₁.gen D₁.gen' W₂ W₂')
        (𝟙 D₁.gen ×ₘ f)
      have e₁ : @rightMate _ _ _ (D₁.gen, V₂) (D₁.gen', V₂') (D₁.gen, W₂) (D₁.gen', W₂')
          (exactPairingProd D₁.gen D₁.gen' V₂ V₂') (exactPairingProd D₁.gen D₁.gen' W₂ W₂')
          (𝟙 D₁.gen ×ₘ f) ▷ (D₁.gen, V₂) =
          𝟙 (D₁.gen' ⊗ D₁.gen) ×ₘ (rightMate V₂ V₂' W₂ W₂' f ▷ V₂) :=
        Prod.ext (by
          show rightMate D₁.gen D₁.gen' D₁.gen D₁.gen' (𝟙 D₁.gen) ▷ D₁.gen = 𝟙 (D₁.gen' ⊗ D₁.gen)
          rw [CenterInduction.rightMate_id, id_whiskerRight]) rfl
      have e₂ : (D₁.gen', W₂') ◁ (𝟙 D₁.gen ×ₘ f) = 𝟙 (D₁.gen' ⊗ D₁.gen) ×ₘ (W₂' ◁ f) :=
        Prod.ext (whiskerLeft_id D₁.gen' D₁.gen) rfl
      rw [e₁, e₂] at h
      exact h) Z.2 Z'.2
  rw [← key₂] at key₁
  -- the two steps compose to the structure morphism and the section of the product
  have e : G.map ((D₁.prod D₂).ι Z Z') ≫ G.map (D₁.prod D₂).π =
      G.map (D₁.ι Z.1 Z'.1 ×ₘ 𝟙 (Z'.2 ⊗ Z.2)) ≫ G.map (D₁.π ×ₘ 𝟙 (Z'.2 ⊗ Z.2)) ≫
        G.map (𝟙 (D₁.gen' ⊗ D₁.gen) ×ₘ D₂.ι Z.2 Z'.2) ≫
          G.map (𝟙 (D₁.gen' ⊗ D₁.gen) ×ₘ D₂.π) := by
    rw [← G.map_comp, ← G.map_comp, ← G.map_comp, ← G.map_comp]
    congr 1
    exact Prod.ext (by simp [AveragingDatum.prod]) (by simp [AveragingDatum.prod])
  have assoc₅ : ∀ {A B C D E F : L} (a : A ⟶ B) (b : B ⟶ C) (c : C ⟶ D) (d : D ⟶ E)
      (f : E ⟶ F), (a ≫ b ≫ c ≫ d) ≫ f = a ≫ b ≫ c ≫ d ≫ f := by
    intros; simp only [Category.assoc]
  exact (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) e)).trans
    (assoc₅ _ _ _ _ _)).trans key₁

/-- Averaging data of two monoidal categories give an averaging datum of their product, which
is universal after applying any functor that is additive in each variable. -/
theorem AveragingDatum.exists_prod {C₁ : Type u} [Category.{v} C₁] [Preadditive C₁]
    [MonoidalCategory C₁] [MonoidalPreadditive C₁] {C₂ : Type u} [Category.{v} C₂]
    [Preadditive C₂] [MonoidalCategory C₂] [MonoidalPreadditive C₂]
    (D₁ : AveragingDatum C₁) (h₁ : D₁.IsAdditivelyPresented)
    (D₂ : AveragingDatum C₂) (h₂ : D₂.IsAdditivelyPresented) :
    ∃ D : AveragingDatum (C₁ × C₂), ∀ (L : Type u') [Category.{v'} L] [Preadditive L]
      (G : C₁ × C₂ ⥤ L), (∀ c₂ : C₂, (Prod.sectL C₁ c₂ ⋙ G).Additive) →
        (∀ c₁ : C₁, (Prod.sectR c₁ C₂ ⋙ G).Additive) → D.IsUniversalFor G :=
  ⟨D₁.prod D₂, fun _ _ _ G hL hR => AveragingDatum.prod_isUniversalFor h₁ h₂ G hL hR⟩

end TensorCat
