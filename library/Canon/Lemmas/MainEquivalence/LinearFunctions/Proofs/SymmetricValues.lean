import Canon.Lemmas.MainEquivalence.LinearFunctions.SectionSteps
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SymmetricTelescopes
import Canon.Lemmas.MainEquivalence.Reducible.TelescopeValues

/-!
# Telescopes of symmetric algebras, with their values

The functions on an open part of a prestack with a symmetric algebra of functions are a telescope of
products of labels with powers of the linear functions.  The products map to the functions as the
products of their values.

## Main results

* `MainEquivalence.map_labelProducts_comp_eq`: the values of a product.
* `MainEquivalence.exists_hasValues_of_isSymmetricAlgebra`: the telescope.
-/

universe w v' v u' u

open CategoryTheory MonoidalCategory Limits Pretriangulated BraidRep FrobeniusSchur
  Functor.LaxMonoidal Functor.OplaxMonoidal SatakeTheory.MainEquivalence SatakeTheory.CoarseFunctor
  Triangulated.CompactThick

noncomputable section

namespace MainEquivalence

section

variable {𝒟 𝒴 ℒ 𝒱 : Type*} [Category* 𝒟] [Category* 𝒴] [MonoidalCategory 𝒴] [Category* ℒ]
  [MonoidalCategory ℒ] [Category* 𝒱] [MonoidalCategory 𝒱] {Ψ : 𝒟 ⥤ 𝒴} {F : 𝒴 ⥤ ℒ} [F.Monoidal]
  {G : ℒ ⥤ 𝒱} [G.Monoidal] {D : 𝒴 ⥤ 𝒱} [D.Monoidal]

/-- **Values of products of labels and functions.** -/
theorem map_labelProducts_comp_eq (τ : F ⋙ G ≅ D) [NatTrans.IsMonoidal τ.hom] {e C A : 𝒴}
    {ε₁ : F.obj e ⟶ 𝟙_ ℒ} {γ₁ : F.obj C ⟶ 𝟙_ ℒ} {j : ℕ} {w : tensorPow C j ⟶ e}
    (hw : F.map w ≫ ε₁ = functionPower F γ₁ j) {γ : D.obj C ⟶ 𝟙_ 𝒱}
    (hγ : τ.inv.app C ≫ G.map γ₁ ≫ η G = γ) {K K' : 𝒟} (i : K' ⟶ K)
    {c : (F ⋙ G).obj (Ψ.obj K) ⟶ 𝟙_ 𝒱} {χ : (Ψ ⋙ D).obj K ⟶ 𝟙_ 𝒱}
    (hc : τ.inv.app (Ψ.obj K) ≫ c = χ) {t : Ψ.obj K ⊗ e ⟶ A} {β : D.obj A ⟶ 𝟙_ 𝒱}
    (ht : D.map t ≫ β = τ.inv.app (Ψ.obj K ⊗ e) ≫ G.map (vectorMul F (𝟙 _) ε₁) ≫ c) :
    D.map ((labelProducts Ψ C j).map i ≫ Ψ.obj K ◁ w ≫ t) ≫ β =
      δ D _ _ ≫ (((Ψ ⋙ D).map i ≫ χ) ⊗ₘ functionPower D γ j) ≫ (λ_ _).hom := by
  have h₁ : D.map (Ψ.obj K ◁ w) ≫ τ.inv.app (Ψ.obj K ⊗ e) =
      τ.inv.app (Ψ.obj K ⊗ tensorPow C j) ≫ G.map (F.map (Ψ.obj K ◁ w)) := τ.inv.naturality _
  have h₂ : G.map (F.map (Ψ.obj K ◁ w)) ≫ G.map (vectorMul F (𝟙 _) ε₁) ≫ c =
      functionMul (F ⋙ G) c (functionPower (F ⋙ G) (G.map γ₁ ≫ η G) j) := by
    rw [← G.map_comp_assoc, map_whiskerLeft_comp_vectorMul, hw, map_vectorMul, vectorMul_comp,
      G.map_id, functionPower_comp, ← vectorMul_eq_functionMul]
    exact congrArg (vectorMul (F ⋙ G) · _) (Category.id_comp c)
  have h₃ : D.map (Ψ.obj K ◁ w) ≫ D.map t ≫ β = functionMul D χ (functionPower D γ j) := by
    rw [ht, reassoc_of% h₁, h₂, ← vectorMul_eq_functionMul, app_comp_vectorMul τ.inv, hc,
      ← app_comp_functionPower τ.inv, hγ, vectorMul_eq_functionMul]
  rw [D.map_comp, D.map_comp, Category.assoc, Category.assoc, h₃]
  exact map_whiskerRight_comp_functionMul _

end

variable {𝒟 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] {𝒞 : Type u} [Category.{v} 𝒞]
  [MonoidalCategory 𝒞] {Ψ : 𝒟 ⥤ 𝒞} [Ψ.Monoidal] {J l : 𝒟} {C : 𝒞} {ι : Ψ.obj J ⟶ C}
  {𝒵 𝒱 : Type*} [Category* 𝒵] [MonoidalCategory 𝒵] [Category* 𝒱] [MonoidalCategory 𝒱]
  [SymmetricCategory 𝒞] [Preadditive 𝒞] [MonoidalPreadditive 𝒞] [IsIdempotentComplete 𝒞]
  [HasColimitsOfShape (Discrete ℕ) 𝒞]
  [∀ X : 𝒞, PreservesColimitsOfShape (Discrete ℕ) (tensorLeft X)] [SymmetricCategory 𝒵]
  {F : 𝒞 ⥤ 𝒵} [F.Braided] {𝒯 : Type u'} [Category.{v'} 𝒯] [Preadditive 𝒯] [HasZeroObject 𝒯]
  [HasShift 𝒯 ℤ] [∀ n : ℤ, (shiftFunctor 𝒯 n).Additive] [Pretriangulated 𝒯] [HasCoproducts.{w} 𝒯]
  {Q : 𝒞 ⥤ 𝒯} [Q.Additive] [PreservesColimitsOfShape (Discrete ℕ) Q]
  {G : 𝒵 ⥤ 𝒱} [G.Monoidal] {D : 𝒞 ⥤ 𝒱} [D.Monoidal]

/-- **Telescopes of symmetric algebras, with their values** on an open part. -/
theorem exists_hasValues_of_isSymmetricAlgebra (τ : F ⋙ G ≅ D) [NatTrans.IsMonoidal τ.hom]
    (h𝒞 : ∀ n : ℕ, n ≠ 0 → ∀ X : 𝒞, IsIso (n • 𝟙 X))
    -- the functions `e`, a symmetric algebra
    {γ₁ : F.obj C ⟶ 𝟙_ 𝒵} {e : 𝒞} {ε₁ : F.obj e ⟶ 𝟙_ 𝒵} (hs : IsSymmetricAlgebra F γ₁ ε₁)
    (hε : ∀ K N : 𝒞, Function.Injective fun φ : N ⟶ K ⊗ e =>
      F.map φ ≫ vectorMul F (𝟙 (F.obj K)) ε₁)
    -- the function `κ`
    {n : ℕ} (v : 𝟙_ 𝒟 ⟶ l ⊗ tensorPow J n) {κ : 𝟙_ 𝒵 ⟶ (Ψ ⋙ F).obj l}
    (hκ : vectorSection (Ψ ⋙ F) v (functionPower (Ψ ⋙ F) (F.map ι ≫ γ₁) n) = κ)
    -- the steps of the telescope
    {σ : ∀ m, Ψ.obj (tensorPow l m) ⊗ e ⟶ Ψ.obj (tensorPow l (m + 1)) ⊗ e}
    (hσ : ∀ m, F.map (σ m) ≫ vectorMul F (𝟙 _) ε₁ = vectorMul F (𝟙 _) ε₁ ≫
      sectionMul (Ψ ⋙ F) κ (tensorPowShift l m).hom)
    -- the telescope
    {A : 𝒞} {t : ∀ m, Ψ.obj (tensorPow l m) ⊗ e ⟶ A} {b : Q.obj A ⟶ _}
    (hT : Triangle.mk (telescopeMap.{w} (fun m => Q.obj (Ψ.obj (tensorPow l m) ⊗ e))
      fun m => Q.map (σ m)) (Sigma.desc fun m => Q.map (t m.down)) b ∈ distTriang 𝒯)
    -- its values
    {β : D.obj A ⟶ 𝟙_ 𝒱} {φ : (Ψ ⋙ D).obj l ⟶ 𝟙_ 𝒱}
    (ht : ∀ m, ∃ c : (F ⋙ G).obj (Ψ.obj (tensorPow l m)) ⟶ 𝟙_ 𝒱,
      D.map (t m) ≫ β = τ.inv.app _ ≫ G.map (vectorMul F (𝟙 _) ε₁) ≫ c ∧
        τ.inv.app _ ≫ c = functionPower (Ψ ⋙ D) φ m)
    {γ : D.obj C ⟶ 𝟙_ 𝒱} (hγ : τ.inv.app C ≫ G.map γ₁ ≫ η G = γ) :
    ∃ T : LabelTelescope.{w} ι Q (Q.obj A), T.HasValues D β φ γ := by
  obtain ⟨w, T, i, hw, h⟩ := exists_labelTelescope_of_isSymmetricAlgebra h𝒞 hs hε v hκ
    (fun m => (tensorPowShift l m).hom) hσ hT fun m => Sigma.ι_desc _ _
  refine ⟨T, i, fun m j => ⟨_, (h m j).symm, ?_⟩⟩
  obtain ⟨c, h₁, h₂⟩ := ht m
  exact map_labelProducts_comp_eq τ (hw j) hγ (i m).hom h₂ h₁

end MainEquivalence

end
