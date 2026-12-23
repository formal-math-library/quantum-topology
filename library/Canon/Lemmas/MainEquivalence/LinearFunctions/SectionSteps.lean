import Canon.FrobeniusSchur.Indicator
import Canon.Lemmas.MainEquivalence.LinearFunctions.VectorMultiplication

/-!
# Products with a section

Let `P` be a monoidal functor from labels to sheaves, and `κ` a section of the sheaf of the label
`l`.  Products with `κ` are maps from the sheaf of a label `K` to the sheaf of `K ⊗ l`.

## Main definition

* `MainEquivalence.sectionMul P κ r`: the product with `κ`, followed by a map of labels.

## Main results

* `MainEquivalence.map_sectionMul_comp`: the values of products, where `κ` is invertible.
* `MainEquivalence.map_sectionMul_comp_app`: products under monoidal functors.
* `MainEquivalence.map_tensorPowShift_comp_functionPower`: one factor more.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidRep FrobeniusSchur Functor.LaxMonoidal
  Functor.OplaxMonoidal

namespace MainEquivalence

section

variable {C D : Type*} [Category* C] [MonoidalCategory C] [Category* D] [MonoidalCategory D]
  {F : C ⥤ D} [F.Monoidal] {X : C} {a : F.obj X ⟶ 𝟙_ D}

/-- **One factor more** on the right, for powers of functions. -/
theorem map_tensorPowShift_comp_functionPower (m : ℕ) :
    F.map (tensorPowShift X m).hom ≫ functionPower F a (m + 1) =
      functionMul F (functionPower F a m) a := by
  induction m with
  | zero =>
    have h : F.map ((λ_ X).hom ≫ (ρ_ X).inv) ≫ functionMul F a (η F) = functionMul F (η F) a := by
      rw [functionMul_η_right, functionMul_η_left, ← F.map_comp_assoc, Category.assoc,
        Iso.inv_hom_id, Category.comp_id]
    exact (congrArg (F.map _ ≫ ·) ((functionPower_eq_functionMul 0).trans
      (congrArg (fun x : F.obj (𝟙_ C) ⟶ 𝟙_ D => functionMul F a x) functionPower_zero))).trans
        (h.trans (congrArg (fun x : F.obj (𝟙_ C) ⟶ 𝟙_ D => functionMul F x a)
          functionPower_zero.symm))
  | succ m ih =>
    have h {Y Z : C} {s : Y ⊗ X ⟶ Z} {b : F.obj Y ⟶ 𝟙_ D} {c : F.obj Z ⟶ 𝟙_ D}
        (h : F.map s ≫ c = functionMul F b a) :
        F.map ((α_ X Y X).hom ≫ X ◁ s) ≫ functionMul F a c =
          functionMul F (functionMul F a b) a := by
      rw [F.map_comp, Category.assoc, map_whiskerLeft_comp_functionMul, h,
        map_associator_comp_functionMul]
    exact (congrArg (F.map _ ≫ ·) (functionPower_eq_functionMul (m + 1))).trans ((h ih).trans
      (congrArg (functionMul F · a) (functionPower_eq_functionMul m).symm))

end

variable {𝒟 𝒵 : Type*} [Category* 𝒟] [MonoidalCategory 𝒟] [Category* 𝒵] [MonoidalCategory 𝒵]
  (P : 𝒟 ⥤ 𝒵) [P.Monoidal] {l K K' : 𝒟}

/-- **The product with the section `κ`**, followed by a map of labels. -/
def sectionMul (κ : 𝟙_ 𝒵 ⟶ P.obj l) (r : K ⊗ l ⟶ K') : P.obj K ⟶ P.obj K' :=
  (ρ_ _).inv ≫ P.obj K ◁ κ ≫ μ P K l ≫ P.map r

variable {P} {κ : 𝟙_ 𝒵 ⟶ P.obj l} {r : K ⊗ l ⟶ K'}

/-- **The values of products** with a section where it is invertible. -/
theorem map_sectionMul_comp {𝒲 : Type*} [Category* 𝒲] [MonoidalCategory 𝒲] {G : 𝒵 ⥤ 𝒲} [G.Monoidal]
    {φ : (P ⋙ G).obj l ⟶ 𝟙_ 𝒲} (hφ : G.map κ ≫ φ = η G) {a : (P ⋙ G).obj K ⟶ 𝟙_ 𝒲}
    {b : (P ⋙ G).obj K' ⟶ 𝟙_ 𝒲} (hb : (P ⋙ G).map r ≫ b = functionMul (P ⋙ G) a φ) :
    G.map (sectionMul P κ r) ≫ b = a := by
  have h₁ : G.map (μ P K l) ≫ functionMul (P ⋙ G) a φ =
      functionMul G (X := P.obj K) (Y := P.obj l) a φ := by
    rw [functionMul_comp, ← G.map_comp_assoc, Functor.Monoidal.μ_δ, G.map_id, Category.id_comp]
  have h₂ : G.map (P.obj K ◁ κ) ≫ functionMul G (X := P.obj K) (Y := P.obj l) a φ =
      G.map (ρ_ _).hom ≫ a := by
    rw [map_whiskerLeft_comp_functionMul]
    exact (congrArg _ hφ).trans functionMul_η_right
  rw [sectionMul, G.map_comp, G.map_comp, G.map_comp, Category.assoc, Category.assoc,
    Category.assoc]
  exact (congrArg (G.map _ ≫ G.map _ ≫ G.map _ ≫ ·) hb).trans ((congrArg (G.map _ ≫ G.map _ ≫ ·)
    h₁).trans ((congrArg (G.map _ ≫ ·) h₂).trans (by
      rw [← G.map_comp_assoc, Iso.inv_hom_id, G.map_id, Category.id_comp])))

/-- **Products with a section under monoidal functors.** -/
theorem map_sectionMul_comp_app {𝒳 : Type*} [Category* 𝒳] [MonoidalCategory 𝒳] {E : 𝒵 ⥤ 𝒳}
    [E.Monoidal] {P' : 𝒟 ⥤ 𝒳} [P'.Monoidal] (θ : P ⋙ E ⟶ P') [NatTrans.IsMonoidal θ] :
    E.map (sectionMul P κ r) ≫ θ.app K' =
      θ.app K ≫ sectionMul P' (ε E ≫ E.map κ ≫ θ.app l) r := by
  have h₁ : E.map (μ P K l) ≫ θ.app (K ⊗ l) = δ E _ _ ≫ (θ.app K ⊗ₘ θ.app l) ≫ μ P' K l := by
    have h : μ (P ⋙ E) K l ≫ θ.app (K ⊗ l) = (θ.app K ⊗ₘ θ.app l) ≫ μ P' K l :=
      NatTrans.IsMonoidal.tensor K l
    rw [← h, comp_μ, Category.assoc, Functor.Monoidal.δ_μ_assoc]
  have h₂ : E.map (P.map r) ≫ θ.app K' = θ.app (K ⊗ l) ≫ P'.map r := θ.naturality r
  have h₃ : E.map (ρ_ (P.obj K)).inv ≫ δ E _ _ = (ρ_ _).inv ≫ E.obj (P.obj K) ◁ ε E := by
    rw [← right_unitality_inv]
    simp
  simp only [sectionMul, Functor.map_comp, Category.assoc]
  rw [h₂, reassoc_of% h₁, ← δ_natural_right_assoc, reassoc_of% h₃]
  rw [tensorHom_def', rightUnitor_inv_naturality_assoc, ← whisker_exchange_assoc]
  simp

variable (P) in
/-- **The section of `l`** that a vector of `l ⊗ W` and a function of `W` give. -/
def vectorSection {W : 𝒟} (v : 𝟙_ 𝒟 ⟶ l ⊗ W) (a : P.obj W ⟶ 𝟙_ 𝒵) : 𝟙_ 𝒵 ⟶ P.obj l :=
  ε P ≫ P.map v ≫ vectorMul P (𝟙 _) a

/-- Sections of vectors under monoidal functors. -/
theorem map_vectorSection_comp_app {𝒳 : Type*} [Category* 𝒳] [MonoidalCategory 𝒳] {E : 𝒵 ⥤ 𝒳}
    [E.Monoidal] {P' : 𝒟 ⥤ 𝒳} [P'.Monoidal] (θ : P ⋙ E ≅ P') [NatTrans.IsMonoidal θ.hom] {W : 𝒟}
    (v : 𝟙_ 𝒟 ⟶ l ⊗ W) (a : P.obj W ⟶ 𝟙_ 𝒵) :
    ε E ≫ E.map (vectorSection P v a) ≫ θ.hom.app l =
      vectorSection P' v (θ.inv.app W ≫ E.map a ≫ η E) := by
  have h₁ : E.map (vectorMul P (𝟙 (P.obj l)) a) ≫ θ.hom.app l = θ.hom.app (l ⊗ W) ≫
      vectorMul P' (𝟙 _) (θ.inv.app W ≫ E.map a ≫ η E) := by
    rw [app_comp_vectorMul, map_vectorMul, Iso.hom_inv_id_app_assoc, vectorMul_comp, E.map_id]
    exact congrArg (vectorMul (P ⋙ E) · _) ((Category.id_comp _).trans (Category.comp_id _).symm)
  have h₂ : E.map (P.map v) ≫ θ.hom.app (l ⊗ W) = θ.hom.app (𝟙_ 𝒟) ≫ P'.map v :=
    θ.hom.naturality v
  have h₃ : ε E ≫ E.map (ε P) ≫ θ.hom.app (𝟙_ 𝒟) = ε P' := by
    simpa using NatTrans.IsMonoidal.unit (τ := θ.hom)
  simp only [vectorSection, Functor.map_comp, Category.assoc]
  rw [h₁, reassoc_of% h₂, reassoc_of% h₃]

end MainEquivalence

end
