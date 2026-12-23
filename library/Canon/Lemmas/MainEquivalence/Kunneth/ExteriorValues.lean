import Canon.Lemmas.MainEquivalence.Kunneth.ExteriorSections
import Mathlib.CategoryTheory.Adjunction.Unique

/-!
# Values at exterior products

Let `p` and `q` be the pullbacks from the two factors of a product, and let `T` be the tensor
product with an object there.  Suppose that the pushforward of `T (p F)` to the second factor is a
fixed object, tensored with an object `H F` of the base.  Then the sections of `T` at the exterior
products are the tensor products of the objects `H F` and of sections of the tensor products with
the fixed object, naturally in both variables.

## Main definitions

* `MainEquivalence.exteriorValuesIso`: sections of tensor products with exterior products.
* `MainEquivalence.pushedValuesIso`: pushforwards of the values of a left adjoint at pullbacks from
  one factor.
-/

noncomputable section

open CategoryTheory MonoidalCategory

namespace MainEquivalence

variable {P B C Z : Type*} [Category* P] [Category* B] [Category* C] [Category* Z]
  [MonoidalCategory C] [MonoidalCategory Z] {p : B ⥤ Z} {q : C ⥤ Z} [q.Monoidal] {R : Z ⥤ C}
  (adj : q ⊣ R) [∀ N M, IsIso (adj.projectionMap N M)] {S : P ⥤ C} {T : Z ⥤ Z} {A : Z}
  (τ : T ≅ tensorRight A) {T' : C ⥤ C} {A' : C} (τ' : T' ≅ tensorRight A') {H : B ⥤ P}
  (φ : p ⋙ T ⋙ R ≅ H ⋙ S ⋙ tensorLeft A')

/-- A functor that is the tensor product with an object is linear. -/
def linearIso (M N : Z) : M ⊗ T.obj N ≅ T.obj (M ⊗ N) :=
  whiskerLeftIso M (τ.app N) ≪≫ (α_ M N A).symm ≪≫ (τ.app (M ⊗ N)).symm

/-- It is so naturally in both variables. -/
theorem linearIso_hom_naturality {M M' N N' : Z} (f : M ⟶ M') (g : N ⟶ N') :
    (f ⊗ₘ T.map g) ≫ (linearIso τ M' N').hom = (linearIso τ M N).hom ≫ T.map (f ⊗ₘ g) := by
  have h (M N : Z) : (linearIso τ M N).hom =
      M ◁ τ.hom.app N ≫ (α_ M N A).inv ≫ τ.inv.app (M ⊗ N) := rfl
  have h₁ : τ.inv.app (M ⊗ N) ≫ T.map (f ⊗ₘ g) = ((f ⊗ₘ g) ▷ A) ≫ τ.inv.app (M' ⊗ N') :=
    (τ.inv.naturality (f ⊗ₘ g)).symm
  have h₂ : T.map g ≫ τ.hom.app N' = τ.hom.app N ≫ (g ▷ A) := τ.hom.naturality g
  rw [h, h, Category.assoc, Category.assoc, h₁, ← tensorHom_id (f ⊗ₘ g),
    ← associator_inv_naturality_assoc, tensorHom_id, ← id_tensorHom, ← id_tensorHom,
    tensorHom_comp_tensorHom_assoc, tensorHom_comp_tensorHom_assoc, h₂, Category.comp_id,
    Category.id_comp]

/-- The map from the tensor product with a section to the pushforward of an exterior product. -/
def toExteriorValue (N : C) (F : B) :
    T'.obj N ⊗ S.obj (H.obj F) ≅ R.obj (T.obj (q.obj N ⊗ p.obj F)) :=
  whiskerRightIso (τ'.app N) _ ≪≫ α_ N A' _ ≪≫ whiskerLeftIso N (φ.app F).symm ≪≫
    asIso (adj.projectionMap N (T.obj (p.obj F))) ≪≫ R.mapIso (linearIso τ (q.obj N) (p.obj F))

/-- It is natural in both variables. -/
theorem toExteriorValue_hom_naturality {N N' : C} (f : N ⟶ N') {F F' : B} (g : F ⟶ F') :
    (T'.map f ⊗ₘ S.map (H.map g)) ≫ (toExteriorValue adj τ τ' φ N' F').hom =
      (toExteriorValue adj τ τ' φ N F).hom ≫ R.map (T.map (q.map f ⊗ₘ p.map g)) := by
  have h (N : C) (F : B) : (toExteriorValue adj τ τ' φ N F).hom = τ'.hom.app N ▷ _ ≫
      (α_ N A' _).hom ≫ N ◁ φ.inv.app F ≫ adj.projectionMap N (T.obj (p.obj F)) ≫
        R.map (linearIso τ (q.obj N) (p.obj F)).hom := rfl
  have h₁ : T'.map f ≫ τ'.hom.app N' = τ'.hom.app N ≫ (f ▷ A') := τ'.hom.naturality f
  have h₂ : (A' ◁ S.map (H.map g)) ≫ φ.inv.app F' = φ.inv.app F ≫ R.map (T.map (p.map g)) :=
    φ.inv.naturality g
  have h₃ : (f ⊗ₘ R.map (T.map (p.map g))) ≫ adj.projectionMap N' (T.obj (p.obj F')) =
      adj.projectionMap N (T.obj (p.obj F)) ≫ R.map (q.map f ⊗ₘ T.map (p.map g)) := by
    rw [tensorHom_def, tensorHom_def, Category.assoc, adj.projectionMap_naturality_right,
      reassoc_of% adj.projectionMap_naturality_left f, ← R.map_comp]
  have h₄ : (T'.map f ⊗ₘ S.map (H.map g)) ≫ τ'.hom.app N' ▷ _ ≫ (α_ N' A' _).hom ≫
      N' ◁ φ.inv.app F' = τ'.hom.app N ▷ _ ≫ (α_ N A' _).hom ≫ N ◁ φ.inv.app F ≫
        (f ⊗ₘ R.map (T.map (p.map g))) := by
    simp only [← tensorHom_id, ← id_tensorHom] at h₁ h₂ ⊢
    rw [tensorHom_comp_tensorHom_assoc, h₁, Category.comp_id, ← Category.id_comp (S.map _),
      ← tensorHom_comp_tensorHom_assoc, associator_naturality_assoc, tensorHom_comp_tensorHom, h₂,
      tensorHom_comp_tensorHom, Category.comp_id, Category.id_comp]
  rw [h, h, Category.assoc, Category.assoc, Category.assoc, Category.assoc, ← R.map_comp,
    ← linearIso_hom_naturality, R.map_comp, ← reassoc_of% h₃, ← reassoc_of% h₄]

variable [MonoidalCategory P] [S.Monoidal] {Γ : C ⥤ P} (adjS : S ⊣ Γ)
  [∀ N V, IsIso (adjS.projectionMapRight N V)]

/-- **The sections of `T` at exterior products** are tensor products. -/
def exteriorValuesIso :
    (T' ⋙ Γ) ⋙ curriedTensor P ⋙ (Functor.whiskeringLeft _ _ _).obj H ≅
      (q ⋙ curriedTensor Z ⋙ (Functor.whiskeringLeft _ _ _).obj p) ⋙
        (Functor.whiskeringRight _ _ _).obj (T ⋙ R ⋙ Γ) :=
  have h {N N' : C} (f : N ⟶ N') {F F' : B} (g : F ⟶ F') :
      (Γ.map (T'.map f) ⊗ₘ H.map g) ≫ adjS.projectionMapRight (T'.obj N') (H.obj F') ≫
        Γ.map (toExteriorValue adj τ τ' φ N' F').hom =
      (adjS.projectionMapRight (T'.obj N) (H.obj F) ≫
        Γ.map (toExteriorValue adj τ τ' φ N F).hom) ≫
          Γ.map (R.map (T.map (q.map f ⊗ₘ p.map g))) := by
    rw [← Category.assoc, tensorHom_comp_projectionMapRight, Category.assoc, ← Γ.map_comp,
      toExteriorValue_hom_naturality, Γ.map_comp, Category.assoc]
  NatIso.ofComponents (fun N => NatIso.ofComponents (fun F =>
    asIso (adjS.projectionMapRight (T'.obj N) (H.obj F)) ≪≫
      Γ.mapIso (toExteriorValue adj τ τ' φ N F)) fun g => by simpa using h (𝟙 N) g) fun f => by
        ext F
        simpa using h f (𝟙 F)

section Adjoints

variable {B C D D₁ D₂ P Z : Type*} [Category* B] [Category* C] [Category* D] [Category* D₁]
  [Category* D₂] [Category* P] [Category* Z] {e : Z ⥤ D} {c : D ⥤ Z} (a : e ⊣ c) {e₁ : B ⥤ D₁}
  {c₁ : D₁ ⥤ B} (a₁ : e₁ ⊣ c₁) {p : B ⥤ Z} {p' : Z ⥤ B} (b : p ⊣ p') {l : D₁ ⥤ D} {κ₁ : D ⥤ D₁}
  (b' : l ⊣ κ₁) (i : κ₁ ⋙ c₁ ≅ c ⋙ p') {c' : D ⥤ Z} {R : Z ⥤ C} {κ₂ : D ⥤ D₂} {c₂ : D₂ ⥤ C}
  (j : κ₂ ⋙ c₂ ≅ c' ⋙ R) {v : D₁ ⥤ P} {w : P ⥤ D₂} (m : l ⋙ κ₂ ≅ v ⋙ w)

/-- **Pushforwards of values at pullbacks from one factor.**  Let the right adjoints `c` and `c₁`
agree after coefficients `κ₁` in one factor, and likewise functors `c'` and `c₂`.  Then the
pushforward of `c' (e (p F))` is the value of `c₂` at the coefficient `κ₂` of the exterior product
`l (e₁ F)`. -/
def pushedValuesIso : p ⋙ (e ⋙ c') ⋙ R ≅ (e₁ ⋙ v) ⋙ w ⋙ c₂ :=
  Functor.isoWhiskerLeft (p ⋙ e) j.symm ≪≫
    Functor.isoWhiskerRight (((b.comp a).ofNatIsoRight i.symm).leftAdjointUniq (a₁.comp b'))
      (κ₂ ⋙ c₂) ≪≫ Functor.isoWhiskerLeft e₁ (Functor.isoWhiskerRight m c₂)

end Adjoints

end MainEquivalence

end
