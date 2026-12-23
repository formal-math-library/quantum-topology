import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coloured.ClosingScalars

/-!
# The cohomology of the part where characters agree

The part of a quotient stack where two families of characters agree is the part of a sum of line
bundles where all coordinates are invertible. There the sheaf of the cycles of the cube of zeros is
the constant sheaf.

## Main definitions

* `WebsterWilliamson.QuotientStack.Map.IsClosing.cyclesIso`: this isomorphism.
* `WebsterWilliamson.QuotientStack.Map.IsClosing.classMap`: the inverse image of the extensions.

## Main results

* `WebsterWilliamson.QuotientStack.Map.IsClosing.bijective_classMap`
-/

universe w

open CategoryTheory Abelian Limits StatementNotions.EtaleCohomology StatementNotions.WebsterWilliamson
open StatementNotions.WebsterWilliamson.Edge
open scoped DirectSum TensorProduct

noncomputable section

namespace WebsterWilliamson.QuotientStack

theorem comp_eq_comp_of_epi {C : Type*} [Category* C] {X Y Z : C} {i : X ⟶ Y} [Epi i] {t : Y ⟶ Y}
    {f : X ⟶ X} {e : Y ⟶ Z} {r : X ⟶ Z} {g : Z ⟶ Z} (h₁ : i ≫ t = f ≫ i) (h₂ : f ≫ r = r ≫ g)
    (h₃ : i ≫ e = r) : t ≫ e = e ≫ g := by
  subst h₃
  rw [← cancel_epi i, reassoc_of% h₁, h₂, Category.assoc]

theorem map_comp_eq_comp {C D : Type*} [Category* C] [Category* D] (G : C ⥤ D) {X Y Z : C} {W : D}
    {t : X ⟶ X} {v : X ⟶ Y} {a : Y ⟶ Y} {e : Y ⟶ Z} {r : Z ⟶ Z} {i : G.obj Z ⟶ W} {g : W ⟶ W}
    (h₁ : t ≫ v = v ≫ a) (h₂ : a ≫ e = e ≫ r) (h₃ : G.map r ≫ i = i ≫ g) :
    G.map t ≫ G.map v ≫ G.map e ≫ i = (G.map v ≫ G.map e ≫ i) ≫ g := by
  simp only [Category.assoc, ← h₃, ← G.map_comp_assoc]
  simp only [← h₂, ← Category.assoc, h₁]

open Charts

attribute [local instance] Abelian.hasFiniteBiproducts

variable {k : Type} [Field k] [Fintype k] {F : Type} [Field F] [Algebra k F]
  [Algebra.IsAlgebraic k F] {ℓ : ℕ} [Fact ℓ.Prime] {S U : QuotientStack k} {N : ℕ} {φ : Map U S}
  {χ χ' : Fin N → Character S} (h : φ.IsClosing χ χ')

section Vertex

variable (F ℓ) (θ : Fin N → Character S)

/-- The regular sheaf is the first vertex of the cube. -/
def zeroCubeIso : (zeroCube F ℓ θ).obj ∅ ≅ regularSheaf (lineSum θ) F ℓ :=
  have : IsIso (lineSum.toZeros (lineSum.isAffineBundle_projection θ).isSmooth
    (regularSheaf S F ℓ) ∅) := isIso_toClosedPart_empty
  (asIso (lineSum.toZeros (lineSum.isAffineBundle_projection θ).isSmooth
    (regularSheaf S F ℓ) ∅)).symm ≪≫ regularIso F (lineSum.isAffineBundle_projection θ).isSmooth ℓ

theorem toZeros_zeroCubeIso : lineSum.toZeros (lineSum.isAffineBundle_projection θ).isSmooth
    (regularSheaf S F ℓ) ∅ ≫ (zeroCubeIso F ℓ θ).hom =
      (regularIso F (lineSum.isAffineBundle_projection θ).isSmooth ℓ).hom :=
  IsIso.hom_inv_id_assoc ..

theorem app_zeroCubeIso : (zeroCubeEnd F ℓ θ).app ∅ ≫ (zeroCubeIso F ℓ θ).hom =
    (zeroCubeIso F ℓ θ).hom ≫ regularEnd F ℓ (lineSum θ) :=
  have : IsIso (lineSum.toZeros (lineSum.isAffineBundle_projection θ).isSmooth
    (regularSheaf S F ℓ) ∅) := isIso_toClosedPart_empty
  comp_eq_comp_of_epi (i := lineSum.toZeros (lineSum.isAffineBundle_projection θ).isSmooth
    (regularSheaf S F ℓ) ∅) (toClosedPart_closedPartHom le_rfl _) rfl (toZeros_zeroCubeIso F ℓ θ)

end Vertex

namespace Map.IsClosing

instance : IsIso ((inverseImage h.isSmooth_toLineSum ℤ_[ℓ]).map
    (cyclesVertex (zeroCube F ℓ fun s ↦ χ s / χ' s))) :=
  h.isIso_inverseImage_cyclesVertex _ _

variable (F ℓ) in
/-- The sections that vanish where one coordinate vanishes, on the part where all coordinates are
one. -/
def cyclesIso : (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]).obj
    (cubeCycles (zeroCube F ℓ fun s ↦ χ s / χ' s)) ≅ regularSheaf U F ℓ :=
  asIso ((inverseImage h.isSmooth_toLineSum ℤ_[ℓ]).map
    (cyclesVertex (zeroCube F ℓ fun s ↦ χ s / χ' s))) ≪≫
      (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]).mapIso (zeroCubeIso F ℓ _) ≪≫
        regularIso F h.isSmooth_toLineSum ℓ

theorem cyclesIso_hom : (h.cyclesIso F ℓ).hom = (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]).map
    (cyclesVertex (zeroCube F ℓ fun s ↦ χ s / χ' s) ≫ (zeroCubeIso F ℓ _).hom) ≫
      (regularIso F h.isSmooth_toLineSum ℓ).hom := by
  rw [Functor.map_comp, Category.assoc]
  rfl

theorem map_cyclesMap_cyclesIso : (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]).map
    (HomologicalComplex.cyclesMap (cubeComplex.map (zeroCubeEnd F ℓ fun s ↦ χ s / χ' s)) (0 : ℕ)) ≫
      (h.cyclesIso F ℓ).hom = (h.cyclesIso F ℓ).hom ≫ regularEnd F ℓ U :=
  map_comp_eq_comp _ (toEmptyVertex.naturality _) (app_zeroCubeIso F ℓ _) rfl

section Classes

variable [NeZero (ℓ : k)]
  [∀ S : QuotientStack k, HasExt.{w} (Sheaf (etaleTopology S F) (ModuleCat.{0} ℤ_[ℓ]))]

variable (F ℓ) in
/-- The classes on the part where all coordinates are one. -/
def classMap (b : ℤ) (ε n : ℕ) :
    Ext (C := Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
      (cubeCycles (zeroCube F ℓ fun s ↦ χ s / χ' s)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε)
        →ₗ[ℤ_[ℓ]] Piece F ℓ U b ε n :=
  extMap ℤ_[ℓ] (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]) (h.cyclesIso F ℓ)
    (constantIso F h.isSmooth_toLineSum ℓ (b + n)) (2 * n + ε)

theorem bijective_classMap [IsAlgClosed F] (b : ℤ) (ε n : ℕ) :
    Function.Bijective (h.classMap F ℓ b ε n) := by
  have key := h.bijective_mapExtAddHom h.isSmooth_toLineSum (F := F) (ℓ := ℓ) (b := b + n)
    (n := 2 * n + ε) ((inverseImage (lineSum.isAffineBundle_projection fun s ↦ χ s / χ' s).isSmooth
      ℤ_[ℓ]).obj (regularSheaf S F ℓ))
  exact ⟨(injective_extMap_iff ℤ_[ℓ] _).2 key.1, (surjective_extMap_iff ℤ_[ℓ] _).2 key.2⟩

theorem classMap_comp {b : ℤ} {ε n : ℕ} (z : Ext
    (C := Sheaf (etaleTopology (lineSum fun s ↦ χ s / χ' s) F) (ModuleCat.{0} ℤ_[ℓ]))
      (cubeCycles (zeroCube F ℓ fun s ↦ χ s / χ' s)) (constantSheaf F ℓ ∅ (b + n)) (2 * n + ε)) :
    h.classMap F ℓ b ε n ((Ext.mk₀ (HomologicalComplex.cyclesMap (cubeComplex.map
      (zeroCubeEnd F ℓ fun s ↦ χ s / χ' s)) (0 : ℕ))).comp z (zero_add _)) =
        frobeniusPiece (h.classMap F ℓ b ε n z) :=
  extMap_mk₀_comp ℤ_[ℓ] (inverseImage h.isSmooth_toLineSum ℤ_[ℓ]) _ h.map_cyclesMap_cyclesIso z

end Classes

end Map.IsClosing

end WebsterWilliamson.QuotientStack
