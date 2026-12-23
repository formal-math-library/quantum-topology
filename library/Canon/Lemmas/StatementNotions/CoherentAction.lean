/-
Actions of chain algebras that are homotopic to the trivial one.
-/
import Canon.Lemmas.FurtherProofs.BlobAction.VertexValues
import Canon.Lemmas.StatementNotions.ChainPairing.Contractible
import Canon.Lemmas.FieldTheoryResults.BlobAction.HomotopicAction
import Canon.StatementNotions.CoherentAction
import Canon.StatementNotions.SimplicialMonoidChains

/-!
# Coherent actions of chain algebras

A chain map homotopic to an associative action is associative up to coherent homotopy.  So the
chain algebra of a simplicial monoid acts coherently with any given maps as values on the vertices
that are homotopic to the identity.

## Main definitions

* `PLBlob.trivialAction X L`: the action in which every vertex is the identity.

## Main results

* `PLBlob.IsCoherentAction.of_homotopy`: the criterion.
* `PLBlob.exists_coherentAction`: actions with given values on the vertices.
-/

open CategoryTheory MonoidalCategory Simplicial
open ChainFactorization StatementNotions.SimplicialMonoid StatementNotions.ChainPairing
open FieldTheoryResults.BlobAction
open scoped MonObj

universe w

noncomputable section

namespace PLBlob

variable {K : Type w} [CommRing K] {X : ChainComplex (ModuleCat.{w} K) ℕ}

variable (X) in
/-- The action of chains in which every vertex acts as the identity and simplices of positive
dimension as zero. -/
def trivialAction (L : SSet.{w}) : L.chainComplex (ModuleCat.of K K) ⊗ X ⟶ X :=
  augmentation K L ▷ X ≫ (λ_ X).hom

theorem unitHom_trivialAction {L : SSet.{w}} (v : L _⦋0⦌) :
    unitHom (simplexChain K v) ▷ X ≫ trivialAction X L = (λ_ X).hom := by
  rw [trivialAction, ← comp_whiskerRight_assoc, unitHom_augmentation, id_whiskerRight,
    Category.id_comp]

/-- A multiplicative map to the unit gives an associative action. -/
theorem whiskerRight_leftUnitor_assoc {C : Type*} [Category* C] [MonoidalCategory C] {A X : C}
    (m : A ⊗ A ⟶ A) (ε : A ⟶ 𝟙_ C) (h : m ≫ ε = (ε ⊗ₘ ε) ≫ (λ_ _).hom) :
    m ▷ X ≫ ε ▷ X ≫ (λ_ X).hom =
      (α_ A A X).hom ≫ A ◁ (ε ▷ X ≫ (λ_ X).hom) ≫ ε ▷ X ≫ (λ_ X).hom := by
  rw [← comp_whiskerRight_assoc, h, tensorHom_def']
  monoidal

theorem trivialAction_assoc (E : SimplicialObject MonCat.{0}) :
    μ[((chainAlgebra K).obj E).X] ▷ X ≫ trivialAction X (simplices.obj E) =
      (α_ _ _ _).hom ≫ _ ◁ trivialAction X (simplices.obj E) ≫ trivialAction X (simplices.obj E) :=
  whiskerRight_leftUnitor_assoc _ _ ((congrArg (· ≫ _) (pontryaginProduct_eq K E)).trans
    (ezHom_augmentation K _ fun θ => simplices_map_mul E θ.op))

/-- A map to the unit, tensored with the factors of a product. -/
theorem whiskerLeft_whiskerRight_leftUnitor {C : Type*} [Category* C] [MonoidalCategory C]
    {A X P Z : C} (ε : A ⟶ 𝟙_ C) (g : X ⊗ P ⟶ Z) :
    A ◁ g ≫ ε ▷ Z ≫ (λ_ Z).hom = (α_ A X P).inv ≫ (ε ▷ X ≫ (λ_ X).hom) ▷ P ≫ g := by
  rw [whisker_exchange_assoc, leftUnitor_naturality]
  monoidal

/-- The product of a map and a map to the unit, restricted along maps that agree there. -/
theorem tensorHom_whiskerRight_leftUnitor {C : Type*} [Category* C] [MonoidalCategory C]
    {S A A' X P Z : C} {i : S ⟶ A} {j : S ⟶ A'} {ε : A ⟶ 𝟙_ C} {ε' : A' ⟶ 𝟙_ C}
    (h : j ≫ ε' = i ≫ ε) (g : X ⊗ P ⟶ Z) :
    (j ⊗ₘ g) ≫ ε' ▷ Z ≫ (λ_ Z).hom = (α_ S X P).inv ≫ (i ▷ X ≫ ε ▷ X ≫ (λ_ X).hom) ▷ P ≫ g := by
  rw [tensorHom_def', Category.assoc, ← comp_whiskerRight_assoc, h,
    whiskerLeft_whiskerRight_leftUnitor, comp_whiskerRight i ε, Category.assoc]

/-- Gluing commutes with the trivial actions. -/
theorem trivialAction_glue {S E E' : SimplicialObject MonCat.{0}} (i : S ⟶ E) (j : S ⟶ E')
    {P Z : ChainComplex (ModuleCat.{w} K) ℕ} (g : X ⊗ P ⟶ Z) :
    (((chainAlgebra K).map j).hom ⊗ₘ g) ≫ trivialAction Z (simplices.obj E') =
      (α_ _ _ _).inv ≫
        (((chainAlgebra K).map i).hom ▷ X ≫ trivialAction X (simplices.obj E)) ▷ P ≫ g :=
  tensorHom_whiskerRight_leftUnitor ((chainComplexMap_augmentation K (simplices.map j)).trans
    (chainComplexMap_augmentation K (simplices.map i)).symm) g

/-- The restriction of a pairing to an element of degree zero, as a map out of the unit complex. -/
theorem restrictLeft_eq_iff {Y Z W : ChainComplex (ModuleCat.{w} K) ℕ} (e : Y ⊗ Z ⟶ W) (x : Y.X 0)
    (g : Z ⟶ W) : BlobAction.restrictLeft e x = g ↔ unitHom x ▷ Z ≫ e = (λ_ Z).hom ≫ g := by
  rw [unit_left_iff]
  exact ⟨fun h n y => congr(($(h).f n).hom y), fun h => HomologicalComplex.hom_ext _ _ fun n =>
    ModuleCat.hom_ext (LinearMap.ext fun y => h y)⟩

/-- An action of chains with any given maps as values on the vertices that are homotopic to the
identity. -/
theorem exists_homotopy_trivialAction {L : SSet.{w}} (F : L _⦋0⦌ → (X ⟶ X))
    (hF : ∀ v, Nonempty (Homotopy (F v) (𝟙 X))) :
    ∃ e : L.chainComplex (ModuleCat.of K K) ⊗ X ⟶ X, Nonempty (Homotopy e (trivialAction X L)) ∧
      ∀ v, unitHom (simplexChain K v) ▷ X ≫ e = (λ_ X).hom ≫ F v := by
  obtain ⟨e, he, h⟩ := BlobAction.exists_homotopy_restrictLeft_eq (trivialAction X L) F fun v => by
    rw [(restrictLeft_eq_iff _ _ (𝟙 X)).2 ((unitHom_trivialAction v).trans
      (Category.comp_id _).symm)]
    exact hF v
  exact ⟨e, he, fun v => (restrictLeft_eq_iff _ _ _).1 (h v)⟩

/-- An action homotopic to an associative one is associative up to coherent homotopy. -/
theorem IsCoherentAction.of_homotopy {A : Mon (ChainComplex (ModuleCat.{w} K) ℕ)}
    {e e₀ : A.X ⊗ X ⟶ X} (h : μ[A.X] ▷ X ≫ e₀ = (α_ _ _ _).hom ≫ A.X ◁ e₀ ≫ e₀)
    (he : Homotopy e e₀) : IsCoherentAction e :=
  (exists_aInfinityModule_of_homotopy e₀ e h he).2

/-- An action of the chains on a simplicial monoid, associative up to coherent homotopy, exists
with any given maps as values on the vertices that are homotopic to the identity. -/
theorem exists_coherentAction (E : SimplicialObject MonCat.{0})
    (F : (simplices.{0, w}.obj E) _⦋0⦌ → (X ⟶ X)) (hF : ∀ v, Nonempty (Homotopy (F v) (𝟙 X))) :
    ∃ e : ((chainAlgebra K).obj E).X ⊗ X ⟶ X, IsCoherentAction e ∧
      ∀ v, unitHom (simplexChain K v) ▷ X ≫ e = (λ_ X).hom ≫ F v := by
  obtain ⟨e, ⟨he⟩, h⟩ := exists_homotopy_trivialAction F hF
  exact ⟨e, .of_homotopy (A := (chainAlgebra K).obj E) (trivialAction_assoc E) he, h⟩

end PLBlob

end
