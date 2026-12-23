/-
Pushing modules forward is monoidal for the relative tensor products.
-/
import Canon.Lemmas.TensorCat.Gauging.CrossedBraiding
import Canon.Lemmas.CategoryTheory.MonoidalOverLax
import Canon.Lemmas.TensorCat.Gauging.FreeModule
import Canon.Lemmas.TensorCat.Gauging.ModuleMap
import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Equalizers

/-!
# Pushing modules forward along a braided functor is monoidal

Let `F` be a braided functor and `φ : A' ≅ F A` an isomorphism of regular algebras as in
`TensorCat.Gauging.AlgebraMap`.  A monoidal functor preserves the split coequalizers that define
the relative tensor products, so `F M ⊗_{A'} F N ≅ F (M ⊗_A N)`, by the map that the tensorator
of `F` induces, and the functor on modules is monoidal.

## Main definitions

* `TensorCat.Gauging.AlgebraMap.mapTensorIso`: the isomorphism.
* `TensorCat.Gauging.AlgebraMap.mapModMonoidal`: the monoidal structure.
* `TensorCat.Gauging.AlgebraMap.mapModForget`: the identity `F (forget M) = forget (F M)`.
-/

noncomputable section

open CategoryTheory MonoidalCategory BraidedCategory MonObj Limits
open CategoryTheory.Separable
open Functor.LaxMonoidal Functor.OplaxMonoidal

universe v₁ v₂ u₁ u₂ u

namespace TensorCat.Gauging

variable {k : Type u} [Field k] {G : Type u} [Group G] [Finite G]
  {D : Type u₁} [Category.{v₁} D] [MonoidalCategory D] [BraidedCategory D]
  [IsIdempotentComplete D]
  {D' : Type u₂} [Category.{v₂} D'] [MonoidalCategory D'] [BraidedCategory D']
  [IsIdempotentComplete D']
  {F : D ⥤ D'} [F.Braided] {T : CentralFunctor (Rep.FinDim k G) D}
  {T' : CentralFunctor (Rep.FinDim k G) D'} (P : AlgebraMap F T T')
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal]
  (hβ : ∀ X : D, T.regularBraiding X = β_ T.regularAlgebra.X X)
  (hβ' : ∀ X : D', T'.regularBraiding X = β_ T'.regularAlgebra.X X)
  (h : T.IsRelativeTensor inferInstance inferInstance)
  (h' : T'.IsRelativeTensor inferInstance inferInstance)

namespace AlgebraMap

omit [IsIdempotentComplete D'] [BraidedCategory D] [MonoidalCategory D'] [BraidedCategory D']
  [F.Braided] in
include h in
/-- A functor carries the projection to a relative tensor product to a coequalizer: a morphism
that equalizes the two actions under the functor factors through it once. -/
theorem exists_map_proj_desc (M N : Mod D T.regularAlgebra.X) {X : D'}
    {f : F.obj (M.X ⊗ N.X) ⟶ X}
    (hf : F.map (T.regularRightAction M ▷ N.X) ≫ f =
      F.map ((α_ M.X T.regularAlgebra.X N.X).hom ≫
        M.X ◁ ModObj.smul (M := T.regularAlgebra.X) (X := N.X)) ≫ f) :
    ∃ f' : F.obj (M ⊗ N).X ⟶ X, F.map (proj T M N) ≫ f' = f := by
  obtain ⟨w, ⟨hc⟩⟩ := h.2.2 M N
  obtain ⟨s, hs⟩ := sep_D T
  have hsplit : HasSplitCoequalizer (T.regularRightAction M ▷ N.X)
      ((α_ M.X T.regularAlgebra.X N.X).hom ≫
        M.X ◁ ModObj.smul (M := T.regularAlgebra.X) (X := N.X)) :=
    T.hasSplitCoequalizer_pair_of_sep s hs M N
  have hc' := isColimitCoforkMapOfIsColimit F w hc
  exact ⟨Cofork.IsColimit.desc hc' f hf, Cofork.IsColimit.π_desc' hc' _ _⟩

omit [IsIdempotentComplete D'] [BraidedCategory D] in
include h in
/-- The image of the projection is an epimorphism. -/
theorem epi_map_proj {E : Type u₂} [Category.{v₂} E] (H : D ⥤ E)
    (M N : Mod D T.regularAlgebra.X) : Epi (H.map (proj T M N)) :=
  have := isSplitEpi_proj h M N
  inferInstance

omit [Finite G] [IsIdempotentComplete D] [IsIdempotentComplete D']
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- The image of an action on the first of two factors, through the tensorator. -/
theorem map_act_whiskerRight {A M N : D} {A' : D'} (φ : A' ⟶ F.obj A) (a : M ⊗ A ⟶ M) :
    (F.obj M ◁ φ ≫ Functor.LaxMonoidal.μ F M A ≫ F.map a) ▷ F.obj N ≫ Functor.LaxMonoidal.μ F M N =
      (F.obj M ◁ φ) ▷ F.obj N ≫ Functor.LaxMonoidal.μ F M A ▷ F.obj N ≫ Functor.LaxMonoidal.μ F (M ⊗ A) N ≫ F.map (a ▷ N) := by
  simp only [comp_whiskerRight, Category.assoc, μ_natural_left]

omit [Finite G] [IsIdempotentComplete D] [IsIdempotentComplete D']
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- The image of an action on the second of two factors, through the tensorator. -/
theorem map_act_whiskerLeft {A M N : D} {A' : D'} (φ : A' ⟶ F.obj A) (l : A ⊗ N ⟶ N) :
    (α_ (F.obj M) A' (F.obj N)).hom ≫
        F.obj M ◁ (φ ▷ F.obj N ≫ Functor.LaxMonoidal.μ F A N ≫ F.map l) ≫ Functor.LaxMonoidal.μ F M N =
      (F.obj M ◁ φ) ▷ F.obj N ≫ Functor.LaxMonoidal.μ F M A ▷ F.obj N ≫ Functor.LaxMonoidal.μ F (M ⊗ A) N ≫
        F.map ((α_ M A N).hom ≫ M ◁ l) := by
  rw [F.map_comp, Functor.LaxMonoidal.associativity_assoc, associator_naturality_middle_assoc]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, μ_natural_right]

omit [Finite G] [IsIdempotentComplete D] [IsIdempotentComplete D']
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- The two images of the actions of `A'` on a tensor product are balanced exactly along the
images of the two actions of `A`. -/
theorem map_balanced_iff {A M N : D} {A' X : D'} (φ : A' ⟶ F.obj A) [IsIso φ]
    {a : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N} (f : F.obj (M ⊗ N) ⟶ X) :
    ((F.obj M ◁ φ ≫ Functor.LaxMonoidal.μ F M A ≫ F.map a) ▷ F.obj N ≫ Functor.LaxMonoidal.μ F M N ≫ f =
      ((α_ (F.obj M) A' (F.obj N)).hom ≫
        F.obj M ◁ (φ ▷ F.obj N ≫ Functor.LaxMonoidal.μ F A N ≫ F.map l)) ≫ Functor.LaxMonoidal.μ F M N ≫ f) ↔
    F.map (a ▷ N) ≫ f = F.map ((α_ M A N).hom ≫ M ◁ l) ≫ f := by
  rw [reassoc_of% map_act_whiskerRight φ a, Category.assoc,
    reassoc_of% map_act_whiskerLeft φ l, cancel_epi, cancel_epi, cancel_epi]

omit [Finite G] [IsIdempotentComplete D] [IsIdempotentComplete D']
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- A morphism out of a product of images that does not distinguish the two images of the
actions gives one out of the image of the product that does not distinguish their images. -/
theorem map_balanced_δ {A M N : D} {A' X : D'} (φ : A' ⟶ F.obj A) [IsIso φ]
    {a : M ⊗ A ⟶ M} {l : A ⊗ N ⟶ N} (g : F.obj M ⊗ F.obj N ⟶ X)
    (hg : (F.obj M ◁ φ ≫ Functor.LaxMonoidal.μ F M A ≫ F.map a) ▷ F.obj N ≫ g =
      ((α_ (F.obj M) A' (F.obj N)).hom ≫
        F.obj M ◁ (φ ▷ F.obj N ≫ Functor.LaxMonoidal.μ F A N ≫ F.map l)) ≫ g) :
    F.map (a ▷ N) ≫ δ F M N ≫ g = F.map ((α_ M A N).hom ≫ M ◁ l) ≫ δ F M N ≫ g := by
  refine (map_balanced_iff φ (δ F M N ≫ g)).1 ?_
  rw [Functor.Monoidal.μ_δ_assoc]
  exact hg

omit [Finite G] [IsIdempotentComplete D] [IsIdempotentComplete D']
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- Two maps that lie over the tensorator and over its inverse are inverse to each other. -/
theorem inverse_of_over_μ {M N Q : D} {X : D'} {p : F.obj M ⊗ F.obj N ⟶ X} {q : M ⊗ N ⟶ Q}
    [Epi p] [Epi (F.map q)] {x : X ⟶ F.obj Q} {y : F.obj Q ⟶ X}
    (hx : p ≫ x = Functor.LaxMonoidal.μ F M N ≫ F.map q) (hy : F.map q ≫ y = δ F M N ≫ p) :
    x ≫ y = 𝟙 X ∧ y ≫ x = 𝟙 (F.obj Q) := by
  constructor
  · rw [← cancel_epi p, reassoc_of% hx, hy, Functor.Monoidal.μ_δ_assoc, Category.comp_id]
  · rw [← cancel_epi (F.map q), reassoc_of% hy, hx, Functor.Monoidal.δ_μ_assoc, Category.comp_id]

include hβ hβ' h in
omit [IsIdempotentComplete D] [IsIdempotentComplete D'] in
/-- The tensorator followed by the image of the projection is balanced. -/
theorem exists_mapTensor (h' : T'.IsRelativeTensor inferInstance inferInstance)
    (M N : Mod D T.regularAlgebra.X) :
    ∃ x : (P.mapMod.obj M ⊗ P.mapMod.obj N).X ⟶ F.obj (M ⊗ N).X,
      proj T' (P.mapMod.obj M) (P.mapMod.obj N) ≫ x = Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (proj T M N) := by
  obtain ⟨w, -⟩ := h.2.2 M N
  obtain ⟨w', ⟨hc⟩⟩ := h'.2.2 (P.mapMod.obj M) (P.mapMod.obj N)
  have w2 : F.map (T.regularRightAction M ▷ N.X) ≫ F.map (proj T M N) =
      F.map ((α_ M.X T.regularAlgebra.X N.X).hom ≫
        M.X ◁ ModObj.smul (M := T.regularAlgebra.X) (X := N.X)) ≫ F.map (proj T M N) := by
    rw [← F.map_comp, ← F.map_comp]
    exact congrArg F.map w
  have e : T'.regularRightAction (P.mapObj M) ▷ F.obj N.X ≫
      (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (proj T M N)) =
      ((α_ (F.obj M.X) T'.regularAlgebra.X (F.obj N.X)).hom ≫
        F.obj M.X ◁ ModObj.smul (M := T'.regularAlgebra.X) (X := (P.mapObj N).X)) ≫
        (Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (proj T M N)) := by
    rw [P.regularRightAction_mapObj hβ hβ']
    exact (map_balanced_iff P.φ.hom (F.map (proj T M N))).2 w2
  exact ⟨Cofork.IsColimit.desc hc _ e, Cofork.IsColimit.π_desc' hc _ _⟩

/-- The map `F M ⊗_{A'} F N ⟶ F (M ⊗_A N)` induced by the tensorator. -/
def mapTensor (M N : Mod D T.regularAlgebra.X) :
    (P.mapMod.obj M ⊗ P.mapMod.obj N).X ⟶ F.obj (M ⊗ N).X :=
  (P.exists_mapTensor hβ hβ' h h' M N).choose

omit [IsIdempotentComplete D] [IsIdempotentComplete D'] in
/-- The map on the projection. -/
@[reassoc]
theorem proj_mapTensor (M N : Mod D T.regularAlgebra.X) :
    proj T' (P.mapMod.obj M) (P.mapMod.obj N) ≫ P.mapTensor hβ hβ' h h' M N =
      Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (proj T M N) :=
  (P.exists_mapTensor hβ hβ' h h' M N).choose_spec

omit [IsIdempotentComplete D'] in
/-- The map is invertible: the functor preserves the coequalizer of the two actions. -/
theorem isIso_mapTensor (M N : Mod D T.regularAlgebra.X) :
    IsIso (P.mapTensor hβ hβ' h h' M N) := by
  obtain ⟨w', -⟩ := h'.2.2 (P.mapMod.obj M) (P.mapMod.obj N)
  have e : F.map (T.regularRightAction M ▷ N.X) ≫
        (δ F M.X N.X ≫ proj T' (P.mapMod.obj M) (P.mapMod.obj N)) =
      F.map ((α_ M.X T.regularAlgebra.X N.X).hom ≫
          M.X ◁ ModObj.smul (M := T.regularAlgebra.X) (X := N.X)) ≫
        (δ F M.X N.X ≫ proj T' (P.mapMod.obj M) (P.mapMod.obj N)) := by
    refine map_balanced_δ P.φ.hom (proj T' (P.mapMod.obj M) (P.mapMod.obj N)) ?_
    rw [← P.regularRightAction_mapObj hβ hβ']
    exact w'
  obtain ⟨y, hy⟩ := exists_map_proj_desc h M N e
  have := epi_map_proj h F M N
  have hp : Epi (proj T' (P.mapMod.obj M) (P.mapMod.obj N)) :=
    ⟨fun _ _ he => proj_hom_ext h' _ _ he⟩
  exact ⟨y, @inverse_of_over_μ D _ _ _ D' _ _ _ F _ M.X N.X (M ⊗ N).X _
    (proj T' (P.mapMod.obj M) (P.mapMod.obj N)) (proj T M N) hp this _ y
    (P.proj_mapTensor hβ hβ' h h' M N) hy⟩

omit [Finite G] [IsIdempotentComplete D] [IsIdempotentComplete D']
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- A map over the tensorator carries the action of `A'` to the image of that of `A`, when the
two projections commute with the actions on the first factor. -/
theorem smul_over_μ {A M N Q : D} {A' X : D'} (φ : A' ⟶ F.obj A) {sM : A ⊗ M ⟶ M}
    {sQ : A ⊗ Q ⟶ Q} {q : M ⊗ N ⟶ Q} {p : F.obj M ⊗ F.obj N ⟶ X} {sX : A' ⊗ X ⟶ X}
    {x : X ⟶ F.obj Q} [Epi (A' ◁ p)]
    (hx : p ≫ x = Functor.LaxMonoidal.μ F M N ≫ F.map q)
    (hs : A ◁ q ≫ sQ = (α_ A M N).inv ≫ sM ▷ N ≫ q)
    (hs' : A' ◁ p ≫ sX = (α_ A' (F.obj M) (F.obj N)).inv ≫
      (φ ▷ F.obj M ≫ Functor.LaxMonoidal.μ F A M ≫ F.map sM) ▷ F.obj N ≫ p) :
    sX ≫ x = A' ◁ x ≫ φ ▷ F.obj Q ≫ Functor.LaxMonoidal.μ F A Q ≫ F.map sQ := by
  rw [← cancel_epi (A' ◁ p), reassoc_of% hs', hx, ← MonoidalCategory.whiskerLeft_comp_assoc, hx]
  simp only [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_whiskerRight]
  rw [whisker_exchange_assoc, whisker_exchange_assoc, μ_natural_right_assoc, ← F.map_comp, hs,
    F.map_comp, F.map_comp, ← associator_inv_naturality_left_assoc]
  congr 1
  rw [μ_natural_left_assoc, Functor.LaxMonoidal.associativity_inv_assoc]

omit [IsIdempotentComplete D] in
/-- The map is a morphism of modules. -/
theorem mapTensor_smul (M N : Mod D T.regularAlgebra.X) :
    ModObj.smul (M := T'.regularAlgebra.X) (X := (P.mapMod.obj M ⊗ P.mapMod.obj N).X) ≫
        P.mapTensor hβ hβ' h h' M N =
      T'.regularAlgebra.X ◁ P.mapTensor hβ hβ' h h' M N ≫
        ModObj.smul (M := T'.regularAlgebra.X) (X := (P.mapMod.obj (M ⊗ N)).X) :=
  @smul_over_μ D _ _ _ D' _ _ _ F _ _ _ _ _ _ _ P.φ.hom _ _ _ _ _ _
    (epi_proj_whiskerLeft h' T'.regularAlgebra.X (P.mapMod.obj M) (P.mapMod.obj N))
    (P.proj_mapTensor hβ hβ' h h' M N) (h.2.1 M N)
    (h'.2.1 (P.mapMod.obj M) (P.mapMod.obj N))

/-- The isomorphism of modules `F M ⊗_{A'} F N ≅ F (M ⊗_A N)`. -/
def mapTensorIso (M N : Mod D T.regularAlgebra.X) :
    P.mapMod.obj M ⊗ P.mapMod.obj N ≅ P.mapMod.obj (M ⊗ N) :=
  let f : P.mapMod.obj M ⊗ P.mapMod.obj N ⟶ P.mapMod.obj (M ⊗ N) :=
    Mod.Hom.mk' (P.mapTensor hβ hβ' h h' M N) (P.mapTensor_smul hβ hβ' h h' M N)
  haveI : IsIso f.hom := P.isIso_mapTensor hβ hβ' h h' M N
  haveI := isIso_of_isIso_hom f
  asIso f

include h in
omit [IsIdempotentComplete D] [IsIdempotentComplete D'] [BraidedCategory D] [BraidedCategory D']
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- The value of a unit isomorphism at the unit of `A`. -/
theorem exists_unitIso : ∃ u : Mod.regular T.regularAlgebra.X ≅ 𝟙_ (Mod D T.regularAlgebra.X),
    Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X) =
      η[T.regularAlgebra.X] ≫ u.hom.hom :=
  h.1

omit [IsIdempotentComplete D] [IsIdempotentComplete D']
  [MonoidalCategory (Mod D T.regularAlgebra.X)]
  [(Mod.forget (D := D) T.regularAlgebra.X).LaxMonoidal]
  [MonoidalCategory (Mod D' T'.regularAlgebra.X)]
  [(Mod.forget (D := D') T'.regularAlgebra.X).LaxMonoidal] in
/-- The algebra isomorphism as an isomorphism of the regular modules. -/
theorem φ_smul :
    μ[T'.regularAlgebra.X] ≫ P.φ.hom = T'.regularAlgebra.X ◁ P.φ.hom ≫
      P.φ.hom ▷ F.obj T.regularAlgebra.X ≫
        Functor.LaxMonoidal.μ F T.regularAlgebra.X T.regularAlgebra.X ≫
          F.map μ[T.regularAlgebra.X] := by
  rw [P.mul, MonoidalCategory.tensorHom_def', Category.assoc]

omit [IsIdempotentComplete D] [IsIdempotentComplete D'] in
/-- A comparison through unit isomorphisms, on plain morphisms. -/
theorem unit_compare {A Q : D} {A' Q' : D'} {eA : 𝟙_ D ⟶ A} {eA' : 𝟙_ D' ⟶ A'}
    {φ : A' ⟶ F.obj A} {u : A ⟶ Q} {a : A' ⟶ Q'} {b : Q' ⟶ A'} {e₁ : 𝟙_ D ⟶ Q} {e' : 𝟙_ D' ⟶ Q'}
    (h₁ : e₁ = eA ≫ u) (h' : e' = eA' ≫ a) (hab : a ≫ b = 𝟙 A')
    (hone : eA' ≫ φ = ε F ≫ F.map eA) :
    e' ≫ b ≫ φ ≫ F.map u = ε F ≫ F.map e₁ := by
  rw [h₁, h', Category.assoc, reassoc_of% hab, reassoc_of% hone, F.map_comp]

/-- The unit comparison `𝟙 ≅ F 𝟙` of modules. -/
def mapUnitIso : 𝟙_ (Mod D' T'.regularAlgebra.X) ≅ P.mapMod.obj (𝟙_ (Mod D T.regularAlgebra.X)) :=
  let f : Mod.regular T'.regularAlgebra.X ⟶ P.mapMod.obj (Mod.regular T.regularAlgebra.X) :=
    Mod.Hom.mk' P.φ.hom P.φ_smul
  haveI : IsIso f.hom := P.φ.isIso_hom
  haveI := isIso_of_isIso_hom f
  (exists_unitIso h').choose.symm ≪≫ asIso f ≪≫ P.mapMod.mapIso (exists_unitIso h).choose

omit [IsIdempotentComplete D] [IsIdempotentComplete D'] in
/-- The unit comparison carries the unit to the unit. -/
theorem ε_mapUnitIso :
    Functor.LaxMonoidal.ε (Mod.forget (D := D') T'.regularAlgebra.X) ≫
        (P.mapUnitIso h h').hom.hom =
      ε F ≫ F.map (Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X)) := by
  have hu : (exists_unitIso h').choose.hom.hom ≫ (exists_unitIso h').choose.inv.hom = 𝟙 _ :=
    congrArg Mod.Hom.hom (exists_unitIso h').choose.hom_inv_id
  change Functor.LaxMonoidal.ε (Mod.forget (D := D') T'.regularAlgebra.X) ≫
      (exists_unitIso h').choose.inv.hom ≫ P.φ.hom ≫
        F.map (exists_unitIso h).choose.hom.hom = _
  exact unit_compare (exists_unitIso h).choose_spec (exists_unitIso h').choose_spec hu P.one

/-- Pushing modules forward lies over `F`. -/
def mapModForget : P.mapMod ⋙ Mod.forget (D := D') T'.regularAlgebra.X ⟶
    Mod.forget (D := D) T.regularAlgebra.X ⋙ F where
  app M := 𝟙 (F.obj M.X)
  naturality _ _ _ := (Category.comp_id _).trans (Category.id_comp _).symm

/-- The comparison after forgetting to the underlying object is a monomorphism. -/
instance mono_mapModForget_app (M : Mod D T.regularAlgebra.X) : Mono (P.mapModForget.app M) :=
  inferInstanceAs (Mono (𝟙 (F.obj M.X)))

/-- Pushing modules forward is monoidal. -/
@[instance_reducible]
def mapModMonoidal : P.mapMod.Monoidal :=
  haveI : ∀ A B, Epi (Functor.LaxMonoidal.μ (Mod.forget (D := D') T'.regularAlgebra.X) A B) :=
    fun A B => ⟨fun _ _ he => proj_hom_ext h' A B he⟩
  haveI : ∀ (A B : Mod D' T'.regularAlgebra.X) (Z : D'),
      Epi (Functor.LaxMonoidal.μ (Mod.forget (D := D') T'.regularAlgebra.X) A B ▷ Z) :=
    fun A B Z => epi_proj_whiskerRight h' A B Z
  (Functor.CoreMonoidal.ofOverLax (U := Mod.forget (D := D) T.regularAlgebra.X)
    (U' := Mod.forget (D := D') T'.regularAlgebra.X) (F := F) P.mapModForget
    (P.mapUnitIso h h') (fun M N => P.mapTensorIso hβ hβ' h h' M N)
    ((congrArg (_ ≫ ·) (Category.comp_id _)).trans (P.ε_mapUnitIso h h'))
    (fun M N => (congrArg (_ ≫ ·) (Category.comp_id _)).trans
      ((P.proj_mapTensor hβ hβ' h h' M N).trans
        ((congrArg (· ≫ _) (MonoidalCategory.id_tensorHom_id _ _)).trans
          (Category.id_comp _)).symm))).toMonoidal

/-- The tensorator of pushing forward, on the projection. -/
@[reassoc]
theorem proj_μ_mapMod (M N : Mod D T.regularAlgebra.X) :
    letI := P.mapModMonoidal hβ hβ' h h'
    proj T' (P.mapMod.obj M) (P.mapMod.obj N) ≫
        (Functor.LaxMonoidal.μ P.mapMod M N).hom =
      Functor.LaxMonoidal.μ F M.X N.X ≫ F.map (proj T M N) :=
  P.proj_mapTensor hβ hβ' h h' M N

/-- The unit comparison of pushing forward carries the unit to the unit. -/
theorem ε_mapMod :
    letI := P.mapModMonoidal hβ hβ' h h'
    Functor.LaxMonoidal.ε (Mod.forget (D := D') T'.regularAlgebra.X) ≫
        (Functor.LaxMonoidal.ε P.mapMod).hom =
      ε F ≫ F.map (Functor.LaxMonoidal.ε (Mod.forget (D := D) T.regularAlgebra.X)) :=
  P.ε_mapUnitIso h h'

end AlgebraMap

end TensorCat.Gauging
