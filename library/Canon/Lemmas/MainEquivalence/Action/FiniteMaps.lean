import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
import Mathlib.CategoryTheory.Monoidal.NaturalTransformation
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# Maps out of universal objects are finite over functions

Functions on a space act on all sheaves over it.  In a commutative square of monoidal functors let a
sheaf be induced from a chart, so that its maps are vectors on the chart.  If functions on the chart
act on the generator through endomorphisms of the sheaf, and all functions on a product with the
chart are sums of products, then the maps to an object with a dual basis on the chart are spanned by
finitely many ones over endomorphisms and parameters.

## Main definitions and results

* `SatakeTheory.MainEquivalence.pulledFunction`: pullback of functions.
* `SatakeTheory.MainEquivalence.functionScalar`: functions acting on objects.
* `SatakeTheory.MainEquivalence.exists_span_of_isUniversalArrowTo`: finitely many maps.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal Functor.OplaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {S V Y Z W : Type*} [Category* S] [MonoidalCategory S] [Category* V] [Category* Y]
  [MonoidalCategory Y] [Category* Z] [MonoidalCategory Z] [Category* W] [MonoidalCategory W]

/-- The pullback of a function along a monoidal functor. -/
def pulledFunction (F : S ⥤ Z) [F.Monoidal] (a : End (𝟙_ S)) : End (𝟙_ Z) :=
  ε F ≫ F.map a ≫ η F

/-- Pullback of functions along a composite. -/
theorem pulledFunction_comp (F : S ⥤ Z) [F.Monoidal] (G : Z ⥤ W) [G.Monoidal] (a : End (𝟙_ S)) :
    pulledFunction (F ⋙ G) a = pulledFunction G (pulledFunction F a) := by
  simp [pulledFunction]

/-- Isomorphic monoidal functors have the same pullback of functions. -/
theorem pulledFunction_eq {F G : S ⥤ Z} [F.Monoidal] [G.Monoidal] (e : F ⟶ G)
    [NatTrans.IsMonoidal e] (a : End (𝟙_ S)) : pulledFunction F a = pulledFunction G a := by
  have h₁ : ε F ≫ e.app _ = ε G := NatTrans.IsMonoidal.unit
  have h₂ : e.app _ ≫ η G = η F := by
    rw [← cancel_epi (ε F), reassoc_of% h₁, Functor.Monoidal.ε_η, Functor.Monoidal.ε_η]
  rw [pulledFunction, pulledFunction, ← h₁, ← h₂, Category.assoc, e.naturality_assoc]

/-- **Functions act on all objects.** -/
def functionScalar (a : End (𝟙_ Z)) (M : Z) : M ⟶ M :=
  (λ_ M).inv ≫ a ▷ M ≫ (λ_ M).hom

/-- Functions acting on vectors. -/
theorem comp_functionScalar (a : End (𝟙_ Z)) {M : Z} (s : 𝟙_ Z ⟶ M) :
    s ≫ functionScalar a M = a ≫ s := by
  rw [functionScalar, leftUnitor_inv_naturality_assoc, whisker_exchange_assoc,
    leftUnitor_naturality, unitors_inv_equal, unitors_equal, rightUnitor_naturality_assoc,
    Iso.inv_hom_id_assoc]

/-- All maps commute with functions. -/
@[reassoc]
theorem functionScalar_naturality (a : End (𝟙_ Z)) {M N : Z} (f : M ⟶ N) :
    functionScalar a M ≫ f = f ≫ functionScalar a N := by
  simp only [functionScalar, Category.assoc, leftUnitor_inv_naturality_assoc,
    whisker_exchange_assoc, leftUnitor_naturality]

/-- Monoidal functors keep the action of functions. -/
theorem map_functionScalar (F : Z ⥤ W) [F.Monoidal] (a : End (𝟙_ Z)) (M : Z) :
    F.map (functionScalar a M) = functionScalar (pulledFunction F a) (F.obj M) := by
  simp only [functionScalar, pulledFunction, F.map_comp, Functor.Monoidal.map_leftUnitor,
    Functor.Monoidal.map_leftUnitor_inv, Functor.Monoidal.map_whiskerRight, comp_whiskerRight,
    Category.assoc]
  simp

variable [Preadditive Z] [Preadditive W] {A : S ⥤ Z} {P : V ⥤ Y} {R : V ⥤ Z} {Q : Y ⥤ W} {C : Z ⥤ W}
  [A.Monoidal] [Q.Monoidal] [C.Monoidal] [C.Additive]
  (e : P ⋙ Q ⟶ R ⋙ C) {M : V} {a : 𝟙_ Y ⟶ P.obj M}

/-- **Maps out of universal objects are finite over functions.** -/
theorem exists_span_of_isUniversalArrowTo
    (ha : C.IsUniversalArrowTo (ε Q ≫ Q.map a ≫ e.app M)) {r : Set (M ⟶ M)}
    (hr : ∀ f : End (𝟙_ Y), ∃ g ∈ r, f ≫ a = a ≫ P.map g)
    (hW : ∀ f : End (𝟙_ W), f ∈ AddSubgroup.closure {z | ∃ (b : End (𝟙_ Y)) (c : End (𝟙_ S)),
      z = pulledFunction C (pulledFunction A c) ≫ pulledFunction Q b}) {F : Z} {n : ℕ}
    {ψ : Fin n → (C.obj F ⟶ 𝟙_ W)} {s : Fin n → (𝟙_ W ⟶ C.obj F)} (h : 𝟙 _ = ∑ j, ψ j ≫ s j) :
    ∃ g : Fin n → (R.obj M ⟶ F), ∀ v, v ∈ AddSubgroup.closure {z | ∃ b ∈ r, ∃ j,
      ∃ c : End (𝟙_ S), z = R.map b ≫ g j ≫ functionScalar (pulledFunction A c) F} := by
  set a' := ε Q ≫ Q.map a ≫ e.app M
  choose g hg using fun j => (ha F).2 (s j)
  dsimp only at hg
  refine ⟨g, fun v => ?_⟩
  let Φ : (R.obj M ⟶ F) →+ (𝟙_ W ⟶ C.obj F) := AddMonoidHom.mk' (fun v => a' ≫ C.map v)
    fun v v' => by rw [C.map_add, Preadditive.comp_add]
  have hΦ : Function.Injective Φ := (ha F).1
  have h₁ (f : End (𝟙_ W)) (j : Fin n) : f ≫ s j ∈ (AddSubgroup.closure {z | ∃ b ∈ r, ∃ j,
      ∃ c : End (𝟙_ S), z = R.map b ≫ g j ≫ functionScalar (pulledFunction A c) F}).map Φ := by
    have h₂ := hW f
    induction h₂ using AddSubgroup.closure_induction with
    | mem f hf =>
      obtain ⟨b, c, rfl⟩ := hf
      obtain ⟨b', hb', hb⟩ := hr b
      refine ⟨_, AddSubgroup.subset_closure ⟨b', hb', j, c, rfl⟩, ?_⟩
      have h₃ : a' ≫ C.map (R.map b') = pulledFunction Q b ≫ a' := by
        have := e.naturality b'
        dsimp only [Functor.comp_map] at this
        simp only [a', pulledFunction, Category.assoc, ← this]
        rw [← Q.map_comp_assoc, ← hb, Q.map_comp_assoc, Functor.Monoidal.η_ε_assoc]
      have h₄ (f : End (𝟙_ W)) : a' ≫ functionScalar f (C.obj (R.obj M)) = f ≫ a' :=
        comp_functionScalar f _
      change a' ≫ C.map _ = _
      rw [← functionScalar_naturality, ← functionScalar_naturality_assoc, C.map_comp, C.map_comp,
        map_functionScalar, reassoc_of% h₄, reassoc_of% h₃, hg j, Category.assoc]
    | zero => exact Limits.zero_comp (X := 𝟙_ W) (f := s j) ▸ zero_mem _
    | add f f' _ _ hf hf' => exact Preadditive.add_comp _ _ _ f f' (s j) ▸ add_mem hf hf'
    | neg f _ hf => exact Preadditive.neg_comp f (s j) ▸ neg_mem hf
  have h₂ : Φ v = ∑ j, (Φ v ≫ ψ j) ≫ s j := by
    simp only [Category.assoc, ← Preadditive.comp_sum, ← h, Category.comp_id]
  obtain ⟨v', hv', h₃⟩ := sum_mem (t := Finset.univ) fun j _ => h₁ (Φ v ≫ ψ j) j
  rw [← h₂] at h₃
  exact hΦ h₃ ▸ hv'

end SatakeTheory.MainEquivalence
