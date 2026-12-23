import Mathlib.CategoryTheory.Triangulated.Functor
import Mathlib.CategoryTheory.Triangulated.Subcategory

/-!
# Where a transformation of exact functors is universal

Let `U` and `V` be triangulated functors out of a triangulated category, `P` an additive functor and
`β` a transformation from `U` followed by `P` to `V`.  By the five lemma the objects at all of whose
shifts `β` is a universal arrow from `P` form a thick subcategory.

## Main definition and results

* `SatakeTheory.shiftUniversal β`: these objects.
* `SatakeTheory.isTriangulated_shiftUniversal`, `SatakeTheory.isStableUnderRetracts_shiftUniversal`
-/

open CategoryTheory Limits Pretriangulated Triangulated ZeroObject

namespace SatakeTheory

variable {C D D' : Type*} [Category* C] [Category* D] [Category* D'] {U : C ⥤ D} {P : D ⥤ D'}
  {V : C ⥤ D'} (β : U ⋙ P ⟶ V)

/-- A transformation is universal at an object if all arrows to its target factor through it by
unique morphisms. -/
def IsUniversalAt (X : C) : Prop :=
  ∀ a : D, Function.Bijective fun f : a ⟶ U.obj X => P.map f ≫ β.app X

/-- The objects at all of whose shifts a transformation is universal. -/
def shiftUniversal [HasShift C ℤ] : ObjectProperty C := fun X => ∀ n : ℤ, IsUniversalAt β (X⟦n⟧)

variable {β}

theorem map_comp_comp_app {a : D} {X Y : C} (f : a ⟶ U.obj X) (g : X ⟶ Y) :
    P.map (f ≫ U.map g) ≫ β.app Y = (P.map f ≫ β.app X) ≫ V.map g := by
  rw [P.map_comp, Category.assoc, Category.assoc]
  exact congrArg (P.map f ≫ ·) (β.naturality g)

/-- Universality passes to retracts. -/
theorem IsUniversalAt.of_retract {X Y : C} (r : Retract X Y) (h : IsUniversalAt β Y) :
    IsUniversalAt β X := fun a => by
  refine ⟨fun f f' hf => ?_, fun g => ?_⟩
  · have e : f ≫ U.map r.i = f' ≫ U.map r.i := (h a).1 (by
      simp only [map_comp_comp_app]
      exact congrArg (· ≫ V.map r.i) hf)
    simpa [← U.map_comp] using congrArg (· ≫ U.map r.r) e
  · obtain ⟨f, hf⟩ := (h a).2 (g ≫ V.map r.i)
    refine ⟨f ≫ U.map r.r, ?_⟩
    simp only [map_comp_comp_app] at hf ⊢
    rw [hf, Category.assoc, ← V.map_comp, r.retract, V.map_id, Category.comp_id]

instance isStableUnderRetracts_shiftUniversal [HasShift C ℤ] :
    (shiftUniversal β).IsStableUnderRetracts :=
  ⟨fun r h n => (h n).of_retract (r.map (shiftFunctor C n))⟩

variable [HasShift C ℤ] [HasZeroObject C] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive]
  [Pretriangulated C] [HasShift D ℤ] [HasZeroObject D] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] [HasShift D' ℤ] [HasZeroObject D']
  [Preadditive D'] [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated D']
  [U.CommShift ℤ] [U.IsTriangulated] [V.CommShift ℤ] [V.IsTriangulated] [P.Additive]

/-- The five lemma for universality. -/
theorem IsUniversalAt.of_triangle {T : Triangle C} (hT : T ∈ distTriang C)
    (h₀ : IsUniversalAt β (T.obj₃⟦(-1 : ℤ)⟧)) (h₁ : IsUniversalAt β T.obj₁)
    (h₃ : IsUniversalAt β T.obj₃) (h₄ : IsUniversalAt β (T.obj₁⟦(1 : ℤ)⟧)) :
    IsUniversalAt β T.obj₂ := fun a => by
  have hU : ∀ S ∈ distTriang C, ∀ g : a ⟶ U.obj S.obj₂, g ≫ U.map S.mor₂ = 0 →
      ∃ h : a ⟶ U.obj S.obj₁, g = h ≫ U.map S.mor₁ := fun S hS =>
    Triangle.coyoneda_exact₂ _ (U.map_distinguished S hS)
  have hV : ∀ S ∈ distTriang C, ∀ g : P.obj a ⟶ V.obj S.obj₂, g ≫ V.map S.mor₂ = 0 →
      ∃ h : P.obj a ⟶ V.obj S.obj₁, g = h ≫ V.map S.mor₁ := fun S hS =>
    Triangle.coyoneda_exact₂ _ (V.map_distinguished S hS)
  have inj : ∀ {X : C}, IsUniversalAt β X → ∀ f : a ⟶ U.obj X, P.map f ≫ β.app X = 0 → f = 0 :=
    fun h f hf => (h a).1 (by simpa using hf)
  refine ⟨fun f f' hf => sub_eq_zero.1 ?_, fun g => ?_⟩
  · replace hf : P.map (f - f') ≫ β.app T.obj₂ = 0 := by
      rw [P.map_sub, Preadditive.sub_comp]
      exact sub_eq_zero.2 hf
    generalize f - f' = f at hf ⊢
    obtain ⟨f₁, rfl⟩ := hU T hT f (inj h₃ _ (by rw [map_comp_comp_app, hf, zero_comp]))
    let m : T.obj₃⟦(-1 : ℤ)⟧ ⟶ T.obj₁ := T.invRotate.mor₁
    obtain ⟨g, hg⟩ : ∃ g : P.obj a ⟶ V.obj (T.obj₃⟦(-1 : ℤ)⟧),
        P.map f₁ ≫ β.app T.obj₁ = g ≫ V.map m :=
      hV _ (inv_rot_of_distTriang _ hT) (P.map f₁ ≫ β.app T.obj₁) (by
        rwa [map_comp_comp_app] at hf)
    obtain ⟨f₀, rfl⟩ := (h₀ a).2 g
    have e : f₁ = f₀ ≫ U.map m := (h₁ a).1 (by
      simp only [map_comp_comp_app]
      exact hg)
    have hz : m ≫ T.mor₁ = 0 := comp_distTriang_mor_zero₁₂ _ (inv_rot_of_distTriang _ hT)
    rw [e, Category.assoc, ← U.map_comp, hz, U.map_zero, comp_zero]
  · obtain ⟨f₃, hf₃ : P.map f₃ ≫ β.app T.obj₃ = _⟩ := (h₃ a).2 (g ≫ V.map T.mor₂)
    obtain ⟨b, rfl⟩ : ∃ b : a ⟶ U.obj T.obj₂, f₃ = b ≫ U.map T.mor₂ :=
      hU _ (rot_of_distTriang _ hT) f₃ (inj h₄ _ (by
        change P.map (f₃ ≫ U.map T.mor₃) ≫ _ = 0
        rw [map_comp_comp_app, hf₃, Category.assoc, ← V.map_comp, comp_distTriang_mor_zero₂₃ _ hT,
          V.map_zero, comp_zero]))
    obtain ⟨c, hc⟩ := hV T hT (g - P.map b ≫ β.app T.obj₂) (by
      rw [Preadditive.sub_comp, ← map_comp_comp_app, hf₃, sub_self])
    obtain ⟨f₁, rfl⟩ := (h₁ a).2 c
    refine ⟨b + f₁ ≫ U.map T.mor₁, ?_⟩
    change P.map (b + _) ≫ β.app T.obj₂ = g
    rw [P.map_add, Preadditive.add_comp, map_comp_comp_app, ← hc]
    abel

/-- **The objects at all of whose shifts a transformation is universal form a triangulated
subcategory.** -/
instance isTriangulated_shiftUniversal : (shiftUniversal β).IsTriangulated where
  exists_zero := ⟨0, isZero_zero C, fun n a => by
    have hz := (shiftFunctor C n).map_isZero (isZero_zero C)
    exact ⟨fun f f' _ => (U.map_isZero hz).eq_of_tgt _ _,
      fun g => ⟨0, (V.map_isZero hz).eq_of_tgt _ _⟩⟩⟩
  isStableUnderShiftBy m :=
    { le_shift := fun X h n =>
        (h (m + n)).of_retract (Retract.ofIso ((shiftFunctorAdd C m n).app X).symm) }
  ext₂' T hT h₁ h₃ := ObjectProperty.le_isoClosure _ _ fun n => by
    refine IsUniversalAt.of_triangle (Triangle.shift_distinguished T hT n) ?_ (h₁ n) (h₃ n) ?_
    · exact (h₃ _).of_retract (Retract.ofIso ((shiftFunctorAdd C n (-1)).app _).symm)
    · exact (h₁ _).of_retract (Retract.ofIso ((shiftFunctorAdd C n 1).app _).symm)

end SatakeTheory
