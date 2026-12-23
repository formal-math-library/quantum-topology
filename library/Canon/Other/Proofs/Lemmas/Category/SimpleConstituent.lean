import Mathlib.CategoryTheory.Abelian.Exact
import Mathlib.CategoryTheory.Preadditive.Schur
import Mathlib.CategoryTheory.Subobject.ArtinianObject
import Mathlib.CategoryTheory.Subobject.NoetherianObject

/-!
# Simple constituents seen by a right exact functor

A non-zero morphism out of the value of a right exact functor at an object of finite length comes
from a non-zero morphism out of its value at a simple object.
-/

open CategoryTheory Limits

namespace Canon

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] [Abelian C] {P : Type u₂} [Category.{v₂} P] [Abelian P]
  (F : C ⥤ P) [F.Additive] [PreservesFiniteColimits F]
  [∀ X : C, IsArtinianObject X] [∀ X : C, IsNoetherianObject X]

/-- A non-zero morphism out of a value of a right exact functor gives one out of its value at a
simple object. -/
theorem exists_simple_map_ne_zero {U : C} {Z : P} (φ : F.obj U ⟶ Z) (hφ : φ ≠ 0) :
    ∃ (S : C) (_ : Simple S) (ψ : F.obj S ⟶ Z), ψ ≠ 0 := by
  obtain ⟨K, hK : F.map K.arrow ≫ φ = 0, hmax⟩ := wellFounded_gt.has_min
    {K : Subobject U | F.map K.arrow ≫ φ = 0}
    ⟨⊥, by change _ = 0; rw [Subobject.bot_arrow, F.map_zero, zero_comp]⟩
  let π := cokernel.π K.arrow
  let hc := CokernelCofork.mapIsColimit _ (cokernelIsCokernel K.arrow) F
  obtain ⟨φ₀, hφ'⟩ := CokernelCofork.IsColimit.desc' hc φ hK
  let φ₁ : F.obj (cokernel K.arrow) ⟶ Z := φ₀
  have hφ₁ : F.map π ≫ φ₁ = φ := hφ'
  have hQ : ¬ IsZero (cokernel K.arrow) := fun h ↦ hφ (by
    rw [← hφ₁, (F.map_isZero h).eq_of_src φ₁ 0, comp_zero])
  obtain ⟨S, hS⟩ := exists_simple_subobject hQ
  refine ⟨(S : C), hS, F.map S.arrow ≫ φ₁, fun h0 ↦ ?_⟩
  let K' := Subobject.mk (pullback.fst π S.arrow)
  have hle : K ≤ K' := Subobject.le_mk_of_comm
    (pullback.lift K.arrow 0 (by rw [zero_comp, cokernel.condition]))
    (by rw [pullback.lift_fst])
  have hK' : F.map K'.arrow ≫ φ = 0 := by
    rw [← Subobject.underlyingIso_hom_comp_eq_mk, F.map_comp, Category.assoc, ← hφ₁,
      ← F.map_comp_assoc (pullback.fst π S.arrow), pullback.condition, F.map_comp, Category.assoc,
      h0, comp_zero, comp_zero]
  have heq : K = K' := by
    by_contra hne
    exact hmax K' hK' (lt_of_le_of_ne hle hne)
  let u := (Subobject.underlyingIso (pullback.fst π S.arrow)).inv ≫ Subobject.ofLE K' K heq.ge
  have hu : u ≫ K.arrow = pullback.fst π S.arrow := by simp [u, K']
  have hz : pullback.snd π S.arrow ≫ S.arrow = 0 := by
    rw [← pullback.condition, ← hu, Category.assoc, cokernel.condition, comp_zero]
  have hS0 : S.arrow = 0 := by rwa [← cancel_epi (pullback.snd π S.arrow), comp_zero]
  exact id_nonzero (S : C) (by rw [← cancel_mono S.arrow, hS0, comp_zero, zero_comp])

end Canon
