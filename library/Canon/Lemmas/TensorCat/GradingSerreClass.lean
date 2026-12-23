/-
The components of a grading of an abelian monoidal category are Serre classes.
-/
import Canon.Lemmas.TensorCat.GradingDual
import Canon.Lemmas.TensorCat.GradingEpi
import Mathlib.CategoryTheory.Abelian.SerreClass.Basic

/-!
# The components of a grading are Serre classes

Let `γ` be a grading `C = ⊕_g C_g` of a monoidal preadditive category by a group.  A homogeneous
object of degree `g` is detected by its morphisms from the homogeneous objects of the other
degrees, which all vanish; hence each component is closed under subobjects, as it is under
quotients (`TensorCat.Grading.of_epi`).  In an abelian category each component is moreover closed
under extensions, so that it is a Serre class.

* `TensorCat.Grading.of_forall_hom_eq_zero'`, `TensorCat.Grading.of_mono`,
  `TensorCat.Grading.of_shortExact`, `TensorCat.Grading.isSerreClass_component`
-/

namespace TensorCat.Grading

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

section Preadditive

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- An object to which the morphisms from the homogeneous objects of the degrees other than `g`
all vanish is homogeneous of degree `g`. -/
theorem of_forall_hom_eq_zero' {g : G} {X : C}
    (h : ∀ (a : G) (Z : C), a ≠ g → γ.component a Z → ∀ f : Z ⟶ X, f = 0) :
    γ.component g X := by
  classical
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine γ.of_iso e.symm (γ.biproduct_mem g b hb fun j => ?_)
  by_cases hj : d j = g
  · exact hj ▸ hY j
  · refine γ.of_isZero g ((IsZero.iff_id_eq_zero _).2 ?_)
    have h0 : b.ι j ≫ e.inv = 0 := h (d j) (Y j) hj (hY j) _
    calc 𝟙 (Y j) = (b.ι j ≫ e.inv) ≫ e.hom ≫ b.π j := by simp
      _ = 0 := by rw [h0, zero_comp]

/-- A subobject of a homogeneous object of degree `g` is homogeneous of degree `g`. -/
theorem of_mono {g : G} {X Y : C} (i : X ⟶ Y) [Mono i] (hY : γ.component g Y) :
    γ.component g X :=
  γ.of_forall_hom_eq_zero' fun a Z ha hZ f => by
    rw [← cancel_mono i, zero_comp]
    exact γ.eq_zero_of_ne ha hZ hY _

end Preadditive

section Abelian

open ZeroObject

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Abelian C]
  [MonoidalCategory C] (γ : Grading G C)

/-- An extension of homogeneous objects of degree `g` is homogeneous of degree `g`. -/
theorem of_shortExact {g : G} {S : ShortComplex C} (hS : S.ShortExact)
    (h₁ : γ.component g S.X₁) (h₃ : γ.component g S.X₃) : γ.component g S.X₂ :=
  γ.of_forall_hom_eq_zero fun a Z ha hZ f => by
    have h0 : S.f ≫ f = 0 := γ.eq_zero_of_ne (Ne.symm ha) h₁ hZ _
    have := hS.epi_g
    rw [← hS.exact.g_desc f h0, γ.eq_zero_of_ne (Ne.symm ha) h₃ hZ (hS.exact.desc f h0),
      comp_zero]

/-- Each component of a grading of an abelian monoidal category is a Serre class. -/
theorem isSerreClass_component (g : G) : (γ.component g).IsSerreClass where
  exists_zero := ⟨0, isZero_zero C, γ.of_isZero g (isZero_zero C)⟩
  prop_of_mono i _ hY := γ.of_mono i hY
  prop_of_epi p _ hX := γ.of_epi p hX
  prop_X₂_of_shortExact hS h₁ h₃ := γ.of_shortExact hS h₁ h₃

end Abelian

end TensorCat.Grading
