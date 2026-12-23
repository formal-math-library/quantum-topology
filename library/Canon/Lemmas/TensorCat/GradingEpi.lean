/-
Quotients and retracts of homogeneous objects of a graded monoidal category.
-/
import Canon.Lemmas.TensorCat.Grading
import Canon.Lemmas.TensorCat.GradedProjection

/-!
# Quotients of homogeneous objects

Let `γ : TensorCat.Grading G C`. The projections `γ.proj a X` onto the parts of degree `a`
detect the homogeneous objects, and they are natural, so the components of a grading are closed
under quotients:

* `TensorCat.Grading.of_proj_eq_zero`: an object whose parts of all degrees but `g` vanish is
  homogeneous of degree `g`;
* `TensorCat.Grading.of_epi`: a quotient of a homogeneous object is homogeneous of the same
  degree;
* `TensorCat.Grading.of_splitting_proj`: an object through which the projection onto the part
  of degree `a` of an object splits is homogeneous of degree `a`.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace Grading

variable {G : Type w} [Group G] {C : Type u} [Category.{v} C] [Preadditive C]
  [MonoidalCategory C] (γ : Grading G C)

/-- An object whose parts of all degrees other than `g` vanish is homogeneous of degree
`g`. -/
theorem of_proj_eq_zero [DecidableEq G] {g : G} {X : C}
    (h : ∀ a : G, a ≠ g → γ.proj a X = 0) : γ.component g X := by
  obtain ⟨n, d, Y, b, hY, ⟨hb⟩, ⟨e⟩⟩ := γ.exists_decomposition X
  refine γ.of_iso e.symm (γ.biproduct_mem g b hb fun i => ?_)
  by_cases hi : d i = g
  · rw [← hi]
    exact hY i
  · refine γ.of_isZero g ?_
    have h1 := comp_proj_of_mem γ (hY i) (b.ι i ≫ e.inv) (d i)
    rw [if_pos rfl, h _ hi, comp_zero] at h1
    have h2 : b.ι i = 0 := by
      rw [← cancel_mono e.inv, zero_comp]
      exact h1.symm
    rw [IsZero.iff_id_eq_zero, ← bicone_ι_π_self b i, h2, zero_comp]

/-- A quotient of a homogeneous object is homogeneous of the same degree. -/
theorem of_epi {g : G} {X Y : C} (f : X ⟶ Y) [Epi f] (hX : γ.component g X) :
    γ.component g Y := by
  classical
  refine γ.of_proj_eq_zero fun a ha => ?_
  rw [← cancel_epi f, comp_zero, ← proj_naturality, proj_of_mem γ hX, if_neg ha, zero_comp]

/-- An object through which the projection of `X` onto its part of degree `a` splits is
homogeneous of degree `a`. -/
theorem of_splitting_proj [DecidableEq G] {a : G} {X Z : C} (i : Z ⟶ X) (p : X ⟶ Z)
    (hip : i ≫ p = 𝟙 Z) (hpi : p ≫ i = γ.proj a X) : γ.component a Z := by
  refine γ.of_proj_eq_zero fun c hc => ?_
  have h1 : i ≫ γ.proj a X = i := by rw [← hpi, ← Category.assoc, hip, Category.id_comp]
  have h2 : γ.proj c Z ≫ i = 0 := by
    rw [proj_naturality, ← h1, Category.assoc, proj_comp_proj, if_neg (Ne.symm hc), comp_zero]
  calc γ.proj c Z = γ.proj c Z ≫ i ≫ p := by rw [hip, Category.comp_id]
    _ = 0 := by rw [← Category.assoc, h2, zero_comp]

end Grading

end TensorCat
