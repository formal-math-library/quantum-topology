import Canon.TensorCat.TubeCategory
import Mathlib.Algebra.Category.ModuleCat.Monoidal.Basic

/-!
# Loops around the annulus coloured by a direct sum

A loop around the annulus, the net with the strand `X` across the radius and nothing else, is
additive in its colour: when `X` is a sum of copies of `A`, the loop coloured by `X` is the sum
of as many loops coloured by `A` (`TensorCat.Tube.mk_loop_eq_card_nsmul`), since the inclusions
and the projections of the summands slide across the radius. In the category of vector spaces
over `ℚ` the loop coloured by the plane is twice the loop coloured by the line
(`TensorCat.Tube.mk_loop_plane`).
-/

universe w v u

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory

namespace Tube

section General

variable (k : Type w) [CommRing k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

omit [MonoidalLinear k C] in
/-- The loop around the annulus coloured by `X` is the sum of loops coloured by `A`, one for
each member of a finite family of inclusions `e i : A ⟶ X` and projections `p i : X ⟶ A` that
present `X` as a sum of copies of `A`. -/
theorem mk_loop_eq_card_nsmul {X A : C} {ι : Type*} (s : Finset ι) (e : ι → (A ⟶ X))
    (p : ι → (X ⟶ A)) (hep : ∀ i ∈ s, e i ≫ p i = 𝟙 A) (hpe : ∑ i ∈ s, p i ≫ e i = 𝟙 X) :
    mk k X ((ρ_ X).hom ≫ (λ_ X).inv) = s.card • mk k A ((ρ_ A).hom ≫ (λ_ A).inv) := by
  have h : ∀ i ∈ s, mk k X (((ρ_ X).hom ≫ (λ_ X).inv ≫ 𝟙_ C ◁ p i) ≫ 𝟙_ C ◁ e i) =
      mk k A ((ρ_ A).hom ≫ (λ_ A).inv) := by
    intro i hi
    rw [← mk_slide]
    congr 1
    rw [rightUnitor_naturality_assoc, ← leftUnitor_inv_naturality, ← Category.assoc (e i),
      hep i hi, Category.id_comp]
  calc mk k X ((ρ_ X).hom ≫ (λ_ X).inv)
      = mk k X (∑ i ∈ s, ((ρ_ X).hom ≫ (λ_ X).inv ≫ 𝟙_ C ◁ p i) ≫ 𝟙_ C ◁ e i) := by
        congr 1
        simp only [Category.assoc, ← MonoidalCategory.whiskerLeft_comp]
        rw [← Preadditive.comp_sum, ← Preadditive.comp_sum, ← whiskerLeft_sum, hpe,
          MonoidalCategory.whiskerLeft_id, Category.comp_id]
    _ = ∑ i ∈ s, mk k A ((ρ_ A).hom ≫ (λ_ A).inv) := by
        rw [map_sum]
        exact Finset.sum_congr rfl h
    _ = s.card • mk k A ((ρ_ A).hom ≫ (λ_ A).inv) := by rw [Finset.sum_const]

end General

/-- In the category of vector spaces over `ℚ`, the loop around the annulus coloured by the plane
`ℚ × ℚ` is twice the loop coloured by the line `ℚ`. -/
theorem mk_loop_plane :
    mk ℚ (ModuleCat.of ℚ (ℚ × ℚ)) ((ρ_ _).hom ≫ (λ_ _).inv) =
      (2 : ℚ) • mk ℚ (ModuleCat.of ℚ ℚ) ((ρ_ _).hom ≫ (λ_ _).inv) := by
  have h := mk_loop_eq_card_nsmul ℚ (X := ModuleCat.of ℚ (ℚ × ℚ)) (A := ModuleCat.of ℚ ℚ)
    (Finset.univ : Finset Bool)
    (fun i => ModuleCat.ofHom (if i then LinearMap.inl ℚ ℚ ℚ else LinearMap.inr ℚ ℚ ℚ))
    (fun i => ModuleCat.ofHom (if i then LinearMap.fst ℚ ℚ ℚ else LinearMap.snd ℚ ℚ ℚ))
    (fun i _ => by cases i <;> exact ModuleCat.hom_ext (LinearMap.ext fun v => rfl))
    (by
      refine ModuleCat.hom_ext (LinearMap.ext fun v => ?_)
      simp [Fintype.univ_bool])
  rw [h, Finset.card_univ, Fintype.card_bool, ← Nat.cast_smul_eq_nsmul ℚ]
  norm_num

end Tube

end TensorCat
