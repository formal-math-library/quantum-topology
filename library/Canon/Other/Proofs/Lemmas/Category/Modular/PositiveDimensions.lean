import Canon.Other.Proofs.Category.PositiveDimensions
import Canon.Other.Proofs.Lemmas.Category.Modular.Orthogonality
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Dimensions of simple objects in a category with positive dimensions

In a ribbon fusion category over `ℂ` with positive dimensions the dimension of a simple object is
at least one, and a simple object of dimension one is invertible.
-/

open CategoryTheory MonoidalCategory Limits

namespace Canon

universe v u

variable {C : Type u} [Category.{v} C] [Abelian C] [Linear ℂ C] [MonoidalCategory C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RigidCategory C] [IsFusionCategory ℂ C]

namespace HasPositiveDimensions

section Pivotal

variable [PivotalCategory C]

/-- The dimension of a simple object as a positive real number. -/
theorem exists_qdim_eq (h : HasPositiveDimensions C) (X : C) [Simple X] :
    ∃ r : ℝ, 0 < r ∧ qdim ℂ X = r := by
  obtain ⟨r, hr, he⟩ := h X inferInstance
  exact ⟨r, hr, endScalar_eq_iff.2 he⟩

/-- A simple object whose dimension squares to one has dimension one. -/
theorem qdim_eq_one_of_sq (h : HasPositiveDimensions C) (X : C) [Simple X]
    (hX : qdim ℂ X ^ 2 = 1) : qdim ℂ X = 1 := by
  obtain ⟨r, hr, he⟩ := h.exists_qdim_eq X
  rw [he] at hX ⊢
  have : r ^ 2 = 1 := by exact_mod_cast hX
  exact_mod_cast (by nlinarith : r = 1)

end Pivotal

variable [BraidedCategory C] [RibbonCategory C] [Finite (SimpleClass C)]

/-- The square of the dimension of a simple class is the sum of the dimensions, with
multiplicities, of the classes in the product with its dual. -/
theorem qdim_sq_eq_sum (s : SimpleClass C) :
    qdim ℂ s.rep ^ 2 = ∑ t : SimpleClass C,
      (multiplicity ℂ (s.rep ⊗ (GrothendieckRing.dualClass ℂ s).rep) t : ℂ) * qdim ℂ t.rep := by
  rw [← qdim_mul_eq_sum, qdim_dualClass, sq]

/-- The square of the dimension of a simple class is a real number at least one, and it is one
only if the product with the dual is the unit. -/
theorem exists_qdim_sq_eq (h : HasPositiveDimensions C) (s : SimpleClass C) :
    ∃ x : ℝ, qdim ℂ s.rep ^ 2 = x ∧ 1 ≤ x ∧
      (x = 1 → Nonempty (s.rep ⊗ (GrothendieckRing.dualClass ℂ s).rep ≅ 𝟙_ C)) := by
  classical
  have := simple_unit ℂ (C := C)
  choose r hr he using fun t : SimpleClass C => h.exists_qdim_eq t.rep
  set P := s.rep ⊗ (GrothendieckRing.dualClass ℂ s).rep
  set u := unitClass ℂ C
  have h1 : multiplicity ℂ P u = 1 := by
    rw [multiplicity_unitClass, if_pos rfl]
  have hu : r u = 1 := by exact_mod_cast (he u).symm.trans qdim_unitClass
  have hrest : 0 ≤ ∑ t ∈ Finset.univ.erase u, (multiplicity ℂ P t : ℝ) * r t :=
    Finset.sum_nonneg fun t _ => mul_nonneg (Nat.cast_nonneg _) (hr t).le
  have hsplit := Finset.add_sum_erase Finset.univ (fun t => (multiplicity ℂ P t : ℝ) * r t)
    (Finset.mem_univ u)
  simp only [h1, hu, Nat.cast_one, one_mul] at hsplit
  refine ⟨∑ t, (multiplicity ℂ P t : ℝ) * r t, ?_, by linarith, fun hx => ?_⟩
  · rw [qdim_sq_eq_sum]
    push_cast
    exact Finset.sum_congr rfl fun t _ => by rw [he]
  · refine GrothendieckRing.nonempty_iso_of_classOf_eq ℂ ((GrothendieckRing.basis ℂ C).ext_elem
      fun t => ?_)
    rw [GrothendieckRing.repr_classOf, GrothendieckRing.repr_classOf,
      multiplicity_simple ℂ (𝟙_ C) t]
    by_cases ht : t = u
    · rw [ht]
      rw [h1, if_pos (show SimpleClass.mk (𝟙_ C) = u from rfl)]
    · have h0 := (Finset.sum_eq_zero_iff_of_nonneg fun t _ =>
        mul_nonneg (Nat.cast_nonneg _) (hr t).le).1 (by linarith :
          ∑ t ∈ Finset.univ.erase u, (multiplicity ℂ P t : ℝ) * r t = 0) t
        (Finset.mem_erase.2 ⟨ht, Finset.mem_univ t⟩)
      rw [mul_eq_zero, or_iff_left (hr t).ne'] at h0
      rw [Nat.cast_eq_zero.1 h0, if_neg (show SimpleClass.mk (𝟙_ C) ≠ t from Ne.symm ht)]

/-- A simple object of dimension one is invertible. -/
theorem isInvertibleObject_of_qdim_eq_one (h : HasPositiveDimensions C) (X : C) [Simple X]
    (hX : qdim ℂ X = 1) : IsInvertibleObject X := by
  obtain ⟨e⟩ := SimpleClass.rep_mk X
  obtain ⟨x, hx, -, hiso⟩ := h.exists_qdim_sq_eq (SimpleClass.mk X)
  rw [qdim_congr e, hX, one_pow] at hx
  obtain ⟨i⟩ := hiso (by exact_mod_cast hx.symm)
  exact ⟨(GrothendieckRing.dualClass ℂ (SimpleClass.mk X)).rep,
    ⟨(e.symm ⊗ᵢ Iso.refl _) ≪≫ i⟩,
    ⟨(Iso.refl _ ⊗ᵢ e.symm) ≪≫ β_ _ _ ≪≫ i⟩⟩

end HasPositiveDimensions

end Canon
