import Canon.Lemmas.TensorCat.VecG.Simples
import Canon.Lemmas.TensorCat.FPdimValues

/-!
# `Vec_G^ω` is pointed

For a finite group `G`, a field `k` and a 3-cocycle `ω`, the one-dimensional objects of
`TensorCat.VecG k ω` have Frobenius–Perron dimension `1`, so the fusion category `Vec_G^ω` is
pointed, and over an algebraically closed field its Frobenius–Perron dimension is the order of
`G`.
-/

universe u v

open CategoryTheory MonoidalCategory

namespace TensorCat

namespace VecG

variable (k : Type u) [Field k] {G : Type v} [Group G] [Finite G]
  (ω : groupCohomology.mulCocycles₃ G kˣ)

/-- The one-dimensional object of degree `g` has Frobenius–Perron dimension `1`: its tensor
product with the one-dimensional object of degree `g⁻¹` is the unit object. -/
theorem FPdim_single (g : G) : FPdim (single k ω g) = 1 := by
  obtain ⟨e⟩ := nonempty_single_tensor_single_iso (k := k) (ω := ω) g g⁻¹
  rw [mul_inv_cancel] at e
  obtain ⟨e₁⟩ := nonempty_unit_iso_single (k := k) (ω := ω)
  exact GrothendieckRing.perronEigenvalue_mk_eq_one_of_tensor_iso_unit k (e ≪≫ e₁.symm)

/-- The fusion category `Vec_G^ω` is pointed. -/
theorem isPointed : IsPointed (VecG k ω) := by
  rw [FrobeniusPerron.isPointed_iff_forall_simple_FPdim_eq_one k]
  intro X hX
  obtain ⟨i, hi⟩ := exists_iso_single_of_simple X
  rw [← FrobeniusPerron.FPdim_eq_of_iso (asIso (incl X i))]
  exact FPdim_single k ω _

/-- Over an algebraically closed field, the Frobenius–Perron dimension of `Vec_G^ω` is the
order of `G`. -/
theorem FPdimCat_eq [IsAlgClosed k] : FPdimCat k (VecG k ω) = Nat.card G := by
  rw [(FrobeniusPerron.isPointed_iff_FPdimCat_eq_rank k).1 (isPointed k ω), rank_eq]

end VecG

end TensorCat
