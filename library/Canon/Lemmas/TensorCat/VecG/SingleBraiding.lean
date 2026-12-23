/-
Graded vector spaces: the braiding of a line with itself.
-/
import Canon.Lemmas.TensorCat.VecG.PushforwardBraided
import Canon.Lemmas.TensorCat.VecG.Simples

/-!
# The braiding of a line with itself

For an abelian 3-cocycle `ζ = (ω, c)` on an abelian group `G`, the braiding of the
one-dimensional object of degree `g` of `Vec_G^(ω,c)` with itself is the scalar `c g g`.

* `TensorCat.VecG.braiding_hom_single_self`, `TensorCat.VecG.braiding_inv_single_self`: the
  braiding of a line with itself and its inverse.
* `TensorCat.VecG.id_single_tensor_single_ne_zero`: the product of two lines is not zero.
-/

universe u v

open CategoryTheory MonoidalCategory groupCohomology

namespace TensorCat

namespace VecG

variable {k : Type u} [CommRing k] {G : Type v} [CommGroup G] (ζ : mulAbelianCocycles₃ G kˣ)

/-- The braiding of the line of degree `g` with itself is the scalar `c g g`. -/
theorem braiding_hom_single_self (g : G) :
    (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (single k _ g)).hom =
      (ζ.1.2 g g : k) • 𝟙 (single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗ single k _ g) := by
  refine hom_ext fun p q => ?_
  obtain ⟨⟨⟩, ⟨⟩⟩ := p
  obtain ⟨⟨⟩, ⟨⟩⟩ := q
  rw [mat_smul_apply, mat_id_apply_self, mul_one]
  exact mat_braiding_hom_swap (ζ := ζ) (single k (mulAbelianCocycles₃.toCocycle ζ) g)
    (single k (mulAbelianCocycles₃.toCocycle ζ) g) PUnit.unit PUnit.unit

/-- The inverse of the braiding of the line of degree `g` with itself is the scalar
`(c g g)⁻¹`. -/
theorem braiding_inv_single_self (g : G) :
    (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (single k _ g)).inv =
      (((ζ.1.2 g g)⁻¹ : kˣ) : k) •
        𝟙 (single k (mulAbelianCocycles₃.toCocycle ζ) g ⊗ single k _ g) := by
  have h1 : (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (single k _ g)).inv ≫
      (β_ (single k (mulAbelianCocycles₃.toCocycle ζ) g) (single k _ g)).hom = 𝟙 _ :=
    Iso.inv_hom_id _
  rw [braiding_hom_single_self, Linear.comp_smul, Category.comp_id] at h1
  rw [← h1, smul_smul, Units.inv_mul, one_smul]

/-- The identity of the product of two lines is not zero. -/
theorem id_single_tensor_single_ne_zero [Nontrivial k] {ω : mulCocycles₃ G kˣ} (g h : G) :
    𝟙 (single k ω g ⊗ single k ω h) ≠ 0 := fun h0 => by
  have h1 := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h0
  simp only [mat_id_apply_self] at h1
  exact one_ne_zero h1

end VecG

end TensorCat
