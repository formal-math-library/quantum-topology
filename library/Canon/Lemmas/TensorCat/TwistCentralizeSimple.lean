/-
Simple objects whose twists multiply on the constituents of their tensor product centralize
each other.
-/
import Canon.Lemmas.TensorCat.TwistScalar
import Canon.Lemmas.TensorCat.SplitSimple
import Canon.TensorCat.Centralizer

/-!
# Twists and the centralizing of simple objects

Let `θ` be a twist on a braided fusion category over an algebraically closed field, and let `X`
and `Y` be simple objects.  The tensor product `X ⊗ Y` is a finite direct sum of simple objects
`Z`, and `θ` acts on each summand by the scalar `θ_Z`.  If all these scalars are equal to
`θ_X θ_Y`, then `θ_{X ⊗ Y} = θ_X θ_Y`, and the balancing axiom
`θ_{X ⊗ Y} = (θ_X ⊗ θ_Y) ∘ c_{Y,X} ∘ c_{X,Y}` shows that the double braiding of `X` and `Y` is
the identity.

## Main result

* `TensorCat.IsTwist.centralize_of_twistScalar_eq_mul`: `X` and `Y` centralize each other as
  soon as `θ_Z = θ_X θ_Y` for every class `Z` of simple objects with `N_{XY}^Z ≠ 0`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory

universe w v u

namespace TensorCat

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C]
  [Preadditive C] [Linear k C] [MonoidalCategory C] [BraidedCategory C] [IsFusion k C]

/-- Two simple objects of a braided fusion category with a twist centralize
each other as soon as the twist of every simple constituent of their tensor product is the
product of their twists. -/
theorem IsTwist.centralize_of_twistScalar_eq_mul {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsTwist θ) (X Y : C)
    [Simple X] [Simple Y]
    (h : ∀ z : SimpleClass C, fusionCoeff k X Y z.out ≠ 0 →
      twistScalar k θ z.out = twistScalar k θ X * twistScalar k θ Y) :
    Centralize X Y := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := C)
  have := IsMultitensor.monoidalLinear (k := k) (C := C)
  have hX := IsLocallyFinite.bijective_algebraMap_end k X
  have hY := IsLocallyFinite.bijective_algebraMap_end k Y
  have hc0 : twistScalar k θ X * twistScalar k θ Y ≠ 0 :=
    mul_ne_zero (twistScalar_ne_zero k θ hX) (twistScalar_ne_zero k θ hY)
  obtain ⟨D⟩ := nonempty_decomposition_out k (X ⊗ Y)
  have hj : ∀ j, D.ι j ≫ θ.hom.app (X ⊗ Y) =
      (twistScalar k θ X * twistScalar k θ Y) • D.ι j := by
    intro j
    have hne : fusionCoeff k X Y (D.idx j).out ≠ 0 := by
      have hι : D.ι j ≠ 0 := fun h0 => by
        have h1 := D.ι_π j
        rw [h0, Limits.zero_comp] at h1
        exact id_nonzero (D.idx j).out h1.symm
      have : Module.Finite k ((D.idx j).out ⟶ X ⊗ Y) := IsLocallyFinite.finite_hom _ _
      unfold fusionCoeff
      exact (Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hι⟩).ne'
    have h1 := θ.hom.naturality (D.ι j)
    simp only [Functor.id_map] at h1
    rw [h1, ← twistScalar_smul_id k θ (IsLocallyFinite.bijective_algebraMap_end k (D.idx j).out),
      h _ hne, Linear.smul_comp]
    exact congrArg _ (Category.id_comp _)
  have hθXY : θ.hom.app (X ⊗ Y) = (twistScalar k θ X * twistScalar k θ Y) • 𝟙 (X ⊗ Y) := by
    calc θ.hom.app (X ⊗ Y) = (∑ j, D.π j ≫ D.ι j) ≫ θ.hom.app (X ⊗ Y) := by
          rw [D.total, Category.id_comp]
      _ = ∑ j, D.π j ≫ ((twistScalar k θ X * twistScalar k θ Y) • D.ι j) := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Category.assoc, hj j]
      _ = (twistScalar k θ X * twistScalar k θ Y) • 𝟙 (X ⊗ Y) := by
          simp_rw [Linear.comp_smul]
          rw [← Finset.smul_sum, D.total]
  have h2 := hθ X Y
  have h3 : (θ.hom.app X ⊗ₘ θ.hom.app Y) =
      (twistScalar k θ X * twistScalar k θ Y) • 𝟙 (X ⊗ Y) := by
    rw [← twistScalar_smul_id k θ hX, ← twistScalar_smul_id k θ hY]
    simp [tensorHom_def, smul_smul, mul_comm]
  rw [hθXY, h3, Linear.comp_smul, Linear.comp_smul, Category.comp_id] at h2
  unfold Centralize
  exact (smul_right_injective _ hc0 h2).symm

end TensorCat
