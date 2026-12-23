import Canon.Lemmas.TensorCat.FusionSubcategory

/-!
# Morphisms from a simple object outside a fusion subcategory

Let `P` be a fusion subcategory of a fusion category over an algebraically closed field, `W` a
simple object that does not lie in `P`, and `N`, `N'` objects of `P`. Then every morphism
`W ⊗ N ⟶ N'` is zero (`TensorCat.IsThickMonoidal.eq_zero_of_simple_tensor`): by duality such a
morphism is a morphism `W ⟶ N' ⊗ N*` to an object of `P`, and a non-zero morphism from a simple
object in a semisimple category exhibits it as a direct summand of the target.
-/

universe w v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory Module

namespace TensorCat

/-- In a fusion category, a morphism `W ⊗ N ⟶ N'` from the tensor product of a simple object `W`
outside a fusion subcategory with an object `N` of the subcategory to an object `N'` of the
subcategory is zero: otherwise `W` is a direct summand of `N' ⊗ N*`. -/
theorem IsThickMonoidal.eq_zero_of_simple_tensor (k : Type w) [Field k] [IsAlgClosed k]
    {𝒜 : Type u} [Category.{v} 𝒜] [Preadditive 𝒜] [Linear k 𝒜] [MonoidalCategory 𝒜]
    [IsFusion k 𝒜] (P : ObjectProperty 𝒜) [IsThickMonoidal P] {W N N' : 𝒜} [Simple W]
    (hW : ¬ P W) (hN : P N) (hN' : P N') (f : W ⊗ N ⟶ N') : f = 0 := by
  let : RigidCategory 𝒜 := IsMultitensor.rigidCategory k 𝒜
  have : MonoidalPreadditive 𝒜 := IsMultitensor.monoidalPreadditiveB k
  have hP : P (N' ⊗ Nᘁ) := P.prop_tensor hN' (IsThickMonoidal.prop_rightDual k P hN)
  -- the morphism `W ⟶ N' ⊗ N*` that corresponds to `f` is zero
  have hg : tensorRightHomEquiv W N Nᘁ N' f = 0 := by
    by_contra hne
    obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso W
    have := fun X Y : 𝒜 => IsLocallyFinite.finite_hom (k := k) X Y
    refine hW (IsThickMonoidal.prop_of_iso P e (prop_out_of_finrank_ne_zero k P
      (IsLocallyFinite.exists_eq_smul_id_of_simple k) hP (SimpleClass.mk W)
      (finrank_pos_iff_exists_ne_zero.mpr
        ⟨e.hom ≫ tensorRightHomEquiv W N Nᘁ N' f, fun h0 => hne ?_⟩).ne'))
    rw [← cancel_epi e.hom, h0, comp_zero]
  rw [← (tensorRightHomEquiv W N Nᘁ N').symm_apply_apply f, hg]
  simp [tensorRightHomEquiv]

end TensorCat

