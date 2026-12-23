import Canon.Lemmas.CategoryTheory.PostcompTraceSum
import Canon.Lemmas.TensorCat.SelfBraidingTrace

/-!
# The trace of the braiding of a direct sum with itself

Let `U` be a direct sum of finitely many objects `S a` of a braided category that is linear
over a field `k`.  The tensor square `U ⊗ U` is the direct sum of the `S a ⊗ S c`, and the
braiding of `U` with itself carries the summand `S a ⊗ S c` to `S c ⊗ S a`.  Hence its trace on
a space of morphisms `s ⟶ U ⊗ U` only sees the diagonal summands:

* `TensorCat.selfBraidingTrace_of_isBilimit`: it is the sum of the traces of the braidings of
  the `S a` with themselves on `s ⟶ S a ⊗ S a`;
* `TensorCat.finrank_hom_tensor_of_isBilimit`: the dimension of `s ⟶ U ⊗ U` is the sum of the
  dimensions of the `s ⟶ S a ⊗ S c`.

The trace for a single object is computed when the braiding is a scalar
(`TensorCat.selfBraidingTrace_of_braiding_eq_smul`) and when the space of morphisms is a line
(`TensorCat.selfBraidingTrace_of_comp_braiding_eq_smul`).
-/

universe w v u

open CategoryTheory MonoidalCategory Limits

namespace TensorCat

variable (k : Type w) [Field k] {C : Type u} [Category.{v} C] [Preadditive C] [Linear k C]
  [MonoidalCategory C] [MonoidalPreadditive C]

omit [Linear k C] in
/-- For a direct sum `U` of objects `S a`, the identity of `U ⊗ U` is the sum over the pairs
`(a, c)` of the projections to `S a ⊗ S c` followed by the inclusions. -/
theorem sum_tensorHom_π_comp_ι {J : Type*} [Fintype J] {S : J → C} (b : Bicone S)
    (hb : b.IsBilimit) :
    ∑ j : J × J, (b.π j.1 ⊗ₘ b.π j.2) ≫ (b.ι j.1 ⊗ₘ b.ι j.2) = 𝟙 (b.pt ⊗ b.pt) := by
  rw [Fintype.sum_prod_type]
  calc ∑ a, ∑ c, (b.π a ⊗ₘ b.π c) ≫ (b.ι a ⊗ₘ b.ι c)
      = ∑ a, ((b.π a ≫ b.ι a) ⊗ₘ ∑ c, b.π c ≫ b.ι c) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [tensor_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [tensorHom_comp_tensorHom]
    _ = 𝟙 (b.pt ⊗ b.pt) := by
        rw [← sum_tensor, IsBilimit.total hb, tensorHom_id, id_whiskerRight]

variable [BraidedCategory C]

/-- The trace of the braiding of a direct sum `U` of objects `S a` with itself, on the
morphisms `s ⟶ U ⊗ U`, is the sum of the traces of the braidings of the `S a` with themselves
on the morphisms `s ⟶ S a ⊗ S a`. -/
theorem selfBraidingTrace_of_isBilimit {J : Type*} [Fintype J] {S : J → C} (b : Bicone S)
    (hb : b.IsBilimit) (s : C) [∀ Y : C, Module.Finite k (s ⟶ Y)] :
    selfBraidingTrace k s b.pt = ∑ a, selfBraidingTrace k s (S a) := by
  classical
  unfold selfBraidingTrace
  rw [Linear.trace_rightComp_eq_sum (V := fun j : J × J => S j.1 ⊗ S j.2)
    (fun j => b.π j.1 ⊗ₘ b.π j.2) (fun j => b.ι j.1 ⊗ₘ b.ι j.2) (sum_tensorHom_π_comp_ι b hb) s,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single a]
  · congr 2
    rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom,
      bicone_ι_π_self, tensorHom_id, id_whiskerRight, Category.comp_id]
  · intro c _ hca
    have h0 : (b.ι a ⊗ₘ b.ι c) ≫ (β_ b.pt b.pt).hom ≫ (b.π a ⊗ₘ b.π c) = 0 := by
      rw [BraidedCategory.braiding_naturality_assoc, tensorHom_comp_tensorHom,
        bicone_ι_π_ne b hca, MonoidalPreadditive.zero_tensor, comp_zero]
    rw [h0]
    have hz : Linear.rightComp k s (0 : S a ⊗ S c ⟶ S a ⊗ S c) = 0 := by
      ext x
      rw [Linear.rightComp_apply, comp_zero, LinearMap.zero_apply]
    rw [hz, map_zero]
  · intro ha
    exact absurd (Finset.mem_univ a) ha

omit [MonoidalPreadditive C] in
/-- If an object `U` braids with itself by the scalar `c`, the trace of this braiding on the
morphisms `s ⟶ U ⊗ U` is `c` times the dimension of that space. -/
theorem selfBraidingTrace_of_braiding_eq_smul {s U : C} [Module.Finite k (s ⟶ U ⊗ U)] {c : k}
    (h : (β_ U U).hom = c • 𝟙 (U ⊗ U)) :
    selfBraidingTrace k s U = c * (Module.finrank k (s ⟶ U ⊗ U) : k) := by
  unfold selfBraidingTrace
  have h1 : Linear.rightComp k s (β_ U U).hom = c • LinearMap.id := by
    ext x
    rw [Linear.rightComp_apply, h, Linear.comp_smul, Category.comp_id, LinearMap.smul_apply,
      LinearMap.id_apply]
  rw [h1, map_smul, LinearMap.trace_id, smul_eq_mul]

omit [MonoidalPreadditive C] in
/-- If every morphism `s ⟶ U ⊗ U` is a multiple of a non-zero morphism `g` on which the
braiding of `U` with itself acts by the scalar `r`, the trace of this braiding on the
morphisms `s ⟶ U ⊗ U` is `r`. -/
theorem selfBraidingTrace_of_comp_braiding_eq_smul {s U : C} {g : s ⟶ U ⊗ U} (hg : g ≠ 0)
    (hspan : ∀ x : s ⟶ U ⊗ U, ∃ a : k, x = a • g) {r : k}
    (h : g ≫ (β_ U U).hom = r • g) : selfBraidingTrace k s U = r := by
  have h1 : Module.finrank k (s ⟶ U ⊗ U) = 1 :=
    finrank_eq_one g hg fun w => by
      obtain ⟨a, rfl⟩ := hspan w
      exact ⟨a, rfl⟩
  have : Module.Finite k (s ⟶ U ⊗ U) := Module.finite_of_finrank_pos (by rw [h1]; exact one_pos)
  unfold selfBraidingTrace
  have h2 : Linear.rightComp k s (β_ U U).hom = r • LinearMap.id := by
    ext x
    obtain ⟨a, rfl⟩ := hspan x
    rw [Linear.rightComp_apply, Linear.smul_comp, h, LinearMap.smul_apply, LinearMap.id_apply,
      smul_comm]
  rw [h2, map_smul, LinearMap.trace_id, h1, Nat.cast_one, smul_eq_mul, mul_one]

omit [BraidedCategory C] in
/-- The dimension of the space of morphisms from `s` to the tensor square of a direct sum `U`
of objects `S a` is the sum of the dimensions of the spaces of morphisms `s ⟶ S a ⊗ S c`. -/
theorem finrank_hom_tensor_of_isBilimit [CharZero k] {J : Type*} [Fintype J] {S : J → C}
    (b : Bicone S) (hb : b.IsBilimit) (s : C) [∀ Y : C, Module.Finite k (s ⟶ Y)] :
    Module.finrank k (s ⟶ b.pt ⊗ b.pt) = ∑ a, ∑ c, Module.finrank k (s ⟶ S a ⊗ S c) := by
  rw [Linear.finrank_hom_eq_sum (V := fun j : J × J => S j.1 ⊗ S j.2)
    (fun j => b.π j.1 ⊗ₘ b.π j.2) (fun j => b.ι j.1 ⊗ₘ b.ι j.2) (sum_tensorHom_π_comp_ι b hb)
    (fun j => by
      rw [tensorHom_comp_tensorHom, bicone_ι_π_self, bicone_ι_π_self, tensorHom_id,
        id_whiskerRight]) s,
    Fintype.sum_prod_type]

end TensorCat
