import Canon.Lemmas.Ostrik.InternalHom
import Canon.Lemmas.TensorCat.CStar.Defs
import Canon.Lemmas.TensorCat.FreeFunctorFPdim
import Canon.Lemmas.TensorCat.ModuleCategory
import Canon.TensorCat.InternalHom
import Canon.TensorCat.ModuleCategory

/-!
# The Frobenius–Perron weights of a module category

Let `M` be a semisimple module category over a fusion category `C` over `ℂ`, and `X` an object of
`M`. The weight of an object `m` seen from `X` is
`TensorCat.moduleWeight C X m = ∑ i, FPdim i * dim Hom(i ⊙ X, m)`, the sum over the classes `i` of
simple objects of `C`. This file proves that

* the weight is non-negative, and is the sum of the weights of the simple constituents of `m`
  (`TensorCat.moduleWeight_eq_finsum`);
* it is an eigenvector of the action: `w (c ⊙ m) = FPdim c * w m`
  (`TensorCat.moduleWeight_action`);
* it is positive on every object that receives a non-zero morphism from some `c ⊙ X`
  (`TensorCat.moduleWeight_pos`).

No dagger is used.
-/

universe v u v₂ u₂

open CategoryTheory MonoidalCategory MonoidalLeftAction CategoryTheory.Semisimple Module

namespace TensorCat

section Basic

variable (C : Type u) [Category.{v} C] [Preadditive C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]

/-- The weight as a sum over the finitely many classes of simple objects of `C`. -/
theorem moduleWeight_eq_sum [Fintype (SimpleClass C)] (X m : M) :
    moduleWeight C X m =
      ∑ i : SimpleClass C, FPdim i.out * (finrank ℂ (i.out ⊙ₗ X ⟶ m) : ℝ) :=
  finsum_eq_sum_of_fintype _

/-- **U5a-1.** The weight is non-negative. -/
theorem moduleWeight_nonneg (X m : M) : 0 ≤ moduleWeight C X m :=
  finsum_nonneg fun _ => mul_nonneg (FrobeniusPerron.FPdim_nonneg _) (Nat.cast_nonneg _)

end Basic

section Action

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M] [MonoidalLeftAction C M]
  [ActionLinear ℂ C M]

/-- A bilinear action commutes with finite sums of morphisms of the acting category. -/
theorem ActionLinear.sum_actionHomLeft {ι : Type*} (s : Finset ι) {c c' : C}
    (f : ι → (c ⟶ c')) (X : M) : (∑ j ∈ s, f j) ⊵ₗ X = ∑ j ∈ s, f j ⊵ₗ X := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ActionLinear.zero_actionHomLeft ℂ]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ActionLinear.add_actionHomLeft (k := ℂ), ih]

/-- Acting on `X` carries a decomposition of an object `Q` of the acting category into members of
a family to a decomposition of `Q ⊙ X` into their images. -/
def _root_.CategoryTheory.Semisimple.Decomposition.actionRight {I : Type*} {S : I → C} {Q : C}
    (D : Decomposition S Q) (X : M) : Decomposition (fun i => S i ⊙ₗ X) (Q ⊙ₗ X) where
  n := D.n
  idx := D.idx
  ι j := D.ι j ⊵ₗ X
  π j := D.π j ⊵ₗ X
  ι_π j := by rw [← comp_actionHomLeft, D.ι_π, id_actionHomLeft]
  ι_π_ne j j' h := by
    rw [← comp_actionHomLeft, D.ι_π_ne j j' h, ActionLinear.zero_actionHomLeft ℂ]
  total := by
    simp_rw [← comp_actionHomLeft]
    rw [← ActionLinear.sum_actionHomLeft, D.total, id_actionHomLeft]

end Action

section Module

variable (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [IsFusion ℂ C] {M : Type u₂} [Category.{v₂} M] [Preadditive M] [Linear ℂ M]
  [MonoidalLeftAction C M] [IsModuleCategory ℂ C M]

/-- The morphisms out of `Q ⊙ X` are counted by the simple constituents of `Q`:
`dim Hom(Q ⊙ X, m) = ∑ i, dim Hom(i, Q) * dim Hom(i ⊙ X, m)`. -/
theorem finrank_hom_actionObj_eq_sum [Fintype (SimpleClass C)] (Q : C) (X m : M) :
    finrank ℂ (Q ⊙ₗ X ⟶ m) =
      ∑ i : SimpleClass C, finrank ℂ (i.out ⟶ Q) * finrank ℂ (i.out ⊙ₗ X ⟶ m) := by
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have := fun X Y : M => IsLocallyFinite.finite_hom (k := ℂ) X Y
  let := IsLocallyFinite.toAbelian ℂ C
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ Q
  rw [(D.actionRight X).finrank_hom_eq_sum (k := ℂ) m]
  exact D.sum_idx (k := ℂ) SimpleClass.homOrthogonal_out
    (fun a => IsLocallyFinite.exists_eq_smul_id_of_simple ℂ a.out inferInstance)
    SimpleClass.id_out_ne_zero (fun i : SimpleClass C => finrank ℂ (i.out ⊙ₗ X ⟶ m))

omit [IsFusion ℂ C] in
/-- Acting by an object `c` with a dual `c'`: `dim Hom(P, c ⊙ m) = dim Hom(c' ⊙ P, m)`. -/
theorem finrank_hom_actionObj_right (c c' : C) [ExactPairing c c'] (P m : M) :
    finrank ℂ (P ⟶ c ⊙ₗ m) = finrank ℂ (c' ⊙ₗ P ⟶ m) := by
  let η : P ⟶ c ⊙ₗ c' ⊙ₗ P := (actionLeftAdjunction M c c').unit.app P
  have h : ∀ x : c' ⊙ₗ P ⟶ m, InternalHom.actionHomEquiv c c' P m x = η ≫ c ⊴ₗ x :=
    fun x => (actionLeftAdjunction M c c').homEquiv_unit P m x
  have hadd : ∀ f g : c' ⊙ₗ P ⟶ m, InternalHom.actionHomEquiv c c' P m (f + g) =
      InternalHom.actionHomEquiv c c' P m f + InternalHom.actionHomEquiv c c' P m g := by
    intro f g
    rw [h, h, h, ActionLinear.actionHomRight_add (k := ℂ)]
    exact Preadditive.comp_add _ _ _ _ _ _
  have hsmul : ∀ (r : ℂ) (f : c' ⊙ₗ P ⟶ m), InternalHom.actionHomEquiv c c' P m (r • f) =
      r • InternalHom.actionHomEquiv c c' P m f := by
    intro r f
    rw [h, h, ActionLinear.actionHomRight_smul (k := ℂ)]
    exact Linear.comp_smul _ _ _ _ _ _
  exact (LinearEquiv.finrank_eq
    { InternalHom.actionHomEquiv c c' P m with map_add' := hadd, map_smul' := hsmul }).symm

/-- **U5a-4 (the eigenvector property).** `w (c ⊙ m) = FPdim c * w m`. -/
theorem moduleWeight_action (X : M) (c : C) (m : M) :
    moduleWeight C X (c ⊙ₗ m) = FPdim c * moduleWeight C X m := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ := IsMultitensor.rigidCategory ℂ C
  rw [moduleWeight_eq_sum, moduleWeight_eq_sum]
  have h1 : ∀ i : SimpleClass C, finrank ℂ (i.out ⊙ₗ X ⟶ c ⊙ₗ m) =
      ∑ l : SimpleClass C, finrank ℂ (l.out ⟶ (cᘁ : C) ⊗ i.out) * finrank ℂ (l.out ⊙ₗ X ⟶ m) :=
    fun i => by
      rw [finrank_hom_actionObj_right C c cᘁ, ← finrank_hom_actionObj_eq_sum C ((cᘁ : C) ⊗ i.out)]
      exact (Linear.homCongr ℂ (αₗ (cᘁ : C) i.out X).symm (Iso.refl m)).finrank_eq
  have h2 : ∀ l : SimpleClass C,
      ∑ i : SimpleClass C, (finrank ℂ (l.out ⟶ (cᘁ : C) ⊗ i.out) : ℝ) * FPdim i.out =
        FPdim c * FPdim l.out := fun l => by
    rw [sum_finrank_hom_tensor_out_mul_FPdim ℂ l.out (cᘁ : C)]
    congr 1
    exact GrothendieckRing.perronEigenvalue_mk_eq_of_exactPairing_of_isFusion ℂ c cᘁ
  simp_rw [h1]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [← mul_assoc, ← h2 l, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- **U5a-5.** An object that receives a non-zero morphism from some `c ⊙ X` has positive
weight. -/
theorem moduleWeight_pos (X : M) {c : C} {m : M} {f : c ⊙ₗ X ⟶ m} (hf : f ≠ 0) :
    0 < moduleWeight C X m := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have := fun X Y : M => IsLocallyFinite.finite_hom (k := ℂ) X Y
  obtain ⟨D⟩ := nonempty_decomposition_out ℂ c
  have hex : ∃ j, D.ι j ⊵ₗ X ≫ f ≠ 0 := by
    by_contra hall
    simp only [not_exists, not_not] at hall
    refine hf ?_
    rw [← (D.actionRight X).total_comp f]
    exact Finset.sum_eq_zero fun j _ => by
      change D.π j ⊵ₗ X ≫ D.ι j ⊵ₗ X ≫ f = 0
      rw [hall j, Limits.comp_zero]
  obtain ⟨j, hj⟩ := hex
  rw [moduleWeight_eq_sum]
  refine lt_of_lt_of_le ?_ (Finset.single_le_sum (f := fun i : SimpleClass C =>
    FPdim i.out * (finrank ℂ (i.out ⊙ₗ X ⟶ m) : ℝ))
    (fun i _ => mul_nonneg (FrobeniusPerron.FPdim_nonneg _) (Nat.cast_nonneg _))
    (Finset.mem_univ (D.idx j)))
  refine mul_pos (lt_of_lt_of_le one_pos
    (FrobeniusPerron.one_le_FPdim ℂ _ (Simple.not_isZero _))) ?_
  exact_mod_cast Module.finrank_pos_iff_exists_ne_zero.mpr ⟨_, hj⟩

variable [IsSemisimple M] [Finite (SimpleClass M)]

/-- **U5a-3.** The weight is additive: it is the sum of the weights of the simple
constituents. -/
theorem moduleWeight_eq_finsum (X m : M) :
    moduleWeight C X m =
      ∑ᶠ j : SimpleClass M, (finrank ℂ (j.out ⟶ m) : ℝ) * moduleWeight C X j.out := by
  classical
  have : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian ℂ C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have : IsLocallyFinite ℂ M := IsModuleCategory.toIsLocallyFinite (C := C)
  have h1 : ∀ i : SimpleClass C, finrank ℂ (i.out ⊙ₗ X ⟶ m) =
      ∑ j : SimpleClass M, finrank ℂ (i.out ⊙ₗ X ⟶ j.out) * finrank ℂ (j.out ⟶ m) :=
    fun i => finrank_hom_eq_sum_simpleClass ℂ
      (IsLocallyFinite.exists_eq_smul_id_of_simple ℂ (C := M)) _ _
  rw [finsum_eq_sum_of_fintype]
  simp_rw [moduleWeight_eq_sum, h1]
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by ring

end Module

end TensorCat
