import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.SphericalCover.Fusion
import Canon.Lemmas.TensorCat.Cyclotomic
import Canon.Lemmas.TensorCat.GlobalDimSpherical

/-!
# The squared norms of a fusion category are cyclotomic

Over an algebraically closed field `k` of characteristic zero:

* `StandardForms.GlobalDimension.scalarDim_mem_maxCyclotomic`: the dimension of a simple object
  of a spherical fusion category `C`, no braiding assumed, lies in `maxCyclotomic k`.  The
  dimension of the induction of the object to the Drinfeld centre is `d(X) · dim C`, and it is a
  combination with natural coefficients of the dimensions of the simple objects of the centre,
  a modular category, which are cyclotomic; `dim C` is cyclotomic and not zero.
* `StandardForms.GlobalDimension.exists_lift_squaredNorm_eq`: every simple object of a fusion
  category has a lift to the spherical cover with the same squared norm.
* `StandardForms.GlobalDimension.squaredNorm_mem_maxCyclotomic`: hence the squared norm of
  every simple object of a fusion category, no pivotal structure assumed, lies in
  `maxCyclotomic k`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorCat
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe w v u

namespace StandardForms.GlobalDimension

variable (k : Type w) [Field k] [IsAlgClosed k] {C : Type u} [Category.{v} C] [Preadditive C]
  [Linear k C] [MonoidalCategory C] [MonoidalPreadditive C] [MonoidalLinear k C]

section Spherical

variable [RigidCategory C] [PivotalCategoryB C] [IsSpherical C]

/-- **The dimension of an induced object.**  In a spherical fusion category of non-zero
dimension, the dimension of a simple object times the dimension of the category is a
combination with natural coefficients, the multiplicities, of the dimensions of the simple
objects of the Drinfeld centre. -/
theorem exists_sum_scalarDim_center_eq (hC : IsFusion k C)
    (hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0)
    [Fintype (SimpleClass (DrinfeldCenter C))] (a : SimpleClass C) :
    ∃ m : SimpleClass (DrinfeldCenter C) → ℕ,
      ∑ z, m z • PivotalCategoryB.scalarDim k z.out =
        PivotalCategoryB.scalarDim k a.out *
          PivotalCategoryB.categoryDim k (fun b : SimpleClass C => b.out) := by
  classical
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hfin : Finite (SimpleClass C) := SimpleClass.finite_of_isFiniteAbelian k C
  let _ : Fintype (SimpleClass C) := Fintype.ofFinite _
  have := IsLocallyFinite.hasFiniteBiproducts k C
  have hunit : Function.Bijective (algebraMap k (End (𝟙_ C))) := hC.unit_end
  have h := isSplitSemisimple_out k hC
  have hY := isSplitSemisimple_out k hZ
  let s : SimpleClass C → C := fun b => b.out
  let s' : SimpleClass C → C := fun b => ((b.out)ᘁ : C)
  let τ : ∀ B : C, (B ⟶ B) → k := fun _ f => PivotalCategoryB.scalarTrace k f
  have hzero := PivotalCategoryB.scalarTrace_zero (C := C) k
  have hadd : ∀ (B : C) (f g : B ⟶ B), τ B (f + g) = τ B f + τ B g :=
    fun _ f g => PivotalCategoryB.scalarTrace_add k hunit f g
  have hcyc : ∀ (B B' : C) (f : B ⟶ B') (g : B' ⟶ B), τ B (f ≫ g) = τ B' (g ≫ f) :=
    fun _ _ f g => PivotalCategoryB.scalarTrace_comp_comm k f g
  refine ⟨fun z => Module.finrank k (a.out ⟶ (DrinfeldCenter.forget C).obj z.out), ?_⟩
  have h1 := CenterInduction.cyclic_id_induction_eq_sum s' h
    (fun z : SimpleClass (DrinfeldCenter C) => z.out) τ hY.orth hY.scalar
    (fun z => SimpleClass.id_out_ne_zero z) hzero hadd hcyc a (hY.decomp _).some
  have h2 := CenterInduction.cyclic_id_indObj_mul s s' a.out τ hzero hadd hcyc
    (fun B B' => PivotalCategoryB.scalarDim_tensor k hunit B B')
  rw [h1] at h2
  refine Eq.trans ?_ (h2.trans ?_)
  · exact Finset.sum_congr rfl fun z _ => by rw [DrinfeldCenter.scalarDim_eq_forget]; rfl
  · unfold PivotalCategoryB.categoryDim
    rw [finsum_eq_sum_of_fintype]
    refine congrArg _ (Finset.sum_congr rfl fun b _ => ?_)
    rw [sq]
    exact congrArg (fun x : k => x * PivotalCategoryB.scalarDim k b.out)
      (PivotalCategoryB.scalarDim_rightDual_of_isSpherical k hunit b.out)

variable [CharZero k]

/-- **The dimensions of a spherical fusion category are cyclotomic** (Etingof, Nikshych and
Ostrik, Corollary 8.53, for a spherical structure).  Over an algebraically closed field of
characteristic zero, the dimension of a simple object of a spherical fusion category lies in
the maximal cyclotomic subfield. -/
theorem scalarDim_mem_maxCyclotomic (hC : IsFusion k C) (X : C) [Simple X] :
    PivotalCategoryB.scalarDim k X ∈ maxCyclotomic k := by
  have hdim : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ≠ 0 :=
    PivotalCategoryB.categoryDim_out_ne_zero k
  have hZ : IsFusion k (DrinfeldCenter C) := DrinfeldCenter.isFusion_of_isFusion k hC hdim
  have hmod : IsModular k (pivotalTwist (DrinfeldCenter C) pivotalIso pivotalIso_naturality) :=
    DrinfeldCenter.isModular_pivotalTwist k hC hdim
  have hfinZ : Finite (SimpleClass (DrinfeldCenter C)) :=
    DrinfeldCenter.finite_simpleClass k hC hdim
  let _ : Fintype (SimpleClass (DrinfeldCenter C)) := Fintype.ofFinite _
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨m, hm⟩ := exists_sum_scalarDim_center_eq k hC hdim (SimpleClass.mk X)
  rw [PivotalCategoryB.scalarDim_eq_of_iso k e] at hm
  have hD : PivotalCategoryB.categoryDim k (fun a : SimpleClass C => a.out) ∈ maxCyclotomic k := by
    have h := IsPremodular.gaussSum_mem_maxCyclotomic k hmod.1 1
    rwa [DrinfeldCenter.gaussSum_pivotalTwist_one k hC hdim] at h
  have hsum : ∑ z, m z • PivotalCategoryB.scalarDim k z.out ∈ maxCyclotomic k := by
    refine Subfield.sum_mem _ fun z _ => ?_
    have hz := hmod.ribbonScalarDim_mem_maxCyclotomic k z
    rw [ribbonScalarDim_pivotalTwist] at hz
    rw [nsmul_eq_mul]
    exact Subfield.mul_mem _ (natCast_mem _ _) hz
  rw [hm] at hsum
  have h := Subfield.mul_mem _ hsum (Subfield.inv_mem _ hD)
  rwa [mul_assoc, mul_inv_cancel₀ hdim, mul_one] at h

end Spherical

section Fusion

variable [RightRigidCategory C] [IsFusion k C]

/-- **Lifts to the spherical cover.**  Over an algebraically closed field in which `2` is
invertible, every simple object of a fusion category underlies a simple object of the spherical
cover with the same squared norm, whose dimension there squares to that norm. -/
theorem exists_lift_squaredNorm_eq (h2 : (2 : k) ≠ 0) (X : C) [Simple X] :
    ∃ A : SphericalCover C, Simple A ∧
      Nonempty ((SphericalCover.forget C).obj A ≅ X) ∧
      squaredNorm k X = PivotalCategoryB.scalarDim k A ^ 2 := by
  have hP : IsFusion k (SphericalCover C) := SphericalCover.isFusion k h2
  obtain ⟨q, d, hN, hsimple, -⟩ := SphericalCover.exists_simple_signObj k h2 (C := C)
  obtain ⟨e⟩ := SimpleClass.nonempty_out_mk_iso X
  have := hsimple (SimpleClass.mk X, true)
  refine ⟨SphericalCover.signObj hN (SimpleClass.mk X, true), this, ⟨e⟩, ?_⟩
  have hA := squaredNorm_eq_mul_of_exactPairing k
    (SphericalCover.signObj hN (SimpleClass.mk X, true))
    (SphericalCover.dualObj (SphericalCover.signObj hN (SimpleClass.mk X, true)))
    (SphericalCover.leftTrace_frameObj hN (SimpleClass.mk X) _ _)
    (SphericalCover.rightTrace_frameObj hN (SimpleClass.mk X) _ _)
  have hX := @squaredNorm_eq_mul_of_exactPairing k _ _ C _ _ _ _ _ _ (SimpleClass.mk X).out _
    ((SimpleClass.mk X).outᘁ : C) _ (q _) _ _ (hN.leftTrace_id _) (hN.rightTrace_id _)
  rw [← squaredNorm_eq_scalarDim_sq, hA, ← squaredNorm_eq_of_iso k e, hX]
  simp

/-- **The squared norms of a fusion category are cyclotomic.**  Over an algebraically closed
field of characteristic zero, the squared norm of every simple object of a fusion category lies
in the maximal cyclotomic subfield. -/
theorem squaredNorm_mem_maxCyclotomic [CharZero k] (X : C) [Simple X] :
    squaredNorm k X ∈ maxCyclotomic k := by
  obtain ⟨A, hA, -, h⟩ := exists_lift_squaredNorm_eq k two_ne_zero X
  rw [h]
  exact Subfield.pow_mem _
    (scalarDim_mem_maxCyclotomic k (SphericalCover.isFusion k two_ne_zero) A) 2

end Fusion

end StandardForms.GlobalDimension
