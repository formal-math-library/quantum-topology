import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-!
# Vanishing of functions on torsors over finite schemes

Let `M` be a faithfully flat algebra over `O` such that `M ⊗ M` is a free `M`-module, as the
functions on a torsor are.  The base changes to which an element of `M` restricts to zero are given
by finitely many equations in `O`; if `O` is projective over `A`, then also those from `A`.

## Main results

* `Ideal.map_comap_of_map_le`: descent of ideals.
* `MainEquivalence.exists_finset_tmul_eq_zero`: the equations.
-/

universe u

open TensorProduct Algebra.TensorProduct

section Descent

variable {O M : Type*} [CommRing O] [CommRing M] [Algebra O M]

/-- **Descent of ideals**: an ideal of a flat algebra with the same extensions along the two maps to
the tensor square comes from the base ring. -/
theorem Ideal.map_comap_of_map_le [Module.Flat O M] {I : Ideal M}
    (h : I.map (includeLeft : M →ₐ[O] M ⊗[O] M) ≤ I.map (includeRight : M →ₐ[O] M ⊗[O] M)) :
    (I.comap (algebraMap O M)).map (algebraMap O M) = I := by
  refine le_antisymm map_comap_le fun y hy ↦ ?_
  let J := I.comap (algebraMap O M)
  let f : O ⧸ J →ₐ[O] M ⧸ I := Ideal.quotientMapₐ I (Algebra.ofId O M) le_rfl
  have hf : Function.Injective f := Ideal.quotientMap_injective
  have h₁ : (y ⊗ₜ 1 : M ⊗[O] (M ⧸ I)) = 0 := by
    let φ := Algebra.TensorProduct.map (AlgHom.id O M) (Ideal.Quotient.mkₐ O I)
    have hφ : I.map (includeRight : M →ₐ[O] M ⊗[O] M) ≤ RingHom.ker φ :=
      map_le_iff_le_comap.2 fun z hz ↦ by
        simp [φ, RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem.2 hz]
    simpa [φ, RingHom.mem_ker] using hφ (h (mem_map_of_mem _ hy))
  have h₂ : (y ⊗ₜ 1 : M ⊗[O] (O ⧸ J)) = 0 := by
    refine Module.Flat.lTensor_preserves_injective_linearMap f.toLinearMap hf ?_
    simpa using h₁
  exact Ideal.Quotient.eq_zero_iff_mem.1
    ((quotIdealMapEquivTensorQuot M J).injective (h₂.trans (map_zero _).symm))

end Descent

namespace MainEquivalence

variable {O M : Type*} [CommRing O] [CommRing M] [Algebra O M]

/-- An element of `M` vanishes over an algebra with a map from `M` if and only if this map kills the
coordinates of the element in the tensor square. -/
theorem tmul_eq_zero_iff_le_ker {ι : Type*} (b : Module.Basis ι M (M ⊗[O] M)) (w : M)
    {B : Type*} [CommRing B] [Algebra O B] (x : M →ₐ[O] B) :
    (1 ⊗ₜ w : B ⊗[O] M) = 0 ↔
      Ideal.span (Set.range (b.repr (1 ⊗ₜ w))) ≤ RingHom.ker x := by
  let : Algebra M B := x.toRingHom.toAlgebra
  have : IsScalarTower O M B := .of_algebraMap_eq fun r ↦ (x.commutes r).symm
  let E := TensorProduct.AlgebraTensorModule.cancelBaseChange O M B B M
  have h : E (1 ⊗ₜ (1 ⊗ₜ w)) = 1 ⊗ₜ w := by simp [E]
  rw [← h, E.map_eq_zero_iff, ← (b.baseChange B).repr.map_eq_zero_iff, Finsupp.ext_iff,
    Ideal.span_le, Set.range_subset_iff]
  refine forall_congr' fun i ↦ ?_
  rw [Module.Basis.baseChange_repr_tmul, Algebra.smul_def, mul_one]
  rfl

/-- **The vanishing of an element** over algebras over the base is given by finitely many
equations. -/
theorem exists_finset_forall_tmul_eq_zero_iff [Module.FaithfullyFlat O M] [Module.Free M (M ⊗[O] M)]
    (w : M) : ∃ s : Finset O, ∀ (B : Type*) [CommRing B] [Algebra O B],
      (1 ⊗ₜ w : B ⊗[O] M) = 0 ↔ ∀ a ∈ s, algebraMap O B a = 0 := by
  classical
  let b := Module.Free.chooseBasis M (M ⊗[O] M)
  let I := Ideal.span (Set.range (b.repr (1 ⊗ₜ w)))
  have hI : (I.comap (algebraMap O M)).map (algebraMap O M) = I := by
    let K := I.map (includeRight : M →ₐ[O] M ⊗[O] M)
    refine Ideal.map_comap_of_map_le (Ideal.map_le_iff_le_comap.2 fun y hy ↦ ?_)
    have h₁ : I ≤ RingHom.ker ((Ideal.Quotient.mkₐ O K).comp includeRight) := fun z hz ↦
      Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_map_of_mem _ hz)
    exact (Ideal.Quotient.eq_zero_iff_mem (I := K)).1 ((tmul_eq_zero_iff_le_ker b w
      ((Ideal.Quotient.mkₐ O K).comp includeLeft)).1 ((tmul_eq_zero_iff_le_ker b w _).2 h₁) hy)
  have hI' : I.FG := Submodule.fg_span (Finsupp.finite_range _)
  rw [← hI] at hI'
  obtain ⟨t, ht, ht'⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hI'
  obtain ⟨s, -, rfl⟩ := Finset.subset_set_image_iff.1 ht
  have hs : I = Ideal.span (s.image (algebraMap O M)) := hI.symm.trans ht'
  refine ⟨s, fun B _ _ ↦ ?_⟩
  have hB : Function.Injective (includeLeft : B →ₐ[O] B ⊗[O] M) :=
    fun y z h ↦ Module.FaithfullyFlat.tensorProduct_mk_injective (A := O) (B := M) B
      (congrArg (TensorProduct.comm O B M) h)
  have h₁ : (1 ⊗ₜ w : B ⊗[O] M) = 0 ↔ (1 ⊗ₜ w : (B ⊗[O] M) ⊗[O] M) = 0 := by
    rw [← (injective_iff_map_eq_zero' _).1 (Module.Flat.rTensor_preserves_injective_linearMap
      (M := M) (includeLeft : B →ₐ[O] B ⊗[O] M).toLinearMap hB)]
    rfl
  rw [h₁, tmul_eq_zero_iff_le_ker b w includeRight, show Ideal.span _ = _ from hs, Ideal.span_le,
    Finset.coe_image, Set.image_subset_iff]
  refine forall₂_congr fun a _ ↦ ?_
  rw [← map_eq_zero_iff _ hB, AlgHom.commutes, ← AlgHom.commutes includeRight]
  rfl

/-- The vanishing of an element of a projective algebra is given by finitely many equations. -/
theorem exists_finset_forall_tmul_one_eq_zero_iff {A : Type*} [CommRing A] [Algebra A O]
    [Module.Projective A O] (a : O) : ∃ s : Finset A, ∀ (B : Type*) [CommRing B] [Algebra A B],
      (a ⊗ₜ 1 : O ⊗[A] B) = 0 ↔ ∀ c ∈ s, algebraMap A B c = 0 := by
  classical
  obtain ⟨f, hf⟩ := Module.projective_def'.1 (inferInstance : Module.Projective A O)
  refine ⟨(f a).support.image (f a), fun B _ _ ↦ ⟨fun h c hc ↦ ?_, fun h ↦ ?_⟩⟩
  · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hc
    have := congrArg (TensorProduct.lid A B ∘ ((Finsupp.lapply i).comp f).rTensor B) h
    simpa [Algebra.smul_def] using this
  · have e : Finsupp.linearCombination A id (f a) = a := LinearMap.congr_fun hf a
    rw [← e, Finsupp.linearCombination_apply, Finsupp.sum, TensorProduct.sum_tmul]
    refine Finset.sum_eq_zero fun i hi ↦ ?_
    rw [TensorProduct.smul_tmul, ← Algebra.algebraMap_eq_smul_one,
      h _ (Finset.mem_image_of_mem _ hi), TensorProduct.tmul_zero]

/-- **Functions on a torsor over a finite scheme** vanish after a base change if and only if
finitely many equations do. -/
theorem exists_finset_tmul_eq_zero {A O M : Type u} [CommRing A] [CommRing O] [CommRing M]
    [Algebra A O] [Algebra O M] [Algebra A M] [IsScalarTower A O M] [Module.Projective A O]
    [Module.FaithfullyFlat O M] {k H : Type u} [Field k] [CommRing H] [Algebra k H] [Algebra k M]
    (e : M ⊗[O] M ≃+* M ⊗[k] H) (he : ∀ x, e (x ⊗ₜ 1) = x ⊗ₜ 1) (w : M) :
    ∃ t : Finset A, ∀ (A' : Type u) [CommRing A'] [Algebra A A'],
      (1 ⊗ₜ w : A' ⊗[A] M) = 0 ↔ ∀ a ∈ t, algebraMap A A' a = 0 := by
  classical
  let E : M ⊗[O] M ≃ₗ[M] M ⊗[k] H :=
    { e with
      map_smul' := fun x z ↦ (congrArg e (Algebra.smul_def x z)).trans ((map_mul e _ _).trans
        ((congrArg (· * e z) (he x)).trans (Algebra.smul_def x (e z)).symm)) }
  have : Module.Free M (M ⊗[O] M) := .of_equiv E.symm
  obtain ⟨s, hs⟩ := exists_finset_forall_tmul_eq_zero_iff (O := O) w
  choose t ht using exists_finset_forall_tmul_one_eq_zero_iff (A := A) (O := O)
  refine ⟨s.biUnion t, fun A' _ _ ↦ ?_⟩
  have h₁ : (1 ⊗ₜ w : A' ⊗[A] M) = 0 ↔ (1 ⊗ₜ w : (O ⊗[A] A') ⊗[O] M) = 0 := by
    rw [← (TensorProduct.comm A A' M).map_eq_zero_iff, TensorProduct.comm_tmul,
      ← (TensorProduct.AlgebraTensorModule.cancelBaseChange A O O M A').symm.map_eq_zero_iff,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      ← (TensorProduct.comm O M (O ⊗[A] A')).map_eq_zero_iff, TensorProduct.comm_tmul]
    rfl
  rw [h₁, hs]
  simp only [Finset.mem_biUnion, forall_exists_index, and_imp]
  exact ⟨fun h c a ha hc ↦ (ht a A').1 (h a ha) c hc, fun h a ha ↦ (ht a A').2 fun c ↦ h c a ha⟩

end MainEquivalence
