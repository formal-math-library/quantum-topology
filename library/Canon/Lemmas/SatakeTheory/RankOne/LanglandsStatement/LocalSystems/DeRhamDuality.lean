import Canon.Lemmas.ClassicalLanglands.CurveField.Duality.Canonical

/-!
# Duality for the de Rham cohomology of a bundle with connection

Let `L` be the lattice family of a bundle in its generic fibre `V`, let `M` be a lattice family
of `V ⊗ Ω` and let `∇` be a connection on `V` carrying `L` into `M`.  The top de Rham cohomology
is the cokernel of `∇` on first cohomology.  By Serre duality and the residue theorem its dual
consists of the horizontal functionals whose twist is regular on `M`; for the family `M` of
forms with values in `L` these are the horizontal regular functionals.

## Main definitions

* `CurveField.twistFunctional`: a functional, as a map on forms with values in `V`.
* `CurveField.formLattice`: the forms with values in a family.

## Main results

* `CurveField.isLatticeFamily_formLattice`: the forms with values in a lattice family are one.
-/

open scoped TensorProduct
open AlgebraicSet KaehlerDifferential Module

namespace SatakeTheory.RankOne.CurveField

open _root_.CurveField

variable {k K : Type*} [Field k] [Field K] [Algebra k K] {V : Type*} [AddCommGroup V] [Module k V]

variable [Module K V] [IsScalarTower k K V]

/-- A functional on `V`, as a map from the forms with values in `V` to the forms. -/
noncomputable def twistFunctional : (V →ₗ[K] K) →ₗ[k] V ⊗[K] Ω[K⁄k] →ₗ[K] Ω[K⁄k] where
  toFun s := (TensorProduct.lid K Ω[K⁄k]).toLinearMap ∘ₗ s.rTensor Ω[K⁄k]
  map_add' s t := by rw [LinearMap.rTensor_add, LinearMap.comp_add]
  map_smul' c s := TensorProduct.ext' fun v ω => by simp [smul_assoc]

omit [Module k V] [IsScalarTower k K V] in
/-- The twist at a pure tensor. -/
@[simp]
theorem twistFunctional_tmul (s : V →ₗ[K] K) (v : V) (ω : Ω[K⁄k]) :
    twistFunctional (k := k) s (v ⊗ₜ ω) = s v • ω := by
  simp [twistFunctional]

/-- The forms with values in a family. -/
noncomputable def formLattice [IsAlgClosed k] [IsCurveField k K] (L : Place k K → Submodule k V)
    (x : Place k K) : Submodule k (V ⊗[K] Ω[K⁄k]) :=
  Submodule.span k {w | ∃ v ∈ L x, ∃ ω ∈ regularForms x, v ⊗ₜ ω = w}

variable [IsAlgClosed k] [IsCurveField k K] [CharZero k] {L : Place k K → Submodule k V}

omit [IsAlgClosed k] [Module k V] [IsScalarTower k K V] in
/-- A basis of `V` and a nonzero form give a basis of the forms with values in `V`. -/
theorem exists_formBasis (b : Basis (Fin (finrank K V)) K V) {η : Ω[K⁄k]} (hη : η ≠ 0) :
    ∃ (b' : Basis (Fin (finrank K (V ⊗[K] Ω[K⁄k]))) K (V ⊗[K] Ω[K⁄k]))
      (e : Fin (finrank K (V ⊗[K] Ω[K⁄k])) ≃ Fin (finrank K V)), ∀ i, b' i = b (e i) ⊗ₜ η := by
  let c : Basis Unit K Ω[K⁄k] := Basis.mk (v := fun _ : Unit => η)
    (LinearIndependent.of_subsingleton () hη) fun ω _ => by
      obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨(), rfl⟩)
  let b₀ := (b.tensorProduct c).reindex (Equiv.prodPUnit _)
  let e := finCongr ((finrank_eq_card_basis b₀).trans (Fintype.card_fin _))
  exact ⟨b₀.reindex e.symm, e, fun i => by simp [b₀, c]⟩

/-- The forms with values in the lattice of a basis are the lattice of its products with a form
generating the regular forms. -/
theorem formLattice_eq_basisLattice {ι ι' : Type*} [Fintype ι] [Fintype ι'] (b : Basis ι K V)
    (x : Place k K) (hx : L x = basisLattice b x) {η : Ω[K⁄k]} (hη : η ≠ 0)
    (hreg : ∀ f : K, f • η ∈ regularForms x ↔ f ∈ x.ring)
    (b' : Basis ι' K (V ⊗[K] Ω[K⁄k])) (e : ι' ≃ ι) (hb' : ∀ i, b' i = b (e i) ⊗ₜ η) :
    formLattice L x = basisLattice b' x := by
  refine le_antisymm (Submodule.span_le.2 ?_) (basisLattice_le b' x ?_ fun i => ?_)
  · rintro _ ⟨v, hv, ω, hω, rfl⟩
    obtain ⟨f, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
    rw [← b.sum_repr v, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun i _ => ?_
    rw [TensorProduct.smul_tmul, smul_smul, TensorProduct.tmul_smul, ← e.apply_symm_apply i,
      ← hb']
    exact smul_mem_basisLattice b'
      (mul_mem (mem_basisLattice.1 (hx ▸ hv) _) ((hreg f).1 hω)) (self_mem_basisLattice b' x _)
  · intro f hf w hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hv, ω, hω, rfl⟩ := hw
      exact Submodule.subset_span
        ⟨v, hv, f • ω, smul_mem_regularForms hf hω, by rw [TensorProduct.tmul_smul]⟩
    | zero => simp
    | add u w _ _ hu hw => rw [smul_add]; exact add_mem hu hw
    | smul c w _ hw => rw [smul_comm]; exact Submodule.smul_mem _ c hw
  · rw [hb']
    refine Submodule.subset_span ⟨_, hx ▸ self_mem_basisLattice b x _, η, ?_, rfl⟩
    rw [← one_smul K η]
    exact (hreg 1).2 (one_mem x.ring)

/-- **The forms with values in a lattice family are a lattice family.** -/
theorem isLatticeFamily_formLattice (hL : IsLatticeFamily L) :
    IsLatticeFamily (formLattice L) := by
  refine ⟨fun x => ?_, ?_⟩
  · obtain ⟨b, hb⟩ := hL.exists_basis x
    obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
    have hη := D_ne_zero_of_ord_eq_one x hπ
    obtain ⟨b', e, he⟩ := exists_formBasis b hη
    exact ⟨b',
      formLattice_eq_basisLattice b x hb hη (smul_D_mem_regularForms_iff x hπ) b' e he⟩
  · obtain ⟨b, hb⟩ := hL.exists_generic
    obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
    obtain ⟨x₀, -⟩ := exists_notMem_ring (K := K) ht
    obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x₀
    have hη := D_ne_zero_of_ord_eq_one x₀ hπ
    obtain ⟨b', e, he⟩ := exists_formBasis b hη
    refine ⟨b', (hb.union (finite_setOf_formOrder_ne_zero (D k K π))).subset fun x hx => ?_⟩
    by_contra h
    simp only [Set.mem_union, Set.mem_ofPred_eq, not_or, not_not] at h
    refine hx (formLattice_eq_basisLattice b x h.1 hη (fun f => ?_) b' e he)
    rw [smul_mem_regularForms_iff x hη, h.2, neg_zero, ordGE_zero, mem_regular]

omit [Module k V] [IsScalarTower k K V] in
/-- Every map from the forms with values in `V` to the forms is a twisted functional. -/
theorem exists_twistFunctional_eq (φ : V ⊗[K] Ω[K⁄k] →ₗ[K] Ω[K⁄k]) :
    ∃ s : V →ₗ[K] K, twistFunctional s = φ := by
  obtain ⟨t, ht⟩ := exists_transcendental (k := k) (K := K)
  obtain ⟨x₀, -⟩ := exists_notMem_ring (K := K) ht
  obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x₀
  have hη := D_ne_zero_of_ord_eq_one x₀ hπ
  choose f hf using fun v : V => exists_smul_eq_of_ne_zero hη (φ (v ⊗ₜ D k K π))
  refine ⟨{ toFun := f, map_add' := fun v w => ?_, map_smul' := fun c v => ?_ },
    TensorProduct.ext' fun v ω => ?_⟩
  · exact smul_left_injective K hη
      (by simp only [add_smul, hf, TensorProduct.add_tmul, map_add])
  · exact smul_left_injective K hη (by
      simp only [RingHom.id_apply, smul_eq_mul, mul_smul, hf, ← TensorProduct.smul_tmul', map_smul])
  · obtain ⟨g, rfl⟩ := exists_smul_eq_of_ne_zero hη ω
    rw [twistFunctional_tmul, TensorProduct.tmul_smul, map_smul, ← hf v]
    exact smul_comm _ g _

omit [CharZero k] in
/-- A twisted functional is regular on the forms with values in a family exactly when the
functional is regular on the family. -/
theorem twistFunctional_mem_dualForms_iff (s : V →ₗ[K] K) :
    twistFunctional s ∈ dualForms (formLattice L) ↔ ∀ x, ∀ v ∈ L x, s v ∈ regular x := by
  refine ⟨fun h x v hv => ?_, fun h x w hw => ?_⟩
  · obtain ⟨π, -, hπ⟩ := exists_ord_eq_one x
    refine mem_regular.2 ((smul_D_mem_regularForms_iff x hπ _).1 ?_)
    rw [← twistFunctional_tmul (k := k)]
    exact h x _ (Submodule.subset_span
      ⟨v, hv, _, D_mem_regularForms (mem_ring_of_ord_nonneg x (by omega)), rfl⟩)
  · induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨v, hv, ω, hω, rfl⟩ := hw
      rw [twistFunctional_tmul]
      exact smul_mem_regularForms (mem_regular.1 (h x v hv)) hω
    | zero => simp
    | add u w _ _ hu hw => rw [map_add]; exact add_mem hu hw
    | smul c w _ hw => rw [LinearMap.map_smul_of_tower]; exact Submodule.smul_mem _ c hw

end SatakeTheory.RankOne.CurveField
