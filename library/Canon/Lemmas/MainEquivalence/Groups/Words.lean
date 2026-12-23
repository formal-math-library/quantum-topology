import Canon.Lemmas.ClassicalLanglands.ReductiveGroup.Isomorphism.Coefficient

/-!
# Homomorphisms of groups from matrix coefficients

Let `v` be a family of tangent vectors at the unit that generates the Lie algebra of a connected
group, and `v'` a family with the same indices for another group.  If every function on the second
group has a partner on the first with the same iterated derivatives along words, the partners are
a homomorphism from the first group to the second one.

## Main result

* `MainEquivalence.exists_bialgHom_of_forall_exists`
-/

noncomputable section

open Coalgebra HopfAlgebra TensorProduct WithConv Set

namespace MainEquivalence

variable {k : Type*} [Field k] [CharZero k] [IsAlgClosed k] {H H' : Type*} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [CommRing H']
  [HopfAlgebra k H'] {S : Type*} (v : S → PointDerivation k H) (v' : S → PointDerivation k H')

/-- **Homomorphisms from matrix coefficients.**  If each function on the second group has a partner
on the first one with the same derivatives along words, the partners are the functions along a
homomorphism. -/
theorem exists_bialgHom_of_forall_exists
    (hv : LieSubalgebra.lieSpan k (PointDerivation k H) (range v) = ⊤)
    (h : ∀ a' : H', ∃ a : H, ∀ w,
      (wordDistribution v w).ofConv a = (wordDistribution v' w).ofConv a') :
    ∃ Φ : H' →ₐc[k] H, ∀ w a',
      (wordDistribution v w).ofConv (Φ a') = (wordDistribution v' w).ofConv a' := by
  choose φ₀ hφ₀ using h
  let φ : H' →ₗ[k] H :=
    { toFun := φ₀
      map_add' := fun x y ↦ eq_of_forall_wordDistribution v hv fun a ↦ by
        simp only [map_add, hφ₀]
      map_smul' := fun r x ↦ eq_of_forall_wordDistribution v hv fun a ↦ by
        simp only [map_smul, hφ₀, RingHom.id_apply] }
  have hφ : ∀ a x, (wordDistribution v a).ofConv (φ x) = (wordDistribution v' a).ofConv x :=
    fun a x ↦ hφ₀ x a
  have hcounit : ∀ x, counit (R := k) (φ x) = counit (R := k) x := fun x ↦ by
    rw [← wordDistribution_one_apply v, hφ, wordDistribution_one_apply]
  have hT : ∀ a x, formTranslate k H (wordDistribution v a) (φ x) =
      φ (formTranslate k H' (wordDistribution v' a) x) := fun a x ↦
    eq_of_forall_wordDistribution v hv fun b ↦ by
      rw [apply_formTranslate, hφ, apply_formTranslate, ← map_mul, ← map_mul, hφ]
  have hone : φ 1 = 1 := by
    refine eq_of_forall_wordDistribution v hv fun a ↦ ?_
    rw [hφ]
    induction a using FreeAlgebra.induction with
    | grade0 r => simp
    | grade1 s => simp [PointDerivation.toForm_one]
    | mul a b ha hb =>
      rw [wordDistribution_mul_apply, wordDistribution_mul_apply, Bialgebra.comul_one,
        Bialgebra.comul_one]
      simp [Algebra.TensorProduct.one_def, ha, hb]
    | add a b ha hb => simp only [map_add, WithConv.ofConv_add, LinearMap.add_apply, ha, hb]
  have hmul : ∀ x y, φ (x * y) = φ x * φ y := by
    let Z : Submodule k H :=
      Submodule.span k (range fun p : H' × H' ↦ φ (p.1 * p.2) - φ p.1 * φ p.2)
    have hmem : ∀ x y, φ (x * y) - φ x * φ y ∈ Z := fun x y ↦ Submodule.subset_span ⟨(x, y), rfl⟩
    have hs : ∀ a, ∀ z ∈ Z, formTranslate k H (wordDistribution v a) z ∈ Z := by
      intro a
      induction a using FreeAlgebra.induction with
      | grade0 r =>
        intro z hz
        rw [AlgHom.commutes, AlgHom.commutes, Module.algebraMap_end_apply]
        exact Z.smul_mem r hz
      | grade1 s =>
        intro z hz
        induction hz using Submodule.span_induction with
        | mem z hz =>
          obtain ⟨⟨x, y⟩, rfl⟩ := hz
          have hd : ∀ t, invariantDerivation k H (v s) (φ t) =
              φ (invariantDerivation k H' (v' s) t) := fun t ↦ by
            simpa [invariantDerivation_apply] using hT (FreeAlgebra.ι k s) t
          rw [wordDistribution_ι, ← invariantDerivation_apply]
          simp only [map_sub, hd, Derivation.leibniz, smul_eq_mul, map_add]
          convert add_mem (hmem x (invariantDerivation k H' (v' s) y))
            (hmem y (invariantDerivation k H' (v' s) x)) using 1
          ring
        | zero => rw [map_zero]; exact zero_mem _
        | add x y _ _ hx hy => rw [map_add]; exact add_mem hx hy
        | smul c x _ hx => rw [map_smul]; exact Z.smul_mem c hx
      | mul a b ha hb =>
        intro z hz
        rw [map_mul, map_mul, Module.End.mul_apply]
        exact ha _ (hb z hz)
      | add a b ha hb =>
        intro z hz
        rw [map_add, map_add, LinearMap.add_apply]
        exact add_mem (ha z hz) (hb z hz)
    have hε : Z ≤ LinearMap.ker (counit (R := k) (A := H)) := by
      refine Submodule.span_le.2 ?_
      rintro _ ⟨⟨x, y⟩, rfl⟩
      simp [hcounit]
    intro x y
    refine sub_eq_zero.1 (eq_zero_of_forall_wordDistribution v hv fun a ↦ ?_)
    rw [← counit_formTranslate]
    exact LinearMap.mem_ker.1 (hε (hs a _ (hmem x y)))
  let e : H' →ₐ[k] H := AlgHom.ofLinearMap φ hone hmul
  refine ⟨BialgHom.ofAlgHom e (AlgHom.ext hcounit) (AlgHom.ext fun x ↦ ?_), hφ⟩
  refine sub_eq_zero.1 (eq_zero_of_forall_wordDistribution_tensor v hv fun a b ↦ ?_)
  change LinearMap.mul' k k (TensorProduct.map (wordDistribution v a).ofConv
    (wordDistribution v b).ofConv
      (TensorProduct.map φ φ (comul x) - comul (φ x))) = 0
  have ha : (wordDistribution v a).ofConv ∘ₗ φ = (wordDistribution v' a).ofConv :=
    LinearMap.ext (hφ a)
  have hb : (wordDistribution v b).ofConv ∘ₗ φ = (wordDistribution v' b).ofConv :=
    LinearMap.ext (hφ b)
  rw [map_sub, map_sub, TensorProduct.map_map, ha, hb, ← wordDistribution_mul_apply,
    ← wordDistribution_mul_apply, hφ, sub_self]

end MainEquivalence
