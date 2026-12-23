import Canon.Lemmas.TensorCat.CentralizerNondegenerate
import Canon.Lemmas.TensorCat.GlobalDimSpherical
import Canon.Lemmas.TensorCat.InvertibleIso
import Canon.Lemmas.TensorCat.MugerCenterSimple

/-!
# Dimensions of a fusion subcategory and of its centralizer

In a braided fusion category `M` with trivial Müger centre over an algebraically closed field of
characteristic zero, the sums of the squared norms of the simple objects of a fusion subcategory
`D` and of its centralizer have product `dim M`
(`TensorCat.sum_squaredNorm_mul_sum_centralizer`), and the sum over a non-empty set of simple
objects is not zero (`TensorCat.sum_squaredNorm_ne_zero`).  No pivotal structure is assumed.
-/

universe w v u

namespace TensorCat

open CategoryTheory MonoidalCategory CategoryTheory.Semisimple

variable (k : Type w) [Field k] [IsAlgClosed k] {M : Type u} [Category.{v} M] [Preadditive M]
  [Linear k M] [MonoidalCategory M] [RightRigidCategory M] [IsFusion k M]

/-- An invertible simple object has squared norm `1`. -/
theorem squaredNorm_out_eq_one_of_isInvertible {a : SimpleClass M} (ha : IsInvertible a.out) :
    squaredNorm k a.out = 1 := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  obtain ⟨ψ⟩ := nonempty_iso_rightDual_rightDual k a.out
  rw [squaredNorm_eq_squaredNormOf k a.out ψ, squaredNormOf_eq]
  exact endScalar_quantumTrace_mul_eq_one_of_isInvertible k ha ψ

variable [CharZero k]

/-- The sum of the squared norms over a non-empty set of simple objects is not zero. -/
theorem sum_squaredNorm_ne_zero (S : Finset (SimpleClass M)) (hS : S.Nonempty) :
    ∑ a ∈ S, squaredNorm k a.out ≠ 0 := by
  classical
  have hfin : Finite (SimpleClass M) := SimpleClass.finite_of_isFiniteAbelian k M
  let _ : Fintype (SimpleClass M) := Fintype.ofFinite _
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  obtain ⟨q, d, hN⟩ := SphericalCover.exists_isNormalizedFrame_out k (C := M)
  let _ : ∀ a : SimpleClass M, ExactPairing (a.outᘁ : M) a.out := q
  have hsq : ∀ a, squaredNorm k a.out = d a ^ 2 := fun a => by
    rw [squaredNorm_eq_mul_of_exactPairing k a.out (a.outᘁ : M) (hN.leftTrace_id a)
      (hN.rightTrace_id a), sq]
  simp only [hsq]
  exact hN.sum_sq_ne_zero (SphericalCover.nonempty_decomp_out k) S hS

omit [CharZero k] in
open Classical in
/-- **Dimensions of a subcategory and of its centralizer.**  In a braided fusion category `M`
with trivial Müger centre, for a fusion subcategory `D`, the product of the sums of the squared
norms of the simple objects in `D` and of those centralizing `D` is the global dimension of
`M`. -/
theorem sum_squaredNorm_mul_sum_centralizer [BraidedCategory M] [Fintype (SimpleClass M)]
    (hM : HasTrivialMugerCenter M) (D : ObjectProperty M) [IsThickMonoidal D] :
    (∑ a ∈ Finset.univ.filter (fun a : SimpleClass M => D a.out), squaredNorm k a.out) *
        ∑ a ∈ Finset.univ.filter (fun a : SimpleClass M => centralizer D a.out),
          squaredNorm k a.out =
      globalDim k M := by
  have := IsMultitensor.monoidalPreadditiveB (k := k) (C := M)
  have := IsMultitensor.monoidalLinear (k := k) (C := M)
  have := IsLocallyFinite.hasFiniteBiproducts k M
  let _ := IsLocallyFinite.toAbelian k M
  obtain ⟨q, d, hN⟩ := SphericalCover.exists_isNormalizedFrame_out k (C := M)
  let X : SimpleClass M → M := fun a => a.out
  let Y : SimpleClass M → M := fun a => (a.outᘁ : M)
  let _ : ∀ a, ExactPairing (Y a) (X a) := q
  have hsq : ∀ a, squaredNorm k a.out = d a ^ 2 := fun a => by
    rw [squaredNorm_eq_mul_of_exactPairing k a.out (Y a) (hN.leftTrace_id a)
      (hN.rightTrace_id a), sq]
  obtain ⟨dual, hdual'⟩ := SimpleClass.exists_dual_of_split k
    (IsLocallyFinite.exists_eq_smul_id_of_simple k (C := M)) Y
  have hdual : ∀ i, Nonempty (Y i ≅ X (dual i)) := fun i => ⟨(hdual' i).some.symm⟩
  have h1s : Simple (𝟙_ M) := IsFusion.simple_unit k M
  let one : SimpleClass M := SimpleClass.mk (h := h1s) (𝟙_ M)
  obtain ⟨e1⟩ : Nonempty (X one ≅ 𝟙_ M) := SimpleClass.nonempty_out_mk_iso (𝟙_ M)
  have h1 : d one ^ 2 = 1 := by
    rw [← hsq]
    exact squaredNorm_out_eq_one_of_isInvertible k (IsInvertible.unit.of_iso e1.symm)
  have key := hN.dimSq_mul_dimSq_centralizer one e1 dual hdual
    (Finset.univ.filter fun a => D a.out) Finset.univ
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, IsThickMonoidal.prop_of_iso D e1.symm D.prop_unit⟩)
    (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, IsThickMonoidal.prop_of_iso D
      (hdual i).some (IsThickMonoidal.prop_rightDual k D (Finset.mem_filter.1 hi).2)⟩)
    (fun y hy z hz => by
      obtain ⟨D'⟩ := nonempty_decomposition_out k (y.out ⊗ z.out)
      exact ⟨D', fun j => Finset.mem_filter.2 ⟨Finset.mem_univ _,
        D.prop_of_retract ⟨D'.ι j, D'.π j, D'.ι_π j⟩
          (D.prop_tensor (Finset.mem_filter.1 hy).2 (Finset.mem_filter.1 hz).2)⟩⟩)
    (Finset.mem_univ _) (fun i _ => Finset.mem_univ _)
    (fun y _ z _ => ⟨(nonempty_decomposition_out k (y.out ⊗ z.out)).some,
      fun j => Finset.mem_univ _⟩)
    (Finset.univ.filter fun a => centralizer D a.out) {one} (fun w => ?_) (fun w => ?_)
  · rw [globalDim_eq_finsum, finsum_eq_sum_of_fintype]
    simp only [hsq]
    rw [key, Finset.sum_singleton, h1, mul_one]
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    rw [centralizer_iff_forall_simpleClass k D]
  · rw [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _,
        IsThickMonoidal.prop_of_iso D e1.symm D.prop_unit⟩,
        fun i _ => (centralize_unit_left (X i)).of_iso_left e1.symm⟩
    · rintro ⟨-, hw⟩
      obtain ⟨e⟩ := (hasTrivialMugerCenter_iff_forall_simple k).1 hM w.out inferInstance
        fun V _ => (centralizer_iff_forall_simpleClass k (⊤ : ObjectProperty M) _).2
          (fun a _ => hw a (Finset.mem_univ a)) V trivial
      rw [← SimpleClass.mk_out w]
      exact (SimpleClass.mk_eq_mk_iff _ _).2 ⟨e⟩

end TensorCat
