import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.RingTheory.LocalProperties.Reduced
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus

/-!
# Linear maps of constant fibre rank over a reduced ring

A finite module over a reduced local ring whose fibres all have the same dimension is free.
Hence a map `d` of finite projective modules over a reduced ring whose kernels over the fields
over the ring all have the same dimension has a generalised inverse `G`, `d G d = d`, and the
kernels over all rings over it come from the kernel of `d`. For the map computing the sections of
a flat family this is Grauert's theorem in degree zero.

## Main results

* `Module.free_of_forall_finrank_field_eq`.
* `LinearMap.exists_comp_comp_eq_of_finrank_ker_eq`, `LinearMap.finrank_ker_baseChange_eq`.
* `LinearMap.exists_baseChange_subtype_eq_of_comp_comp_eq`.
-/

open TensorProduct

universe u v

namespace Module

/-- A finite module over a reduced local ring whose fibres over all fields have one dimension is
free. -/
theorem free_of_forall_finrank_field_eq {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R]
    [IsReduced R] [AddCommGroup M] [Module R M] [Module.Finite R M] (n : ℕ)
    (h : ∀ (K : Type u) [Field K] [Algebra R K], finrank K (K ⊗[R] M) = n) : Free R M := by
  let b := finBasisOfFinrankEq _ _ (h (IsLocalRing.ResidueField R))
  choose v hv using fun i ↦ TensorProduct.mk_surjective R M (IsLocalRing.ResidueField R)
    Ideal.Quotient.mk_surjective (b i)
  have hspan := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  let ψ : (Fin n → R) →ₗ[R] M := Fintype.linearCombination R v
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  suffices hinj : Function.Injective ψ from Free.of_equiv (LinearEquiv.ofBijective ψ ⟨hinj, hsurj⟩)
  refine (injective_iff_map_eq_zero ψ).2 fun z hz ↦ funext fun i ↦ ?_
  refine IsNilpotent.eq_zero (R := R) ?_
  rw [nilpotent_iff_mem_prime]
  intro q hq
  let K := q.ResidueField
  have hsurjK : Function.Surjective (ψ.baseChange K) := LinearMap.lTensor_surjective K hsurj
  have hinjK : Function.Injective (ψ.baseChange K) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (by rw [finrank_baseChange, finrank_fin_fun, h K])).2 hsurjK
  have h0 : (1 : K) ⊗ₜ[R] z = 0 := hinjK (by
    rw [LinearMap.baseChange_tmul, hz, tmul_zero, map_zero])
  have h1 := congrArg (fun w ↦ TensorProduct.piScalarRight R K K (Fin n) w i) h0
  simpa [Algebra.smul_def, Ideal.algebraMap_residueField_eq_zero, K] using h1

/-- A finite module over a local ring has no fibre of larger dimension than the closed one. -/
theorem finrank_baseChange_le_residueField {R : Type u} {M : Type v} [CommRing R] [IsLocalRing R]
    [AddCommGroup M] [Module R M] [Module.Finite R M] (K : Type u) [Field K] [Algebra R K] :
    finrank K (K ⊗[R] M) ≤
      finrank (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M) := by
  let b := Module.finBasis (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField R ⊗[R] M)
  choose v hv using fun i ↦ TensorProduct.mk_surjective R M (IsLocalRing.ResidueField R)
    Ideal.Quotient.mk_surjective (b i)
  have hspan := IsLocalRing.span_eq_top_of_tmul_eq_basis v b hv
  let ψ := Fintype.linearCombination R v
  have hsurj : Function.Surjective ψ := by
    rw [← LinearMap.range_eq_top, Fintype.range_linearCombination, hspan]
  have hK : Function.Surjective (ψ.baseChange K) := LinearMap.lTensor_surjective K hsurj
  refine ((ψ.baseChange K).finrank_le_finrank_of_surjective hK).trans_eq ?_
  rw [finrank_baseChange, finrank_fin_fun]

end Module

namespace LinearMap

variable {A : Type u} [CommRing A] {M N : Type u} [AddCommGroup M] [Module A M] [AddCommGroup N]
  [Module A N]

/-- The dimension of a cokernel after a change to a field. -/
theorem finrank_baseChange_coker_add (d : M →ₗ[A] N) (K : Type u) [Field K] [Algebra A K]
    [Module.Finite A M] [Module.Finite A N] :
    Module.finrank K (K ⊗[A] (N ⧸ LinearMap.range d)) + Module.finrank K (K ⊗[A] M) =
      Module.finrank K (K ⊗[A] N) + Module.finrank K (LinearMap.ker (d.baseChange K)) := by
  let q := (LinearMap.range d).mkQ
  have hex : Function.Exact (d.baseChange K) (q.baseChange K) :=
    lTensor_exact K (LinearMap.exact_map_mkQ_range d) (Submodule.mkQ_surjective _)
  have hq : Function.Surjective (q.baseChange K) :=
    LinearMap.lTensor_surjective K (Submodule.mkQ_surjective _)
  have h1 := (q.baseChange K).finrank_range_add_finrank_ker
  have h2 := (d.baseChange K).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.2 hq, finrank_top, LinearMap.exact_iff.1 hex] at h1
  omega

/-- A map of finite projective modules over a reduced ring with kernels of one dimension over all
fields has a generalised inverse. -/
theorem exists_comp_comp_eq_of_finrank_ker_eq [IsReduced A] (d : M →ₗ[A] N) [Module.Finite A M]
    [Module.Projective A M] [Module.Finite A N] [Module.Projective A N] (n : ℕ)
    (h : ∀ (K : Type u) [Field K] [Algebra A K],
      Module.finrank K (LinearMap.ker (d.baseChange K)) = n) :
    ∃ G : N →ₗ[A] M, d ∘ₗ G ∘ₗ d = d := by
  have : Module.FinitePresentation A N := Module.finitePresentation_of_projective A N
  have : Module.FinitePresentation A (N ⧸ LinearMap.range d) :=
    Module.finitePresentation_of_surjective _ (Submodule.mkQ_surjective _)
      (by rw [Submodule.ker_mkQ]; exact Module.Finite.iff_fg.1 inferInstance)
  have hC : Module.Projective A (N ⧸ LinearMap.range d) := by
    refine Module.freeLocus_eq_univ_iff.1 (Set.eq_univ_iff_forall.2 fun p ↦ ?_)
    let R := Localization.AtPrime p.asIdeal
    rw [Module.mem_freeLocus_iff_tensor p R]
    have hM : Module.Free R (R ⊗[A] M) := Module.free_of_flat_of_isLocalRing
    have hN : Module.Free R (R ⊗[A] N) := Module.free_of_flat_of_isLocalRing
    refine Module.free_of_forall_finrank_field_eq
      (Module.finrank R (R ⊗[A] N) + n - Module.finrank R (R ⊗[A] M)) fun K _ _ ↦ ?_
    let := Algebra.compHom K (algebraMap A R)
    have : IsScalarTower A R K := .of_algebraMap_eq fun _ ↦ rfl
    have e := fun (P : Type u) [AddCommGroup P] [Module A P] ↦
      (AlgebraTensorModule.cancelBaseChange A R K K P).finrank_eq
    rw [e (N ⧸ LinearMap.range d)]
    have hh := d.finrank_baseChange_coker_add K
    have eM : Module.finrank K (K ⊗[A] M) = Module.finrank R (R ⊗[A] M) :=
      (e M).symm.trans Module.finrank_baseChange
    have eN : Module.finrank K (K ⊗[A] N) = Module.finrank R (R ⊗[A] N) :=
      (e N).symm.trans Module.finrank_baseChange
    rw [h K, eM, eN] at hh
    omega
  obtain ⟨s, hs⟩ := Module.projective_lifting_property (LinearMap.range d).mkQ LinearMap.id
    (Submodule.mkQ_surjective _)
  let π : N →ₗ[A] LinearMap.range d := (LinearMap.id - s ∘ₗ (LinearMap.range d).mkQ).codRestrict _
    fun y ↦ by
      rw [← Submodule.Quotient.mk_eq_zero (p := LinearMap.range d)]
      have := LinearMap.congr_fun hs (Submodule.Quotient.mk y)
      simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply] at this
      simp [this]
  have hπ : ∀ x, (π (d x) : N) = d x := fun x ↦ by
    simp [π, (Submodule.Quotient.mk_eq_zero (LinearMap.range d)).2 ⟨x, rfl⟩]
  have : Module.Projective A (LinearMap.range d) :=
    Module.Projective.of_split (LinearMap.range d).subtype π (LinearMap.ext fun y ↦ by
      obtain ⟨y, x, rfl⟩ := y
      exact Subtype.ext (hπ x))
  obtain ⟨t, ht⟩ := Module.projective_lifting_property d.rangeRestrict LinearMap.id
    d.surjective_rangeRestrict
  refine ⟨t ∘ₗ π, LinearMap.ext fun x ↦ ?_⟩
  exact (congrArg Subtype.val (LinearMap.congr_fun ht (π (d x)))).trans (hπ x)

/-- If the kernels over all fields have at least a given dimension, with equality over the fields
which are quotients of the ring, equality holds over all fields. -/
theorem finrank_ker_baseChange_eq (d : M →ₗ[A] N) [Module.Finite A M] [Module.Projective A M]
    [Module.Finite A N] [Module.Projective A N] {n : ℕ}
    (hle : ∀ (K : Type u) [Field K] [Algebra A K],
      n ≤ Module.finrank K (LinearMap.ker (d.baseChange K)))
    (hmax : ∀ (K : Type u) [Field K] [Algebra A K], Function.Surjective (algebraMap A K) →
      Module.finrank K (LinearMap.ker (d.baseChange K)) = n)
    (K : Type u) [Field K] [Algebra A K] :
    Module.finrank K (LinearMap.ker (d.baseChange K)) = n := by
  obtain ⟨m, hm, hle'⟩ := Ideal.exists_le_maximal (RingHom.ker (algebraMap A K))
    (RingHom.ker_ne_top _)
  let R := Localization.AtPrime m
  have hunit : ∀ y : m.primeCompl, IsUnit (algebraMap A K y) := fun y ↦
    isUnit_iff_ne_zero.2 fun h ↦ y.2 (hle' h)
  let := (IsLocalization.lift (S := R) hunit).toAlgebra
  have : IsScalarTower A R K :=
    .of_algebraMap_eq fun a ↦ (IsLocalization.lift_eq (S := R) hunit a).symm
  have hM : Module.Free R (R ⊗[A] M) := Module.free_of_flat_of_isLocalRing
  have hN : Module.Free R (R ⊗[A] N) := Module.free_of_flat_of_isLocalRing
  have e := fun (F : Type u) [Field F] [Algebra A F] [Algebra R F] [IsScalarTower A R F]
      (P : Type u) [AddCommGroup P] [Module A P] ↦
    (AlgebraTensorModule.cancelBaseChange A R F F P).finrank_eq
  have hC := Module.finrank_baseChange_le_residueField (R := R)
    (M := R ⊗[A] (N ⧸ LinearMap.range d)) K
  rw [e K (N ⧸ LinearMap.range d),
    e (IsLocalRing.ResidueField R) (N ⧸ LinearMap.range d)] at hC
  have h1 := d.finrank_baseChange_coker_add K
  have h2 := d.finrank_baseChange_coker_add (IsLocalRing.ResidueField R)
  rw [hmax (IsLocalRing.ResidueField R) m.algebraMap_residueField_surjective] at h2
  have eM := fun (F : Type u) [Field F] [Algebra A F] [Algebra R F] [IsScalarTower A R F] ↦
    (e F M).symm.trans Module.finrank_baseChange
  have eN := fun (F : Type u) [Field F] [Algebra A F] [Algebra R F] [IsScalarTower A R F] ↦
    (e F N).symm.trans Module.finrank_baseChange
  rw [eM K, eN K] at h1
  rw [eM (IsLocalRing.ResidueField R), eN (IsLocalRing.ResidueField R)] at h2
  have := hle K
  omega

/-- With a generalised inverse, the kernels after every change of base come from the kernel. -/
theorem exists_baseChange_subtype_eq_of_comp_comp_eq (d : M →ₗ[A] N) {G : N →ₗ[A] M}
    (hG : d ∘ₗ G ∘ₗ d = d) (S : Type u) [CommRing S] [Algebra A S] {y : S ⊗[A] M}
    (hy : d.baseChange S y = 0) :
    ∃ x : S ⊗[A] LinearMap.ker d, (LinearMap.ker d).subtype.baseChange S x = y := by
  let P : M →ₗ[A] LinearMap.ker d := (LinearMap.id - G ∘ₗ d).codRestrict _ fun m ↦ by
    simpa [sub_eq_zero] using (LinearMap.congr_fun hG m).symm
  refine ⟨P.baseChange S y, ?_⟩
  rw [← LinearMap.comp_apply, ← LinearMap.baseChange_comp]
  have : (LinearMap.ker d).subtype ∘ₗ P = LinearMap.id - G ∘ₗ d := LinearMap.ext fun m ↦ rfl
  rw [this, LinearMap.baseChange_sub, LinearMap.baseChange_id, LinearMap.sub_apply,
    LinearMap.baseChange_comp, LinearMap.comp_apply, hy, map_zero, sub_zero, LinearMap.id_apply]

end LinearMap
