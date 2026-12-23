import Canon.Other.Proofs.Category.Frobenius.Symmetric
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Projective

/-!
# Basic facts on Frobenius triples and separable algebras

* The copairing of a Frobenius triple reproduces every element, so the algebra is finitely
  generated and projective, and the pairing of the counit is perfect.
* A functional with bijective pairing on a finitely generated projective algebra is the counit of
  exactly one Frobenius triple.
* A separable algebra that is projective as a module is finitely generated.
-/

open scoped TensorProduct
open TensorProduct

namespace Canon

variable {k A : Type*} [CommRing k] [Ring A] [Algebra k A]

@[simp]
theorem tracePairing_apply (l : A →ₗ[k] k) (x y : A) : tracePairing l x y = l (x * y) :=
  rfl

theorem isCentralTensor_sum_iff {ι : Type*} (s : Finset ι) (a b : ι → A) :
    IsCentralTensor k (∑ i ∈ s, a i ⊗ₜ[k] b i) ↔
      ∀ w : A, ∑ i ∈ s, (w * a i) ⊗ₜ[k] b i = ∑ i ∈ s, a i ⊗ₜ[k] (b i * w) := by
  simp [IsCentralTensor, Finset.mul_sum, Finset.sum_mul]

/-- Applies a bilinear map to the two sides of the centrality equation of a tensor. -/
theorem IsCentralTensor.sum_apply {M ι : Type*} [AddCommMonoid M] [Module k M] {s : Finset ι}
    {a b : ι → A} (h : IsCentralTensor k (∑ i ∈ s, a i ⊗ₜ[k] b i)) (g : A →ₗ[k] A →ₗ[k] M)
    (w : A) : ∑ i ∈ s, g (w * a i) (b i) = ∑ i ∈ s, g (a i) (b i * w) := by
  simpa using congrArg (TensorProduct.lift g) ((isCentralTensor_sum_iff s a b).mp h w)

namespace FrobeniusTriple

variable (F : FrobeniusTriple k A) {ι : Type*} {s : Finset ι} {a b : ι → A}

theorem sum_counit_left (hF : F.copairing = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    ∑ i ∈ s, F.counit (a i) • b i = 1 := by
  simpa [hF] using F.counit_left

theorem sum_counit_right (hF : F.copairing = ∑ i ∈ s, a i ⊗ₜ[k] b i) :
    ∑ i ∈ s, F.counit (b i) • a i = 1 := by
  simpa [hF] using F.counit_right

/-- The copairing is inverse to the pairing, in its first factor. -/
theorem sum_counit_mul_smul (hF : F.copairing = ∑ i ∈ s, a i ⊗ₜ[k] b i) (z : A) :
    ∑ i ∈ s, F.counit (b i * z) • a i = z := by
  have h := (hF ▸ F.central).sum_apply
    ((LinearMap.lsmul k A ∘ₗ F.counit).flip) z
  simp only [LinearMap.flip_apply, LinearMap.comp_apply, LinearMap.lsmul_apply] at h
  rw [← h]
  simp_rw [← mul_smul_comm]
  rw [← Finset.mul_sum, F.sum_counit_right hF, mul_one]

/-- The copairing is inverse to the pairing, in its second factor. -/
theorem sum_counit_mul_smul' (hF : F.copairing = ∑ i ∈ s, a i ⊗ₜ[k] b i) (z : A) :
    ∑ i ∈ s, F.counit (z * a i) • b i = z := by
  have h := (hF ▸ F.central).sum_apply (LinearMap.lsmul k A ∘ₗ F.counit) z
  simp only [LinearMap.comp_apply, LinearMap.lsmul_apply] at h
  rw [h]
  simp_rw [← smul_mul_assoc]
  rw [← Finset.sum_mul, F.sum_counit_left hF, one_mul]

theorem module_finite (F : FrobeniusTriple k A) : Module.Finite k A := by
  classical
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
  refine ⟨⟨S.image Prod.fst, eq_top_iff.mpr fun z _ => ?_⟩⟩
  rw [← F.sum_counit_mul_smul hS z]
  exact Submodule.sum_mem _ fun i hi =>
    Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))

theorem module_projective (F : FrobeniusTriple k A) : Module.Projective k A := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
  refine Module.Projective.of_split
    (LinearMap.pi fun i : S => F.counit ∘ₗ LinearMap.mulLeft k (i : A × A).2)
    (Fintype.linearCombination k fun i : S => (i : A × A).1) (LinearMap.ext fun z => ?_)
  simp only [LinearMap.comp_apply, Fintype.linearCombination_apply, LinearMap.pi_apply,
    LinearMap.mulLeft_apply, LinearMap.id_apply]
  rw [Finset.sum_coe_sort S fun i => F.counit (i.2 * z) • i.1]
  exact F.sum_counit_mul_smul hS z

theorem bijective_tracePairing (F : FrobeniusTriple k A) :
    Function.Bijective (tracePairing F.counit) := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
  refine ⟨(injective_iff_map_eq_zero _).mpr fun x hx => ?_,
    fun f => ⟨∑ i ∈ S, f i.1 • i.2, LinearMap.ext fun w => ?_⟩⟩
  · have hx' : ∀ w, F.counit (x * w) = 0 := fun w => by
      simpa using LinearMap.congr_fun hx w
    simpa [hx'] using (F.sum_counit_mul_smul' hS x).symm
  · have h : ∑ i ∈ S, F.counit (i.2 * w) * f i.1 = f w := by
      simpa using congrArg f (F.sum_counit_mul_smul hS w)
    rw [tracePairing_apply, Finset.sum_mul, map_sum, ← h]
    exact Finset.sum_congr rfl fun i _ => by rw [smul_mul_assoc, map_smul, smul_eq_mul, mul_comm]

theorem isPerfPair_tracePairing (F : FrobeniusTriple k A) (hF : F.IsSymmetric) :
    (tracePairing F.counit).IsPerfPair := by
  have h : (tracePairing F.counit).flip = tracePairing F.counit := by
    ext x y
    exact hF y x
  exact ⟨F.bijective_tracePairing, h.symm ▸ F.bijective_tracePairing⟩

/-- The copairing of a Frobenius triple is inverse to the pairing of its counit. -/
theorem isInverseCopairing (F : FrobeniusTriple k A) :
    IsInverseCopairing (tracePairing F.counit) F.copairing := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
  exact ⟨fun x => by simpa [hS] using F.sum_counit_mul_smul' hS x,
    fun x => by simpa [hS] using F.sum_counit_mul_smul hS x⟩

/-- The copairing of a symmetric Frobenius triple is bicentral. -/
theorem isBicentralTensor (F : FrobeniusTriple k A) (hF : F.IsSymmetric) :
    IsBicentralTensor k F.copairing := by
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
  intro w z
  have key : F.copairing * (z ⊗ₜ[k] (1 : A)) = ((1 : A) ⊗ₜ[k] z) * F.copairing := by
    simp only [hS, Finset.sum_mul, Finset.mul_sum, Algebra.TensorProduct.tmul_mul_tmul,
      one_mul, mul_one]
    calc ∑ i ∈ S, (i.1 * z) ⊗ₜ[k] i.2
        = ∑ i ∈ S, (∑ j ∈ S, F.counit (j.2 * (i.1 * z)) • j.1) ⊗ₜ[k] i.2 :=
          Finset.sum_congr rfl fun i _ => by rw [F.sum_counit_mul_smul hS]
      _ = ∑ j ∈ S, j.1 ⊗ₜ[k] ∑ i ∈ S, F.counit (z * j.2 * i.1) • i.2 := by
          simp only [sum_tmul, tmul_sum, smul_tmul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => by
            rw [← mul_assoc, hF, ← mul_assoc]
      _ = ∑ j ∈ S, j.1 ⊗ₜ[k] (z * j.2) :=
          Finset.sum_congr rfl fun j _ => by rw [F.sum_counit_mul_smul' hS]
  have hcomm : ((1 : A) ⊗ₜ[k] z) * (w ⊗ₜ[k] (1 : A)) = (w ⊗ₜ[k] (1 : A)) * (1 ⊗ₜ[k] z) := by
    simp
  rw [mul_assoc, key, ← mul_assoc, ← hcomm, mul_assoc, F.central w, ← mul_assoc]

/-- A Frobenius triple is determined by its counit. -/
theorem counit_injective :
    Function.Injective (fun F : FrobeniusTriple k A => F.counit) := by
  intro F G hFG
  obtain ⟨S, hS⟩ := TensorProduct.exists_finset F.copairing
  obtain ⟨T, hT⟩ := TensorProduct.exists_finset G.copairing
  have hl : F.counit = G.counit := hFG
  have he : F.copairing = G.copairing := by
    rw [hS, hT]
    calc ∑ i ∈ S, i.1 ⊗ₜ[k] i.2
        = ∑ i ∈ S, (∑ j ∈ T, G.counit (j.2 * i.1) • j.1) ⊗ₜ[k] i.2 :=
          Finset.sum_congr rfl fun i _ => by rw [G.sum_counit_mul_smul hT i.1]
      _ = ∑ j ∈ T, j.1 ⊗ₜ[k] ∑ i ∈ S, F.counit (j.2 * i.1) • i.2 := by
          simp only [sum_tmul, tmul_sum, smul_tmul, hl]
          exact Finset.sum_comm
      _ = ∑ j ∈ T, j.1 ⊗ₜ[k] j.2 :=
          Finset.sum_congr rfl fun j _ => by rw [F.sum_counit_mul_smul' hS j.2]
  cases F; cases G; congr

end FrobeniusTriple

/-- A functional with bijective pairing on a finitely generated projective algebra is the counit
of a Frobenius triple. -/
theorem exists_frobeniusTriple_of_bijective [Module.Finite k A] [Module.Projective k A]
    {l : A →ₗ[k] k} (hl : Function.Bijective (tracePairing l)) :
    ∃ F : FrobeniusTriple k A, F.counit = l := by
  obtain ⟨n, p, q, -, -, hpq⟩ := Module.Finite.exists_comp_eq_id_of_projective k A
  let φ : A ≃ₗ[k] (A →ₗ[k] k) := LinearEquiv.ofBijective (tracePairing l) hl
  set a : Fin n → A := fun i => p (Pi.single i 1) with ha
  let f : Fin n → A →ₗ[k] k := fun i => LinearMap.proj i ∘ₗ q
  set b : Fin n → A := fun i => φ.symm (f i) with hb
  have hdual : ∀ i z, l (b i * z) = q z i := fun i z =>
    LinearMap.congr_fun (φ.apply_symm_apply (f i)) z
  have hz : ∀ z, ∑ i, q z i • a i = z := fun z => by
    conv_rhs => rw [← LinearMap.id_apply (R := k) z, ← hpq, LinearMap.comp_apply,
      pi_eq_sum_univ' (q z), map_sum]
    simp [ha]
  have hinj : ∀ x y : A, (∀ z, l (x * z) = l (y * z)) → x = y := fun x y h =>
    hl.1 (LinearMap.ext h)
  have hbw : ∀ w j, ∑ i, q (w * a i) j • b i = b j * w := fun w j => hinj _ _ fun z => by
    rw [mul_assoc, hdual, Finset.sum_mul, map_sum]
    simp only [smul_mul_assoc, map_smul, hdual, smul_eq_mul]
    conv_rhs => rw [← hz z, Finset.mul_sum, map_sum, Finset.sum_apply]
    simp only [mul_smul_comm, map_smul, Pi.smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  refine ⟨⟨l, ∑ i, a i ⊗ₜ[k] b i, (isCentralTensor_sum_iff _ _ _).mpr fun w => ?_, ?_, ?_⟩, rfl⟩
  · calc ∑ i, (w * a i) ⊗ₜ[k] b i
        = ∑ i, (∑ j, q (w * a i) j • a j) ⊗ₜ[k] b i :=
          Finset.sum_congr rfl fun i _ => by rw [hz]
      _ = ∑ j, a j ⊗ₜ[k] ∑ i, q (w * a i) j • b i := by
          simp only [sum_tmul, tmul_sum, smul_tmul]
          exact Finset.sum_comm
      _ = ∑ j, a j ⊗ₜ[k] (b j * w) := Finset.sum_congr rfl fun j _ => by rw [hbw]
  · refine hinj _ _ fun z => ?_
    simp only [map_sum, LinearMap.rTensor_tmul, lid_tmul, Finset.sum_mul, smul_mul_assoc,
      map_smul, smul_eq_mul, hdual, one_mul]
    conv_rhs => rw [← hz z, map_sum]
    simp only [map_smul, smul_eq_mul]
    exact Finset.sum_congr rfl fun i _ => mul_comm _ _
  · simp only [map_sum, LinearMap.lTensor_tmul, rid_tmul]
    conv_rhs => rw [← hz 1]
    exact Finset.sum_congr rfl fun i _ => by rw [← hdual i 1, mul_one]

/-- A separable algebra that is projective as a module is finitely generated. -/
theorem IsSeparableAlgebra.module_finite [Module.Projective k A] (h : IsSeparableAlgebra k A) :
    Module.Finite k A := by
  classical
  obtain ⟨e, he, h1⟩ := h
  obtain ⟨S, rfl⟩ := TensorProduct.exists_finset e
  obtain ⟨s, hs⟩ := (Module.projective_def (R := k) (P := A)).mp inferInstance
  have h1' : ∑ i ∈ S, i.1 * i.2 = 1 := by simpa using h1
  set J : Finset A := S.biUnion fun i => (s i.1).support with hJ
  refine ⟨⟨(J ×ˢ S).image fun p => p.1 * p.2.2, eq_top_iff.mpr fun z _ => ?_⟩⟩
  -- the coefficient of `j` in the expansion of `z * i.1`, weighted by `i.2`
  have key : ∀ j : A, ∑ i ∈ S, s (z * i.1) j • i.2 = ∑ i ∈ S, s i.1 j • (i.2 * z) := fun j => by
    simpa using he.sum_apply (LinearMap.lsmul k A ∘ₗ Finsupp.lapply j ∘ₗ s) z
  set K : Finset A := S.biUnion fun i => (s (z * i.1)).support with hK
  have hz : z = ∑ j ∈ K, j * ∑ i ∈ S, s (z * i.1) j • i.2 := by
    conv_lhs => rw [← mul_one z, ← h1', Finset.mul_sum]
    simp only [← mul_assoc]
    calc ∑ i ∈ S, z * i.1 * i.2
        = ∑ i ∈ S, (∑ j ∈ K, s (z * i.1) j • j) * i.2 := Finset.sum_congr rfl fun i hi => by
          congr 1
          conv_lhs => rw [← hs (z * i.1)]
          rw [Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
            (Finset.subset_biUnion_of_mem (fun i => (s (z * i.1)).support) hi)]
          · rfl
          · exact fun _ _ => zero_smul _ _
      _ = _ := by
          simp only [Finset.sum_mul, Finset.mul_sum, mul_smul_comm, smul_mul_assoc]
          exact Finset.sum_comm
  rw [hz]
  refine Submodule.sum_mem _ fun j _ => ?_
  by_cases hj : j ∈ J
  · rw [Finset.mul_sum]
    refine Submodule.sum_mem _ fun i hi => ?_
    rw [mul_smul_comm]
    exact Submodule.smul_mem _ _
      (Submodule.subset_span (Finset.mem_image.mpr ⟨(j, i), Finset.mem_product.mpr ⟨hj, hi⟩, rfl⟩))
  · have h0 : ∀ i ∈ S, s i.1 j = 0 := fun i hi => by
      by_contra hne
      exact hj (Finset.mem_biUnion.mpr ⟨i, hi, Finsupp.mem_support_iff.mpr hne⟩)
    rw [key j, Finset.sum_eq_zero fun i hi => by rw [h0 i hi, zero_smul], mul_zero]
    exact Submodule.zero_mem _

end Canon
