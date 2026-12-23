import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Localization.Away.Basic

/-!
# Complexes of flat modules with coefficients

Let a complex of flat modules over a noetherian ring be exact with coefficients in a localisation of
the quotient by `p` for every prime `p` that contains an ideal. Then it is exact with coefficients
in every finitely generated module that the ideal annihilates. In particular a function in the ideal
acts bijectively on its cohomology.

## Main results

* `FlatComplex.ExactWith`: exactness with coefficients in a module.
* `FlatComplex.exactWith_quotient`: quotients by primes from their localisations.
* `FlatComplex.exactWith_of_le_annihilator`: noetherian induction.
* `FlatComplex.exists_of_smul_eq_and_exists_smul_add`: functions on the cohomology.
-/

universe u v

open TensorProduct LinearMap

namespace FlatComplex

variable {A : Type u} [CommRing A] {X : ℤ → Type v} [∀ i, AddCommGroup (X i)]
  [∀ i, Module A (X i)]

/-- A complex of modules is exact with coefficients in `M`. -/
def ExactWith (d : ∀ i j, X i →ₗ[A] X j) (M : Type u) [AddCommGroup M] [Module A M] : Prop :=
  ∀ i j k, i + 1 = j → j + 1 = k → Function.Exact ((d i j).lTensor M) ((d j k).lTensor M)

variable {d : ∀ i j, X i →ₗ[A] X j} {K M N C : Type u} [AddCommGroup K] [Module A K]
  [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup C] [Module A C]

/-- Differentials commute with maps of the coefficients. -/
theorem lTensor_rTensor (φ : M →ₗ[A] N) (i j : ℤ) (x : M ⊗[A] X i) :
    (d i j).lTensor N (φ.rTensor (X i) x) = φ.rTensor (X j) ((d i j).lTensor M x) :=
  congr($((lTensor_comp_rTensor _ φ (d i j)).trans (rTensor_comp_lTensor _ φ (d i j)).symm) x)

/-- Differentials with coefficients in the ring. -/
theorem lid_lTensor (i j : ℤ) (x : A ⊗[A] X i) :
    TensorProduct.lid A (X j) ((d i j).lTensor A x) = d i j (TensorProduct.lid A (X i) x) := by
  obtain ⟨x, rfl⟩ := (TensorProduct.lid A (X i)).symm.surjective x
  rw [lid_symm_apply, lTensor_tmul, lid_tmul, lid_tmul, one_smul, one_smul]

/-- A complex is exact with coefficients zero. -/
theorem ExactWith.of_subsingleton [Subsingleton M] : ExactWith d M := fun _ _ _ _ _ _ =>
  ⟨fun _ => ⟨0, Subsingleton.elim _ _⟩, fun _ => Subsingleton.elim _ _⟩

variable (hd : ∀ i j k, d j k ∘ₗ d i j = 0)

include hd in
/-- The square of the differential with coefficients vanishes. -/
theorem lTensor_lTensor (i j k : ℤ) (x : M ⊗[A] X i) :
    (d j k).lTensor M ((d i j).lTensor M x) = 0 := by
  rw [← comp_apply, ← lTensor_comp, hd, lTensor_zero, zero_apply]

variable [∀ i, Module.Flat A (X i)] {ι : K →ₗ[A] M} {φ : M →ₗ[A] N} {π : N →ₗ[A] C}
  (hι : Function.Injective ι) (hιφ : Function.Exact ι φ) (hφπ : Function.Exact φ π)
  (hπ : Function.Surjective π)

include hd hι hιφ hφπ hπ

/-- Let the complex be exact with coefficients in the kernel and the cokernel of a map. Then the map
is injective on the cohomology. -/
theorem ExactWith.exists_of_rTensor (hK : ExactWith d K) (hC : ExactWith d C) {i j k : ℤ}
    (hi : i + 1 = j) (hj : j + 1 = k) {x : M ⊗[A] X j} (hx : (d j k).lTensor M x = 0)
    {y : N ⊗[A] X i} (hy : (d i j).lTensor N y = φ.rTensor (X j) x) :
    ∃ z, (d i j).lTensor M z = x := by
  have hE (j : ℤ) := Module.Flat.rTensor_exact (X j) hιφ
  have hE' (j : ℤ) := rTensor_exact (X j) hφπ hπ
  obtain ⟨w, hw⟩ := (hC (i - 1) i j (by omega) hi (π.rTensor (X i) y)).1 (by
    rw [lTensor_rTensor, hy, (hE' j).apply_apply_eq_zero])
  obtain ⟨w, rfl⟩ := rTensor_surjective (X (i - 1)) hπ w
  rw [lTensor_rTensor] at hw
  obtain ⟨v, hv⟩ := (hE' i (y - (d (i - 1) i).lTensor N w)).1 (by rw [map_sub, hw, sub_self])
  obtain ⟨u, hu⟩ := (hE j (x - (d i j).lTensor M v)).1 (by
    rw [map_sub, ← lTensor_rTensor, hv, map_sub, hy, lTensor_lTensor hd, sub_zero, sub_self])
  obtain ⟨t, ht⟩ := (hK i j k hi hj u).1
    (Module.Flat.rTensor_preserves_injective_linearMap ι hι (by
      rw [← lTensor_rTensor, hu, map_sub, hx, lTensor_lTensor hd, sub_zero, map_zero]))
  exact ⟨v + ι.rTensor (X i) t, by rw [map_add, lTensor_rTensor, ht, hu, add_sub_cancel]⟩

/-- Let the complex be exact with coefficients in the kernel and the cokernel of a map. Then the map
is surjective on the cohomology. -/
theorem ExactWith.exists_rTensor_add (hK : ExactWith d K) (hC : ExactWith d C) {i j k : ℤ}
    (hi : i + 1 = j) (hj : j + 1 = k) {x : N ⊗[A] X j} (hx : (d j k).lTensor N x = 0) :
    ∃ z y, (d j k).lTensor M z = 0 ∧ φ.rTensor (X j) z + (d i j).lTensor N y = x := by
  have hE (j : ℤ) := Module.Flat.rTensor_exact (X j) hιφ
  have hE' (j : ℤ) := rTensor_exact (X j) hφπ hπ
  obtain ⟨y, hy⟩ := (hC i j k hi hj (π.rTensor (X j) x)).1 (by rw [lTensor_rTensor, hx, map_zero])
  obtain ⟨y, rfl⟩ := rTensor_surjective (X i) hπ y
  rw [lTensor_rTensor] at hy
  obtain ⟨v, hv⟩ := (hE' j (x - (d i j).lTensor N y)).1 (by rw [map_sub, hy, sub_self])
  obtain ⟨u, hu⟩ := (hE k ((d j k).lTensor M v)).1 (by
    rw [← lTensor_rTensor, hv, map_sub, hx, lTensor_lTensor hd, sub_zero])
  obtain ⟨t, ht⟩ := (hK j k (k + 1) hj rfl u).1
    (Module.Flat.rTensor_preserves_injective_linearMap ι hι (by
      rw [← lTensor_rTensor, hu, lTensor_lTensor hd, map_zero]))
  refine ⟨v - ι.rTensor (X j) t, y, ?_, ?_⟩
  · rw [map_sub, lTensor_rTensor, ht, hu, sub_self]
  · rw [map_sub, (hE j).apply_apply_eq_zero, sub_zero, hv, sub_add_cancel]

omit hι hιφ hφπ hπ

/-- Exactness passes to extensions of the coefficients. -/
theorem ExactWith.of_exact {f : K →ₗ[A] M} {g : M →ₗ[A] N} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (hK : ExactWith d K)
    (hN : ExactWith d N) : ExactWith d M := fun i j k hi hj x => by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (hN i j k hi hj (g.rTensor (X j) x)).1 (by rw [lTensor_rTensor, hx, map_zero])
    exact hK.exists_of_rTensor hd hf hfg ((exact_zero_iff_surjective PUnit g).2 hg)
      (Function.surjective_to_subsingleton _) .of_subsingleton hi hj hx hy
  · rintro ⟨y, rfl⟩
    exact lTensor_lTensor hd _ _ _ _

/-- Exactness passes to kernels of surjections of the coefficients. -/
theorem ExactWith.of_exact_left {f : K →ₗ[A] M} {g : M →ₗ[A] N} (hf : Function.Injective f)
    (hg : Function.Surjective g) (hfg : Function.Exact f g) (hM : ExactWith d M)
    (hN : ExactWith d N) : ExactWith d K := fun i j k hi hj x => by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨y, hy⟩ := (hM i j k hi hj (f.rTensor (X j) x)).1 (by rw [lTensor_rTensor, hx, map_zero])
    exact ExactWith.exists_of_rTensor hd (ι := (0 : PUnit →ₗ[A] K))
      (Function.injective_of_subsingleton _) ((exact_zero_iff_injective PUnit f).2 hf) hfg hg
      .of_subsingleton hN hi hj hx hy
  · rintro ⟨y, rfl⟩
    exact lTensor_lTensor hd _ _ _ _

/-- Exactness is tested on the finitely generated submodules of the coefficients. -/
theorem ExactWith.of_fg (h : ∀ M' : Submodule A M, M'.FG → ExactWith d M') : ExactWith d M :=
    fun i j k hi hj x => by
  refine ⟨fun hx => ?_, ?_⟩
  · obtain ⟨M', hM', hx'⟩ :=
      TensorProduct.exists_finite_submodule_left_of_setFinite {x} (Set.finite_singleton x)
    obtain ⟨x, rfl⟩ := hx' rfl
    obtain ⟨y, rfl⟩ := (h M' (Module.Finite.iff_fg.1 hM') i j k hi hj x).1
      (Module.Flat.rTensor_preserves_injective_linearMap M'.subtype M'.injective_subtype (by
        rw [← lTensor_rTensor, hx, map_zero]))
    exact ⟨M'.subtype.rTensor _ y, lTensor_rTensor _ _ _ _⟩
  · rintro ⟨y, rfl⟩
    exact lTensor_lTensor hd _ _ _ _

variable [IsNoetherianRing A]

/-- A finitely generated module takes exactness from the quotients by the primes that contain its
annihilator. -/
theorem exactWith_of_primes [Module.Finite A M] (h : ∀ Q : PrimeSpectrum A,
    Module.annihilator A M ≤ Q.asIdeal → ExactWith d (A ⧸ Q.asIdeal)) : ExactWith d M := by
  revert h
  induction ‹Module.Finite A M› using
    IsNoetherianRing.induction_on_isQuotientEquivQuotientPrime A with
  | subsingleton M => exact fun _ => .of_subsingleton
  | quotient M p e =>
    refine fun h => .of_exact hd (f := e.symm.toLinearMap) (g := (0 : M →ₗ[A] PUnit))
      e.symm.injective (Function.surjective_to_subsingleton _)
      ((exact_zero_iff_surjective PUnit _).2 e.symm.surjective) (h p ?_) .of_subsingleton
    rw [e.annihilator_eq, Ideal.annihilator_quotient]
  | exact M₁ M₂ M₃ f g hf hg hfg h₁ h₃ =>
    exact fun h => .of_exact hd hf hg hfg
      (h₁ fun Q hQ => h Q ((LinearMap.annihilator_le_of_injective f hf).trans hQ))
      (h₃ fun Q hQ => h Q ((LinearMap.annihilator_le_of_surjective g hg).trans hQ))

/-- The quotient by a prime takes exactness from larger primes and from one of its localisations. -/
theorem exactWith_quotient {p : Ideal A} [p.IsPrime] {f : A} (hf : f ∉ p) {B : Type u} [CommRing B]
    [Algebra A B] [Algebra (A ⧸ p) B] [IsScalarTower A (A ⧸ p) B]
    [IsLocalization.Away (Ideal.Quotient.mk p f) B] (hB : ExactWith d B)
    (h : ∀ Q : PrimeSpectrum A, p < Q.asIdeal → ExactWith d (A ⧸ Q.asIdeal)) :
    ExactWith d (A ⧸ p) := by
  classical
  let ι : A ⧸ p →ₗ[A] B := (IsScalarTower.toAlgHom A (A ⧸ p) B).toLinearMap
  have hι : Function.Injective ι := IsLocalization.injective B
    (powers_le_nonZeroDivisors_of_noZeroDivisors (mt Ideal.Quotient.eq_zero_iff_mem.1 hf))
  refine .of_exact_left hd hι (Submodule.mkQ_surjective _) (LinearMap.exact_map_mkQ_range ι) hB
    (.of_fg hd fun C hC => ?_)
  have : Module.Finite A C := .of_fg hC
  have hpC : p ≤ Module.annihilator A C := fun a ha => Module.mem_annihilator.2 fun x => by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ x.1
    refine Subtype.ext ?_
    change a • x.1 = 0
    rw [← hy, ← map_smul, Algebra.smul_def, IsScalarTower.algebraMap_apply A (A ⧸ p) B,
      Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero, zero_mul,
      map_zero]
  have hfC (x : C) : ∃ n, f ^ n • x = 0 := by
    obtain ⟨y, hy⟩ := Submodule.mkQ_surjective _ x.1
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (Ideal.Quotient.mk p f) y
    refine ⟨n, Subtype.ext ?_⟩
    change f ^ n • x.1 = 0
    rw [← hy, ← map_smul, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    refine ⟨a, ha.symm.trans ?_⟩
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply A (A ⧸ p) B, map_pow, map_pow, mul_comm]
    rfl
  obtain ⟨G, hG⟩ := Module.finite_def.1 this
  choose n hn using hfC
  have hann : f ^ ∑ x ∈ G, n x ∈ Module.annihilator A C := by
    rw [← Submodule.annihilator_top, ← hG, Submodule.mem_annihilator_span]
    rintro ⟨x, hx⟩
    rw [← Finset.add_sum_erase _ _ hx, add_comm, pow_add, mul_smul, hn, smul_zero]
  exact exactWith_of_primes hd fun Q hQ => h Q (lt_of_le_of_ne (hpC.trans hQ) fun e =>
    hf (Ideal.IsPrime.mem_of_pow_mem ‹_› _ (e.ge (hQ hann))))

/-- **Exactness by noetherian induction.** -/
theorem exactWith_of_le_annihilator [Module.Finite A M] {I : Ideal A}
    (h : ∀ (p : Ideal A) [p.IsPrime], I ≤ p →
      (∀ Q : PrimeSpectrum A, p < Q.asIdeal → ExactWith d (A ⧸ Q.asIdeal)) → ExactWith d (A ⧸ p))
    (hM : I ≤ Module.annihilator A M) : ExactWith d M := by
  suffices H : ∀ (p : Ideal A), p.IsPrime → I ≤ p → ExactWith d (A ⧸ p) from
    exactWith_of_primes hd fun Q hQ => H Q.asIdeal Q.isPrime (hM.trans hQ)
  intro p
  induction p using WellFoundedGT.induction with
  | ind p ih => exact fun hp hI => h p hI fun Q hQ => ih _ hQ Q.isPrime (hI.trans hQ.le)

/-- **Functions on the cohomology.** Let the complex be exact with coefficients in the finitely
generated modules that a function annihilates. Then the function is injective and surjective on the
cohomology. -/
theorem exists_of_smul_eq_and_exists_smul_add {a : A}
    (h : ∀ (M : Type u) [AddCommGroup M] [Module A M] [Module.Finite A M],
      a ∈ Module.annihilator A M → ExactWith d M) {i j k : ℤ}
    (hi : i + 1 = j) (hj : j + 1 = k) {x : X j} (hx : d j k x = 0) :
    ((∃ y, d i j y = a • x) → ∃ z, d i j z = x) ∧ ∃ z y, d j k z = 0 ∧ a • z + d i j y = x := by
  let φ : A →ₗ[A] A := LinearMap.lsmul A A a
  have hK : a ∈ Module.annihilator A (LinearMap.ker φ) :=
    Module.mem_annihilator.2 fun x => Subtype.ext x.2
  have hC : a ∈ Module.annihilator A (A ⧸ LinearMap.range φ) := Module.mem_annihilator.2 fun x => by
    obtain ⟨x, rfl⟩ := Submodule.mkQ_surjective _ x
    exact (Submodule.Quotient.mk_eq_zero _).2 ⟨x, rfl⟩
  have hφ (i : ℤ) (x : A ⊗[A] X i) :
      TensorProduct.lid A (X i) (φ.rTensor (X i) x) = a • TensorProduct.lid A (X i) x := by
    obtain ⟨x, rfl⟩ := (TensorProduct.lid A (X i)).symm.surjective x
    rw [lid_symm_apply, rTensor_tmul, lid_tmul, lid_tmul, one_smul, lsmul_apply, smul_assoc,
      one_smul]
  have h1 : (d j k).lTensor A ((TensorProduct.lid A (X j)).symm x) = 0 := by
    rw [lid_symm_apply, lTensor_tmul, hx, tmul_zero]
  refine ⟨?_, ?_⟩
  · rintro ⟨y, hy⟩
    obtain ⟨z, hz⟩ := ExactWith.exists_of_rTensor hd (LinearMap.ker φ).injective_subtype
      (LinearMap.exact_subtype_ker_map φ) (LinearMap.exact_map_mkQ_range φ)
      (Submodule.mkQ_surjective _) (h _ hK) (h _ hC) hi hj h1
      (y := (TensorProduct.lid A (X i)).symm y) ((TensorProduct.lid A (X j)).injective (by
        rw [lid_lTensor, hφ, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hy]))
    exact ⟨TensorProduct.lid A (X i) z, by rw [← lid_lTensor, hz, LinearEquiv.apply_symm_apply]⟩
  · obtain ⟨z, y, hz, hy⟩ := ExactWith.exists_rTensor_add hd (LinearMap.ker φ).injective_subtype
      (LinearMap.exact_subtype_ker_map φ) (LinearMap.exact_map_mkQ_range φ)
      (Submodule.mkQ_surjective _) (h _ hK) (h _ hC) hi hj h1
    refine ⟨TensorProduct.lid A (X j) z, TensorProduct.lid A (X i) y, ?_, ?_⟩
    · rw [← lid_lTensor, hz, map_zero]
    · rw [← lid_lTensor, ← hφ, ← map_add, hy, LinearEquiv.apply_symm_apply]

end FlatComplex
