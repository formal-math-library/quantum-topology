import Canon.Lemmas.DerivedGeometry.FlatDescent.SemilinearBaseChange
import Canon.Lemmas.RingTheory.Flat.SemisimplicialAmitsur

/-!
# The Amitsur complex of base changes of a module

Let `A n` be a semicosimplicial system of algebras over `R` as for the Amitsur complex, `A 0`
being faithfully flat, and let `H n` be base changes of an `R`-module `M` to the `A n`, with
semilinear cofaces under `M`.  Their alternating complex resolves `M`.

## Main results

* `Algebra.exists_sum_cofaces_baseChange_eq`: exactness in positive degrees.
* `Algebra.injective_baseChange_zero`, `Algebra.exists_baseChange_zero_eq`: `M` is the kernel of
  the first differential.
-/

open TensorProduct

namespace Algebra

/-- A semilinear base change along a structure map is a bijection from the tensor product. -/
theorem exists_bijective_of_isSemilinearBaseChange {R S M N : Type*} [CommRing R] [CommRing S]
    [inst : Algebra R S] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module S N] {φ : R →+* S}
    (hφ : inst = φ.toAlgebra) {g : M →ₛₗ[φ] N} (hg : g.IsSemilinearBaseChange) :
    ∃ ψ : S ⊗[R] M →+ N, Function.Bijective ψ ∧ ∀ s m, ψ (s ⊗ₜ m) = s • g m := by
  subst hφ
  exact ⟨g.tensorLift, (LinearMap.isSemilinearBaseChange_iff g).1 hg, fun _ _ => rfl⟩

variable {R : Type*} [CommRing R] {A : ℕ → Type*} [∀ n, CommRing (A n)] [∀ n, Algebra R (A n)]
  (δ : ∀ n, Fin (n + 2) → (A n →ₐ[R] A (n + 1))) (v : ∀ n, A 0 →ₐ[R] A n)
  (hδ : ∀ n (i : Fin (n + 2)) (b : A n), δ (n + 1) i.succ (δ n 0 b) = δ (n + 1) 0 (δ n i b))
  (hv : ∀ n (i : Fin (n + 2)) (a : A 0), δ (n + 1) i.succ (v (n + 1) a) = v (n + 2) a)
  (hv₀ : ∀ a : A 0, δ 0 1 a = v 1 a)
  (hbij : ∀ n, Function.Bijective (TensorProduct.productMap (v (n + 1)) (δ n 0)))
  {M : Type*} [AddCommGroup M] [Module R M]
  {H : ℕ → Type*} [∀ n, AddCommGroup (H n)] [∀ n, Module (A n) (H n)]
  (Φ : ∀ n, M →ₛₗ[algebraMap R (A n)] H n) (hΦ : ∀ n, (Φ n).IsSemilinearBaseChange)
  (τ : ∀ n, Fin (n + 2) → (H n →+ H (n + 1)))
  (hτ : ∀ n i (a : A n) (z : H n), τ n i (a • z) = δ n i a • τ n i z)
  (hτΦ : ∀ n i (m : M), τ n i (Φ n m) = Φ (n + 1) m)

include hΦ hτ hτΦ in
/-- The alternating sums of cofaces correspond. -/
theorem exists_bijective_cofaces_baseChange :
    ∃ ψ : ∀ n, A n ⊗[R] M →+ H n, (∀ n, Function.Bijective (ψ n)) ∧
      (∀ n (a : A n) m, ψ n (a ⊗ₜ m) = a • Φ n m) ∧
      ∀ n x, ψ (n + 1) ((∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • (δ n i).toLinearMap.rTensor M) x) =
        ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • τ n i (ψ n x) := by
  choose ψ hψ hψm using fun n =>
    exists_bijective_of_isSemilinearBaseChange (toAlgebra_algebraMap (R := R) (S := A n)).symm
      (hΦ n)
  refine ⟨ψ, hψ, hψm, fun n x => ?_⟩
  simp only [LinearMap.coe_sum, Finset.sum_apply, LinearMap.smul_apply, map_sum, map_zsmul]
  refine Finset.sum_congr rfl fun i _ => congrArg _ ?_
  induction x using _root_.TensorProduct.induction_on with
  | zero => simp
  | tmul a m => rw [LinearMap.rTensor_tmul, AlgHom.toLinearMap_apply, hψm, hψm, hτ, hτΦ]
  | add s t hs ht => simp only [map_add, hs, ht]

variable [Module.FaithfullyFlat R (A 0)]

include hδ hv hv₀ hbij hΦ hτ hτΦ in
/-- **The complex of base changes is exact in positive degrees.** -/
theorem exists_sum_cofaces_baseChange_eq (n : ℕ) (z : H (n + 1))
    (hz : ∑ i : Fin (n + 3), (-1 : ℤ) ^ (i : ℕ) • τ (n + 1) i z = 0) :
    ∃ w : H n, ∑ i : Fin (n + 2), (-1 : ℤ) ^ (i : ℕ) • τ n i w = z := by
  obtain ⟨ψ, hψ, -, hd⟩ := exists_bijective_cofaces_baseChange δ Φ hΦ τ hτ hτΦ
  obtain ⟨x, rfl⟩ := (hψ _).2 z
  obtain ⟨y, rfl⟩ := (exact_amitsur δ v hδ hv hv₀ hbij M n x).1 ((hψ _).1
    (((hd _ x).trans hz).trans (map_zero _).symm))
  exact ⟨ψ n y, (hd n y).symm⟩

include hv₀ hbij hΦ hτ hτΦ in
/-- **The module maps injectively to its base change.** -/
theorem injective_baseChange_zero : Function.Injective (Φ 0) := by
  obtain ⟨ψ, hψ, hψm, -⟩ := exists_bijective_cofaces_baseChange δ Φ hΦ τ hτ hτΦ
  have h : ∀ m, Φ 0 m = ψ 0 ((1 : A 0) ⊗ₜ m) := fun m => by rw [hψm, one_smul]
  intro m m' hm
  rw [h, h] at hm
  exact (injective_and_exact_amitsur_zero δ v hv₀ hbij M).1 ((hψ 0).1 hm)

include hv₀ hbij hΦ hτ hτΦ in
/-- **The kernel of the first differential is the module.** -/
theorem exists_baseChange_zero_eq (z : H 0)
    (hz : ∑ i : Fin 2, (-1 : ℤ) ^ (i : ℕ) • τ 0 i z = 0) : ∃ m, Φ 0 m = z := by
  obtain ⟨ψ, hψ, hψm, hd⟩ := exists_bijective_cofaces_baseChange δ Φ hΦ τ hτ hτΦ
  obtain ⟨x, rfl⟩ := (hψ _).2 z
  obtain ⟨m, rfl⟩ := ((injective_and_exact_amitsur_zero δ v hv₀ hbij M).2 x).1 ((hψ _).1
    (((hd _ x).trans hz).trans (map_zero _).symm))
  exact ⟨m, by rw [hψm, one_smul]⟩

end Algebra
