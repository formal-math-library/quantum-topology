import Canon.Lemmas.RingTheory.SimpleQuotientHom
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.RightExactness
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Finiteness.Cardinality
import Mathlib.RingTheory.TensorProduct.Maps
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.RingTheory.TensorProduct.Finite

/-!
# Freeness of modules with a semilinear coaction

Let `A` and `H` be finite-dimensional algebras over a field `k`, let `ρA : A →ₐ[k] A ⊗ H` and let
`M` be a finite-dimensional `A`-module with a `k`-linear map `ρM : M → M ⊗ H` which is semilinear
along `ρA` and whose image generates `M ⊗ H` over `A ⊗ H`. If the composite of `ρA` with
`A ⊗ H → (A ⧸ P) ⊗ H` is injective for every proper two-sided ideal `P` and `A` has a character,
then `M` is free over `A`. This is the rank argument of Skryabin for the theorem of Nichols and
Zoeller.
-/

open scoped TensorProduct

namespace SemilinearCoaction

variable {k A H M N : Type*} [Field k] [Ring A] [Algebra k A] [Ring H] [Algebra k H]
  [AddCommGroup M] [Module k M] [Module A M] [IsScalarTower k A M]
  [AddCommGroup N] [Module k N] [Module A N] [IsScalarTower k A N]

variable (M) in
/-- The action of `A ⊗ H` on `M ⊗ H` through the action of `A` on `M` and left multiplication
in `H`. -/
noncomputable def tensorAct : A ⊗[k] H →ₐ[k] Module.End k (M ⊗[k] H) :=
  (Module.endTensorEndAlgHom (R := k) (S := k) (A := k)).comp
    (Algebra.TensorProduct.map (Algebra.lsmul k k M) (Algebra.lmul k H))

/-- The action of `A ⊗ H` on pure tensors. -/
@[simp] theorem tensorAct_tmul (a : A) (x : H) (m : M) (h : H) :
    tensorAct M (a ⊗ₜ[k] x) (m ⊗ₜ[k] h) = (a • m) ⊗ₜ[k] (x * h) := rfl

/-- The action of `A ⊗ H` on `M ⊗ H` commutes with `f ⊗ H` for an `A`-linear map `f`. -/
theorem rTensor_tensorAct (f : M →ₗ[A] N) (z : A ⊗[k] H) (w : M ⊗[k] H) :
    (f.restrictScalars k).rTensor H (tensorAct M z w) =
      tensorAct N z ((f.restrictScalars k).rTensor H w) := by
  induction z using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul m h => simp
    | add u v hu hv => simp [map_add, hu, hv]
  | add u v hu hv => simp [map_add, hu, hv]

/-- An element of `P ⊗ H` acts by zero on every module on which `P` does. -/
theorem tensorAct_eq_zero (P : Ideal A) (hP : ∀ a ∈ P, ∀ m : N, a • m = 0) (z : A ⊗[k] H)
    (hz : (P.restrictScalars k).mkQ.rTensor H z = 0) : tensorAct N z = 0 := by
  obtain ⟨y, rfl⟩ :=
    (rTensor_exact H (LinearMap.exact_subtype_mkQ (P.restrictScalars k))
      (Submodule.mkQ_surjective _) z).1 hz
  clear hz
  induction y using TensorProduct.induction_on with
  | zero => simp
  | tmul a x =>
    refine LinearMap.ext fun w => ?_
    induction w using TensorProduct.induction_on with
    | zero => simp
    | tmul m h => simp [hP _ a.2]
    | add u v hu hv => simp only [map_add, hu, hv, LinearMap.zero_apply, add_zero]
  | add u v hu hv => simp only [map_add, hu, hv, add_zero]

variable (ρA : A →ₐ[k] A ⊗[k] H)

/-- Generators of an `A`-module with a generating semilinear coaction are linearly independent if
a quotient killed by an ideal `P`, along which `ρA` stays injective, is as large as the number of
generators allows. -/
theorem linearIndependent_of_finrank_eq {Q : Type*} [AddCommGroup Q] [Module k Q] [Module A Q]
    [IsScalarTower k A Q] [FiniteDimensional k A] [FiniteDimensional k H] [FiniteDimensional k Q]
    (ρN : N →ₗ[k] N ⊗[k] H)
    (hsemi : ∀ (a : A) (m : N), ρN (a • m) = tensorAct N (ρA a) (ρN m))
    (hgen : Submodule.span k
      (Set.range fun p : (A ⊗[k] H) × N => tensorAct N p.1 (ρN p.2)) = ⊤)
    {n : ℕ} (g : Fin n → N) (hg : Submodule.span A (Set.range g) = ⊤)
    (P : Ideal A) (q : N →ₗ[A] Q) (hq : Function.Surjective q)
    (hP : ∀ a ∈ P, ∀ m : Q, a • m = 0)
    (hinj : ∀ a, (P.restrictScalars k).mkQ.rTensor H (ρA a) = 0 → a = 0)
    (hdim : Module.finrank k Q = n * Module.finrank k (A ⧸ P.restrictScalars k)) :
    LinearIndependent A g := by
  classical
  let qT : N ⊗[k] H →ₗ[k] Q ⊗[k] H := (q.restrictScalars k).rTensor H
  have hqT : Function.Surjective qT :=
    LinearMap.rTensor_surjective H (g := q.restrictScalars k) hq
  let Ψ : (Fin n → A ⊗[k] H) →ₗ[k] Q ⊗[k] H :=
    ∑ i, (LinearMap.applyₗ (qT (ρN (g i))) ∘ₗ (tensorAct Q).toLinearMap) ∘ₗ LinearMap.proj i
  have hΨ : ∀ c, Ψ c = ∑ i, tensorAct Q (c i) (qT (ρN (g i))) := fun c => by
    simp [Ψ, LinearMap.sum_apply]
  have hnat : ∀ z w, qT (tensorAct N z w) = tensorAct Q z (qT w) := rTensor_tensorAct q
  let π : (Fin n → A ⊗[k] H) →ₗ[k] (Fin n → (A ⧸ P.restrictScalars k) ⊗[k] H) :=
    LinearMap.pi fun i => (P.restrictScalars k).mkQ.rTensor H ∘ₗ LinearMap.proj i
  have hπ : Function.Surjective π := fun y => by
    choose c hc using fun i =>
      LinearMap.rTensor_surjective H (Submodule.mkQ_surjective (P.restrictScalars k)) (y i)
    exact ⟨c, funext hc⟩
  have hle : LinearMap.ker π ≤ LinearMap.ker Ψ := by
    intro c hc
    rw [LinearMap.mem_ker] at hc ⊢
    rw [hΨ]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [tensorAct_eq_zero P hP (c i) (congrFun hc i), LinearMap.zero_apply]
  have hsurj : Function.Surjective Ψ := by
    rw [← LinearMap.range_eq_top]
    refine top_le_iff.1 ?_
    rw [← LinearMap.range_eq_top.2 hqT, LinearMap.range_eq_map,
      ← hgen, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨⟨z, w⟩, rfl⟩, rfl⟩
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun A).1
      (hg ▸ Submodule.mem_top : w ∈ Submodule.span A (Set.range g))
    refine ⟨fun i => z * ρA (a i), ?_⟩
    simp [hΨ, hsemi, hnat, map_mul, Module.End.mul_apply, map_sum]
  have hfin : Module.finrank k (Fin n → (A ⧸ P.restrictScalars k) ⊗[k] H) =
      Module.finrank k (Q ⊗[k] H) := by
    rw [Module.finrank_pi_fintype, Module.finrank_tensorProduct, Module.finrank_tensorProduct,
      Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, hdim, mul_assoc]
  have heq : LinearMap.ker π = LinearMap.ker Ψ := by
    refine Submodule.eq_of_le_of_finrank_eq hle ?_
    have h1 := π.finrank_range_add_finrank_ker
    have h2 := Ψ.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.2 hπ, finrank_top, hfin] at h1
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top] at h2
    omega
  refine Fintype.linearIndependent_iff.2 fun a ha i => hinj _ ?_
  have hz : (fun j => ρA (a j)) ∈ LinearMap.ker Ψ := by
    rw [LinearMap.mem_ker, hΨ]
    simp only [← hnat, ← hsemi, ← map_sum, ha, map_zero]
  rw [← heq, LinearMap.mem_ker] at hz
  exact congrFun hz i

variable (M) in
/-- The semilinear coaction on `ι → M` given coordinatewise. -/
noncomputable def piCoaction (ι : Type*) [Fintype ι] [DecidableEq ι]
    (ρM : M →ₗ[k] M ⊗[k] H) : (ι → M) →ₗ[k] (ι → M) ⊗[k] H :=
  ∑ j, ((LinearMap.single A (fun _ : ι => M) j).restrictScalars k).rTensor H ∘ₗ ρM ∘ₗ
    LinearMap.proj j

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (ρM : M →ₗ[k] M ⊗[k] H)

/-- The coordinatewise coaction on a tuple supported in one coordinate. -/
theorem piCoaction_single (j : ι) (m : M) :
    piCoaction (A := A) M ι ρM (Pi.single j m) =
      ((LinearMap.single A (fun _ : ι => M) j).restrictScalars k).rTensor H (ρM m) := by
  simp only [piCoaction, LinearMap.sum_apply, LinearMap.comp_apply, LinearMap.coe_proj,
    Function.eval]
  rw [Finset.sum_eq_single j] <;> simp +contextual

/-- The coordinatewise coaction is semilinear. -/
theorem piCoaction_smul (hsemi : ∀ (a : A) (m : M), ρM (a • m) = tensorAct M (ρA a) (ρM m))
    (a : A) (f : ι → M) :
    piCoaction (A := A) M ι ρM (a • f) =
      tensorAct (ι → M) (ρA a) (piCoaction (A := A) M ι ρM f) := by
  simp [piCoaction, hsemi, rTensor_tensorAct, map_sum]

/-- The coordinatewise coaction generates if the given one does. -/
theorem span_piCoaction
    (hgen : Submodule.span k
      (Set.range fun p : (A ⊗[k] H) × M => tensorAct M p.1 (ρM p.2)) = ⊤) :
    Submodule.span k (Set.range fun p : (A ⊗[k] H) × (ι → M) =>
      tensorAct (ι → M) p.1 (piCoaction (A := A) M ι ρM p.2)) = ⊤ := by
  refine top_le_iff.1 fun x _ => ?_
  induction x using TensorProduct.induction_on with
  | zero => exact zero_mem _
  | tmul f h =>
    rw [← Finset.univ_sum_single f, TensorProduct.sum_tmul]
    refine Submodule.sum_mem _ fun j _ => ?_
    have hm : f j ⊗ₜ[k] h ∈ Submodule.span k
        (Set.range fun p : (A ⊗[k] H) × M => tensorAct M p.1 (ρM p.2)) := hgen ▸ Submodule.mem_top
    have h' := Submodule.mem_map_of_mem
      (f := ((LinearMap.single A (fun _ : ι => M) j).restrictScalars k).rTensor H) hm
    rw [Submodule.map_span, ← Set.range_comp] at h'
    refine Submodule.span_mono ?_ (by simpa using h')
    rintro _ ⟨⟨z, m⟩, rfl⟩
    exact ⟨(z, Pi.single j m), by simp [piCoaction_single, rTensor_tensorAct]⟩
  | add u v hu hv => exact add_mem (hu trivial) (hv trivial)

/-- **Freeness of modules with a generating semilinear coaction** (Skryabin): if `ρA` stays
injective modulo every proper two-sided ideal and `A` has a character, then a finite-dimensional
module with such a coaction is free. -/
theorem free [FiniteDimensional k A] [FiniteDimensional k H] [FiniteDimensional k M]
    (hsemi : ∀ (a : A) (m : M), ρM (a • m) = tensorAct M (ρA a) (ρM m))
    (hgen : Submodule.span k
      (Set.range fun p : (A ⊗[k] H) × M => tensorAct M p.1 (ρM p.2)) = ⊤)
    (hinj : ∀ P : Ideal A, P.IsTwoSided → P ≠ ⊤ →
      ∀ a, (P.restrictScalars k).mkQ.rTensor H (ρA a) = 0 → a = 0)
    (χ : A →ₐ[k] k) : Module.Free A M := by
  classical
  rcases subsingleton_or_nontrivial M with hM | hM
  · exact Module.Free.of_subsingleton A M
  obtain ⟨t, n, g, P, W, ht, hg, hP, hPtop, hPW, hdim⟩ :=
    SimpleQuotientHom.exists_pow_quotient (k := k) (A := A) (N := M)
  have hli := linearIndependent_of_finrank_eq ρA (piCoaction (A := A) M (Fin t) ρM)
    (piCoaction_smul ρA ρM hsemi) (span_piCoaction ρM hgen) g hg P W.mkQ W.mkQ_surjective hPW
    (hinj P hP hPtop) hdim
  exact SimpleQuotientHom.free_of_pow_linearEquiv χ ht (Module.Basis.mk hli hg.ge).equivFun

end SemilinearCoaction
