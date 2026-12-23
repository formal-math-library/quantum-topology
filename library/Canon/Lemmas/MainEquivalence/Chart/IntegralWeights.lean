import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Minpoly
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.RingTheory.Flat.Equalizer

/-!
# Diagonalisable endomorphisms with integral eigenvalues

An endomorphism of a vector space that is the sum of its eigenspaces for integral eigenvalues is a
grading of the space. Its restrictions are gradings, and linear maps on the parts glue.

## Main results

* `Module.End.iSup_eigenspace_eq_top_of_injective`: restrictions of gradings.
* `Module.End.exists_linearMap_of_eigenspace`: linear maps on the parts glue.
* `Module.End.exists_pow_eq_zero_of_commutator`: an endomorphism of a finite module that shifts the
  parts is nilpotent.
-/

open TensorProduct

namespace Module.End

variable {k V W : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  {e : Module.End k V} {d : Module.End k W} {f : V →ₗ[k] W}

/-- Maps that commute with endomorphisms carry sums of eigenvectors to sums of eigenvectors. -/
theorem apply_mem_iSup_eigenspace (h : ∀ v, f (e v) = d (f v))
    (he : ⨆ m : ℤ, e.eigenspace (m : k) = ⊤) (v : V) : f v ∈ ⨆ m : ℤ, d.eigenspace (m : k) := by
  have hv : v ∈ ⨆ m : ℤ, e.eigenspace (m : k) := he ▸ trivial
  induction hv using Submodule.iSup_induction' with
  | mem m v hv =>
    exact Submodule.mem_iSup_of_mem m (mem_eigenspace_iff.2 (by
      rw [← h, mem_eigenspace_iff.1 hv, map_smul]))
  | zero => rw [map_zero]; exact zero_mem _
  | add v w _ _ hv hw => rw [map_add]; exact add_mem hv hw

/-- A restriction of a diagonalisable endomorphism with integral eigenvalues is diagonalisable. -/
theorem iSup_eigenspace_eq_top_of_injective [CharZero k] (hf : Function.Injective f)
    (h : ∀ v, f (e v) = d (f v)) (hd : ⨆ m : ℤ, d.eigenspace (m : k) = ⊤) :
    ⨆ m : ℤ, e.eigenspace (m : k) = ⊤ := by
  classical
  refine eq_top_iff.2 fun v _ ↦ ?_
  have hv : f v ∈ ⨆ m : ℤ, d.eigenspace (m : k) := hd ▸ trivial
  obtain ⟨g, hg, hv⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ (f v)).1 hv
  replace hv : ∑ m ∈ g.support, g m = f v := hv
  have hp (p : Polynomial k) (v : V) : f (Polynomial.aeval e p v) = Polynomial.aeval d p (f v) := by
    induction p using Polynomial.induction_on' with
    | add p q hp hq => simp only [map_add, LinearMap.add_apply, hp, hq]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
        map_smul]
      congr 1
      induction n with
      | zero => rfl
      | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, h, ih]
  let q (m : ℤ) : Polynomial k := Lagrange.basis g.support (fun i ↦ (i : k)) m
  have hinj : Set.InjOn (fun i : ℤ ↦ (i : k)) g.support := Int.cast_injective.injOn
  have hq (m : ℤ) (hm : m ∈ g.support) : f (Polynomial.aeval e (q m) v) = g m := by
    rw [hp, ← hv, map_sum, Finset.sum_eq_single_of_mem m hm fun i hi him ↦ ?_,
      aeval_apply_of_hasEigenvector ⟨hg m, Finsupp.mem_support_iff.1 hm⟩,
      Lagrange.eval_basis_self hinj hm, one_smul]
    rw [aeval_apply_of_hasEigenvector ⟨hg i, Finsupp.mem_support_iff.1 hi⟩,
      Lagrange.eval_basis_of_ne him.symm hi, zero_smul]
  have hsum : v = ∑ m ∈ g.support, Polynomial.aeval e (q m) v := hf (by
    rw [map_sum, Finset.sum_congr rfl hq, hv])
  rw [hsum]
  exact sum_mem fun m hm ↦ Submodule.mem_iSup_of_mem m (mem_eigenspace_iff.2 (hf (by
    rw [h, hq m hm, map_smul, hq m hm, mem_eigenspace_iff.1 (hg m)])))

/-- Linear maps on the eigenspaces glue. -/
theorem exists_linearMap_of_eigenspace [CharZero k] (he : ⨆ m : ℤ, e.eigenspace (m : k) = ⊤)
    (L : ℤ → V →ₗ[k] W) : ∃ g : V →ₗ[k] W, ∀ m : ℤ, ∀ v ∈ e.eigenspace (m : k), g v = L m v := by
  classical
  have h := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (A := fun m : ℤ ↦ e.eigenspace (m : k)) (e.eigenspaces_iSupIndep.comp Int.cast_injective) he
  let E := LinearEquiv.ofBijective (DirectSum.coeLinearMap fun m : ℤ ↦ e.eigenspace (m : k)) h
  refine ⟨DirectSum.toModule k ℤ W (fun m ↦ L m ∘ₗ (e.eigenspace (m : k)).subtype) ∘ₗ
    E.symm.toLinearMap, fun m v hv ↦ ?_⟩
  have hE : E.symm v = DirectSum.lof k ℤ (fun m : ℤ ↦ e.eigenspace (m : k)) m ⟨v, hv⟩ :=
    E.symm_apply_eq.2 ((DirectSum.coeLinearMap_lof
      (A := fun m : ℤ ↦ e.eigenspace (m : k)) m ⟨v, hv⟩).symm)
  simp [hE]

/-- Linear maps that agree on an eigenspace agree on the eigenspace of a tensor product. -/
theorem rTensor_apply_eq_of_eigenspace {U : Type*} [AddCommGroup U] [Module k U] {μ : k}
    {L L' : V →ₗ[k] W} (h : ∀ v ∈ e.eigenspace μ, L v = L' v) {z : V ⊗[k] U}
    (hz : e.rTensor U z = μ • z) : L.rTensor U z = L'.rTensor U z := by
  obtain ⟨y, rfl⟩ := (Module.Flat.rTensor_exact U
    (LinearMap.exact_subtype_ker_map (e - μ • LinearMap.id)) z).1 (by
      rw [LinearMap.rTensor_sub, LinearMap.rTensor_smul, LinearMap.sub_apply, hz,
        LinearMap.rTensor_id, LinearMap.smul_apply, LinearMap.id_apply, sub_self])
  rw [← LinearMap.rTensor_comp_apply, ← LinearMap.rTensor_comp_apply]
  congr 2
  exact LinearMap.ext fun v ↦ h v (mem_eigenspace_iff.2 (sub_eq_zero.1 v.2))

/-- A diagonalisable endomorphism of a finite module has finitely many integral eigenvalues. -/
theorem exists_forall_eigenspace_eq_bot [CharZero k] {B : Type*} [CommRing B] [Algebra k B]
    [Module B V] [IsScalarTower k B V] [Module.Finite B V]
    (he : ⨆ m : ℤ, e.eigenspace (m : k) = ⊤) (heB : ∀ (b : B) v, e (b • v) = b • e v) :
    ∃ N : ℤ, ∀ m : ℤ, N < |m| → e.eigenspace (m : k) = ⊥ := by
  let X : Set V := {v | ∃ m : ℤ, v ∈ e.eigenspace (m : k)}
  have hX : Submodule.span B X = ⊤ := eq_top_iff.2 fun v _ ↦ by
    have hv : v ∈ ⨆ m : ℤ, e.eigenspace (m : k) := he ▸ trivial
    induction hv using Submodule.iSup_induction' with
    | mem m v hv => exact Submodule.subset_span ⟨m, hv⟩
    | zero => exact zero_mem _
    | add v w _ _ hv hw => exact add_mem (hv trivial) (hw trivial)
  obtain ⟨G, hG, hGX⟩ := (Submodule.fg_span_iff_fg_span_finset_subset X).1
    (hX ▸ Module.Finite.fg_top)
  have hG (v : V) (hv : v ∈ G) : ∃ m : ℤ, v ∈ e.eigenspace (m : k) := hG hv
  choose! wt hwt using hG
  obtain ⟨N, hN⟩ := (G.image fun v ↦ |wt v|).exists_le
  refine ⟨N, fun m hm ↦ (Submodule.eq_bot_iff _).2 fun v hv ↦ ?_⟩
  refine (Submodule.disjoint_def.1 (e.eigenspaces_iSupIndep (m : k))) v hv ?_
  have hv' : v ∈ Submodule.span B (G : Set V) := hGX ▸ hX ▸ trivial
  obtain ⟨b, -, rfl⟩ := Submodule.mem_span_finset.1 hv'
  refine sum_mem fun x hx ↦ Submodule.mem_iSup_of_mem (wt x : k)
    (Submodule.mem_iSup_of_mem (fun h ↦ ?_) (mem_eigenspace_iff.2 ?_))
  · exact hm.not_ge (Int.cast_injective h ▸ hN _ (Finset.mem_image_of_mem _ hx))
  · rw [heB, mem_eigenspace_iff.1 (hwt x hx), smul_comm]

/-- An endomorphism of a finite module that shifts the integral eigenvalues of another one is
nilpotent. -/
theorem exists_pow_eq_zero_of_commutator [CharZero k] {B : Type*} [CommRing B] [Algebra k B]
    [Module B V] [IsScalarTower k B V] [Module.Finite B V] {g : Module.End k V}
    (he : ⨆ m : ℤ, e.eigenspace (m : k) = ⊤) (heB : ∀ (b : B) v, e (b • v) = b • e v) {w : ℤ}
    (hw : w ≠ 0) (h : ∀ v, e (g v) - g (e v) = (w : k) • g v) : ∃ n, g ^ n = 0 := by
  obtain ⟨N, hN⟩ := exists_forall_eigenspace_eq_bot he heB
  have hg (n : ℕ) (m : ℤ) (v : V) (hv : v ∈ e.eigenspace (m : k)) :
      (g ^ n) v ∈ e.eigenspace ((m + n * w : ℤ) : k) := by
    induction n with
    | zero => simpa using hv
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, mem_eigenspace_iff, sub_eq_iff_eq_add.1 (h _),
        mem_eigenspace_iff.1 ih, map_smul, ← add_smul]
      congr 1
      push_cast
      ring
  refine ⟨(2 * N + 1).toNat, LinearMap.ext fun v ↦ ?_⟩
  have hv : v ∈ ⨆ m : ℤ, e.eigenspace (m : k) := he ▸ trivial
  induction hv using Submodule.iSup_induction' with
  | mem m v hv =>
    obtain hm | hm := lt_or_ge N |m|
    · rw [hN m hm, Submodule.mem_bot] at hv
      rw [hv, map_zero, map_zero]
    have h₁ := abs_nonneg m
    have h₂ := abs_sub_abs_le_abs_sub ((2 * N + 1) * w) (-m)
    rw [abs_neg, sub_neg_eq_add, abs_mul, abs_of_nonneg (by omega : 0 ≤ 2 * N + 1)] at h₂
    have h₃ : 2 * N + 1 ≤ (2 * N + 1) * |w| := le_mul_of_one_le_right (by omega) (Int.one_le_abs hw)
    have h₄ := hg (2 * N + 1).toNat m v hv
    rwa [hN _ (by
      rw [Int.toNat_of_nonneg (by omega), add_comm m]
      linarith), Submodule.mem_bot] at h₄
  | zero => simp
  | add v w _ _ hv hw => simp [hv, hw]

end Module.End
