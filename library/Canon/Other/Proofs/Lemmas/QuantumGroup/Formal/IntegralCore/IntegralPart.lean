import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.Dilatation
import Mathlib.LinearAlgebra.Multilinear.Basic

/-!
# The integral part of a dilated lattice

For a family `e` in a module over the series in `√ℏ` and scaling factors `s i` in the ring of the
integral core, the integral part of the middle lattice is its intersection with the lattice of
the `e i` over `ℤ[v, v⁻¹]`. For the monomial basis of a tensor power it is the module `K_n` of
Habiro and Lê, Section 7.1.

## Main definitions

* `Canon.FormalQuantumGroup.integralPart`: the integral part.

## Main results

* `Canon.FormalQuantumGroup.mem_integralPart_of_smul_mem`: an element of the middle lattice with
  a non-zero multiple in the integral lattice lies in the integral part.
* `Canon.FormalQuantumGroup.map_mem_integralPart`, `map₂_mem_integralPart`: stability.
* `Canon.FormalQuantumGroup.multilinearMap_mem_span`: multilinear maps and spans over a subring.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

variable {M : Type*} [AddCommGroup M] [Module (PowerSeries ℂ) M] {ι : Type*}

/-- The elements of the middle lattice that have coordinates in `ℤ[v, v⁻¹]`. -/
def integralPart (e : ι → M) (s : ι → PowerSeries ℂ) : AddSubgroup M :=
  (dilatation e s).toAddSubgroup ⊓ (parameterSpan e).toAddSubgroup

variable {e : ι → M} {s : ι → PowerSeries ℂ} {x : M}

theorem mem_integralPart :
    x ∈ integralPart e s ↔ x ∈ dilatation e s ∧ x ∈ parameterSpan e :=
  Iff.rfl

/-- The integral part is stable under `ℤ[v, v⁻¹]`. -/
theorem parameterHom_smul_mem_integralPart (a : ℤ[T;T⁻¹]) (hx : x ∈ integralPart e s) :
    parameterHom a • x ∈ integralPart e s :=
  ⟨(dilatation e s).smul_mem (⟨_, parameterHom_mem a⟩ : rootCyclotomicRing) hx.1,
    (parameterSpan e).smul_mem (⟨_, a, rfl⟩ : ↥parameterHom.range) hx.2⟩

/-- An element of the middle lattice with a non-zero multiple in the integral lattice lies in
the integral part. -/
theorem mem_integralPart_of_smul_mem (he : LinearIndependent (PowerSeries ℂ) e)
    (hs : ∀ i, s i ∈ rootCyclotomicRing) {a : ℤ[T;T⁻¹]} (ha : a ≠ 0)
    (h1 : x ∈ dilatation e s) (h2 : parameterHom a • x ∈ parameterSpan e) :
    x ∈ integralPart e s := by
  classical
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h2
  let F : ι →₀ PowerSeries ℂ := Finsupp.onFinset f.support
    (fun i ↦ (f i : PowerSeries ℂ) * s i) fun i hi ↦
    Finsupp.mem_support_iff.2 fun h0 ↦ hi (by simp [h0])
  let G : ι →₀ PowerSeries ℂ := g.mapRange Subtype.val rfl
  have hF : Finsupp.linearCombination (PowerSeries ℂ) e F = x := by
    rw [← hf, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset F Finsupp.support_onFinset_subset _ (by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [F, mul_smul, Subring.smul_def]
  have hG : Finsupp.linearCombination (PowerSeries ℂ) e G = parameterHom a • x := by
    rw [← hg, Finsupp.linearCombination_apply, show G = g.mapRange Subtype.val rfl from rfl]
    refine (Finsupp.sum_mapRange_index fun i ↦ zero_smul (PowerSeries ℂ) (e i)).trans ?_
    rfl
  refine ⟨h1, ?_⟩
  rw [← hF, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have h := DFunLike.congr_fun (he (hG.trans (by rw [← hF, ← map_smul]) :
    Finsupp.linearCombination (PowerSeries ℂ) e G =
      Finsupp.linearCombination (PowerSeries ℂ) e (parameterHom a • F))) i
  obtain ⟨c, hc⟩ := (g i).2
  have hi : F i ∈ parameterHom.range := by
    refine mem_range_of_mul_mem_range (a := c) ?_ ha ?_
    · simpa [F] using mul_mem (f i).2 (hs i)
    · rw [hc]
      simpa [G, mul_comm] using h.symm
  exact (parameterSpan e).smul_mem (⟨_, hi⟩ : ↥parameterHom.range) (Submodule.subset_span ⟨i, rfl⟩)

/-- An element of the middle lattice scaled by a factor from `ℤ[v, v⁻¹]` that is integral is the
multiple by that factor of an element of the integral part. -/
theorem exists_mem_integralPart_eq_smul (he : LinearIndependent (PowerSeries ℂ) e)
    (hs : ∀ i, s i ∈ rootCyclotomicRing) {a : ℤ[T;T⁻¹]} (ha : a ≠ 0) {y : M}
    (hy : y ∈ dilatation e s) (hx : x = parameterHom a • y) (h2 : x ∈ parameterSpan e) :
    ∃ z ∈ integralPart e s, x = parameterHom a • z :=
  ⟨y, mem_integralPart_of_smul_mem he hs ha hy (hx ▸ h2), hx⟩

section Map

/-- A linear map that takes a family into an integral lattice takes its integral lattice
there. -/
theorem map_mem_parameterSpan {N : Type*} [AddCommGroup N] [Module (PowerSeries ℂ) N] {κ : Type*}
    {e' : κ → N} (f : M →ₗ[PowerSeries ℂ] N) (h : ∀ i, f (e i) ∈ parameterSpan e')
    (hx : x ∈ parameterSpan e) : f x ∈ parameterSpan e' := by
  induction hx using Submodule.span_induction with
  | mem y hy => obtain ⟨i, rfl⟩ := hy; exact h i
  | zero => simp
  | add y z _ _ hy hz => rw [map_add]; exact add_mem hy hz
  | smul c y _ hy =>
    rw [Subring.smul_def, map_smul, ← Subring.smul_def]
    exact Submodule.smul_mem _ c hy

variable {N : Type*} [AddCommGroup N] [Module (PowerSeries ℂ) N] {κ : Type*} {e' : κ → N}
  {r : κ → PowerSeries ℂ}

/-- A linear map that respects both lattices respects the integral part. -/
theorem map_mem_integralPart (f : M →ₗ[PowerSeries ℂ] N)
    (h1 : ∀ i, f (e i) ∈ parameterSpan e') (h2 : ∀ i, s i • f (e i) ∈ dilatation e' r)
    (hx : x ∈ integralPart e s) : f x ∈ integralPart e' r := by
  refine ⟨(Submodule.span_le (p := (dilatation e' r).comap
      (f.restrictScalars rootCyclotomicRing))).2 ?_ hx.1, map_mem_parameterSpan f h1 hx.2⟩
  rintro _ ⟨i, rfl⟩
  simpa [map_smul] using h2 i

variable {M' : Type*} [AddCommGroup M'] [Module (PowerSeries ℂ) M'] {ι' : Type*} {e₂ : ι' → M'}
  {s₂ : ι' → PowerSeries ℂ}

/-- A bilinear map that respects both lattices respects the integral part. -/
theorem map₂_mem_integralPart (f : M →ₗ[PowerSeries ℂ] M' →ₗ[PowerSeries ℂ] N)
    (h1 : ∀ i j, f (e i) (e₂ j) ∈ parameterSpan e')
    (h2 : ∀ i j, (s i * s₂ j) • f (e i) (e₂ j) ∈ dilatation e' r)
    (hx : x ∈ integralPart e s) {y : M'} (hy : y ∈ integralPart e₂ s₂) :
    f x y ∈ integralPart e' r := by
  refine map_mem_integralPart (f.flip y) (fun i ↦ ?_) (fun i ↦ ?_) hx
  · exact map_mem_parameterSpan (f (e i)) (h1 i) hy.2
  · have : (s i • f (e i)) y ∈ dilatation e' r :=
      (Submodule.span_le (p := (dilatation e' r).comap
        ((s i • f (e i)).restrictScalars rootCyclotomicRing))).2
        (by
          rintro _ ⟨j, rfl⟩
          simpa [map_smul, smul_smul, mul_comm] using h2 i j) hy.1
    simpa using this

end Map

/-- A multilinear map takes spans over a subring of scalars into the span of its values. -/
theorem multilinearMap_mem_span {n : ℕ} {A : Fin n → Type*} [∀ i, AddCommGroup (A i)]
    [∀ i, Module (PowerSeries ℂ) (A i)] (f : MultilinearMap (PowerSeries ℂ) A M)
    (R : Subring (PowerSeries ℂ)) {κ : Fin n → Type*} (g : ∀ i, κ i → A i) {x : ∀ i, A i}
    (hx : ∀ i, x i ∈ Submodule.span R (Set.range (g i))) :
    f x ∈ Submodule.span R (Set.range fun j : ∀ i, κ i ↦ f fun i ↦ g i (j i)) := by
  classical
  choose c hc using fun i ↦ Finsupp.mem_span_range_iff_exists_finsupp.1 (hx i)
  rw [show x = fun i ↦ ∑ j ∈ (c i).support, (c i j : PowerSeries ℂ) • g i j from
    funext fun i ↦ (hc i).symm.trans rfl, MultilinearMap.map_sum_finset]
  refine Submodule.sum_mem _ fun j _ ↦ ?_
  rw [MultilinearMap.map_smul_univ,
    show ∏ i, (c i (j i) : PowerSeries ℂ) = ((∏ i, c i (j i) : R) : PowerSeries ℂ) from
      (map_prod R.subtype _ _).symm]
  exact Submodule.smul_mem _ (∏ i, c i (j i)) (Submodule.subset_span ⟨j, rfl⟩)

end Canon.FormalQuantumGroup

end
