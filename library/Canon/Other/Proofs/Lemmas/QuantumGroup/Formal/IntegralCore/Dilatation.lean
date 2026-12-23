import Canon.Other.Proofs.Lemmas.QuantumGroup.Formal.IntegralCore.CyclotomicRing
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# The stability principle of dilated lattices

For a family `e` in a module over the series in `√ℏ` and scaling factors `a i` in `ℤ[v, v⁻¹]` with
square roots `s i`, the middle lattice of the dilatation triple is spanned over the ring of the
integral core by the `s i • e i`. A linear or bilinear map that carries the lattice of the `e i`
and the lattice of the `a i • e i` into those of an independent family carries the middle lattice
into the middle one (Habiro–Lê, Proposition 5.20).

## Main definitions

* `Canon.FormalQuantumGroup.parameterSpan`: the lattice of a family over `ℤ[v, v⁻¹]`.
* `Canon.FormalQuantumGroup.dilatation`: the middle lattice.

## Main results

* `Canon.FormalQuantumGroup.map₂_mem_dilatation`: the stability principle.
-/

noncomputable section

open scoped LaurentPolynomial

namespace Canon.FormalQuantumGroup

variable {M : Type*} [AddCommGroup M] [Module (PowerSeries ℂ) M]
  {ι : Type*}

/-- The lattice of a family over `ℤ[v, v⁻¹]`. -/
def parameterSpan (e : ι → M) : Submodule ↥parameterHom.range M :=
  Submodule.span _ (Set.range e)

/-- The lattice over the ring of the integral core spanned by a family scaled by `s`. -/
def dilatation (e : ι → M) (s : ι → PowerSeries ℂ) : Submodule ↥rootCyclotomicRing M :=
  Submodule.span _ (Set.range fun i ↦ s i • e i)

/-- The generators. -/
theorem smul_mem_dilatation (e : ι → M) (s : ι → PowerSeries ℂ) (i : ι) :
    s i • e i ∈ dilatation e s :=
  Submodule.subset_span ⟨i, rfl⟩

/-- Sums with coefficients in the ring are in the lattice. -/
theorem sum_smul_mem_dilatation (e : ι → M) (s : ι → PowerSeries ℂ) (c : ι →₀ PowerSeries ℂ)
    (hc : ∀ i, ∃ x ∈ rootCyclotomicRing, c i = x * s i) :
    (c.sum fun i r ↦ r • e i) ∈ dilatation e s := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  obtain ⟨x, hx, hci⟩ := hc i
  dsimp only
  rw [hci, mul_smul]
  exact Submodule.smul_mem _ (⟨x, hx⟩ : rootCyclotomicRing) (smul_mem_dilatation e s i)

/-- The stability principle for scalars: if `f a = g b` then `f √a` is a multiple of `√b`. -/
theorem exists_eq_mul_root {f g r s a b : PowerSeries ℂ} (hf : f ∈ rootCyclotomicRing)
    (hg : g ∈ rootCyclotomicRing) (hs : s ^ 2 = a) (hr : r ^ 2 = b) (hb : b ≠ 0)
    (h : f * a = g * b) : ∃ x ∈ rootCyclotomicRing, f * s = x * r := by
  have hdvd : r ^ 2 ∣ (f * s) ^ 2 := ⟨f * g, by rw [mul_pow, hs, hr]; linear_combination f * h⟩
  obtain ⟨x, hx⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff two_ne_zero).1 hdvd
  exact ⟨x, mem_of_mul_eq_of_sq hf hg hs hr hb h (by rw [hx, mul_comm]), by rw [hx, mul_comm]⟩

section Map

variable {N : Type*} [AddCommGroup N] [Module (PowerSeries ℂ) N] {κ : Type*} {e' : κ → N}
  {a : ι → ℤ[T;T⁻¹]} {b : κ → ℤ[T;T⁻¹]} {s : ι → PowerSeries ℂ} {r : κ → PowerSeries ℂ}
  {e : ι → M}

/-- An element of the lattice that stays in the dilated lattice when multiplied by `a` is, times a
square root of `a`, in the middle lattice. -/
theorem smul_mem_dilatation_of_mem (he : LinearIndependent (PowerSeries ℂ) e')
    (hb : ∀ k, b k ≠ 0) (hr : ∀ k, r k ^ 2 = parameterHom (b k)) {y : N} {a : ℤ[T;T⁻¹]}
    {s : PowerSeries ℂ} (hs : s ^ 2 = parameterHom a) (h1 : y ∈ parameterSpan e')
    (h2 : parameterHom a • y ∈ parameterSpan fun k ↦ parameterHom (b k) • e' k) :
    s • y ∈ dilatation e' r := by
  obtain ⟨f, hf⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h1
  obtain ⟨g, hg⟩ := Finsupp.mem_span_range_iff_exists_finsupp.1 h2
  let F : κ →₀ PowerSeries ℂ := f.mapRange Subtype.val rfl
  let G : κ →₀ PowerSeries ℂ := Finsupp.onFinset g.support
    (fun k ↦ (g k : PowerSeries ℂ) * parameterHom (b k)) fun k hk ↦
    Finsupp.mem_support_iff.2 fun h0 ↦ hk (by simp [h0])
  have hF : Finsupp.linearCombination (PowerSeries ℂ) e' F = y := by
    rw [← hf, Finsupp.linearCombination_apply,
      show F = f.mapRange Subtype.val rfl from rfl]
    refine (Finsupp.sum_mapRange_index fun k ↦ zero_smul (PowerSeries ℂ) (e' k)).trans ?_
    rfl
  have hG : Finsupp.linearCombination (PowerSeries ℂ) e' G = parameterHom a • y := by
    rw [← hg, Finsupp.linearCombination_apply,
      Finsupp.sum_of_support_subset G Finsupp.support_onFinset_subset _ (by simp)]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [G, mul_smul, Subring.smul_def]
  have hk : ∀ k, F k * parameterHom a = (g k : PowerSeries ℂ) * parameterHom (b k) := fun k ↦ by
    have h := he (hG.trans (by rw [← hF, ← map_smul]) :
      Finsupp.linearCombination (PowerSeries ℂ) e' G =
        Finsupp.linearCombination (PowerSeries ℂ) e' (parameterHom a • F))
    simpa [G, mul_comm] using (DFunLike.congr_fun h k).symm
  rw [← hF, ← map_smul, Finsupp.linearCombination_apply]
  refine sum_smul_mem_dilatation _ _ _ fun k ↦ ?_
  have hmem : ∀ x : ↥parameterHom.range, (x : PowerSeries ℂ) ∈ rootCyclotomicRing := by
    rintro ⟨_, c, rfl⟩
    exact parameterHom_mem c
  obtain ⟨x, hx, hxk⟩ := exists_eq_mul_root (f := F k) (hmem (f k)) (hmem (g k)) hs (hr k)
    (by rw [ne_eq, map_eq_zero_iff _ parameterHom_injective]; exact hb k) (hk k)
  exact ⟨x, hx, by simpa [mul_comm] using hxk⟩

variable {M' : Type*} [AddCommGroup M'] [Module (PowerSeries ℂ) M'] {ι' : Type*} {e₂ : ι' → M'}
  {a₂ : ι' → ℤ[T;T⁻¹]} {s₂ : ι' → PowerSeries ℂ}

/-- The stability principle for a bilinear map. -/
theorem map₂_mem_dilatation (f : M →ₗ[PowerSeries ℂ] M' →ₗ[PowerSeries ℂ] N)
    (he : LinearIndependent (PowerSeries ℂ) e') (hb : ∀ k, b k ≠ 0)
    (hs : ∀ i, s i ^ 2 = parameterHom (a i)) (hs₂ : ∀ j, s₂ j ^ 2 = parameterHom (a₂ j))
    (hr : ∀ k, r k ^ 2 = parameterHom (b k)) (h1 : ∀ i j, f (e i) (e₂ j) ∈ parameterSpan e')
    (h2 : ∀ i j, parameterHom (a i * a₂ j) • f (e i) (e₂ j) ∈
      parameterSpan fun k ↦ parameterHom (b k) • e' k)
    {x : M} (hx : x ∈ dilatation e s) {y : M'} (hy : y ∈ dilatation e₂ s₂) :
    f x y ∈ dilatation e' r := by
  refine Submodule.apply_mem_map₂ (f.restrictScalars₁₂ rootCyclotomicRing rootCyclotomicRing)
    hx hy |> fun h ↦ ?_ |> id
  revert h
  rw [dilatation, dilatation, Submodule.map₂_span_span]
  refine fun h ↦ (Submodule.span_le.2 ?_) h
  rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, rfl⟩, rfl⟩
  simp only [LinearMap.restrictScalars₁₂_apply_apply, map_smul, LinearMap.smul_apply, smul_smul,
    SetLike.mem_coe]
  exact smul_mem_dilatation_of_mem he hb hr
    (by rw [mul_pow, hs, hs₂, map_mul, mul_comm]) (h1 i j) (h2 i j)

end Map

end Canon.FormalQuantumGroup

end
