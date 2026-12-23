/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.RingTheory.CohenMacaulay.Regular
import Canon.Lemmas.RingTheory.FreeResolutionDual.Syzygy
import Canon.Lemmas.RingTheory.RegularSequenceHeight
import Mathlib.RingTheory.Depth.Rees

/-!
# The dual of a free resolution over a regular local ring

Let `F` be a resolution by finite free modules of a module `N` over a regular local ring `A` of
dimension `c`. The dual complex is exact above degree `c`; if `N` is supported at the closed
point it is exact below `c` too, and when moreover `N ≠ 0` it is not exact in degree `c`.

## Main results

* `IsRegularLocalRing.exact_dualMap_of_le`
* `IsRegularLocalRing.cochainsExactAt_of_lt`
* `IsRegularLocalRing.not_cochainsExactAt`
-/

open IsLocalRing RingTheory.Sequence CategoryTheory Abelian

universe u v w

namespace IsRegularLocalRing

variable {A : Type u} [CommRing A] [IsRegularLocalRing A] {c : ℕ} {F : ℕ → Type v}
  [∀ q, AddCommGroup (F q)] [∀ q, Module A (F q)] [∀ q, Module.Free A (F q)]
  [∀ q, Module.Finite A (F q)] {d : ∀ q, F (q + 1) →ₗ[A] F q}
  {N : Type w} [AddCommGroup N] [Module A N] [Module.Finite A N] {e : F 0 →ₗ[A] N}

/-- Above the dimension the dual of an exact sequence of finite free modules is exact. -/
theorem exact_dualMap_of_le (hc : ringKrullDim A = c)
    (hd : ∀ q, Function.Exact (d (q + 1)) (d q)) {q : ℕ} (hq : c ≤ q) :
    Function.Exact (d q).dualMap (d (q + 1)).dualMap :=
  (LinearMap.cochainsExactAt_succ_iff d (fun i => (hd i).linearMap_comp_eq_zero) q).1
    (cochainsExactAt_succ_of_ringKrullDim_le hc d hd A hq)

/-- A module supported at the closed point of a regular local ring of dimension `c` is killed by
a regular sequence of length `c`. -/
theorem exists_isRegular_annihilating [Nontrivial N] (hc : ringKrullDim A = c)
    (hN : Module.support A N ⊆ {closedPoint A}) :
    ∃ rs : List A, rs.length = c ∧ IsRegular A rs ∧ (∀ r ∈ rs, r ∈ maximalIdeal A) ∧
      ∀ r ∈ rs, ∀ n : N, r • n = 0 := by
  obtain ⟨-, -, rs₀, hreg₀, hnu, hlen⟩ := IsRegularLocalRing.isCohenMacaulayLocalRing A
  rw [hc] at hlen
  set I : Ideal A := Module.annihilator A N with hI
  have hIm : I ≤ maximalIdeal A := by
    refine le_maximalIdeal fun h => ?_
    have h1 : (1 : A) ∈ I := h ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := exists_ne (0 : N)
    exact hn (by simpa using Module.mem_annihilator.1 h1 n)
  have hsupp : Module.support A (A ⧸ I) = PrimeSpectrum.zeroLocus (I : Set A) := by
    rw [Module.support_eq_zeroLocus, Ideal.annihilator_quotient]
  have hsub : Module.support A (A ⧸ I) ⊆ PrimeSpectrum.zeroLocus (maximalIdeal A : Set A) := by
    intro p hp
    rw [hsupp, hI, ← Module.support_eq_zeroLocus] at hp
    rw [hN hp]
    exact (PrimeSpectrum.mem_zeroLocus _ _).2 le_rfl
  have hlt : ∀ J : Ideal A, J ≤ maximalIdeal A →
      J • (⊤ : Submodule A (ModuleCat.of A A)) < ⊤ := by
    intro J hJ
    refine lt_top_iff_ne_top.2 fun h => (maximalIdeal.isMaximal A).ne_top (top_le_iff.1 ?_)
    rw [← (show J * ⊤ = (⊤ : Ideal A) from h), Ideal.mul_top]
    exact hJ
  have hext := ModuleCat.subsingleton_ext_of_exists_isRegular (maximalIdeal A)
    (ModuleCat.of A (A ⧸ I)) hsub (ModuleCat.of A A) (hlt _ le_rfl) rs₀ hnu hreg₀
  obtain ⟨rs, hl, hmem, hreg⟩ := ModuleCat.exists_isRegular_of_exists_subsingleton_ext I
    rs₀.length (ModuleCat.of A A) (hlt I hIm) (ModuleCat.of A (A ⧸ I)) hsupp hext
  refine ⟨rs, ?_, hreg, fun r hr => hIm (hmem r hr),
    fun r hr => Module.mem_annihilator.1 (hmem r hr)⟩
  rw [hl]
  exact_mod_cast hlen

omit [∀ q, Module.Finite A (F q)]

/-- Below the dimension the cochains on a resolution of a module supported at the closed point
are exact. -/
theorem cochainsExactAt_of_lt (hc : ringKrullDim A = c) (he : Function.Exact (d 0) e)
    (hd : ∀ q, Function.Exact (d (q + 1)) (d q))
    (hN : Module.support A N ⊆ {closedPoint A}) {q : ℕ} (hq : q < c) :
    LinearMap.CochainsExactAt d A q := by
  rcases subsingleton_or_nontrivial N with hs | hnt
  · -- the regular parameters kill the zero module
    obtain ⟨-, -, rs, hreg, -, hlen⟩ := IsRegularLocalRing.isCohenMacaulayLocalRing A
    rw [hc] at hlen
    exact LinearMap.cochainsExactAt_of_lt_length he hd hreg.toIsWeaklyRegular
      (fun r _ n => Subsingleton.elim _ _) (hq.trans_eq (by exact_mod_cast hlen.symm))
  · obtain ⟨rs, hl, hreg, -, hann⟩ := exists_isRegular_annihilating (N := N) hc hN
    exact LinearMap.cochainsExactAt_of_lt_length he hd hreg.toIsWeaklyRegular hann
      (hq.trans_eq hl.symm)

/-- At the dimension the cochains on a resolution of a non-zero module supported at the closed
point are not exact. -/
theorem not_cochainsExactAt [Nontrivial N] (hc : ringKrullDim A = c)
    (he : Function.Exact (d 0) e) (hes : Function.Surjective e)
    (hd : ∀ q, Function.Exact (d (q + 1)) (d q))
    (hN : Module.support A N ⊆ {closedPoint A}) : ¬ LinearMap.CochainsExactAt d A c := by
  intro h
  obtain ⟨rs, hl, hreg, hmem, hann⟩ := exists_isRegular_annihilating (N := N) hc hN
  rw [← hl] at h
  have hsub := LinearMap.subsingleton_of_cochainsExactAt_length he hes hd hreg.toIsWeaklyRegular
    hann h
  obtain ⟨r, hr, hrreg⟩ := IsSMulRegular.subsingleton_linearMap_iff.1 hsub
  have hrm : r ∈ maximalIdeal A := by
    refine le_maximalIdeal (fun h' => ?_) hr
    have h1 : (1 : A) ∈ Module.annihilator A N := h' ▸ Submodule.mem_top
    obtain ⟨n, hn⟩ := exists_ne (0 : N)
    exact hn (by simpa using Module.mem_annihilator.1 h1 n)
  have hw : IsWeaklyRegular A (rs ++ [r]) := by
    rw [isWeaklyRegular_append_iff, isWeaklyRegular_cons_iff]
    exact ⟨hreg.toIsWeaklyRegular, hrreg, IsWeaklyRegular.nil _ _⟩
  have hmem' : ∀ x ∈ rs ++ [r], x ∈ maximalIdeal A := by
    simpa [or_imp, forall_and] using ⟨hmem, hrm⟩
  have hlen := (IsRegular.of_isWeaklyRegular_of_mem_maximalIdeal A hmem' hw).length_le_ringKrullDim
  rw [hc, List.length_append, hl, List.length_singleton] at hlen
  have : c + 1 ≤ c := by exact_mod_cast hlen
  omega

end IsRegularLocalRing
