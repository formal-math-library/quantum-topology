/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.Acyclic
import Canon.Lemmas.MatrixFactorization.WeightedCechExact

/-!
# Čech homology along an augmentation

Let a surjection of modules with weights commute with the differentials, which square to zero, and
shift the weights by a character.  Suppose the source has a finite grading, stable on the kernel,
in which the differential has no component of degree below `s`, and that the component of degree
`s` is exact on the kernel.  Then the kernel is exact, so the cone of the surjection is, and the
surjection is bijective on the Čech homology of every weight.

## Main definitions

* `LocalizedCech.WeightedModule.IsAugmentation`: the data.

## Main results

* `LocalizedCech.WeightedModule.IsAugmentation.isExactCone`: the cone is exact.
* `LocalizedCech.WeightedModule.IsAugmentation.nonempty_homology`: the homologies agree.
-/

noncomputable section

open Finset MatrixFactorization MvPolynomial
open MatrixFactorization.Perturbation (FiniteGrading exact_of_leading)

namespace LocalizedCech

namespace WeightedModule

variable {ι : Type} [LinearOrder ι] {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}
  {M M' : WeightedModule χ δ}

/-- A surjection that shifts the weights by `w`, with a grading `e` of the source in the degrees
`lo ≤ i < hi` whose component of degree `s`, the least of the differential, is exact on the
kernel. -/
structure IsAugmentation (f : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier) (w : Γ →* ℂˣ)
    (e : ℤ → Module.End (MvPolynomial ι ℂ) M.carrier) (lo hi s : ℤ) : Prop where
  surjective : Function.Surjective f
  shift : ShiftsWeights f w
  differential : ∀ m, f (M.differential m) = M'.differential (f m)
  sq : M.differential * M.differential = 0
  proj : ∀ i j, e i * e j = if i = j then e i else 0
  eq_zero : ∀ i, i < lo ∨ hi ≤ i → e i = 0
  sum_eq : ∑ i ∈ Finset.Ico lo hi, e i = 1
  proj_ker : ∀ i m, f m = 0 → f (e i m) = 0
  lower : ∀ i j, j < i + s → e j * M.differential * e i = 0
  exact : ∀ i m, e i m = m → f m = 0 → e (i + s) (M.differential m) = 0 →
    ∃ y, e (i - s) y = y ∧ f y = 0 ∧ e i (M.differential y) = m

namespace IsAugmentation

variable {f : M.carrier →ₗ[MvPolynomial ι ℂ] M'.carrier} {w : Γ →* ℂˣ}
  {e : ℤ → Module.End (MvPolynomial ι ℂ) M.carrier} {lo hi s : ℤ}
  (h : IsAugmentation f w e lo hi s)
include h

omit [LinearOrder ι] in
/-- A projection of the grading followed by another. -/
theorem proj_apply (i j : ℤ) (m : M.carrier) : e i (e j m) = if i = j then e i m else 0 := by
  rw [← Module.End.mul_apply, h.proj]
  split_ifs <;> simp

/-- The grading of the kernel. -/
def grading : FiniteGrading (LinearMap.ker f) where
  lo := lo
  hi := hi
  π i := ((e i).restrict fun _ hm => h.proj_ker i _ hm).toAddMonoidHom
  π_self i m := Subtype.ext ((h.proj_apply i i m.1).trans (if_pos rfl))
  π_of_ne hij m := Subtype.ext ((h.proj_apply _ _ m.1).trans (if_neg hij))
  π_eq_zero {i} hi' m := Subtype.ext (LinearMap.congr_fun (h.eq_zero i hi') m.1)
  sum_π m := Subtype.ext <| by
    rw [AddSubmonoidClass.coe_finsetSum]
    show ∑ i ∈ Finset.Ico lo hi, e i m.1 = m.1
    rw [← LinearMap.sum_apply, h.sum_eq, Module.End.one_apply]

omit [LinearOrder ι] in
theorem differential_mem_ker (m : M.carrier) (hm : m ∈ LinearMap.ker f) :
    M.differential m ∈ LinearMap.ker f := by
  rw [LinearMap.mem_ker] at hm ⊢
  rw [h.differential, hm, map_zero]

omit [LinearOrder ι] in
/-- **The kernel is exact.** -/
theorem exists_eq_differential {m : M.carrier} (hf : f m = 0) (hm : M.differential m = 0) :
    ∃ y, f y = 0 ∧ M.differential y = m := by
  let D : LinearMap.ker f →+ LinearMap.ker f :=
    (M.differential.restrict h.differential_mem_ker).toAddMonoidHom
  have hlow : ∀ i j, j < i + s → ∀ x, h.grading.π j (D (h.grading.π i x)) = 0 :=
    fun i j hij x => Subtype.ext (LinearMap.congr_fun (h.lower i j hij) x.1)
  have hex : Function.Exact D D := exact_of_leading h.grading h.grading h.grading D D
    (fun x => Subtype.ext (LinearMap.congr_fun h.sq x.1)) hlow hlow fun i x hx hdx => by
      obtain ⟨y, hy, hfy, hyx⟩ := h.exact i x.1 (congrArg Subtype.val hx) x.2
        (congrArg Subtype.val hdx)
      exact ⟨⟨y, hfy⟩, Subtype.ext hy, Subtype.ext hyx⟩
  obtain ⟨y, hy⟩ := (hex ⟨m, hf⟩).1 (Subtype.ext hm)
  exact ⟨y.1, y.2, congrArg Subtype.val hy⟩

omit [LinearOrder ι] in
/-- The cone of an augmentation is exact. -/
theorem isExactCone : IsExactCone f := fun a b ha hab => by
  obtain ⟨b₀, rfl⟩ := h.surjective b
  obtain ⟨y, hfy, hy⟩ := h.exists_eq_differential (m := a - M.differential b₀)
    (by rw [map_sub, h.differential, hab, sub_self])
    (by rw [map_sub, ha, show M.differential (M.differential b₀) = 0 from
      LinearMap.congr_fun h.sq b₀, sub_self])
  exact ⟨b₀ + y, 0, by rw [map_add, hy, add_sub_cancel],
    by rw [map_add, hfy, add_zero, map_zero, add_zero]⟩

omit [LinearOrder ι] in
theorem sq_target : M'.differential * M'.differential = 0 := LinearMap.ext fun m => by
  obtain ⟨m, rfl⟩ := h.surjective m
  rw [Module.End.mul_apply, ← h.differential, ← h.differential, ← Module.End.mul_apply, h.sq,
    LinearMap.zero_apply, LinearMap.zero_apply, map_zero]

/-- **An augmentation is bijective on the homology of every weight.** -/
theorem nonempty_homology (I : Finset ι) (c : Γ →* ℂˣ) :
    Nonempty (M.Homology I c ≃ₗ[ℂ] M'.Homology I (c * w)) :=
  nonempty_homology_equiv_of_exact_cone h.sq h.sq_target h.shift h.isExactCone h.differential I c

end IsAugmentation

end WeightedModule

end LocalizedCech
