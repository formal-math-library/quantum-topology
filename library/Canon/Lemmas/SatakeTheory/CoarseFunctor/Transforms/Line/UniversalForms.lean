import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.UniversalPoints
import Mathlib.LinearAlgebra.Projection

/-!
# Linear forms with value one at a vector

A linear form with value one at a vector splits it off, and each complement of the vector is the
kernel of such a form.  The forms with value one at a vector over an algebra are given by the maps
out of an algebra over it.  This is smooth, and a polynomial algebra if a coordinate of the vector
is invertible.

## Main definition

* `SatakeTheory.Transforms.IsUniversalForm`: the universal form with value one at a vector.

## Main results

* `SatakeTheory.Transforms.exists_ker_eq`: complements of a vector.
* `SatakeTheory.Transforms.exists_isUniversalForm`: universal forms exist.
* `SatakeTheory.Transforms.IsUniversalForm.formallySmooth`,
  `SatakeTheory.Transforms.IsUniversalForm.mem_polynomialMaps`: their algebras.
-/

noncomputable section

universe u

open CategoryTheory

namespace SatakeTheory.Transforms

section Forms

variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {φ ψ : M →ₗ[R] R} {v : M}

/-- A linear form with value one at a vector splits it off. -/
theorem isCompl_span_ker (h : φ v = 1) : Function.Injective (fun s : R => s • v) ∧
    IsCompl (Submodule.span R {v}) (LinearMap.ker φ) := by
  refine ⟨fun s t e => by simpa [h] using congrArg φ e, Submodule.disjoint_def.2 fun x hx hx' => ?_,
    Submodule.codisjoint_iff_exists_add_eq.2 fun x => ?_⟩
  · obtain ⟨s, rfl⟩ := Submodule.mem_span_singleton.1 hx
    simp_all
  · exact ⟨φ x • v, x - φ x • v, Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self v),
      by simp [h], add_sub_cancel _ _⟩

/-- Linear forms with value one at a vector are determined by their kernels. -/
theorem eq_of_ker_le (h : φ v = 1) (h' : ψ v = 1) (hk : LinearMap.ker φ ≤ LinearMap.ker ψ) :
    φ = ψ := by
  refine LinearMap.ext fun x => ?_
  have hx : ψ (x - φ x • v) = 0 := hk (by simp [h])
  rw [map_sub, map_smul, h', smul_eq_mul, mul_one, sub_eq_zero] at hx
  exact hx.symm

/-- A complement of a vector is the kernel of a linear form. -/
theorem exists_ker_eq {K : Submodule R M} (hv : Function.Injective fun s : R => s • v)
    (hK : IsCompl (Submodule.span R {v}) K) :
    ∃ φ : M →ₗ[R] R, φ v = 1 ∧ LinearMap.ker φ = K := by
  have hi : IsCompl (LinearMap.range (LinearMap.toSpanSingleton R M v)) K := by
    rwa [LinearMap.range_toSpanSingleton]
  refine ⟨LinearMap.linearProjOfIsCompl K _ hv hi, ?_, LinearMap.ker_linearProjOfIsCompl _ _ _ _⟩
  simpa using LinearMap.linearProjOfIsCompl_apply_left K (LinearMap.toSpanSingleton R M v) hv hi 1

end Forms

section Algebras

variable {k : Type u} [CommRing k] {R B : CommAlgCat.{u} k} {n : ℕ}

/-- `v` is the universal linear form with value one at the vector `x`. -/
def IsUniversalForm (x : Fin n → R) (j : R ⟶ B) (v : Fin n → B) : Prop :=
  ∑ i, j (x i) * v i = 1 ∧ ∀ (C : CommAlgCat.{u} k) (f : R ⟶ C) (w : Fin n → C),
    ∑ i, f (x i) * w i = 1 → ∃! t : B ⟶ C, j ≫ t = f ∧ ∀ i, t (v i) = w i

/-- There is a universal linear form with value one at each vector. -/
theorem exists_isUniversalForm (x : Fin n → R) : ∃ (B : CommAlgCat.{u} k) (j : R ⟶ B)
    (v : Fin n → B), j.hom.toRingHom.FinitePresentation ∧ IsUniversalForm x j v := by
  obtain ⟨P, i, X, hX, hi⟩ := BunUnipotent.exists_isFreeExtension R n
  obtain ⟨B, q, hq, hq₀, hu⟩ := BunUnipotent.exists_vanishing P (n := 1)
    fun _ => ∑ t, i (x t) * X t - 1
  refine ⟨B, i ≫ q, fun t => q (X t), hq.comp hi, ?_, fun C f w hw => ?_⟩
  · simpa [sub_eq_zero] using hq₀ 0
  · obtain ⟨h, ⟨rfl, hh⟩, hh₀⟩ := hX C f w
    obtain ⟨t, rfl, ht₀⟩ := hu C h fun _ => by simpa [sub_eq_zero, hh] using hw
    exact ⟨t, ⟨Category.assoc _ _ _, hh⟩, fun t' ht' => ht₀ _ (hh₀ _
      ⟨(Category.assoc _ _ _).symm.trans ht'.1, ht'.2⟩)⟩

variable {x : Fin n → R} {j : R ⟶ B} {v : Fin n → B} (h : IsUniversalForm x j v)

include h

/-- The algebra of a universal form is formally smooth. -/
theorem IsUniversalForm.formallySmooth : j.hom.toRingHom.FormallySmooth := by
  let := j.hom.toRingHom.toAlgebra
  refine Algebra.FormallySmooth.of_comp_surjective fun C _ _ I hI g => ?_
  let _ : Algebra k C := ((algebraMap R C).comp (algebraMap k R)).toAlgebra
  have : IsScalarTower k R C := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : IsScalarTower k R B := .of_algebraMap_eq fun r => (j.hom.commutes r).symm
  choose w hw using fun i => Ideal.Quotient.mk_surjective (g (v i))
  let f : R ⟶ CommAlgCat.of k C := CommAlgCat.ofHom (IsScalarTower.toAlgHom k R C)
  let q : CommAlgCat.of k C ⟶ CommAlgCat.of k (C ⧸ I) := CommAlgCat.ofHom (Ideal.Quotient.mkₐ k I)
  let g' : B ⟶ CommAlgCat.of k (C ⧸ I) := CommAlgCat.ofHom (g.restrictScalars k)
  have hg : j ≫ g' = f ≫ q := CommAlgCat.hom_ext (AlgHom.ext g.commutes)
  let s : C := ∑ i, algebraMap R C (x i) * w i
  have hs : Ideal.Quotient.mk I s = 1 := by
    refine Eq.trans ?_ ((congrArg g h.1).trans (map_one g))
    rw [map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => (map_mul _ _ _).trans
      ((congrArg₂ (· * ·) (g.commutes (x i)).symm (hw i)).trans (map_mul g _ _).symm)
  have hm : s - 1 ∈ I := Ideal.Quotient.eq.1 (hs.trans (map_one _).symm)
  have hs' : (2 - s) * s = 1 := by
    have h' : (s - 1) * (s - 1) ∈ I ^ 2 := pow_two I ▸ Ideal.mul_mem_mul hm hm
    rw [hI, Ideal.mem_bot] at h'
    linear_combination -h'
  obtain ⟨t, ⟨ht, ht'⟩, -⟩ := h.2 (.of k C) f (fun i => (2 - s) * w i)
    ((Finset.sum_congr rfl fun i _ => mul_left_comm _ _ _).trans
      ((Finset.mul_sum _ _ _).symm.trans hs'))
  refine ⟨{ t.hom with commutes' := fun r => AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom ht) r },
    ?_⟩
  have key : t ≫ q = g' := by
    refine (h.2 _ (f ≫ q) (fun i => g (v i)) ?_).unique ⟨?_, fun i => ?_⟩ ⟨hg, fun i => rfl⟩
    · rw [← hg]
      exact (Finset.sum_congr rfl fun i _ => (map_mul g _ _).symm).trans
        ((map_sum g _ _).symm.trans ((congrArg g h.1).trans (map_one g)))
    · rw [← Category.assoc, ht]
    · refine (congrArg (Ideal.Quotient.mk I) (ht' i)).trans ?_
      rw [map_mul, map_sub, hs, hw, map_ofNat]
      norm_num
  exact AlgHom.ext fun b => AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom key) b

/-- If a coordinate of the vector is invertible, the algebra is a polynomial algebra. -/
theorem IsUniversalForm.mem_polynomialMaps {i : Fin n} (hi : IsUnit (x i)) :
    polynomialMaps k j := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by have := i.2; omega⟩
  refine ⟨m, v ∘ i.succAbove, fun C f y => ?_⟩
  obtain ⟨u, hu⟩ := hi.map f.hom
  have key (t : B ⟶ C) (ht : j ≫ t = f) (ht' : ∀ s, t (v (i.succAbove s)) = y s) :
      t (v i) = ↑u⁻¹ * (1 - ∑ s, f (x (i.succAbove s)) * y s) := by
    rw [Units.eq_inv_mul_iff_mul_eq, hu, eq_sub_iff_add_eq]
    have h' := congrArg t h.1
    rw [Fin.sum_univ_succAbove _ i] at h'
    subst ht
    simpa [ht'] using h'
  obtain ⟨t, ⟨ht, ht'⟩, ht₀⟩ := h.2 C f
    (i.insertNth (α := fun _ => C) (↑u⁻¹ * (1 - ∑ s, f (x (i.succAbove s)) * y s)) y) (by
      rw [Fin.sum_univ_succAbove _ i]
      have hu' : f (x i) = u := hu.symm
      simp [hu'])
  refine ⟨t, ⟨ht, fun s => (ht' _).trans (Fin.insertNth_apply_succAbove ..)⟩, fun t' h' =>
    ht₀ t' ⟨h'.1, fun s => ?_⟩⟩
  cases s using i.succAboveCases with
  | x => rw [Fin.insertNth_apply_same, key t' h'.1 h'.2]
  | p s => rw [Fin.insertNth_apply_succAbove, ← h'.2 s, Function.comp_apply]

end Algebras

end SatakeTheory.Transforms

end
