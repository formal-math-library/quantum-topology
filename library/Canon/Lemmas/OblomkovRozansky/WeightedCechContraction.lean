/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MatrixFactorization.WeightedCechFiniteness
import Canon.Lemmas.OblomkovRozansky.CechHomotopyInvariance
import Mathlib.Algebra.Polynomial.AlgebraMap

/-!
# Finiteness of Čech homology through homotopic operators

Let two operators of a module with weights commute with the action and the differential and be
homotopic.  A polynomial in one of them then changes a cycle of the Čech complex by a boundary
from the same polynomial in the other.  So if, for finitely many weight vectors, some polynomial
in the first maps them into a submodule and the same polynomial in the second fixes them, every
class comes from the submodule, and finiteness of the homology passes from it to the module.

## Main results

* `LocalizedCech.WeightedModule.finiteDimensional_homology_of_contraction`.
-/

noncomputable section

open Finset MvPolynomial

namespace LocalizedCech.WeightedModule

open OblomkovRozansky (CechHomotopy.cochainMap_cochainMap CechHomotopy.cochainMap_id)

variable {ι : Type} [LinearOrder ι] {Γ : Type*} [CommMonoid Γ] {χ : ι → Γ →* ℂˣ} {δ : Γ →* ℂˣ}
  {K N : WeightedModule χ δ} {A B h : Module.End (MvPolynomial ι ℂ) N.carrier}
  {I : Finset ι} {c : Γ →* ℂˣ}

omit [LinearOrder ι] in
/-- The map of cochains of a product. -/
theorem cochainMap_mul_apply (f g : Module.End (MvPolynomial ι ℂ) N.carrier) (x : N.Cochain) :
    cochainMap (M' := N) (f * g) x = cochainMap (M' := N) f (cochainMap (M' := N) g x) :=
  (CechHomotopy.cochainMap_cochainMap (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal N.toLocal
    N.toLocal g f x).symm

omit [LinearOrder ι] in
/-- The map of cochains of the identity. -/
theorem cochainMap_one_apply (x : N.Cochain) : cochainMap (M' := N) 1 x = x :=
  CechHomotopy.cochainMap_id (fun i => (X i : MvPolynomial ι ℂ)) N.toLocal x

/-- A cycle goes to a boundary under the difference of homotopic operators. -/
theorem cochainMap_sub_cochainMap_mem_boundaries
    (hAB : A = B + (N.differential * h + h * N.differential))
    (hh : ShiftsWeights (M := N) (M' := N) h δ) {x : N.Cochain} (hx : x ∈ N.cycles I c) :
    cochainMap (M' := N) A x - cochainMap (M' := N) B x ∈ N.boundaries I c := by
  have hmap : ∀ (f g : Module.End (MvPolynomial ι ℂ) N.carrier) (J : Finset ι),
      cochainMap (M' := N) (f - g) x J = cochainMap (M' := N) f x J - cochainMap (M' := N) g x J :=
    fun f g J => by simp only [cochainMap_apply, map_sub, LinearMap.sub_apply]
  have hkey := sub_cochainMap_cochainMap_mem_boundaries (g := LinearMap.id)
    (f := LinearMap.id - (A - B)) h (by rw [LinearMap.id_comp, sub_sub_cancel, hAB,
      add_sub_cancel_left]) hh hx
  refine (congrArg (· ∈ N.boundaries I c) (funext fun J => ?_)).mp hkey
  rw [Pi.sub_apply, show cochainMap (M' := N) LinearMap.id _ = _ from cochainMap_one_apply _,
    hmap, hmap, show cochainMap (M' := N) LinearMap.id x = x from cochainMap_one_apply x,
    sub_sub_cancel, Pi.sub_apply]

/-- An operator commuting with the differential and keeping the action keeps cycles and
boundaries. -/
theorem cochainMap_end_mem (hA : A * N.differential = N.differential * A)
    (hAw : ShiftsWeights (M := N) (M' := N) A 1) :
    (∀ x ∈ N.cycles I c, cochainMap (M' := N) A x ∈ N.cycles I c) ∧
      ∀ x ∈ N.boundaries I c, cochainMap (M' := N) A x ∈ N.boundaries I c := by
  have hd := cochainMap_coverDifferential (f := A) (fun m => LinearMap.congr_fun hA m) I
  refine ⟨fun x hx => ⟨hAw.cochainMap_mem_graded_one hx.1, LinearMap.mem_ker.2 ?_⟩, fun x hx => ?_⟩
  · rw [← hd, LinearMap.mem_ker.1 hx.2, map_zero]
  · obtain ⟨y, hy, rfl⟩ := Submodule.mem_map.1 hx
    exact Submodule.mem_map.2 ⟨_, hAw.cochainMap_mem_graded_one hy, (hd y).symm⟩

/-- A polynomial in an operator and the same in a homotopic one keep the cycles and differ on
them by boundaries. -/
theorem cochainMap_aeval_mem (hA : A * N.differential = N.differential * A)
    (hB : B * N.differential = N.differential * B)
    (hAw : ShiftsWeights (M := N) (M' := N) A 1) (hBw : ShiftsWeights (M := N) (M' := N) B 1)
    (hAB : A = B + (N.differential * h + h * N.differential))
    (hh : ShiftsWeights (M := N) (M' := N) h δ) (Q : Polynomial ℂ) {x : N.Cochain}
    (hx : x ∈ N.cycles I c) :
    cochainMap (M' := N) (Polynomial.aeval A Q) x ∈ N.cycles I c ∧
      cochainMap (M' := N) (Polynomial.aeval B Q) x ∈ N.cycles I c ∧
      cochainMap (M' := N) (Polynomial.aeval A Q) x -
        cochainMap (M' := N) (Polynomial.aeval B Q) x ∈ N.boundaries I c := by
  have hadd : ∀ f g : Module.End (MvPolynomial ι ℂ) N.carrier,
      cochainMap (M' := N) (f + g) x = cochainMap (M' := N) f x + cochainMap (M' := N) g x :=
    fun f g => funext fun J => by simp [cochainMap_apply]
  induction Q using Polynomial.induction_on with
  | C a =>
    have hC : cochainMap (M' := N) (algebraMap ℂ _ a) x = a • x := by
      funext J
      rw [Algebra.algebraMap_eq_smul_one, cochainMap_apply, LinearMap.map_smul_of_tower,
        LinearMap.smul_apply, ← cochainMap_apply, cochainMap_one_apply, Pi.smul_apply]
    simp only [Polynomial.aeval_C, hC, sub_self]
    exact ⟨Submodule.smul_mem _ a hx, Submodule.smul_mem _ a hx, zero_mem _⟩
  | add p q hp hq =>
    simp only [map_add, hadd]
    exact ⟨add_mem hp.1 hq.1, add_mem hp.2.1 hq.2.1, by
      rw [add_sub_add_comm]; exact add_mem hp.2.2 hq.2.2⟩
  | monomial n a ih =>
    rw [pow_succ', mul_left_comm, map_mul (Polynomial.aeval A), map_mul (Polynomial.aeval B),
      Polynomial.aeval_X, Polynomial.aeval_X, cochainMap_mul_apply, cochainMap_mul_apply]
    refine ⟨(cochainMap_end_mem hA hAw).1 _ ih.1, (cochainMap_end_mem hB hBw).1 _ ih.2.1, ?_⟩
    have := add_mem ((cochainMap_end_mem hA hAw).2 _ ih.2.2)
      (cochainMap_sub_cochainMap_mem_boundaries hAB hh ih.2.1)
    rwa [map_sub, sub_add_sub_cancel] at this

/-- **Finiteness through homotopic operators.**  When `A` and `B` are homotopic operators of `N`
and any finitely many vectors of the weights of the cochains have a polynomial `Q` with `Q(A)`
mapping them into the image of `K` and `Q(B)` fixing them, the homology of `N` is
finite-dimensional as soon as that of `K` is. -/
theorem finiteDimensional_homology_of_contraction
    (A B h : Module.End (MvPolynomial ι ℂ) N.carrier)
    (hA : A * N.differential = N.differential * A) (hB : B * N.differential = N.differential * B)
    (hAB : A = B + (N.differential * h + h * N.differential))
    (hAa : ∀ s m, N.action s (A m) = A (N.action s m))
    (hBa : ∀ s m, N.action s (B m) = B (N.action s m))
    (hha : ∀ s m, (δ s : ℂ) • h (N.action s m) = N.action s (h m))
    (Ψ : K.carrier →ₗ[MvPolynomial ι ℂ] N.carrier) (hΨ : Function.Injective Ψ)
    (hΨa : ∀ s m, N.action s (Ψ m) = Ψ (K.action s m))
    (hΨd : ∀ m, Ψ (K.differential m) = N.differential (Ψ m))
    (hK : FiniteDimensional ℂ (K.Homology I c))
    (hred : ∀ s : Finset N.carrier,
      (∀ m ∈ s, ∃ J ∈ cover I, ∃ k, m ∈ N.weightSpace (c * δ ^ J.card * weightProd χ J ^ k)) →
      ∃ Q : Polynomial ℂ, ∀ m ∈ s,
        Polynomial.aeval A Q m ∈ LinearMap.range Ψ ∧ Polynomial.aeval B Q m = m) :
    FiniteDimensional ℂ (N.Homology I c) := by
  classical
  obtain ⟨S, hS, hle⟩ := Submodule.finite_quotient_submoduleOf_iff.1 hK
  let ΨC : K.Cochain →ₗ[ℂ] N.Cochain := (cochainMap Ψ).restrictScalars ℂ
  have hΨD : ∀ z, ΨC (K.coverDifferential I z) = N.coverDifferential I (ΨC z) :=
    fun z => cochainMap_coverDifferential hΨd I z
  have hΨw : ShiftsWeights Ψ 1 := shiftsWeights_one hΨa
  refine Submodule.finite_quotient_submoduleOf_iff.2 ⟨S.map ΨC, hS.map _, fun x hx => ?_⟩
  choose k m hm hkm using hx.1.2
  obtain ⟨Q, hQ⟩ := hred ((I.powerset.filter Finset.Nonempty).image m) (fun v hv => by
    obtain ⟨J, hJ, rfl⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_filter, Finset.mem_powerset] at hJ
    exact ⟨J, ⟨hJ.2, hJ.1⟩, k J, hm J⟩)
  obtain ⟨hAx, -, hdiff⟩ := cochainMap_aeval_mem hA hB (shiftsWeights_one hAa)
    (shiftsWeights_one hBa) hAB (fun s m => (hha s m).symm) Q hx
  have hmem : ∀ J ∈ cover I,
      m J ∈ (I.powerset.filter Finset.Nonempty).image m := fun J hJ =>
    Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hJ.2, hJ.1⟩)
  have hfix : cochainMap (M' := N) (Polynomial.aeval B Q) x = x := funext fun J => by
    by_cases hJ : J ∈ cover I
    · refine N.smul_pow_injective J (k J) ?_
      simp only
      rw [cochainMap_apply, ← map_smul, hkm J, localMap_toLocal, (hQ _ (hmem J hJ)).2]
    · rw [cochainMap_apply, hx.1.1 J hJ, map_zero]
  rw [hfix] at hdiff
  have hz : ∀ J, ∃ z : K.Local J, z ∈ K.localWeight J (c * δ ^ J.card) ∧ (J ∉ cover I → z = 0) ∧
      IsLocalizedModule.map (Submonoid.powers (indexProd J)) (K.toLocal J) (N.toLocal J) Ψ z =
        cochainMap (M' := N) (Polynomial.aeval A Q) x J := by
    intro J
    by_cases hJ : J ∈ cover I
    swap
    · exact ⟨0, Submodule.zero_mem _, fun _ => rfl, by rw [map_zero, hAx.1.1 J hJ]⟩
    obtain ⟨n, hn⟩ := (hQ _ (hmem J hJ)).1
    have hstep : N.weightSpace (c * δ ^ J.card * weightProd χ J ^ k J) ≤
        (N.weightSpace (c * δ ^ J.card * weightProd χ J ^ k J)).comap
          (A.restrictScalars ℂ) := fun v hv => N.weightSpace_congr (fun s => by simp)
        ((shiftsWeights_one (M := N) (N := N) hAa).map_mem hv)
    have hQm : Polynomial.aeval A Q (m J) ∈
        N.weightSpace (c * δ ^ J.card * weightProd χ J ^ k J) :=
      Polynomial.aeval_apply_smul_mem_of_le_comap' (hm J) Q A hstep
    rw [← hn] at hQm
    obtain ⟨z, hz⟩ := K.exists_smul_pow_eq J (k J) n
    refine ⟨z, ⟨k J, n, hΨw.mem_of_map_mem hΨ (N.weightSpace_congr (fun s => by simp) hQm), hz⟩,
      fun h => absurd hJ h, N.smul_pow_injective J (k J) ?_⟩
    simp only
    rw [← map_smul, hz, localMap_toLocal, hn, cochainMap_apply, ← map_smul, hkm J,
      localMap_toLocal]
  choose z hzw hz0 hzy using hz
  have hzy' : ΨC z = cochainMap (M' := N) (Polynomial.aeval A Q) x := funext hzy
  have hzc : z ∈ K.cycles I c := ⟨⟨hz0, hzw⟩, cochainMap_injective hΨ (by
    show ΨC (K.coverDifferential I z) = ΨC 0
    rw [hΨD, hzy', LinearMap.mem_ker.1 hAx.2, map_zero])⟩
  obtain ⟨s, hs, b, ⟨v, hv, rfl⟩, hsum⟩ := Submodule.mem_sup.1 (hle hzc)
  refine Submodule.mem_sup.2 ⟨ΨC s, Submodule.mem_map_of_mem hs,
    N.coverDifferential I (ΨC v) - (ΨC z - x),
    sub_mem (Submodule.mem_map_of_mem (hΨw.cochainMap_mem_graded_one hv)) (hzy' ▸ hdiff), ?_⟩
  rw [← hΨD, ← add_sub_assoc, ← map_add, hsum, sub_sub_cancel]

end LocalizedCech.WeightedModule

end
