import Canon.Models.Published5.ClusterScattering.Pairing
import Canon.Published5.ClusterScattering.GenericPath
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Paths that are generic for all rational hyperplanes

Two different rational hyperplanes meet in codimension two, and a hyperplane has no relative
boundary. So a path is generic for all rational hyperplanes when its end points lie on none of them
and it crosses them transversally and at general points.
-/

open Cluster
open scoped ContDiff Topology

namespace Published5.Scattering

variable {ι : Type*} [Fintype ι]

/-- The pairing with an integer covector, as a linear map. -/
noncomputable def pairingMap (n : ι → ℤ) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  dotProductBilin ℝ ℝ (Int.cast ∘ n : ι → ℝ)

/-- The linear map `pairingMap n` is the pairing with `n`. -/
theorem pairingMap_apply (n : ι → ℤ) (x : ι → ℝ) : pairingMap n x = intPairing n x :=
  rfl

/-- The kernel of `pairingMap n` is the hyperplane of `n`. -/
theorem coe_ker_pairingMap (n : ι → ℤ) :
    (LinearMap.ker (pairingMap n) : Set (ι → ℝ)) = {x | intPairing n x = 0} :=
  rfl

/-- The pairing with a non-zero covector is surjective. -/
theorem pairingMap_surjective {n : ι → ℤ} (hn : n ≠ 0) : Function.Surjective (pairingMap n) := by
  refine LinearMap.surjective fun h => hn (funext fun i => ?_)
  have h1 := congrFun (dotProduct_eq_zero _ (DFunLike.congr_fun h)) i
  simpa using h1

/-- Two different rational hyperplanes are transversal. -/
theorem pairingMap_prod_surjective {n n' : ι → ℤ} (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : {y : ι → ℝ | intPairing n y = 0} ≠ {y | intPairing n' y = 0}) :
    Function.Surjective ((pairingMap n).prod (pairingMap n')) := by
  have key : ∀ {a b : ι → ℤ}, a ≠ 0 → (∃ y, intPairing a y = 0 ∧ intPairing b y ≠ 0) →
      ∀ u v : ℝ, ∃ x, intPairing a x = u ∧ intPairing b x = v := by
    rintro a b ha ⟨y, hay, hby⟩ u v
    obtain ⟨z, hz⟩ := pairingMap_surjective ha u
    rw [pairingMap_apply] at hz
    refine ⟨z + ((v - intPairing b z) / intPairing b y) • y, ?_, ?_⟩
    · rw [intPairing_add_right, intPairing_smul_right, hay, hz, mul_zero, add_zero]
    · rw [intPairing_add_right, intPairing_smul_right, div_mul_cancel₀ _ hby, add_sub_cancel]
  rintro ⟨u, v⟩
  rcases Set.symmDiff_nonempty.2 h with ⟨y, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
  · obtain ⟨x, hx⟩ := key hn ⟨y, h1, h2⟩ u v
    exact ⟨x, Prod.ext hx.1 hx.2⟩
  · obtain ⟨x, hx⟩ := key hn' ⟨y, h1, h2⟩ v u
    exact ⟨x, Prod.ext hx.2 hx.1⟩

/-- A rational hyperplane has codimension one. -/
theorem finrank_ker_pairingMap {n : ι → ℤ} (hn : n ≠ 0) :
    Module.finrank ℝ (LinearMap.ker (pairingMap n)) + 1 = Fintype.card ι := by
  have h := LinearMap.finrank_range_add_finrank_ker (pairingMap n)
  rw [LinearMap.range_eq_top.2 (pairingMap_surjective hn), finrank_top, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h
  omega

/-- Two different rational hyperplanes meet in codimension two. -/
theorem finrank_ker_inf_ker_pairingMap {n n' : ι → ℤ} (hn : n ≠ 0) (hn' : n' ≠ 0)
    (h : {y : ι → ℝ | intPairing n y = 0} ≠ {y | intPairing n' y = 0}) :
    Module.finrank ℝ (LinearMap.ker (pairingMap n) ⊓ LinearMap.ker (pairingMap n') :
      Submodule ℝ (ι → ℝ)) + 2 = Fintype.card ι := by
  have h1 := LinearMap.finrank_range_add_finrank_ker ((pairingMap n).prod (pairingMap n'))
  rw [LinearMap.range_eq_top.2 (pairingMap_prod_surjective hn hn' h), finrank_top,
    LinearMap.ker_prod, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at h1
  omega

/-- A point is general when any two rational hyperplanes that contain it are equal. -/
theorem isGeneral_iff {x : ι → ℝ} : IsGeneral x ↔ ∀ n n' : ι → ℤ, n ≠ 0 → n' ≠ 0 →
    intPairing n x = 0 → intPairing n' x = 0 →
      {y : ι → ℝ | intPairing n y = 0} = {y | intPairing n' y = 0} := by
  constructor
  · exact fun h n n' hn hn' hx hx' => h ⟨⟨n, hn, rfl⟩, hx⟩ ⟨⟨n', hn', rfl⟩, hx'⟩
  · rintro h _ ⟨⟨n, hn, rfl⟩, hx⟩ _ ⟨⟨n', hn', rfl⟩, hx'⟩
    exact h n n' hn hn' hx hx'

omit [Fintype ι] in
/-- A point of a set lies off the relative boundary when, near the point, the set is its whole
affine span. -/
theorem notMem_intrinsicFrontier_iff {s : Set (ι → ℝ)} {x : ι → ℝ} (hx : x ∈ s) :
    x ∉ intrinsicFrontier ℝ s ↔ ∀ᶠ y in 𝓝 x, y ∈ affineSpan ℝ s → y ∈ s := by
  constructor
  · intro hx'
    have h1 := subset_intrinsicClosure (𝕜 := ℝ) hx
    rw [← intrinsicInterior_union_intrinsicFrontier] at h1
    obtain ⟨y, hy, rfl⟩ := mem_intrinsicInterior.1 (h1.resolve_right hx')
    rw [mem_interior_iff_mem_nhds, mem_nhds_subtype] at hy
    obtain ⟨U, hU, hUs⟩ := hy
    filter_upwards [hU] with z hz hzs
    exact @hUs ⟨z, hzs⟩ hz
  · intro h hmem
    obtain ⟨y, hy, rfl⟩ := mem_intrinsicFrontier.1 hmem
    exact hy.2 (mem_interior_iff_mem_nhds.2
      ((continuous_subtype_val.continuousAt.eventually h).mono fun z hz => hz z.2))

omit [Fintype ι] in
/-- A linear subspace has no relative boundary. -/
theorem intrinsicFrontier_submodule (S : Submodule ℝ (ι → ℝ)) :
    intrinsicFrontier ℝ (S : Set (ι → ℝ)) = ∅ := by
  have h : ((↑) ⁻¹' (S : Set (ι → ℝ)) : Set (affineSpan ℝ (S : Set (ι → ℝ)))) = Set.univ :=
    Set.eq_univ_of_forall fun x => (Submodule.span_eq S).le (affineSpan_subset_span x.2)
  rw [intrinsicFrontier, h, frontier_univ, Set.image_empty]

/-- **Paths that are generic for all rational hyperplanes**: the smooth immersions whose end points
lie on no rational hyperplane and which run through general points and are transversal to the
rational hyperplanes. -/
theorem isGenericPath_rationalHyperplanes_iff {γ : ℝ → ι → ℝ} :
    IsGenericPath (rationalHyperplanes ι) γ ↔ ContDiff ℝ ∞ γ ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, deriv γ t ≠ 0) ∧
      (∀ n : ι → ℤ, n ≠ 0 → intPairing n (γ 0) ≠ 0) ∧
      (∀ n : ι → ℤ, n ≠ 0 → intPairing n (γ 1) ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, IsGeneral (γ t)) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ n : ι → ℤ, n ≠ 0 → intPairing n (γ t) = 0 →
        intPairing n (deriv γ t) ≠ 0 := by
  constructor
  · intro h
    refine ⟨h.contDiff, h.deriv_ne_zero, fun n hn => h.source_notMem _ ⟨n, hn, rfl⟩,
      fun n hn => h.target_notMem _ ⟨n, hn, rfl⟩, fun t ht => isGeneral_iff.2 ?_,
      fun t ht n hn h0 h1 => h.transversal t ht _ ⟨n, hn, rfl⟩ h0 (Submodule.subset_span h1)⟩
    intro n n' hn hn' h0 h0'
    by_contra hne
    refine h.notMem_inter t ht _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩ ?_ ⟨h0, h0'⟩
    have h1 := finrank_ker_inf_ker_pairingMap hn hn' hne
    rwa [← Submodule.span_eq (LinearMap.ker (pairingMap n) ⊓ LinearMap.ker (pairingMap n'))] at h1
  · rintro ⟨hs, hi, h0, h1, hg, ht⟩
    refine ⟨hs, hi, ?_, ?_, ?_, ?_, ?_⟩
    · rintro _ ⟨n, hn, rfl⟩
      exact h0 n hn
    · rintro _ ⟨n, hn, rfl⟩
      exact h1 n hn
    · rintro t - _ ⟨n, hn, rfl⟩ hmem
      change γ t ∈ intrinsicFrontier ℝ (LinearMap.ker (pairingMap n) : Set (ι → ℝ)) at hmem
      rwa [intrinsicFrontier_submodule] at hmem
    · rintro t ht' _ ⟨n, hn, rfl⟩ _ ⟨n', hn', rfl⟩ hdim ⟨hmem, hmem'⟩
      have heq := isGeneral_iff.1 (hg t ht') n n' hn hn' hmem hmem'
      have h2 := finrank_ker_pairingMap hn
      rw [← Submodule.span_eq (LinearMap.ker (pairingMap n)), coe_ker_pairingMap] at h2
      change Module.finrank ℝ (Submodule.span ℝ
        ({y | intPairing n y = 0} ∩ {y | intPairing n' y = 0})) + 2 = _ at hdim
      rw [← heq, Set.inter_self] at hdim
      omega
    · rintro t ht' _ ⟨n, hn, rfl⟩ hmem hspan
      change deriv γ t ∈ Submodule.span ℝ (LinearMap.ker (pairingMap n) : Set (ι → ℝ)) at hspan
      rw [Submodule.span_eq] at hspan
      exact ht t ht' n hn hmem hspan

section RationalHyperplanes

variable {γ : ℝ → ι → ℝ} (hγ : IsGenericPath (rationalHyperplanes ι) γ)
include hγ

/-- A path that is generic for all rational hyperplanes runs through general points. -/
theorem IsGenericPath.isGeneral : ∀ t ∈ Set.Icc (0 : ℝ) 1, IsGeneral (γ t) :=
  (isGenericPath_rationalHyperplanes_iff.1 hγ).2.2.2.2.1

/-- A path that is generic for all rational hyperplanes is transversal to them. -/
theorem IsGenericPath.intPairing_deriv_ne_zero : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ n : ι → ℤ, n ≠ 0 →
    intPairing n (γ t) = 0 → intPairing n (deriv γ t) ≠ 0 :=
  (isGenericPath_rationalHyperplanes_iff.1 hγ).2.2.2.2.2

end RationalHyperplanes

end Published5.Scattering
