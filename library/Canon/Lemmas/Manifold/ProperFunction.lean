/-
Proper smooth real functions on manifolds.
-/
import Canon.Lemmas.Manifold.RegularValue
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Proper smooth functions on a manifold

A σ-compact Hausdorff manifold has a smooth real function all of whose sublevel sets are compact:
take an exhaustion of the manifold by compact sets `K 0 ⊆ K 1 ⊆ …`, each contained in the
interior of the next; the requirement that the value at `x` be at least the first index `n` with
`x ∈ K n` is convex and is met locally by constants, so a partition of unity gives a smooth
function meeting it everywhere.

By Sard's theorem such a function has regular values above every bound, when all the points of
the manifold are interior points.

## Main results

* `Manifold.exists_contMDiff_isCompact_preimage_Iic`: a smooth function with compact sublevel
  sets.
* `Manifold.exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt`: moreover, there are
  regular values above every bound.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (F : Type*) [TopologicalSpace F] [ChartedSpace H F] [IsManifold I ∞ F] [T2Space F]
  [SigmaCompactSpace F]

/-- A σ-compact Hausdorff manifold has a smooth real function all of whose sublevel sets are
compact. -/
theorem exists_contMDiff_isCompact_preimage_Iic :
    ∃ f : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ ∀ c, IsCompact (f ⁻¹' Iic c) := by
  have : LocallyCompactSpace F := Manifold.locallyCompact_of_finiteDimensional I
  let K : CompactExhaustion F := CompactExhaustion.choice F
  let t : F → Set ℝ := fun x => Ici (K.find x : ℝ)
  have ht : ∀ x, Convex ℝ (t x) := fun x => convex_Ici _
  have hloc : ∀ x : F, ∃ c : ℝ, ∀ᶠ y in 𝓝 x, c ∈ t y := by
    intro x
    refine ⟨((K.find x + 1 : ℕ) : ℝ), ?_⟩
    have h1 : x ∈ interior (K (K.find x + 1)) := K.subset_interior_succ _ (K.mem_find x)
    filter_upwards [isOpen_interior.mem_nhds h1] with y hy
    have h2 : K.find y ≤ K.find x + 1 := K.mem_iff_find_le.1 (interior_subset hy)
    show (K.find y : ℝ) ≤ ((K.find x + 1 : ℕ) : ℝ)
    exact_mod_cast h2
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local_const I (n := ⊤) ht hloc
  refine ⟨g, g.contMDiff, fun c => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_ge c
  refine (K.isCompact n).of_isClosed_subset (isClosed_Iic.preimage g.contMDiff.continuous) ?_
  intro x hx
  refine K.mem_iff_find_le.2 ?_
  have h1 : (K.find x : ℝ) ≤ g x := hg x
  have h2 : g x ≤ c := hx
  exact_mod_cast (h1.trans h2).trans hn

variable {I F}

/-- A σ-compact Hausdorff manifold all of whose points are interior points has a smooth real
function with compact sublevel sets and with regular values above every bound. -/
theorem exists_contMDiff_isCompact_preimage_Iic_forall_exists_gt
    (hF : ∀ x : F, I.IsInteriorPoint x) :
    ∃ f : F → ℝ, ContMDiff I 𝓘(ℝ, ℝ) ∞ f ∧ (∀ c, IsCompact (f ⁻¹' Iic c)) ∧
      ∀ c₀ : ℝ, ∃ c > c₀, ∀ x, f x = c → mfderiv I 𝓘(ℝ, ℝ) f x ≠ 0 := by
  obtain ⟨f, hf, hc⟩ := exists_contMDiff_isCompact_preimage_Iic I F
  refine ⟨f, hf, hc, fun c₀ => ?_⟩
  obtain ⟨c, hc1, hc2⟩ := exists_mem_Ioo_forall_mfderiv_ne_zero hF hf (lt_add_one c₀)
  exact ⟨c, hc1.1, hc2⟩

end Manifold
