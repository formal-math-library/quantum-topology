/-
The essential part of a normal curve of a punctured surface, in the skein algebra of the closed
surface.
-/
import Canon.Lemmas.Skein.ClosedDomain.Fill
import Canon.Lemmas.Skein.ClosedDomain.TrivialComponents
import Canon.Lemmas.Surface.NormalCurve.CurveSystem

/-!
# The essential part of a normal curve

Let `U` be an open subset of the oriented surface `S`, with an ideal triangulation `lam`.  A
normal curve of `lam` need not be a multicurve of `S`: some of its curves may bound discs of
`S`.  Removing them gives a normal curve with smaller edge numbers whose image in `S` is a
smooth multicurve, and the class of the original curve in the skein algebra of `S` is a power
of `-A² - A⁻²` times the class of this essential part.

## Main results

* `Skein.exists_isNormalCurve_isSmoothMulticurve_curveClass_eq`: the essential part of a normal
  curve.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set

noncomputable section

namespace Skein

open Surface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {F E : Type*}

/-- **The essential part of a normal curve.**  For a normal curve `C` of an ideal triangulation
of the open subset `U` of the surface `S` there is a normal curve `C₀` contained in `C`, with
edge numbers at most those of `C`, whose image in `S` is a smooth multicurve, such that the
class of `C` in the skein algebra of `S` is a power of `-A² - A⁻²` times the class of `C₀`: the
curves of `C` which bound a disc of `S` are removed. -/
theorem exists_isNormalCurve_isSmoothMulticurve_curveClass_eq
    (o : Manifold.Orientation (𝓡∂ 2) S) (R : Type*) [CommRing R] (A : Rˣ) {U : Opens S}
    {lam : IdealTriangulation U F E} {C : Set U} {k : E → ℤ} (hC : lam.IsNormalCurve C k) :
    ∃ (C₀ : Set U) (k₀ : E → ℤ) (m : ℕ), lam.IsNormalCurve C₀ k₀ ∧ C₀ ⊆ C ∧ (∀ e, k₀ e ≤ k e) ∧
      IsSmoothMulticurve (Subtype.val '' C₀ : Set S) ∧
      curveClass o R A (Subtype.val '' C : Set S) =
        (-(A : R) ^ 2 - ((A⁻¹ : Rˣ) : R) ^ 2) ^ m • curveClass o R A (Subtype.val '' C₀) := by
  obtain ⟨n, γ, hγ, rfl, hk⟩ := hC
  have hγS : IsCurveSystem fun i t => (γ i t : S) := hγ.toIsCurveSystem.coe_opens
  -- the curves which bound no disc of `S`
  obtain ⟨m, ι, hι, hιr⟩ := exists_injective_range_eq
    fun i => ¬ BoundsSmoothDisk (range fun t => (γ i t : S))
  have hιn : ∀ j, ¬ BoundsSmoothDisk (range fun t => (γ (ι j) t : S)) := fun j => by
    have : ι j ∈ {i | ¬ BoundsSmoothDisk (range fun t => (γ i t : S))} :=
      hιr ▸ mem_range_self j
    exact this
  have hsub : (⋃ j, range (γ (ι j))) ⊆ ⋃ i, range (γ i) :=
    iUnion_subset fun j => subset_iUnion (fun i => range (γ i)) (ι j)
  have hfin : ∀ e, ((⋃ i, range (γ i)) ∩ lam.edgeSet e).Finite := fun e =>
    (IdealTriangulation.finite_iUnion_range_inter_iUnion_edgeSet hγ.toIsCurveSystem
      hγ.isEdgeTransverse).subset
      (inter_subset_inter_right _ (subset_iUnion (fun e => lam.edgeSet e) e))
  refine ⟨⋃ j, range (γ (ι j)), fun e => (((⋃ j, range (γ (ι j))) ∩ lam.edgeSet e).ncard : ℤ),
    {i | BoundsSmoothDisk (range fun t => (γ i t : S))}.ncard,
    ⟨m, fun j => γ (ι j), hγ.comp_injective hι, rfl, fun e => rfl⟩, hsub, fun e => ?_, ?_, ?_⟩
  · rw [hk e]
    beta_reduce
    exact_mod_cast ncard_le_ncard (inter_subset_inter_left _ hsub) (hfin e)
  · rw [image_val_iUnion_range]
    exact ⟨m, fun j => range fun t => (γ (ι j) t : S),
      fun j => ⟨hγS.isSmoothSimpleClosedCurve (ι j), hιn j⟩,
      fun a b hab => hγS.pairwise_disjoint_range fun h => hab (hι h), rfl⟩
  · rw [image_val_iUnion_range, image_val_iUnion_range,
      curveClass_iUnion_eq_pow_smul o R A (c := fun i => range fun t => (γ i t : S))
        hγS.isSmoothSimpleClosedCurve hγS.pairwise_disjoint_range, ← hιr, biUnion_range]

end Skein
