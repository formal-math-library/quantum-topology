/-
The skein algebra of a surface triangulated without finitely many points is of polynomial growth.
-/
import Canon.Lemmas.Algebra.DomainEnvelope
import Canon.Lemmas.Skein.ClosedDomain.ConeDomain

/-!
# Polynomial growth of the skein algebra of a filled surface

Let `S` be an oriented surface without boundary and `U` an open subset with finite complement and
a smooth ideal triangulation with finitely many edges.  The classes of the subsets in normal
position span the skein algebra of `S`, such a class depends only on the numbers of points on the
edges, and the product of two of them is a combination of those with at most the sums of the
numbers: the skein algebra is of polynomial growth, with the total number of points as weight.

## Main results

* `Skein.SkeinAlgebra.hasPolynomialGrowth_of_isNormalCurve`.
-/

open scoped Manifold ContDiff
open TopologicalSpace Set Surface

noncomputable section

namespace Skein

/-- **Polynomial growth, by normal curves.**  If `U` has finite complement in `S` and a smooth
ideal triangulation with finitely many edges, the Kauffman bracket skein algebra of `S` at
`A = w⁻²` is of polynomial growth. -/
theorem SkeinAlgebra.hasPolynomialGrowth_of_isNormalCurve {S : Type} [TopologicalSpace S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
    [BoundarylessManifold (𝓡∂ 2) S] [T2Space S] {F E : Type} [Fintype F] [Fintype E]
    {R : Type*} [CommRing R] [Nontrivial R] (w : Rˣ) (o : Manifold.Orientation (𝓡∂ 2) S)
    {U : Opens S} (hU : ((U : Set S)ᶜ).Finite) (lam : IdealTriangulation U F E)
    (h : lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U)) :
    Algebra.HasWeightedGrowth R (SkeinAlgebra o R (w⁻¹ ^ 2)) := by
  classical
  let cls : Set U → SkeinAlgebra o R (w⁻¹ ^ 2) := fun C =>
    curveClass o R (w⁻¹ ^ 2) (Subtype.val '' C : Set S)
  let ι := {k : E → ℤ // ∃ C, lam.IsNormalCurve C k}
  let b : ι → SkeinAlgebra o R (w⁻¹ ^ 2) := fun i => cls i.2.choose
  let wt : (E → ℤ) → ℕ := fun k => ∑ e, (k e).toNat
  have hb : ∀ {C k} (hC : lam.IsNormalCurve C k), cls C = b ⟨k, C, hC⟩ := fun {C k} hC =>
    curveClass_image_val_eq_of_isNormalCurve o R (w⁻¹ ^ 2) h hC
      (Exists.choose_spec (⟨C, hC⟩ : ∃ C, lam.IsNormalCurve C k))
  refine ⟨ι, b, fun i => wt i.1, 1, Fintype.card E, ?_, fun i j => ?_, fun n => ?_⟩
  · rw [eq_top_iff, ← span_range_curveClass_image_val_eq_top w o hU lam h, Submodule.span_le]
    rintro _ ⟨⟨⟨C, k⟩, hC⟩, rfl⟩
    exact Submodule.subset_span ⟨⟨k, C, hC⟩, (hb hC).symm⟩
  · obtain ⟨C, a, hC, -, hmem⟩ :=
      exists_curveClass_image_val_mul_sub_smul_mem_span w o lam h i.2.choose_spec j.2.choose_spec
    have hsum : wt (i.1 + j.1) ≤ wt i.1 + wt j.1 := by
      simp only [wt, ← Finset.sum_add_distrib, Pi.add_apply]
      exact Finset.sum_le_sum fun e _ => by omega
    have hle : ∀ (D : Set U) (m : E → ℤ), lam.IsNormalCurve D m → m ≤ i.1 + j.1 →
        cls D ∈ Submodule.span R (b '' {k : ι | wt k.1 ≤ wt i.1 + wt j.1}) := fun D m hD hm => by
      rw [hb hD]
      exact Submodule.subset_span
        ⟨⟨m, D, hD⟩, le_trans (Finset.sum_le_sum fun e _ => Int.toNat_le_toNat (hm e)) hsum, rfl⟩
    rw [← sub_add_cancel (b i * b j) (a • cls C)]
    refine add_mem (Submodule.span_le.2 ?_ hmem) (Submodule.smul_mem _ _ (hle C _ hC le_rfl))
    rintro _ ⟨D, m, hD, hm, -, rfl⟩
    exact hle D m hD hm.le
  · let box := Fintype.piFinset fun _ : E => Finset.Icc (0 : ℤ) n
    refine ⟨box.subtype fun k => ∃ C, lam.IsNormalCurve C k, ?_, fun i hi => ?_⟩
    · refine (Finset.card_subtype _ _).trans_le ((Finset.card_filter_le _ _).trans ?_)
      simp [box, Fintype.card_piFinset]
    · obtain ⟨m, γ, -, -, hk⟩ := i.2.choose_spec
      refine Finset.mem_subtype.2 (Fintype.mem_piFinset.2 fun e => Finset.mem_Icc.2 ⟨?_, ?_⟩)
      · rw [show i.1 e = _ from hk e]
        exact Int.natCast_nonneg _
      · have h1 : (i.1 e).toNat ≤ wt i.1 :=
          Finset.single_le_sum (fun e _ => Nat.zero_le (i.1 e).toNat) (Finset.mem_univ e)
        have h2 : wt i.1 ≤ n := hi
        omega

end Skein
