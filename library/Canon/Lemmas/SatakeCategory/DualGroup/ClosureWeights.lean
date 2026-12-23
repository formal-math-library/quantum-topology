/-
The translations in the closure of an orbit in the affine Grassmannian.
-/
import Canon.Lemmas.ClassicalLanglands.Convolution.Order.Fields

/-!
# The translations in an orbit closure

The cocharacters `χ` with `t^χ` in the closure of the orbit of `t^μ`, `μ` dominant, lie below `μ`
and are stable under the simple reflections; those for the orbit of an antidominant `y` lie above
`y`. For the Satake category they are the weights of the intermediate extension on that orbit, so
these are the facts about weights that the comparison with the dual group uses. The closure
relations of the orbits are a hypothesis.

## Main results

* `HopfAlgebra.BorelTorus.translations_of_closure`: below `μ`, stable under simple reflections.
* `HopfAlgebra.BorelTorus.exists_dominant_above`: above an antidominant `y`.
-/

noncomputable section

open RootPairing AlgebraicGeometry

universe u v

namespace RootPairing.Base

variable {ι M N : Type*} [AddCommGroup M] [AddCommGroup N] {P : RootPairing ι ℤ M N} (b : P.Base)
  [Finite ι] [P.IsReduced]

/-- An antidominant coweight lies below its conjugates. -/
theorem apply_sub_mem_corootCone {y : N} (hy : b.IsDominantCoweight (-y)) {w : N ≃ₗ[ℤ] N}
    (hw : w ∈ b.coweightWeyl) : w y - y ∈ b.corootCone := by
  have h := b.sub_apply_mem_corootCone hy hw
  rwa [map_neg, sub_neg_eq_add, neg_add_eq_sub] at h

end RootPairing.Base

namespace HopfAlgebra.BorelTorus

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)] {X : Type u} [AddCommGroup X]
  [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X) (hH : IsReductive k H)
  (hclosure : letI := zariskiTopologyPoints (loopQuotient k H)
    ∀ m, P.IsDominant m → closure (P.arcOrbit m) =
      ⋃ n ∈ {n | P.IsDominant n ∧ P.DominanceLE n m}, P.arcOrbit n)
include hH hclosure

/-- The translations in the closure of a dominant orbit contain the dominant one, lie below it
and are stable under the reflections in the simple roots. -/
theorem translations_of_closure {μ : X →+ ℤ} (hμ : P.IsDominant μ) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    P.grassmannianPoint μ ∈ closure (P.arcOrbit μ) ∧
      ∀ χ, P.grassmannianPoint χ ∈ closure (P.arcOrbit μ) → P.DominanceLE χ μ ∧
        ∀ α ∈ P.simpleRoots, ∀ l, P.IsCoroot α l →
          P.grassmannianPoint (χ - χ α • l) ∈ closure (P.arcOrbit μ) := by
  let := zariskiTopologyPoints (loopQuotient k H)
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  have hne : P.grassmannianPoint μ ∈ P.arcOrbit μ :=
    grassmannianPoint_apply_mem_arcOrbit hev htor (one_mem b.coweightWeyl) μ
  refine ⟨subset_closure hne, fun χ hχ => ?_⟩
  rw [hclosure μ hμ] at hχ ⊢
  obtain ⟨n, ⟨hn, hle⟩, hχn⟩ := Set.mem_iUnion₂.1 hχ
  obtain ⟨f, hf, rfl⟩ := exists_apply_eq_of_mem_arcOrbit hev htor hsurj
    ((isDominant_iff hev hpos).1 hn) hχn
  refine ⟨(dominanceLE_iff hev hbrd hpos).2 ?_, fun α hα l hl => ?_⟩
  · rw [← sub_add_sub_cancel μ n (f n)]
    exact add_mem ((dominanceLE_iff hev hbrd hpos).1 hle)
      (b.sub_apply_mem_corootCone ((isDominant_iff hev hpos).1 hn) hf)
  · obtain ⟨i, hi, rfl⟩ := hbrd.image_support ▸ hα
    rw [hl.unique P (isCoroot_coroot hev hbrd i)]
    have he : f n - f n (D.P.root i) • D.P.coroot i = D.P.coreflection i (f n) := by
      rw [coreflection_apply, RootPairing.root', hev]
    rw [he]
    exact Set.mem_biUnion ⟨hn, hle⟩ (grassmannianPoint_apply_mem_arcOrbit hev htor
      (mul_mem (b.coreflection_mem_coweightWeyl hi) hf) n)

/-- An antidominant translation lies in the closure of some dominant orbit, whose translations
all lie above it. -/
theorem exists_dominant_above {y : X →+ ℤ} (hy : P.IsDominant (-y)) :
    letI := zariskiTopologyPoints (loopQuotient k H)
    ∃ μ, P.IsDominant μ ∧ P.grassmannianPoint y ∈ P.arcOrbit μ ∧
      ∀ χ, P.grassmannianPoint χ ∈ closure (P.arcOrbit μ) → P.DominanceLE y χ := by
  let := zariskiTopologyPoints (loopQuotient k H)
  have := hH.1
  obtain ⟨ι, _, D, b, F, htor, -, hsurj, _, hev, -, -, -, hbrd, hpos⟩ := P.exists_cellDatum hH
  obtain ⟨g, hg, hμ⟩ := b.exists_isDominantCoweight_apply y
  obtain ⟨w, hw, hcone, -⟩ := b.exists_longest
  have hy' := (isDominant_iff hev hpos).1 hy
  refine ⟨g y, (isDominant_iff hev hpos).2 hμ, ?_, fun χ hχ => ?_⟩
  · have h := grassmannianPoint_apply_mem_arcOrbit hev htor (P := P) (inv_mem hg) (g y)
    rwa [show g⁻¹ (g y) = y from g.symm_apply_apply y] at h
  rw [hclosure _ ((isDominant_iff hev hpos).2 hμ)] at hχ
  obtain ⟨n, ⟨hn, hle⟩, hχn⟩ := Set.mem_iUnion₂.1 hχ
  obtain ⟨f, hf, rfl⟩ := exists_apply_eq_of_mem_arcOrbit hev htor hsurj
    ((isDominant_iff hev hpos).1 hn) hχn
  rw [dominanceLE_iff hev hbrd hpos]
  have h1 : f n - w n ∈ b.corootCone := by
    have hd := b.sub_apply_mem_corootCone ((isDominant_iff hev hpos).1 hn)
      (mul_mem (inv_mem hw) hf)
    rw [show f n - w n = w ((w⁻¹ * f) n - n) by
      rw [map_sub]; exact congrArg (· - w n) (w.apply_symm_apply (f n)).symm, hcone, neg_sub]
    exact hd
  have h2 : w n - w (g y) ∈ b.corootCone := by
    rw [← map_sub, hcone, neg_sub]
    exact (dominanceLE_iff hev hbrd hpos).1 hle
  have h3 : w (g y) - y ∈ b.corootCone := b.apply_sub_mem_corootCone hy' (mul_mem hw hg)
  have h := add_mem (add_mem h1 h2) h3
  rwa [sub_add_sub_cancel, sub_add_sub_cancel] at h

end HopfAlgebra.BorelTorus
