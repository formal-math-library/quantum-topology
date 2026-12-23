/-
Sums of orbifolds, the dimension of images, top classes with integral zero.
-/
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.GermDimension
import Canon.Lemmas.StableMappingClass.Recon.BaseChange.ProductAtlas
import Mathlib.Topology.Constructions

/-!
# Pieces covering a fibre product

What base change along a cover of a fibre product by orbifolds asks of the pieces.

## Main results

* `StableMappingClass.Recon.HasDimLT.image`: a bound on the dimension passes along open and
  closed embeddings.
* `StableMappingClass.Recon.isAcyclicAt_sigma`: the points of a sum of orbifolds are acyclic.
* `StableMappingClass.Recon.eq_zero_of_integral_of_top`: a top class with integral zero is zero.
-/

open AlgebraicTopology Set Topology DirectSum ModuliIntersectionData
open StableMappingClass.Moduli

universe u

noncomputable section

namespace StableMappingClass.Recon

variable {X : Type u} [TopologicalSpace X]

/-- The dimension passes along closed and open embeddings. -/
theorem HasDimLT.image {P : Type u} [TopologicalSpace P] {e : C(P, X)}
    (he : IsOpenEmbedding e) (hc : IsClosedEmbedding e) :
    ∀ {n : ℕ} {K : Set P}, HasDimLT K n → HasDimLT (e '' K) n
  | 0, K, h => by
    change K = ∅ at h
    change e '' K = ∅
    rw [h, image_empty]
  | n + 1, K, h => by
    rintro _ ⟨x, hx, rfl⟩ U hU hxU
    obtain ⟨C, hC, hCU, hCx, hdim⟩ := h x hx (e ⁻¹' U) (hU.preimage e.continuous) hxU
    refine ⟨e '' C, hC.image e.continuous, ?_, ?_, ?_⟩
    · rintro _ ⟨y, hy, rfl⟩
      exact ⟨⟨y, (hCU hy).1, rfl⟩, (hCU hy).2⟩
    · obtain ⟨W, hW, hxW, hWC⟩ := mem_nhdsWithin.1 hCx
      refine mem_nhdsWithin.2 ⟨e '' W, he.isOpenMap W hW, ⟨x, hxW, rfl⟩, ?_⟩
      rintro _ ⟨⟨y, hy, rfl⟩, z, hz, hzy⟩
      exact ⟨y, hWC ⟨hy, he.injective hzy ▸ hz⟩, rfl⟩
    · rw [← image_sdiff he.injective, hc.closure_image_eq, ← image_inter he.injective]
      exact HasDimLT.image he hc hdim

section Sigma

variable {ι : Type} {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)] {d : ℕ}
  {w : ∀ i, Z i → ℕ} {c : ∀ i, Z i → OrbifoldChart d (Z i)}

/-- The points of a sum of orbifolds have no local cohomology. -/
theorem isAcyclicAt_sigma
    (h : ∀ i, IsOrbifoldAtlas (w i) (c i)) (z : Σ i, Z i) : IsAcyclicAt z := by
  obtain ⟨i, z⟩ := z
  let c' : OrbifoldChart d (Σ i, Z i) :=
    { G := (c i z).G
      act := (c i z).act
      source := (c i z).source
      isOpen_source := (c i z).isOpen_source
      convex_source := (c i z).convex_source
      zero_mem := (c i z).zero_mem
      act_mem := (c i z).act_mem
      toFun := Sigma.mk i ∘ (c i z).toFun
      continuousOn := continuous_sigmaMk.comp_continuousOn (c i z).continuousOn
      isOpen_image := fun U hU hUo => by
        rw [image_comp]
        exact isOpenMap_sigmaMk _ ((c i z).isOpen_image U hU hUo)
      eq_iff := fun v hv v' hv' =>
        (sigma_mk_injective.eq_iff (f := Sigma.mk i)).trans ((c i z).eq_iff v hv v' hv') }
  exact congrArg (Sigma.mk i) ((h i).apply_zero z) ▸
    (isLocallyContractibleAt_center c').isAcyclicAt

end Sigma

/-- A class of top degree of a connected orbifold whose integral is zero is zero. -/
theorem eq_zero_of_integral_of_top [T2Space X] [CompactSpace X] [ConnectedSpace X] {d : ℕ}
    {w : X → ℕ} {c : X → OrbifoldChart d X} (h : IsOrbifoldAtlas w c) (hd : d ≠ 0)
    {b : singularCohomologyB ℂ X ℂ (2 * d)}
    (hb : h.integral (ComplexCohomology.of (2 * d) b) = 0) : b = 0 :=
  h.eq_zero_of_forall_integral_mul_eq_zero hd (k := 0) (zero_add _) fun a => by
    obtain ⟨r, hr⟩ := h.exists_eq_smul_one a
    rw [hr, smul_mul_assoc, one_mul, map_smul, hb, smul_zero]

end StableMappingClass.Recon
