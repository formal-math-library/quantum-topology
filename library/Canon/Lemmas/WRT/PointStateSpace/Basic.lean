/-
Generators and linear maps of the spaces of surfaces with banded points.
-/
import Canon.WRT.IntegralLattice

/-!
# The universal construction of `V_p` of a surface with banded points

The space `V_p` is spanned by the vectors of the 3-manifolds with boundary the surface.  A map of
these 3-manifolds gives a linear map of the spaces when it keeps turnbacks and turns every test
manifold glued afterwards into a test manifold glued before.

## Main results

* `WRT.PointStateSpace.span_range_mk`, `WRT.PointStateSpace.hom_ext`: the vectors span.
* `WRT.PointStateSpace.mk_eq_mk_of_isGluedValue`: a criterion for equal vectors.
* `WRT.PointStateSpace.exists_map_mk`: linear maps from maps of the 3-manifolds.
* `WRT.PointStateSpace.image_lattice_eq`: a criterion for a map to carry lattice onto lattice.
-/

open scoped Manifold ContDiff
open BordismB Set

noncomputable section

namespace WRT.PointStateSpace

variable {p : ℕ} {A : ℂˣ} {S S' : ExtendedSurface} {P : BandedPoints S} {Q : BandedPoints S'}

/-- The vectors of the 3-manifolds with boundary the surface span the space. -/
theorem span_range_mk : Submodule.span ℂ (range (mk p A (P := P))) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun x => ?_
  obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective (pointKernel p A P ⊔ turnbackSpan P) x
  induction a using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add f g hf hg => exact add_mem hf hg
  | single F c =>
    have h : Finsupp.single F c = c • Finsupp.single F (1 : ℂ) := by
      rw [Finsupp.smul_single, smul_eq_mul, mul_one]
    rw [h]
    exact Submodule.smul_mem _ c
      (Submodule.subset_span (s := range (mk p A (P := P))) (mem_range_self F))

/-- Linear maps which agree on the vectors of the 3-manifolds are equal. -/
theorem hom_ext {V : Type*} [AddCommGroup V] [Module ℂ V]
    {T T' : PointStateSpace p A P →ₗ[ℂ] V} (h : ∀ F, T (mk p A F) = T' (mk p A F)) : T = T' :=
  LinearMap.ext_on_range span_range_mk h

/-- Two 3-manifolds with boundary the surface have one vector when they have the same glued
values with every test manifold and these values are unique. -/
theorem mk_eq_mk_of_isGluedValue {F F' : PointFilling P}
    (h : ∀ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier})
      (N : ExtendedBordismB S E'.1) (K : Set N.toBordismB.carrier),
      P.IsTangle N.toBordismB.inCollar K →
      (∀ z, F.IsGluedValue p A N K z ↔ F'.IsGluedValue p A N K z) ∧
        ∀ z z', F.IsGluedValue p A N K z → F.IsGluedValue p A N K z' → z = z') :
    mk p A F = mk p A F' := by
  refine (Submodule.Quotient.eq _).2 (Submodule.mem_sup_left ?_)
  simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker, map_sub,
    Finsupp.linearCombination_single, one_smul, sub_eq_zero]
  intro E' N K z
  obtain ⟨hiff, huniq⟩ := h E' N K.1 K.2
  rcases z.2 F with hF | ⟨hF, hF0⟩
  · rcases z.2 F' with hF' | ⟨hF', -⟩
    · exact huniq _ _ hF ((hiff _).2 hF')
    · exact absurd ⟨_, (hiff _).1 hF⟩ hF'
  · rcases z.2 F' with hF' | ⟨-, hF'0⟩
    · exact absurd ⟨_, (hiff _).2 hF'⟩ hF
    · rw [hF0, hF'0]

/-- A map of 3-manifolds with boundary induces a linear map of the spaces, when it keeps
turnbacks and every test manifold of the target gives one of the source with the same glued
values. -/
theorem exists_map_mk (R : PointFilling P → PointFilling Q)
    (hR : ∀ (E' : {E' : ExtendedSurface // IsEmpty E'.surface.carrier})
      (N : ExtendedBordismB S' E'.1) (K : Set N.toBordismB.carrier),
      Q.IsTangle N.toBordismB.inCollar K →
      ∃ (E'' : {E'' : ExtendedSurface // IsEmpty E''.surface.carrier})
        (N' : ExtendedBordismB S E''.1) (K' : Set N'.toBordismB.carrier),
        P.IsTangle N'.toBordismB.inCollar K' ∧
          ∀ F z, (R F).IsGluedValue p A N K z ↔ F.IsGluedValue p A N' K' z)
    (hT : ∀ F, F.HasTurnback → (R F).HasTurnback) :
    ∃ T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A Q,
      ∀ F, T (mk p A F) = mk p A (R F) := by
  have hle : pointKernel p A P ⊔ turnbackSpan P ≤
      (pointKernel p A Q ⊔ turnbackSpan Q).comap (Finsupp.lmapDomain ℂ ℂ R) := by
    refine sup_le (fun a ha => Submodule.mem_sup_left ?_) fun a ha => Submodule.mem_sup_right ?_
    · simp only [pointKernel, Submodule.mem_iInf, LinearMap.mem_ker] at ha ⊢
      intro E' N K z
      obtain ⟨E'', N', K', hK', hiff⟩ := hR E' N K.1 K.2
      rw [Finsupp.lmapDomain_apply, Finsupp.linearCombination_mapDomain]
      refine ha E'' N' ⟨K', hK'⟩ ⟨z.1 ∘ R, fun F => ?_⟩
      rcases z.2 (R F) with hF | ⟨hF, hF0⟩
      · exact Or.inl ((hiff F _).1 hF)
      · exact Or.inr ⟨fun ⟨v, hv⟩ => hF ⟨v, (hiff F v).2 hv⟩, hF0⟩
    · classical
      rw [turnbackSpan, Finsupp.mem_supported] at ha ⊢
      refine (Finset.coe_subset.2 Finsupp.mapDomain_support).trans ?_
      rw [Finset.coe_image]
      exact image_subset_iff.2 fun F hF => hT F (ha hF)
  refine ⟨Submodule.mapQ _ _ _ hle, fun F => ?_⟩
  refine (Submodule.mapQ_apply _ _ _ _).trans ?_
  exact congrArg (Submodule.Quotient.mk (p := pointKernel p A Q ⊔ turnbackSpan Q))
    Finsupp.mapDomain_single

/-- A linear map which carries the vectors of the 3-manifolds without closed components onto
those of such 3-manifolds carries the lattice onto the lattice. -/
theorem image_lattice_eq (T : PointStateSpace p A P →ₗ[ℂ] PointStateSpace p A Q)
    (h : ∀ F : PointFilling P, F.NoClosedComponent →
      ∃ G : PointFilling Q, G.NoClosedComponent ∧ T (mk p A F) = mk p A G)
    (h' : ∀ G : PointFilling Q, G.NoClosedComponent →
      ∃ F : PointFilling P, F.NoClosedComponent ∧ T (mk p A F) = mk p A G) :
    T '' (lattice p A P : Set (PointStateSpace p A P)) = lattice p A Q := by
  have hspan : (lattice p A P).map (T.restrictScalars (integralRing p A)) = lattice p A Q := by
    rw [lattice, lattice, Submodule.map_span]
    congr 1
    ext v
    constructor
    · rintro ⟨_, ⟨F, hF, rfl⟩, rfl⟩
      obtain ⟨G, hG, hFG⟩ := h F hF
      exact ⟨G, hG, hFG.symm⟩
    · rintro ⟨G, hG, rfl⟩
      obtain ⟨F, hF, hFG⟩ := h' G hG
      exact ⟨_, ⟨F, hF, rfl⟩, hFG⟩
  rw [← hspan]
  rfl

end WRT.PointStateSpace
