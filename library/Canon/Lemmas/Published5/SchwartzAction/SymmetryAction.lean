import Canon.Lemmas.FareySet.SurfaceFeed
import Canon.Lemmas.Published5.SeedLaurent
import Canon.QuantumTeichmuller.MappingClassAction
import Canon.QuantumTeichmuller.MappingClassOperator

/-!
# Mapping classes and Laurent polynomials in all seeds

Some elements of the quantum Teichmüller space are Laurent polynomials in the coordinates of every
seed to which mutations lead from an ideal triangulation without self-folded triangles. A mapping
class permutes these triangulations, so its action preserves these elements.

## Main results

* `Published5.SchwartzAction.mem_seedLaurent_iff`: the action of a mapping class preserves these
  elements.
* `Published5.SchwartzAction.exists_isMappingClassAction`: the action exists.
-/

open FareySet FareySet.IdealTriangulation Skein.QuantumTorus

namespace Published5.SchwartzAction

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*}
  [CommRing R] [IsDomain R]

omit [Fintype ι] [DecidableEq ι] in
/-- A symmetry preserves the triangulations without self-folded triangles. -/
theorem isNondegenerate_smul (Φ : orderNormalizer G C) {T : IdealTriangulation G p cusp ι}
    (hT : T.IsNondegenerate) : (Φ • T).IsNondegenerate :=
  isNondegenerate_iff.2 fun i => (cornerCount_smul Φ T i i).trans (isNondegenerate_iff.1 hT i)

/-- The action of a mapping class preserves the elements that are Laurent polynomials in the
coordinates of every seed to which mutations lead from a triangulation without self-folded
triangles. -/
theorem mem_seedLaurent_iff {q : Rˣ} {Φ : orderNormalizer G C}
    {Ψ : quantumTeichmullerSpace G p cusp ι q ≃ₐ[R] quantumTeichmullerSpace G p cusp ι q}
    (hΨ : IsMappingClassAction q Φ Ψ) (A : quantumTeichmullerSpace G p cusp ι q) :
    (∀ (T : NondegenerateTriangulation G p cusp ι) ks, (Ψ A).1 T.1 ∈ seedLaurent q T.1 ks) ↔
      ∀ (T : NondegenerateTriangulation G p cusp ι) ks, A.1 T.1 ∈ seedLaurent q T.1 ks := by
  obtain ⟨B, hB, hB'⟩ := hΨ
  have key (T : IdealTriangulation G p cusp ι) :
      (∀ ks, (Ψ A).1 (Φ • T) ∈ seedLaurent q (Φ • T) ks) ↔ ∀ ks, A.1 T ∈ seedLaurent q T ks := by
    let τ : {i // T.IsInnerEdge i} ≃ {i // (Φ • T).IsInnerEdge i} :=
      Equiv.subtypeEquivRight fun i => (isInnerEdge_smul_iff Φ T i).symm
    have h (i) := hB T i.1 i.2 (τ i).2
    have hA' : (Ψ A).1 (Φ • T) = B T (A.1 T) := hB' A T
    rw [hA']
    refine ⟨fun hA ks => ?_, fun hA => apply_mem_seedLaurent (τ := τ)
      (fun i j => adjacency_smul Φ T i.1 j.1) (f := (B T : _ →ₐ[R] _)) h hA⟩
    have h1 := apply_mem_seedLaurent (τ := τ.symm) (fun i j => (adjacency_smul Φ T i.1 j.1).symm)
      (f := ((B T).symm : _ →ₐ[R] _)) (fun i => (AlgEquiv.symm_apply_eq _).2 (h (τ.symm i)).symm)
      hA ks
    exact (B T).symm_apply_apply (A.1 T) ▸ h1
  refine ⟨fun h T => (key T.1).1 (h ⟨Φ • T.1, isNondegenerate_smul Φ T.2⟩), fun h T => ?_⟩
  rw [← smul_inv_smul Φ T.1]
  exact (key _).2 (h ⟨Φ⁻¹ • T.1, isNondegenerate_smul Φ⁻¹ T.2⟩)

/-- A symmetry of the Farey set has an action on the quantum Teichmüller space. -/
theorem exists_isMappingClassAction (q : Rˣ) (Φ : orderNormalizer G C) :
    ∃ Ψ : quantumTeichmullerSpace G p cusp ι q ≃ₐ[R] quantumTeichmullerSpace G p cusp ι q,
      IsMappingClassAction q Φ Ψ :=
  ⟨symmAction q Φ, innerFractionSymmEquiv q Φ, innerFractionSymmEquiv_innerFractionGen Φ,
    symmAction_apply_smul Φ⟩

end Published5.SchwartzAction
