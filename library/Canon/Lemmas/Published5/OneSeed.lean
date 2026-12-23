import Canon.Lemmas.GarsideBaxter.DonaldsonThomas.Surface.NondegenerateFlips
import Canon.Lemmas.Published5.SeedFlip
import Canon.Published5.QuantumFunctions

/-!
# The functions on the quantum moduli space from one seed

All ideal triangulations of a surface without self-folded triangles lead to the same seeds.  So the
functions on the quantum moduli space are the elements of the skew field of fractions of one quantum
torus that are Laurent polynomials in the coordinates of every seed of its mutation class.

## Main results

* `Published5.forall_mem_seedLaurent_iff`: one triangulation is enough.
* `Published5.QuantumFunctions.exists_ringEquiv`: the functions as universally Laurent elements.
-/

open FareySet FareySet.IdealTriangulation Relation

noncomputable section

namespace Published5

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ} {T U : IdealTriangulation G p cusp ι}

/-- Laurent polynomials in the coordinates of all seeds of `T` are such for the flips of `T`. -/
private theorem mem_seedLaurent_of_isFlip (hT : T.IsNondegenerate) (hU : U.IsNondegenerate) {k : ι}
    (hk : T.IsFlip U k) {x : quantumTeichmullerSpace G p cusp ι κ}
    (hx : ∀ ks, x.1 T ∈ seedLaurent κ T ks) (ks) : x.1 U ∈ seedLaurent κ U ks := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  have := T.isFareyAction
  let τ : {i // T.IsInnerEdge i} ≃ {i // U.IsInnerEdge i} :=
    Equiv.subtypeEquivRight hk.isInnerEdge_iff
  have h := apply_mem_seedLaurent_of_forall (f := ((Θ T U).symm : _ →ₐ[R] _))
    (ks := ⟨k, hk.isInnerEdge⟩ :: ks.map τ.symm) (ks' := ks) (fun i => ⟨τ i, ?_⟩) (hx _)
  · rw [quantumTeichmullerSpace.apply_eq hΘ x T U] at h
    exact (Θ T U).symm_apply_apply (x.1 U) ▸ h
  · refine (AlgEquiv.symm_apply_eq _).2 ?_
    have h1 := apply_seedCoordinate_of_isFlip hT hU (k := ⟨k, hk.isInnerEdge⟩) hk hΘ (τ := τ)
      (fun _ => rfl) (ks.map τ.symm) i
    rw [List.map_map, Equiv.self_comp_symm, List.map_id] at h1
    exact h1.symm

/-- Laurent polynomials in the coordinates of all seeds do not depend on the indices. -/
private theorem mem_seedLaurent_of_reindex (α : Equiv.Perm ι)
    {x : quantumTeichmullerSpace G p cusp ι κ}
    (hx : ∀ ks, x.1 (T.reindex α) ∈ seedLaurent κ (T.reindex α) ks) (ks) :
    x.1 T ∈ seedLaurent κ T ks := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  rw [quantumTeichmullerSpace.apply_eq hΘ x T (T.reindex α)]
  let τ : {i // (T.reindex α).IsInnerEdge i} ≃ {i // T.IsInnerEdge i} :=
    α.subtypeEquiv (isInnerEdge_reindex_iff T α)
  exact apply_mem_seedLaurent (τ := τ) (fun i j => (adjacency_reindex T α i.1 j.1).symm)
    (f := (Θ T (T.reindex α) : _ →ₐ[R] _))
    (fun i => hΘ.2.2.1 T α i.1 (τ i).2 i.2) hx ks

/-- **One triangulation is enough.** An element of the quantum Teichmüller space that is a Laurent
polynomial in the coordinates of every seed to which mutations lead from one triangulation without
self-folded triangles is one for every such triangulation. -/
theorem forall_mem_seedLaurent_iff (hT : T.IsNondegenerate) (hU : U.IsNondegenerate)
    (x : quantumTeichmullerSpace G p cusp ι κ) :
    (∀ ks, x.1 T ∈ seedLaurent κ T ks) ↔ ∀ ks, x.1 U ∈ seedLaurent κ U ks := by
  suffices key : ∀ {T U : IdealTriangulation G p cusp ι}, T.IsNondegenerate → U.IsNondegenerate →
      (∀ ks, x.1 T ∈ seedLaurent κ T ks) → ∀ ks, x.1 U ∈ seedLaurent κ U ks from
    ⟨key hT hU, key hU hT⟩
  intro T U hT hU hx
  have := T.isFareyAction
  obtain ⟨σ, hσ⟩ := GarsideBaxter.DonaldsonThomas.exists_reflTransGen_isFlip_nondegenerate T U
    (isNondegenerate_iff.1 hT) (isNondegenerate_iff.1 hU)
  refine mem_seedLaurent_of_reindex σ ?_
  generalize U.reindex σ = V at hσ ⊢
  induction hσ with
  | refl => exact hx
  | tail _ h ih =>
    obtain ⟨⟨i, hi⟩, hA, hB⟩ := h
    exact mem_seedLaurent_of_isFlip (isNondegenerate_iff.2 hA) (isNondegenerate_iff.2 hB) hi ih

/-- **Universally Laurent elements.** The value at one triangulation without self-folded triangles
identifies the functions on the quantum moduli space with the elements of its skew field of
fractions that are Laurent polynomials in the coordinates of every seed to which mutations lead
from it. -/
theorem QuantumFunctions.exists_ringEquiv (T : NondegenerateTriangulation G p cusp ι) :
    ∃ f : QuantumFunctions G p cusp ι ≃+*
      (⨅ ks, seedLaurent formalParameter T.1 ks : Subalgebra _ _), ∀ A, (f A).1 = A.1.1 T.1 := by
  let f : QuantumFunctions G p cusp ι →+*
      (⨅ ks, seedLaurent formalParameter T.1 ks : Subalgebra _ _) :=
    { toFun := fun A => ⟨A.1.1 T.1, Algebra.mem_iInf.2 fun ks => A.2 T ks⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  refine ⟨.ofBijective f ⟨fun A B h => ?_, fun x => ?_⟩, fun _ => rfl⟩
  · exact Subtype.ext (quantumTeichmullerSpace.ext_of_apply_eq T.1 (congrArg Subtype.val h))
  · obtain ⟨y, hy, -⟩ := quantumTeichmullerSpace.existsUnique_apply_eq formalParameter T.1 x.1
    refine ⟨⟨y, fun U => (forall_mem_seedLaurent_iff T.2 U.2 y).1 fun ks => ?_⟩, Subtype.ext hy⟩
    rw [hy]
    exact Algebra.mem_iInf.1 x.2 ks

end Published5

end
