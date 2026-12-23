import Canon.Other.Proofs.Lemmas.Manifold.Double.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.DoubleComponents
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.DoublePieces
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.IdealCutoff
import Canon.Other.Proofs.Lemmas.Manifold.TruncatedGluing.OfComplex

/-!
# The two copies of a complex in a double

When the truncation of a complex at a set `I` of ideal vertices is a manifold with boundary `M`,
the complex without the open cells of the vertices in `I` maps onto `M`. Followed by the two
embeddings in a double of `M`, this makes the double of two copies of the complex.

## Main results

* `Canon.TruncatedGluing.exists_isDoubleCopies`: a double is made of two copies of the complex.
-/

noncomputable section

open Set Function Topology
open scoped Manifold ContDiff

namespace Canon.TruncatedGluing

open ChainMail

/-- **The two copies.** If no two vertices of `I` are adjacent and the truncation at `I` is
homeomorphic to `M` with the cuts on the boundary, every double of `M` is made of two copies of
the complex. -/
theorem exists_isDoubleCopies {n : ℕ} [Nontrivial (Fin n)] {S : OrientedSingularManifold (Fin n)}
    {I : Set (Fin n)} (hI : ∀ v ∈ I, ∀ w ∈ I, v ≠ w → ({v, w} : Finset (Fin n)) ∉ S.faces)
    {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
    [IsManifold (𝓡∂ 3) ∞ M] [Nonempty M] {o : ManifoldOrientation (𝓡∂ 3) M}
    (e : idealSpace S I ≃ₜ M)
    (he : ∀ x, e x ∈ (𝓡∂ 3).boundary M ↔ x.1 ∈ truncationSet S I)
    {D : ClosedOrientedManifold 3} (hD : IsDouble o D.orientation) :
    ∃ h h', IsDoubleCopies S I D h h' := by
  classical
  obtain ⟨i, j, hd⟩ := hD
  obtain ⟨c, hc⟩ := exists_cutoffHomeomorph I hI fun v _ => exists_ne v
  let Φ : cutSpace S I ≃ₜ M := c.symm.trans e
  let φ : Space S → M := fun x =>
    if hx : x ∈ cutSpace S I then Φ ⟨x, hx⟩ else Classical.arbitrary M
  have hφ : ∀ x : cutSpace S I, φ x.1 = Φ x := fun x => dif_pos x.2
  have hbd : ∀ x, Φ x ∈ (𝓡∂ 3).boundary M ↔ ∃ v ∈ I, x.1 ∈ vertexCell S v := fun x => by
    refine (he (c.symm x)).trans ?_
    constructor
    · rintro ⟨-, v, hvI, h⟩
      exact ⟨v, hvI, c.apply_symm_apply x ▸ (hc (c.symm x) v hvI).1 h⟩
    · rintro ⟨v, hvI, h⟩
      exact ⟨(c.symm x).2, v, hvI, (hc (c.symm x) v hvI).2 ((c.apply_symm_apply x).symm ▸ h)⟩
  have hcont : ∀ {k : M → D.carrier}, Continuous k → ContinuousOn (k ∘ φ) (cutSpace S I) :=
    fun hk => hk.comp_continuousOn
      (continuousOn_iff_continuous_domRestrict.2 (Φ.continuous.congr fun x => (hφ x).symm))
  have hinj : InjOn φ (cutSpace S I) := fun x hx y hy h => by
    rw [hφ ⟨x, hx⟩, hφ ⟨y, hy⟩] at h
    exact congrArg Subtype.val (Φ.injective h)
  have himage : φ '' cutSpace S I = univ := eq_univ_of_forall fun y =>
    ⟨_, (Φ.symm y).2, (hφ _).trans (Φ.apply_symm_apply y)⟩
  refine ⟨i ∘ φ, j ∘ φ, ⟨hcont hd.isClosedEmbedding_left.continuous,
    hcont hd.isClosedEmbedding_right.continuous,
    hd.isClosedEmbedding_left.injective.comp_injOn hinj,
    hd.isClosedEmbedding_right.injective.comp_injOn hinj, ?_, fun x hx y hy => ?_,
    fun g hg x hx => ?_⟩⟩
  · rw [image_comp, image_comp, himage, image_univ, image_univ, hd.union_eq]
  · simp only [comp_apply]
    rw [hφ ⟨x, hx⟩, hφ ⟨y, hy⟩]
    constructor
    · intro h
      refine ⟨congrArg Subtype.val (Φ.injective (hd.eq_of_apply_eq h)), ?_⟩
      obtain ⟨z, hz, hzx⟩ : i (Φ ⟨x, hx⟩) ∈ i '' (𝓡∂ 3).boundary M :=
        hd.inter_eq ▸ ⟨mem_range_self _, _, h.symm⟩
      exact (hbd _).1 (hd.isClosedEmbedding_left.injective hzx ▸ hz)
    · rintro ⟨rfl, h⟩
      exact hd.eq_on_boundary _ ((hbd ⟨x, hx⟩).2 h)
  · refine hd.reversing_of_comp_eq (fun m hm => ?_) ?_
    · obtain ⟨z, hz, rfl⟩ : m ∈ φ '' cutSpace S I := himage ▸ mem_univ m
      have hzo : z ∈ offIdeal S I := fun v hv h =>
        ((𝓡∂ 3).disjoint_interior_boundary).le_bot
          ⟨hm, hφ ⟨z, hz⟩ ▸ (hbd ⟨z, hz⟩).2 ⟨v, hv, h⟩⟩
      exact congrArg (fun w => j (φ w)) (hg hzo)
    · refine ((𝓡∂ 3).isInteriorPoint_or_isBoundaryPoint _).resolve_right fun h => ?_
      obtain ⟨v, hvI, hv⟩ := (hbd ⟨x, offIdeal_subset_cutSpace hx⟩).1
        (hφ ⟨x, offIdeal_subset_cutSpace hx⟩ ▸ h)
      exact hx v hvI hv

end Canon.TruncatedGluing

end
