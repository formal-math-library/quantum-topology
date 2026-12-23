/-
The grid of two discs on a middle level of genus two.
-/
import Canon.Manifold3.SeifertInvariants.Proofs.Isotopy.Small.Pair.Grid

/-!
# The grid of two side discs

On a level of genus two the circles of two side discs that miss an essential curve, cross twice or
more without bigons and leave a commutative group when killed are the lines of a grid.

## Main results

* `Manifold3.SeifertIsotopy.exists_gridPosition_of_sideDiscs`
-/

open Set Function Topology

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {M : Type} [TopologicalSpace M] [T2Space M] {L A A' γ n n' : Set M}

omit [T2Space M] in
/-- The circle of a disc on a level. -/
theorem IsSideDisc.exists_circle (hD : IsSideDisc L A n) :
    ∃ e : C(Circle, M), Injective e ∧ range e = n ∩ L := by
  obtain ⟨⟨⟨f, hf, rfl, hfL⟩, -⟩, -⟩ := hD
  refine ⟨⟨fun z => (boundaryLoop f hf.continuous hfL z : M),
    continuous_subtype_val.comp (boundaryLoop f hf.continuous hfL).continuous⟩,
    fun x y h => (isEmbedding_boundaryLoop hf hfL).injective (Subtype.ext h), ?_⟩
  show range (Subtype.val ∘ boundaryLoop f hf.continuous hfL) = _
  rw [range_comp, range_boundaryLoop, Subtype.image_preimage_coe, inter_comm]

/-- **The grid of two side discs.** -/
theorem exists_gridPosition_of_sideDiscs (htype : Surface.IsOfType ↥L 2 0 0) (hsub : γ ⊆ L)
    (hess : ∃ e : C(Circle, M), Injective e ∧ range e = γ ∧ ¬e.Nullhomotopic)
    (hn : IsSideDisc L A n) (hnc : IsPreconnected (L \ n)) (hnγ : Disjoint n γ)
    (hn' : IsSideDisc L A' n') (hn'c : IsPreconnected (L \ n')) (hn'γ : Disjoint n' γ)
    (hfin : (n ∩ n' ∩ L).Finite) (htwo : ((n ∩ L) ∩ (n' ∩ L)).Nontrivial)
    (htr : MarkedSurface.Transverse ∅ (Subtype.val ⁻¹' n' : Set ↥(L \ γ)) (Subtype.val ⁻¹' n))
    (hbig : ¬ Surface.HasBigon (L \ γ) (n ∩ L) (n' ∩ L))
    (hcomm : IsCommutativeOff (L \ γ) (n ∩ L) (n' ∩ L)) :
    ∃ gd Ψ, GridPosition L (L \ γ) (n ∩ L) (n' ∩ L) gd Ψ := by
  obtain ⟨Ψ, -, hΨ, -⟩ := exists_unrolledPosition htype hn'.1 hn'c hn'γ hsub hess
  obtain ⟨e, -, he, -⟩ := hess
  have hpre : ∀ S : Set M, (Subtype.val ⁻¹' (S ∩ L) : Set ↥(L \ γ)) = Subtype.val ⁻¹' S :=
    fun S => Set.ext fun x => and_iff_left x.2.1
  have hnL : L \ (n ∩ L) = L \ n := by
    ext
    simp
  exact hΨ.exists_gridPosition (he ▸ range_nonempty e) hsub hn.exists_circle
    (fun x hx => ⟨hx.2, disjoint_left.1 hnγ hx.1⟩) (hnL ▸ hnc)
    (hfin.subset fun x hx => ⟨⟨hx.1.1, hx.2.1⟩, hx.1.2⟩) htwo (by rwa [hpre, hpre]) hbig hcomm

end Manifold3.SeifertIsotopy

end
