/-
The simplicial volume with small boundary is at most the sum over the pieces.
-/
import Canon.Manifold3.GromovNorm.Proofs.Additivity.CutCycle
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Duality
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Lifts
import Canon.Manifold3.GromovNorm.Proofs.Additivity.Setting
import Canon.Lemmas.SingularHomology.Bounded.Straightening
import Canon.Lemmas.TopManifold.Boundary
import Canon.Lemmas.TopManifold.LocalConnectivity

/-!
# The norm of a manifold is at most the sum of the norms of its pieces

Let a compact 3-manifold be cut along tori, and let a covering be given with which the norm can
be computed along the tori and the boundary.  A bounded cocycle is then, up to the coboundary of a
bounded cochain, one that reads only the cells of the vertices of a lift for the lifted slabs and
boundary, so it vanishes on the simplices in the slab and the boundary.  Its value on a
fundamental chain is the sum of its values on the fundamental chains of the pieces.

## Main results

* `Manifold3.Additivity.mem_boundary_or_slab_of_mem_boundary_piece`: the boundary of a piece.
* `Manifold3.Additivity.exists_cell_cocycle`: the cocycle at cells.
* `Manifold3.Additivity.exists_cochain_vanishing`: the cocycle zero on the slab and boundary.
* `Manifold3.Additivity.smallBoundaryVolume_le_tsum`: the inequality.
-/

open Set Topology TopManifold SingularSubdivision Finsupp TupleCochain
open scoped Pointwise

noncomputable section

universe u

namespace Manifold3.Additivity

variable {E M : Type u} [TopologicalSpace E] [TopologicalSpace M] {S N : Set M} {c : S × ℝ → M}

/-- **The boundary of a piece** lies in the boundary of the manifold and the slab. -/
theorem mem_boundary_or_slab_of_mem_boundary_piece [LocallyConnectedSpace M]
    (hcl : IsClosed (c '' {p | p.2 ∈ Icc (-1 : ℝ) 1}))
    (hNdef : N = (c '' {p | p.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) {x₀ : M}
    (x : ↥(connectedComponentIn N x₀))
    (hx : x ∈ manifoldBoundary (2 + 1) ↥(connectedComponentIn N x₀)) :
    (x : M) ∈ manifoldBoundary (2 + 1) M ∪ c '' {p | p.2 ∈ Icc (-1 : ℝ) 1} := by
  by_contra h
  rw [mem_union, not_or] at h
  set O := connectedComponentIn (c '' {p : S × ℝ | p.2 ∈ Icc (-1 : ℝ) 1})ᶜ (x : M)
  have hO : IsOpen O := hcl.isOpen_compl.connectedComponentIn
  have hxO : (x : M) ∈ O := mem_connectedComponentIn h.2
  have hON : O ⊆ N := fun y hy => by
    rw [hNdef]
    rintro ⟨q, hq, rfl⟩
    exact connectedComponentIn_subset _ _ hy ⟨q, Ioo_subset_Icc_self hq, rfl⟩
  have hOP : O ⊆ connectedComponentIn N x₀ := by
    rw [connectedComponentIn_eq x.2]
    exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hxO hON
  have hι : IsOpenEmbedding (Set.inclusion hOP) :=
    ⟨IsEmbedding.inclusion _, by
      rw [range_inclusion]
      exact hO.preimage continuous_subtype_val⟩
  exact h.1 ((mem_boundary_iff_of_isOpenEmbedding hO.isOpenEmbedding_subtypeVal ⟨x, hxO⟩).2
    ((mem_boundary_iff_of_isOpenEmbedding hι ⟨x, hxO⟩).1 hx))

variable {p : C(E, M)} {A : Set M}

/-- **A cocycle at cells.**  A bounded cocycle differs by the coboundary of a bounded cochain
from an invariant function of the vertices of a lift, of no larger bound, that reads their cells
for the slab and `A` only and is zero when two cells are equal. -/
theorem exists_cell_cocycle [LocallyPathConnectedSpace E] [Nonempty E]
    (hp : IsNormCover p S A) (hc : IsOpenEmbedding c) (hc0 : ∀ s : S, c (s, 0) = s)
    (hcl : IsClosed (c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}))
    (hNdef : N = (c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) (hA : Disjoint A (range c))
    (hAc : IsClosed A) {f : C(Splx 3, M) → ℝ} (hf : ∀ ρ, cobdry M 3 f ρ = 0) {C : ℝ}
    (hC : ∀ ρ, |f ρ| ≤ C) {D : Set M} (hD : D = A ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}) :
    ∃ Φ : (Fin 4 → E) → ℝ, (∀ v, |Φ v| ≤ C) ∧ coboundary E 3 Φ = 0 ∧
      (∀ (g : deckTransformations p) v, Φ (fun i => g • v i) = Φ v) ∧
      (∀ v w, (∀ i, CutSides.cell (p ⁻¹' D) (v i) = CutSides.cell (p ⁻¹' D) (w i)) → Φ v = Φ w) ∧
      (∀ v i j, i ≠ j → CutSides.cell (p ⁻¹' D) (v i) = CutSides.cell (p ⁻¹' D) (v j) → Φ v = 0) ∧
      ∃ b : C(Splx 2, M) → ℝ, (∃ B, ∀ ρ, |b ρ| ≤ B) ∧
        ∀ τ : C(Splx 3, E), f (p.comp τ) - Φ (vertexTuple τ) = cobdry M 2 b (p.comp τ) := by
  classical
  subst hD
  set D : Set M := A ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}
  have hdeck : ∀ (g : deckTransformations p) (e : E), p ((g : E ≃ₜ E) e) = p e := deck_apply p
  have : ContinuousConstSMul (deckTransformations p) E := ⟨fun g => (g : E ≃ₜ E).continuous⟩
  let L : SubMulAction (deckTransformations p) (Set E) :=
    { carrier := range (CutSides.cell (p ⁻¹' D))
      smul_mem' := by
        rintro g _ ⟨x, rfl⟩
        exact ⟨(g : E ≃ₜ E) x, (image_cell_eq (hdeck g) D x).symm⟩ }
  let lab : E → L := fun x => ⟨CutSides.cell (p ⁻¹' D) x, x, rfl⟩
  have hlab : ∀ (g : deckTransformations p) x, lab (g • x) = g • lab x := fun g x =>
    Subtype.ext (image_cell_eq (hdeck g) D x).symm
  have hstab : ∀ s : L, HasInvariantMean ↥(MulAction.stabilizer (deckTransformations p) s) := by
    rintro ⟨_, x, rfl⟩
    refine hp.hasInvariantMean_stabilizer _ ?_
    have hfix : ∀ g ∈ MulAction.stabilizer (deckTransformations p) (lab x),
        (g : E ≃ₜ E) '' CutSides.cell (p ⁻¹' D) x = CutSides.cell (p ⁻¹' D) x :=
      fun g hg => congrArg Subtype.val (MulAction.mem_stabilizer_iff.1 hg)
    rcases cell_stabiliser hp.isCoveringMap hc hc0 hcl hNdef hA hAc x with h | ⟨T, hT, e, he, hT'⟩
    · refine Or.inl ⟨x, fun g hg => ?_⟩
      have hx := hfix g hg
      rw [h, image_singleton] at hx
      exact singleton_eq_singleton_iff.1 hx
    · exact Or.inr ⟨T, hT, e, he, fun g hg => hT' g (hdeck g) (hfix g hg)⟩
  obtain ⟨Φ, hΦC, hΦ, hΦinv, hΦalt, b, hb, hfb⟩ :=
    exists_label_cocycle p hp.fillings hp.cocyclesVanish hp.deck_eq_one (deck_apply p)
      hp.exists_lift (fun τ τ' h => hp.exists_unique_lift τ τ' h) lab hlab hstab hf hC
  refine ⟨fun v => Φ (lab ∘ v), fun v => hΦC _, funext fun v => ?_, fun g v => ?_,
    fun v w h => congrArg Φ (funext fun i => Subtype.ext (h i)),
    fun v i j hne h => hΦalt _ i j hne (Subtype.ext h), b, hb, hfb⟩
  · exact (coboundary_comp lab Φ v).symm.trans (congrFun hΦ (lab ∘ v))
  · exact (congrArg Φ (funext fun i => hlab g (v i))).trans (hΦinv g (lab ∘ v))

/-- **A cochain zero on the slab and on `A`.**  A bounded cocycle differs by the coboundary of a
bounded cochain from a cocycle of no larger bound that vanishes on the simplices in the union of
the slab and `A`. -/
theorem exists_cochain_vanishing [LocallyPathConnectedSpace E] [Nonempty E]
    (hp : IsNormCover p S A) (hc : IsOpenEmbedding c) (hc0 : ∀ s : S, c (s, 0) = s)
    (hcl : IsClosed (c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}))
    (hNdef : N = (c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ) (hA : Disjoint A (range c))
    (hAc : IsClosed A) {f : C(Splx 3, M) → ℝ} (hf : ∀ ρ, cobdry M 3 f ρ = 0) {C : ℝ}
    (hC : ∀ ρ, |f ρ| ≤ C) :
    ∃ (F : C(Splx 3, M) → ℝ) (b : C(Splx 2, M) → ℝ), (∃ B, ∀ ρ, |b ρ| ≤ B) ∧
      (∀ ρ, f ρ - F ρ = cobdry M 2 b ρ) ∧ (∀ ρ, |F ρ| ≤ C) ∧ (∀ ρ, cobdry M 3 F ρ = 0) ∧
      ∀ ρ : C(Splx 3, M), range ρ ⊆ A ∪ c '' {q | q.2 ∈ Icc (-1 : ℝ) 1} → F ρ = 0 := by
  classical
  obtain ⟨Φ, hΦC, -, -, -, hΦalt, b, hb, hfb⟩ :=
    exists_cell_cocycle hp hc hc0 hcl hNdef hA hAc hf hC rfl
  choose lift hlift using fun ρ : C(Splx 3, M) => hp.exists_lift ρ
  let F : C(Splx 3, M) → ℝ := fun ρ => Φ (vertexTuple (lift ρ))
  have hfF : ∀ ρ, f ρ - F ρ = cobdry M 2 b ρ := fun ρ => by
    have h := hfb (lift ρ)
    rwa [hlift] at h
  refine ⟨F, b, hb, hfF, fun ρ => hΦC _, fun ρ => ?_, fun ρ hρ => ?_⟩
  · have h : F = fun σ => f σ - cobdry M 2 b σ := funext fun σ => by linarith [hfF σ]
    rw [h, cobdry_sub, hf, cobdry_cobdry, sub_zero]
  · have : PreconnectedSpace (Splx 3) := by
      exact Subtype.preconnectedSpace (convex_stdSimplex ℝ (Fin 4)).isPreconnected
    refine hΦalt _ 0 1 (by decide) ?_
    refine CutSides.cell_eq_of_isPreconnected (isPreconnected_range (lift ρ).continuous) ?_
      ⟨_, rfl⟩ ⟨_, rfl⟩
    rintro _ ⟨t, rfl⟩
    exact hρ ⟨t, (DFunLike.congr_fun (hlift ρ) t).symm⟩

/-- **The norm is at most the sum of the norms of the pieces.** -/
theorem smallBoundaryVolume_le_tsum [T2Space M] [CompactSpace M] [ConnectedSpace M]
    (hM : IsTopologicalManifold (2 + 1) M) (hbd : HasToroidalBoundary M) {k : ℕ}
    (eS : S ≃ₜ Fin k × (Circle × Circle)) (hc : IsOpenEmbedding c) (hc0 : ∀ x : S, c (x, 0) = x)
    (hcl : IsClosed (c '' {q | q.2 ∈ Icc (-1 : ℝ) 1}))
    (hNdef : N = (c '' {q | q.2 ∈ Ioo (-1 : ℝ) 1})ᶜ)
    (hp : IsNormCover p S (manifoldBoundary (2 + 1) M))
    (μ : ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) M)ᶜ)
    (hfin : smallBoundaryVolume μ ≠ ⊤)
    (ν : ∀ P : {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x},
      ROrientation ℤ (2 + 1) ↥(manifoldBoundary (2 + 1) ↥(P : Set M))ᶜ) :
    smallBoundaryVolume μ ≤ ∑' P, smallBoundaryVolume (ν P) := by
  classical
  have := hM.locallyPathConnectedSpace
  have : LocallyPathConnectedSpace E := hp.isCoveringMap.isLocalHomeomorph.locallyPathConnectedSpace
  have : Nonempty E := by
    obtain ⟨x⟩ := (inferInstance : Nonempty M)
    obtain ⟨τ, -⟩ := hp.exists_lift (ContinuousMap.const (Splx 0) x)
    exact ⟨τ (stdSimplex.vertex 0)⟩
  obtain ⟨hfinP, hP⟩ := GromovThurston.cutPieces_of_isCutAlong hM hbd eS ⟨c, hc, hc0, hcl, hNdef⟩
  have : Fintype {P : Set M | ∃ x ∈ N, P = connectedComponentIn N x} := hfinP.fintype
  rw [tsum_fintype]
  refine le_of_forall_lt fun a ha => ?_
  have ha' : a ≠ ⊤ := ne_top_of_lt ha
  obtain ⟨t, hat, ht⟩ : ∃ t : ℝ,
      a < ENNReal.ofReal t ∧ ENNReal.ofReal t < smallBoundaryVolume μ := by
    obtain ⟨d, hd, hd'⟩ := exists_between ha
    exact ⟨d.toReal, by rwa [ENNReal.ofReal_toReal (ne_top_of_lt hd')],
      by rwa [ENNReal.ofReal_toReal (ne_top_of_lt hd')]⟩
  refine hat.trans_le ?_
  obtain ⟨z, hz, hμ⟩ := exists_fundamental_chain hM μ
  obtain ⟨f, hf1, hf, hdual⟩ := exists_cocycle_of_lt hM hz hμ hfin ht
  obtain ⟨F, b, hb, hfF, hF1, hF, hF0⟩ := exists_cochain_vanishing hp hc hc0 hcl hNdef
    (disjoint_left.2 fun x hx ⟨q, hq⟩ => notMem_boundary_band eS hc q (hq.symm ▸ hx))
    (isClosed_boundary_of_forall_exists_chart fun y => hM.exists_halfSpace_chart y) hf hf1
  have hle := hdual F b hb hfF fun ρ hρ => hF0 ρ (hρ.trans subset_union_left)
  obtain ⟨w, v, d, heq, hv, hw⟩ := exists_cut_chain hM hbd eS hc hc0 hcl hNdef _ rfl μ z hz hμ
  have hv0 : linearCombination ℤ F v = 0 := by
    rw [linearCombination_apply]
    refine Finset.sum_eq_zero fun τ hτ => ?_
    have h0 : F τ = 0 := hF0 τ ((hv τ hτ).elim (fun h => h.trans subset_union_left)
      fun h => h.trans subset_union_right)
    simp only [h0, smul_zero]
  have hd0 : linearCombination ℤ F (sbdry M (2 + 1) d) = 0 := by
    rw [← linearCombination_cobdry, show cobdry M (2 + 1) F = 0 from funext hF]
    simp
  rw [heq, map_add, map_add, hv0, hd0, add_zero, add_zero, map_sum] at hle
  refine (ENNReal.ofReal_le_ofReal hle).trans ((Finset.le_sum_of_subadditive ENNReal.ofReal
    ENNReal.ofReal_zero.le (fun _ _ => ENNReal.ofReal_add_le) _ _).trans ?_)
  refine Finset.sum_le_sum fun P _ => ?_
  obtain ⟨hwb, ν₀, hν₀⟩ := hw P
  obtain ⟨hPc, hPm, -⟩ := hP P P.2
  obtain ⟨x₀, hx₀, hPdef⟩ := P.2
  have : ConnectedSpace ↥(P : Set M) :=
    isConnected_iff_connectedSpace.1 (hPdef ▸ isConnected_connectedComponentIn_iff.2 hx₀)
  rw [show linearCombination ℤ F (push ⟨Subtype.val, continuous_subtype_val⟩ (2 + 1) (w P)) =
      linearCombination ℤ
        (fun ρ : C(Splx (2 + 1), ↥(P : Set M)) =>
          F ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(P : Set M), M)).comp ρ)) (w P) by
    rw [push, lmapDomain_apply, linearCombination_mapDomain]; rfl]
  rw [← smallBoundaryVolume_congr hPm (Homeomorph.refl _) hPm ν₀ (ν P)]
  refine ofReal_linearCombination_le hPm hwb hν₀ (fun ρ => ?_) (fun ρ => hF1 _) fun ρ hρ => ?_
  · refine Eq.trans ?_ (hF ((⟨Subtype.val, continuous_subtype_val⟩ : C(↥(P : Set M), M)).comp ρ))
    exact Finset.sum_congr rfl fun i _ => by rw [ContinuousMap.comp_assoc]
  · refine hF0 _ ?_
    rintro _ ⟨s, rfl⟩
    obtain ⟨P, hP'⟩ := P
    obtain rfl : P = connectedComponentIn N x₀ := hPdef
    exact mem_boundary_or_slab_of_mem_boundary_piece hcl hNdef (ρ s) (hρ ⟨s, rfl⟩)

end Manifold3.Additivity
