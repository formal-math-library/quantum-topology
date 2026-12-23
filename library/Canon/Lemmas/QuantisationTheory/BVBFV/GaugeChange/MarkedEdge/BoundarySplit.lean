/-
The faces with a mark for one splitting of the vertices.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.GaugeChange.MarkedEdge.BoundaryFace

/-!
# The faces with a mark for one splitting

An edge with both ends among the points of a boundary cluster is an internal edge of the
collapsing subgraph.  For a splitting of the vertices the faces with the mark add up to the
constants of collapses of degree zero at the subgraphs and their edges times the outer graphs.

## Main definitions

* `QuantisationTheory.BVBFV.markedCollapseFactor`: the constant of a collapse with a mark.

## Main results

* `QuantisationTheory.BVBFV.sum_markStrata_glue`: the marks inside a cluster.
* `QuantisationTheory.BVBFV.sum_markedFace_split`: **the faces of one splitting.**

This file contains lemmas and auxiliary definitions only.
-/

open Function
open scoped Manifold ContDiff

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

open _root_.BVBFV

variable {n q : ℕ} {P : PolarisedManifold n} {G : GaugeData n P.M P.N} {ι : Type}
  {V : Interaction n P.M ι} {S R l : List (G.variables ι).Point}
  (L : ListSplit S R l) {k' o K : ℕ} (e : Fin (k' + 1) ⊕ Fin o ≃ Fin K)
  {τ : Fin K → V.Monomial}

/-- A point of the cluster is not one outside. -/
theorem vertex_outerInsertion_notMem_stratum {T : BoundaryStratum K (boundaryCount G l)}
    (hTv : ∀ v, v ∈ T.1.1 ↔ ∃ j, e (Sum.inl j) = v)
    (hTb : ∀ b, b ∈ T.1.2 ↔ ∃ j, L.inner.vertex j = b) (g : L.OuterEdge e τ) :
    (L.outerInsertion e g).vertex ∉ stratumMembers (Sum.inl T) := by
  intro hm
  rcases g with g | g
  · obtain ⟨j, hj⟩ := (hTv _).1 (Finset.inl_mem_disjSum.1 hm)
    exact Sum.inl_ne_inr (e.injective hj)
  · obtain ⟨j, hj⟩ := (hTb _).1 (Finset.inr_mem_disjSum.1 hm)
    exact Sum.inl_ne_inr (L.bijective_vertex.1 (a₁ := Sum.inl j) (a₂ := Sum.inr g.1) hj)

/-- The insertions of the cluster are at its points. -/
theorem vertex_innerInsertion_mem {T : BoundaryStratum K (boundaryCount G l)}
    (hTv : ∀ v, v ∈ T.1.1 ↔ ∃ j, e (Sum.inl j) = v)
    (hTb : ∀ b, b ∈ T.1.2 ↔ ∃ j, L.inner.vertex j = b) (g : L.InnerEdge e τ) :
    (L.innerInsertion e g).vertex ∈ stratumMembers (Sum.inl T) := by
  rcases g with g | g
  · exact Finset.inl_mem_disjSum.2 ((hTv _).2 ⟨g.1, rfl⟩)
  · exact Finset.inr_mem_disjSum.2 ((hTb _).2 ⟨g.1, rfl⟩)

open Classical in
/-- **The marks inside a cluster are the internal edges of the collapsing subgraph.** -/
theorem sum_markStrata_glue {A : Type*} [AddCommMonoid A]
    {T : BoundaryStratum K (boundaryCount G l)}
    (hTv : ∀ v, v ∈ T.1.1 ↔ ∃ j, e (Sum.inl j) = v)
    (hTb : ∀ b, b ∈ T.1.2 ↔ ∃ j, L.inner.vertex j = b)
    {Q : L.InnerEdge e τ → Option (L.InnerEdge e τ)}
    {P' : Fin (externalCount Q) ⊕ L.OuterEdge e τ →
      (Fin (externalCount Q) ⊕ L.OuterEdge e τ) ⊕ Fin R.length}
    (hQ : IsJoining V G _ S Q)
    (hP' : IsOuterGraph (externalFields Q) P')
    (F : Fin (graphSlots V G τ l (L.glue e Q P')).length → A) (F' : L.InnerEdge e τ → A)
    (hF : ∀ h h' i, isInternalHead Q h = true → Q h = some h' →
      (graphSlots V G τ l (L.glue e Q P')).get i = Sum.inr (L.innerInsertion e h) → F i = F' h) :
    ∑ i ∈ (edgeSlotSet (L.glue e Q P')).filter
        (fun i => (Sum.inl T : Stratum K (boundaryCount G l)) ∈ markStrata (L.glue e Q P') i), F i =
      ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true), F' h := by
  set Γ := L.glue e Q P'
  have hinner : ∀ i, i ∈ (edgeSlotSet Γ).filter
      (fun i => (Sum.inl T : Stratum K (boundaryCount G l)) ∈ markStrata Γ i) →
      ∃ h h', isInternalHead Q h = true ∧ Q h = some h' ∧
        (graphSlots V G τ l Γ).get i = Sum.inr (L.innerInsertion e h) := by
    intro i hi
    obtain ⟨hi, hT⟩ := Finset.mem_filter.1 hi
    obtain ⟨g, g', hget, hg⟩ := (Finset.mem_filter.1 hi).2
    obtain ⟨hv, hv'⟩ := (mem_markStrata_iff hget hg _).1 hT
    rcases L.slot_or_internal e Q g with ⟨b, rfl⟩ | ⟨h, h', rfl, hh⟩
    · exfalso
      rw [show Γ (L.slotInsertion e Q b) = _ from ListSplit.glue_slotInsertion L e b] at hg
      rcases hb : P' b with b' | c <;> rw [hb] at hg <;> simp at hg
      subst hg
      rcases b with c | g
      · rcases b' with c' | g'
        · exact (hP'.1 _ _ hb).2.2.1 c c' rfl rfl
        · exact vertex_outerInsertion_notMem_stratum L e hTv hTb g' hv'
      · exact vertex_outerInsertion_notMem_stratum L e hTv hTb g hv
    · refine ⟨h, h', ?_, hh, hget⟩
      have hmem : Sum.inr (L.innerInsertion e h) ∈ graphSlots V G τ l Γ := hget ▸ List.get_mem _ _
      have hfac : HalfEdge.hasFactor Γ (L.innerInsertion e h) = true := by
        simpa [graphSlots, mem_insertionList] using hmem
      have hl : h.field.isLeft = true := by
        rw [HalfEdge.hasFactor,
          show Γ (L.innerInsertion e h) = _ from ListSplit.glue_internal L e hh]
          at hfac
        simpa [ListSplit.innerInsertion, VariableEmbedding.field_insertion] using hfac
      simp [isInternalHead, hh, hl]
  choose hd hd' h1 h2 h3 using hinner
  refine Finset.sum_bij hd (fun i hi => Finset.mem_filter.2 ⟨Finset.mem_univ _, h1 i hi⟩)
    (fun i hi j hj he => ?_) (fun h hh => ?_)
    fun i hi => hF _ _ i (h1 i hi) (h2 i hi) (h3 i hi)
  · exact List.nodup_iff_injective_get.1 (nodup_graphSlots _)
      ((h3 i hi).trans ((congrArg (fun h => Sum.inr (L.innerInsertion e h)) he).trans
        (h3 j hj).symm))
  · have hh' := (Finset.mem_filter.1 hh).2
    obtain ⟨h', hg⟩ : ∃ h', Q h = some h' := by
      simp only [isInternalHead, Bool.and_eq_true] at hh'
      exact Option.isSome_iff_exists.1 hh'.1
    have hmem : Sum.inr (L.innerInsertion e h) ∈ graphSlots V G τ l Γ :=
      (L.glueSlots_perm e P' hQ hP').subset (List.mem_append_right _
        (List.mem_map.2 ⟨Sum.inr h, inr_mem_subgraphFactorSlots.2 hh', rfl⟩))
    obtain ⟨i, hi⟩ := List.mem_iff_get.1 hmem
    have hglue : Γ (L.innerInsertion e h) = Sum.inl (L.innerInsertion e h') :=
      ListSplit.glue_internal L e hg
    have hi' : i ∈ (edgeSlotSet Γ).filter
        (fun i => (Sum.inl T : Stratum K (boundaryCount G l)) ∈ markStrata Γ i) :=
      Finset.mem_filter.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, _, _, hi, hglue⟩,
        (mem_markStrata_iff hi hglue _).2 ⟨vertex_innerInsertion_mem L e hTv hTb h,
          vertex_innerInsertion_mem L e hTv hTb h'⟩⟩
    exact ⟨i, hi', L.inner.injective_insertion (e.injective.comp Sum.inl_injective)
      (Sum.inr.inj ((h3 i hi').symm.trans hi))⟩

/-- The constant of a collapse with a mark. -/
def markedCollapseFactor {τi : Fin (k' + 1) → V.Monomial}
    (Q : HalfEdge V G τi S → Option (HalfEdge V G τi S)) (inA : Bool) : LaurentPolynomial ℂ :=
  hbarMonomial (((markCollapseSign Q * L.orderSign : ℤ) : ℂ) * Complex.I ^ (k' + 1) *
      (∏ b, blockConstant n (blockAt G S b).1 (blockAt G S b).2.length) *
      ((-1) ^ (n + 1) * Complex.I) ^ internalEdgeCount V G τi S Q *
      (blockConstant n inA (externalCount Q))⁻¹)
    ((internalEdgeCount V G τi S Q : ℤ) - ((k' : ℤ) + 1) -
      (∑ b, ((blockAt G S b).2.length : ℤ)) + externalCount Q)

variable {lam : P.PairForm q}

open Classical in
/-- **The faces with a mark of one splitting.** -/
theorem sum_markedFace_split (hlam : IsSmoothOnTwoPoints P lam) (hq : q + 1 = n)
    (hG : IsStokesGaugeData P G) (hB : IsBoundaryAdapted P G)
    (hS : ∀ c, (CompositeIndex.block? (S.get c).1).isSome)
    {T : BoundaryStratum K (boundaryCount G l)}
    (hTv : ∀ v, v ∈ T.1.1 ↔ ∃ j, e (Sum.inl j) = v)
    (hTb : ∀ b, b ∈ T.1.2 ↔ ∃ j, L.inner.vertex j = b) :
    ∑ Γ ∈ Finset.univ.filter (IsGraph V G τ l),
        hbarMonomial (graphConstant Γ * ∑ i ∈ (edgeSlotSet Γ).filter
            (fun i => (Sum.inl T : Stratum K (boundaryCount G l)) ∈ markStrata Γ i),
          (((graphSign Γ : ℤˣ) : ℤ) : ℂ) *
            (-1) ^ slotDegreeSum Γ ((graphSlots V G τ l Γ).take i) *
            configurationIntegral P.orientation P.boundaryOrientation fun x y w =>
              (boundaryClusterFace G e L.vertexEquiv P.boundaryOrientation
                (valueList G (markedFactors lam Γ i)) x y w : ℂ)) (graphExponent Γ) =
      ∑ inA : Bool,
        if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) then
          ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G (fun i => τ ((e ∘ Sum.inl) i)) S inA),
            ∑ h ∈ Finset.univ.filter (fun h => isInternalHead Q h = true),
              markedCollapseFactor L Q inA *
                outerGraphSum P.orientation P.boundaryOrientation
                  (fun i => τ ((e ∘ Sum.inr) i)) (externalFields Q) inA
                  (markedFaceForm lam Q h P.boundaryOrientation inA) R
        else 0 := by
  rw [L.sum_graphs e hS]
  have hrhs : ∀ (inA : Bool)
      (F : (L.InnerEdge e τ → Option (L.InnerEdge e τ)) → LaurentPolynomial ℂ),
      (if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) then
        ∑ Q ∈ Finset.univ.filter (IsCollapsedGraph V G (fun i => τ ((e ∘ Sum.inl) i)) S inA), F Q
      else 0) =
      ∑ Q ∈ Finset.univ.filter (IsJoining V G (fun i => τ ((e ∘ Sum.inl) i)) S),
        if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
          IsCollapsedGraph V G _ S inA Q then F Q else 0 := by
    intro inA F
    rw [← Finset.sum_filter, Finset.filter_filter]
    split_ifs with h
    · exact Finset.sum_congr
        (Finset.filter_congr fun Q _ => ⟨fun hc => ⟨hc.1, h, hc⟩, fun hc => hc.2.2⟩) fun _ _ => rfl
    · rw [Finset.filter_eq_empty_iff.2 fun Q _ hc => h hc.2.1, Finset.sum_empty]
  simp only [hrhs]
  rw [Finset.sum_comm (γ := Bool)]
  refine Finset.sum_congr rfl fun Q hQ => ?_
  have hQ' : IsJoining V G (fun i => τ ((e ∘ Sum.inl) i)) S Q := (Finset.mem_filter.1 hQ).2
  simp only [outerGraphSum, Finset.mul_sum, Finset.ite_sum_zero, hbarMonomial_sum]
  conv_rhs => rw [Finset.sum_congr rfl fun inA _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun P' hP => ?_
  have hP' := (Finset.mem_filter.1 hP).2
  rw [sum_markStrata_glue L e hTv hTb hQ' hP' _ (fun h => ∑ inA : Bool,
    if (∀ x ∈ S, ∃ J, CompositeIndex.block? x.1 = some (inA, J)) ∧
        IsCollapsedGraph V G (fun i => τ ((e ∘ Sum.inl) i)) S inA Q then
      hbarMonomial (graphConstant (L.glue e Q P') *
        ((((markCollapseSign Q * L.orderSign : ℤˣ) : ℤ) : ℂ) *
          configurationIntegral P.orientation P.boundaryOrientation fun x y v =>
            (outerFaceIntegrand (externalFields Q) P'
              (markedFaceForm lam Q h P.boundaryOrientation inA) x y v : ℂ)))
        (graphExponent (L.glue e Q P'))
    else 0) fun h h' i hh hg hi => ?_, Finset.sum_comm]
  swap
  · rw [configurationIntegral_markedFace_glue L e P' hlam hq hG hS hQ' hP' hh hg hi hB,
      Finset.mul_sum, Finset.mul_sum, hbarMonomial_sum]
    refine Finset.sum_congr rfl fun inA _ => ?_
    split_ifs
    · rfl
    · simp [hbarMonomial_zero]
  refine Finset.sum_congr rfl fun inA _ => Finset.sum_congr rfl fun h _ => ?_
  split_ifs
  swap
  · rfl
  rw [markedCollapseFactor, hbarMonomial_mul]
  have hb : blockConstant n inA (externalCount Q) ≠ 0 := by
    refine mul_ne_zero (pow_ne_zero _ ?_) (pow_ne_zero _ (by norm_num))
    split_ifs <;> simp [Complex.I_ne_zero]
  have hK := ListSplit.bulk_count e
  have hI : Complex.I ^ K = Complex.I ^ (k' + 1) * Complex.I ^ o := by
    rw [← pow_add]
    congr 1
    omega
  rw [graphConstant, graphExponent, L.edgeCount_glue e P' hQ',
    L.prod_blockAt fun z => blockConstant n z.1 z.2.length,
    L.sum_blockAt fun z => (z.2.length : ℤ), hI, hK]
  congr 1
  · simp only [Units.val_mul, Int.cast_mul, pow_add]
    field_simp
  · push_cast
    ring

end QuantisationTheory.BVBFV
