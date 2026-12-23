/-
Lemmas only: the topological types of nodal domains.
-/
import Canon.Geometry.SkeinCount.CurveSpace
import Canon.Lemmas.OpenClosedTFT.Boundary.SurfaceEuler
import Canon.Lemmas.SkeinCount.Bands.Loops
import Canon.Lemmas.StatementNotions.CurveArea.EulerComponents

/-!
# The topological types of nodal domains

The boundary circles of the smoothed domain of a nodal map are pieced together from those of the
normalised domain, cut at the nodes.  So their number is bounded in terms of the Euler
characteristic and the number of components, and only finitely many topological types occur when
these are bounded (`SkeinsOnBranes.NodalMap.topologicalType_mem`).

This file contains lemmas and auxiliary definitions only.
-/

open Set AlgebraicTopology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes

/-- A compact surface has finitely many boundary circles. -/
theorem finite_connectedComponents_boundary (S : Type) [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S] :
    Finite (ConnectedComponents ((𝓡∂ 2).boundary S)) := by
  let cs : ChartedSpace (EuclideanSpace ℝ (Fin 1)) ((𝓡∂ 2).boundary S) :=
    Manifold.BoundaryChart.boundaryChartedSpace 2 S
  have : CompactSpace ((𝓡∂ 2).boundary S) := Manifold.compactSpace_boundary
  have : LocallyConnectedSpace ((𝓡∂ 2).boundary S) :=
    ChartedSpace.locallyConnectedSpace (EuclideanSpace ℝ (Fin 1)) _
  exact finite_of_compact_of_discrete

/-- The Euler characteristic of a compact surface and the number of its boundary circles add up to
at most twice the number of its components. -/
theorem eulerCharacteristic_add_card_boundary_le {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [CompactSpace S]
    (o : Manifold.Orientation (𝓡∂ 2) S) :
    eulerCharacteristic S + Nat.card (ConnectedComponents ((𝓡∂ 2).boundary S)) ≤
      2 * Nat.card (ConnectedComponents S) := by
  have := ChartedSpace.locallyConnectedSpace (EuclideanHalfSpace 2) S
  have : Finite (ConnectedComponents S) := finite_of_compact_of_discrete
  have := Fintype.ofFinite (ConnectedComponents S)
  have := finite_connectedComponents_boundary S
  have hfin (c : ConnectedComponents S) :
      ∃ N, IsHomologyFinite ↥(ConnectedComponents.mk ⁻¹' {c}) N := by
    have hc : IsClopen (ConnectedComponents.mk ⁻¹' {c}) :=
      (isClopen_discrete _).preimage ConnectedComponents.continuous_coe
    let O : TopologicalSpace.Opens S := ⟨_, hc.2⟩
    have : CompactSpace O := isCompact_iff_compactSpace.1 hc.1.isCompact
    exact exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) O
  choose N hN using hfin
  choose g hg using OpenClosedTFT.exists_genus_component o
  rw [eulerCharacteristic_eq_sum_components fun c =>
    (hN c).mono (Finset.le_sup (Finset.mem_univ c)),
    ← Nat.card_congr (Equiv.sigmaFiberEquiv (continuous_subtype_val : Continuous (Subtype.val :
      (𝓡∂ 2).boundary S → S)).connectedComponentsMap), Nat.card_sigma, Nat.cast_sum,
    ← Finset.sum_add_distrib, Nat.card_eq_fintype_card, mul_comm, ← Finset.card_univ,
    ← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ 2 fun c _ => ?_
  rw [hg c]
  exact (sub_add_cancel (2 - 2 * (g c : ℤ)) _).trans_le (by omega)

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X]

/-- The image of a boundary loop is open and closed in the boundary. -/
theorem IsBoundaryLoops.isClopen_range {S : Type} [TopologicalSpace S] [T2Space S]
    [ChartedSpace (EuclideanHalfSpace 2) S] {n : ℕ} {γ : Fin n → ℝ → S} (hγ : IsBoundaryLoops γ)
    (k : Fin n) : IsClopen {x : (𝓡∂ 2).boundary S | (x : S) ∈ range (γ k)} := by
  have hcl : ∀ j, IsClosed {x : (𝓡∂ 2).boundary S | (x : S) ∈ range (γ j)} := fun j => by
    have hper : Function.Periodic (γ j) 1 := fun θ => ((hγ.1 j).2 θ).1
    refine IsClosed.preimage continuous_subtype_val ?_
    rw [← hper.image_Icc one_pos 0]
    exact (isCompact_Icc.image (hγ.1 j).1.continuous).isClosed
  refine ⟨hcl k, ?_⟩
  rw [← isClosed_compl_iff]
  convert isClosed_iUnion_of_finite fun j : {j // j ≠ k} => hcl j using 1
  refine Set.ext fun x => ⟨fun hx => ?_, fun hx => ?_⟩
  · obtain ⟨⟨j, θ⟩, ⟨-, h⟩, -⟩ := hγ.2 x x.2
    exact mem_iUnion.2 ⟨⟨j, fun hj => hx ⟨θ, hj ▸ h⟩⟩, θ, h⟩
  · obtain ⟨⟨j, hj⟩, θ, h⟩ := mem_iUnion.1 hx
    rintro ⟨θ', h'⟩
    exact hj (hγ.eq_iff (h.trans h'.symm)).1

namespace NodalMap

variable (u : NodalMap E X)

/-- The boundary points over the nodes. -/
def boundaryNodes : Set ((𝓡∂ 2).boundary u.carrier) :=
  {q | ∃ r, s((q : u.carrier), r) ∈ u.nodes}

/-- There are at most two points over each node. -/
theorem ncard_boundaryNodes_le :
    u.boundaryNodes.Finite ∧ u.boundaryNodes.ncard ≤ 2 * u.nodes.card := by
  classical
  let T : Finset u.carrier := u.nodes.biUnion Sym2.toFinset
  have hT : u.boundaryNodes ⊆ Subtype.val ⁻¹' (T : Set u.carrier) := fun q ⟨r, hr⟩ =>
    Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨_, hr, Sym2.mem_toFinset.2 (Sym2.mem_mk_left _ _)⟩)
  have hfin : (Subtype.val ⁻¹' (T : Set u.carrier) : Set ((𝓡∂ 2).boundary u.carrier)).Finite :=
    T.finite_toSet.preimage Subtype.val_injective.injOn
  refine ⟨hfin.subset hT, (ncard_le_ncard hT hfin).trans ?_⟩
  refine (ncard_image_of_injective _ Subtype.val_injective).symm.trans_le
    ((ncard_le_ncard (image_preimage_subset _ _) T.finite_toSet).trans ?_)
  rw [ncard_coe_finset, mul_comm]
  refine Finset.card_biUnion_le_card_mul _ _ _ fun z _ => ?_
  rw [Sym2.card_toFinset]
  split_ifs <;> norm_num

variable {u}

/-- A part of a boundary loop without nodes is a step along the smoothed boundary. -/
theorem isBoundaryStep_of_loops {n : ℕ} {γ : Fin n → ℝ → u.carrier} (hγ : IsBoundaryLoops γ)
    {k : Fin n} {a b : ℝ} (hab : a < b) (h : ∀ θ ∈ Ioo a b, ∀ r, s(γ k θ, r) ∉ u.nodes)
    {p q : (𝓡∂ 2).boundary u.carrier} (hp : γ k a = p)
    (hq : s(γ k b, (q : u.carrier)) ∈ u.nodes ∨ γ k b = q ∧ ∀ r, s(γ k b, r) ∉ u.nodes) :
    u.IsBoundaryStep p q := by
  have hba := sub_pos.2 hab
  have hd : ∀ θ, HasDerivAt (fun θ : ℝ => a + θ * (b - a)) (b - a) θ := fun θ => by
    simpa using ((hasDerivAt_id θ).mul_const (b - a)).const_add a
  have h1 : a + 1 * (b - a) = b := by ring
  refine ⟨γ k ∘ fun θ => a + θ * (b - a), (hγ.1 k).1.comp (ContDiff.contMDiff (by fun_prop)),
    fun θ => ⟨((hγ.1 k).2 _).2.1, boundarySpeed_comp_reparam_pos (hγ.1 k).1
      ((hd θ).deriv.symm ▸ hba) ((hγ.1 k).2 _).2.2⟩, by simpa using hp, fun θ hθ =>
      h _ ⟨?_, ?_⟩, ?_⟩
  · nlinarith [hθ.1]
  · nlinarith [hθ.2]
  · simpa only [Function.comp_apply, h1] using hq

variable (u)

/-- Each boundary circle of the smoothed domain has a point over a node or is a boundary circle of
the normalised domain. -/
theorem card_quot_isBoundaryStep_le [Finite (ConnectedComponents ((𝓡∂ 2).boundary u.carrier))] :
    Nat.card (Quot u.IsBoundaryStep) ≤
      Nat.card (ConnectedComponents ((𝓡∂ 2).boundary u.carrier)) + u.boundaryNodes.ncard := by
  obtain ⟨n, γ, hγ⟩ := exists_isBoundaryLoops u.orientation u.orientation_eq
  have hfin := u.ncard_boundaryNodes_le.1
  have : Finite u.boundaryNodes := hfin
  let rep := Function.surjInv (ConnectedComponents.surjective_coe
    (α := (𝓡∂ 2).boundary u.carrier))
  let f : ConnectedComponents ((𝓡∂ 2).boundary u.carrier) ⊕ u.boundaryNodes →
      Quot u.IsBoundaryStep := Sum.elim (fun c => Quot.mk _ (rep c)) fun q => Quot.mk _ q
  have hf : Function.Surjective f := by
    rintro ⟨p⟩
    obtain ⟨⟨k, a⟩, ⟨-, hp⟩, -⟩ := hγ.2 p p.2
    have hper : Function.Periodic (γ k) 1 := fun θ => ((hγ.1 k).2 θ).1
    by_cases hN : ∃ θ ∈ Ioc a (a + 1), ∃ r, s(γ k θ, r) ∈ u.nodes
    · -- run to the next node
      have hNfin : {θ ∈ Ioc a (a + 1) | ∃ r, s(γ k θ, r) ∈ u.nodes}.Finite := by
        refine Finite.of_injOn (f := boundaryLoop hγ k) (t := u.boundaryNodes) (fun θ h => h.2)
          (fun θ h θ' h' e => ?_) hfin
        obtain ⟨-, m, hm⟩ := hγ.eq_iff (congrArg Subtype.val e)
        have h1 : (m : ℝ) < 1 := by linarith [h.1.2, h'.1.1]
        have h2 : (-1 : ℝ) < m := by linarith [h.1.1, h'.1.2]
        have h3 : m = 0 := by
          have h1' : m < 1 := by exact_mod_cast h1
          have h2' : -1 < m := by exact_mod_cast h2
          omega
        simpa [h3] using hm
      obtain ⟨b, ⟨hb, r, hr⟩, hmin⟩ := exists_min_image _ id hNfin hN
      have hrb : r ∈ (𝓡∂ 2).boundary u.carrier := by
        rw [← ModelWithCorners.compl_interior, mem_compl_iff, ← (u.isNodeSet _ _ hr).2.1,
          ← mem_compl_iff, ModelWithCorners.compl_interior]
        exact ((hγ.1 k).2 b).2.1
      refine ⟨Sum.inr ⟨⟨r, hrb⟩, γ k b, Sym2.eq_swap ▸ hr⟩, (Quot.sound (isBoundaryStep_of_loops hγ
        hb.1 (fun θ hθ r' hr' => (hmin θ ⟨⟨hθ.1, hθ.2.le.trans hb.2⟩, r', hr'⟩).not_gt hθ.2) hp
        (Or.inl hr))).symm⟩
    · push Not at hN
      have hc := (hγ.isClopen_range k).connectedComponent_subset (x := p) ⟨a, hp⟩
      have hr : rep p ∈ connectedComponent p := by
        rw [← ConnectedComponents.coe_eq_coe']
        exact Function.surjInv_eq _ _
      obtain ⟨θ, hθ⟩ := hc hr
      obtain ⟨b, hb, hθb⟩ := hper.exists_mem_Ioc one_pos θ a
      refine ⟨Sum.inl p, (Quot.sound (isBoundaryStep_of_loops hγ hb.1 (fun θ hθ => hN θ
        ⟨hθ.1, hθ.2.le.trans hb.2⟩) hp (Or.inr ⟨hθb.symm.trans hθ, hN b hb⟩))).symm⟩
  refine (Nat.card_le_card_of_surjective f hf).trans_eq ?_
  rw [Nat.card_sum, Nat.card_coe_set_eq]

/-- **Bounds for the topological type** of a domain with at most `N` components and smoothed Euler
characteristic at least `n`. -/
theorem topologicalType_mem {n : ℤ} {N : ℕ} (hn : n ≤ u.smoothedEuler)
    (hN : Nat.card (ConnectedComponents u.carrier) ≤ N) :
    u.topologicalType ∈ Icc n (2 * N) ×ˢ Iic (3 * (2 * N - n)).toNat := by
  classical
  have := finite_connectedComponents_boundary u.carrier
  have h1 := eulerCharacteristic_add_card_boundary_le u.orientation
  have h2 := u.card_quot_isBoundaryStep_le
  have h3 := u.ncard_boundaryNodes_le.2
  have h5 : (u.nodes.card : ℤ) ≤ ∑ q ∈ u.nodes,
      if ¬ q.IsDiag ∧ ∀ p ∈ q, p ∈ (𝓡∂ 2).interior u.carrier then 2 else 1 := by
    refine (by simp : (u.nodes.card : ℤ) = ∑ _q ∈ u.nodes, 1).trans_le
      (Finset.sum_le_sum fun q _ => ?_)
    split_ifs <;> norm_num
  have h6 : u.smoothedEuler = eulerCharacteristic u.carrier - ∑ q ∈ u.nodes,
      if ¬ q.IsDiag ∧ ∀ p ∈ q, p ∈ (𝓡∂ 2).interior u.carrier then 2 else 1 := rfl
  refine ⟨⟨hn, ?_⟩, ?_⟩
  · show u.smoothedEuler ≤ _
    omega
  · refine (Nat.add_le_add h2 (Finset.card_filter_le _ _)).trans ?_
    omega

end NodalMap

end SkeinsOnBranes
