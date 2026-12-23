/-
The Euler characteristic of a smoothing of a nodal surface.
-/
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.SingularHomology.EulerRemoval
import Canon.Lemmas.SkeinCount.Smoothing.Domain
import Canon.Lemmas.SkeinCount.Smoothing.Neck
import Canon.Lemmas.SkeinCount.Smoothing.PointCharts

/-!
# The Euler characteristic of a smoothing of a nodal surface

Every smoothing of the domain of a nodal map `u` has the Euler characteristic `u.smoothedEuler`: the
smoothing without the cores of its necks is the normalised domain without the points over the nodes.

Route: Mayer–Vietoris for the necks and for discs about the points, in place of triangulations.

## Main result

* `SkeinsOnBranes.NodalMap.IsSmoothing.eulerCharacteristic_eq`
-/

open Set Topology AlgebraicTopology
open scoped Manifold

noncomputable section

namespace SkeinsOnBranes.NodalMap

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Type} [TopologicalSpace X]
  [ChartedSpace E X] (u : NodalMap E X)

open Classical in
/-- The Euler characteristic of the normalised domain without the points over the nodes. -/
theorem eulerCharacteristic_compl_overNodes :
    (∃ N, IsHomologyFinite ↥u.overNodesᶜ N) ∧ eulerCharacteristic ↥u.overNodesᶜ =
      eulerCharacteristic u.carrier + ∑ n ∈ u.nodes, ∑ p ∈ n.toFinset,
        ((if p ∈ (𝓡∂ 2).boundary u.carrier then 1 else 0) - 1) := by
  let P : Finset u.carrier := u.nodes.biUnion Sym2.toFinset
  have hU : ∀ p, ((P : Set u.carrier) \ {p})ᶜ ∈ 𝓝 p := fun p =>
    (P.finite_toSet.sdiff).isClosed.isOpen_compl.mem_nhds fun h => h.2 rfl
  choose φ hφ hφ0 hφU using fun p => Surface.exists_isOpenEmbedding_modelAt p (hU p)
  have him : ∀ p, φ p '' {0} = {p} := fun p => by rw [image_singleton, hφ0]
  obtain ⟨N, hN⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ 2) u.carrier
  obtain ⟨h1, h2⟩ := eulerCharacteristic_compl_biUnion_image P φ (fun p _ => hφ p)
    (fun p => ({0} : Set (Surface.modelAt p))) (fun p _ => him p ▸ isClosed_singleton)
    (fun p _ q hq hpq => by
      rw [him, disjoint_singleton_right]
      exact fun h => hφU p h ⟨hq, hpq.symm⟩) (N := 3)
    (fun p _ => (Surface.eulerCharacteristic_modelAt p).1.mono (by norm_num))
    fun p _ => (Surface.eulerCharacteristic_compl_zero p).1
  have hP : ⋃ p ∈ P, φ p '' {0} = u.overNodes := by
    ext p
    simp [him, P, overNodes]
  rw [hP] at h1 h2
  refine ⟨h1.1 ⟨N, hN⟩, (h2 ⟨N, hN⟩).trans (congrArg _ ?_)⟩
  rw [Finset.sum_biUnion fun n hn m hm hnm => Finset.disjoint_left.2 fun p hpn hpm =>
    hnm (u.eq_of_mem_nodes hn hm (Sym2.mem_toFinset.1 hpn) (Sym2.mem_toFinset.1 hpm))]
  refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun p _ => ?_
  rw [(Surface.eulerCharacteristic_modelAt p).2, (Surface.eulerCharacteristic_compl_zero p).2]

/-- **Every smoothing of the nodal domain has the Euler characteristic `smoothedEuler`.** -/
theorem IsSmoothing.eulerCharacteristic_eq {T : Type} [TopologicalSpace T] {c : T → u.Domain}
    (h : u.IsSmoothing c) : eulerCharacteristic T = u.smoothedEuler := by
  classical
  choose ν hν hνc hνo using fun n : u.nodes => h.exists_neck n n.2
  let V : Set u.Domain := (u.toDomain '' u.overNodes)ᶜ
  let e : ↥(c ⁻¹' V) ≃ₜ ↥u.overNodesᶜ := (h.isHomeomorph.homeomorph _).trans
    ((u.isHomeomorph_toDomain.homeomorph _).symm.trans
      (Homeomorph.setCongr (congrArg compl u.preimage_image_overNodes)))
  obtain ⟨⟨N, hN⟩, hχ⟩ := u.eulerCharacteristic_compl_overNodes
  have hcl : ∀ n : u.nodes, IsClosed (ν n '' u.core n) := fun n => by
    have hf : {p | p ∈ n.1}.Finite := n.1.toFinset.finite_toSet.subset fun p hp =>
      Finset.mem_coe.2 (Sym2.mem_toFinset.2 hp)
    exact hνc n ▸ (u.isClosedMap_toDomain _ hf.isClosed).preimage h.continuous
  obtain ⟨h1, h2⟩ := eulerCharacteristic_compl_biUnion_image Finset.univ ν (fun n _ => hν n)
    (fun n => u.core n) (fun n _ => hcl n)
    (fun n _ m _ hnm => disjoint_left.2 (by
      rintro _ ⟨x, rfl⟩ hx
      rw [← hνc] at hx
      obtain ⟨q, hq, hqx⟩ := hx
      have hx : ν n x ∈ ν n '' u.core n := ⟨x, hνo n x ⟨q, ⟨m, m.2, hq⟩, hqx⟩, rfl⟩
      rw [← hνc] at hx
      obtain ⟨p, hp, hpx⟩ := hx
      exact hnm (Subtype.ext (u.eq_of_toDomain_eq n.2 m.2 hp hq (hpx.trans hqx.symm))))) (N := 4)
    (fun n _ => (u.eulerCharacteristic_compl_core n.2).1)
    fun n _ => (u.eulerCharacteristic_compl_core n.2).2.1
  have hV : (⋃ n ∈ Finset.univ, ν n '' u.core n)ᶜ = c ⁻¹' V := by
    rw [preimage_compl, compl_inj_iff]
    ext t
    simp only [Finset.mem_univ, iUnion_true, mem_iUnion, ← hνc]
    exact ⟨fun ⟨n, p, hp, h⟩ => ⟨p, ⟨n, n.2, hp⟩, h⟩,
      fun ⟨p, ⟨n, hn, hp⟩, h⟩ => ⟨⟨n, hn⟩, p, hp, h⟩⟩
  rw [hV] at h1 h2
  have h3 := h2 (h1.2 ⟨N, hN.of_homeomorph e.symm⟩)
  rw [eulerCharacteristic_eq_of_homeomorph e, hχ,
    Finset.sum_congr rfl fun n _ => (u.eulerCharacteristic_compl_core n.2).2.2,
    Finset.sum_coe_sort u.nodes fun n =>
      if ∃ p ∈ n, p ∈ (𝓡∂ 2).boundary u.carrier then (1 : ℤ) else 0] at h3
  have key : ∀ n ∈ u.nodes, ∑ p ∈ n.toFinset,
      ((if p ∈ (𝓡∂ 2).boundary u.carrier then 1 else 0) - 1) =
        (if ∃ p ∈ n, p ∈ (𝓡∂ 2).boundary u.carrier then (1 : ℤ) else 0) -
          if ¬ n.IsDiag ∧ ∀ p ∈ n, p ∈ (𝓡∂ 2).interior u.carrier then 2 else 1 := fun n hn => by
    induction n with
    | _ p q =>
      obtain ⟨-, hpq, hd, -⟩ := u.isNodeSet p q hn
      rcases eq_or_ne p q with rfl | hne
      · simp [Sym2.toFinset_mk_eq, ← ModelWithCorners.compl_interior, hd rfl]
      · by_cases hp : p ∈ (𝓡∂ 2).interior u.carrier
        · simp [Sym2.toFinset_mk_eq, ← ModelWithCorners.compl_interior, hne, hp, hpq.1 hp]
        · simp [Sym2.toFinset_mk_eq, ← ModelWithCorners.compl_interior, hne, hp, mt hpq.2 hp]
  rw [Finset.sum_congr rfl key, Finset.sum_sub_distrib] at h3
  rw [smoothedEuler]
  linarith

end SkeinsOnBranes.NodalMap
