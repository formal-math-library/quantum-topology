/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.MarkedSurface.TaggedArc.RealisationUnique
import Canon.Lemmas.Surface.IdealTriangulationContractible
import Canon.Lemmas.Surface.TriangulationRank
import Canon.MarkedSurface.BandGraph.Loop
import Canon.MarkedSurface.TaggedArc.Proofs.BaseRealisation

/-!
# The disc with three marked points

A disc with three marked points on its boundary is a single ideal triangle. It has no arcs and no
essential loops.

## Main results

* `MarkedSurface.nonempty_realisation_of_triangle`: the triangle is cut into triangles by no arc.
* `MarkedSurface.isEmpty_arc_of_triangle`, `MarkedSurface.isEmpty_essentialLoop_of_disc`.
-/

open Set Surface Metric
open scoped Manifold ContDiff

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S] {M : Finset S}

/-- The boundary of a disc is its unit circle. -/
theorem mem_boundary_iff_norm_eq_one (e : S ≃ₜ closedBall (0 : ℂ) 1) (x : S) :
    x ∈ (𝓡∂ 2).boundary S ↔ ‖(e x : ℂ)‖ = 1 := by
  rw [← TopManifold.boundary_eq_modelBoundary, ← TopManifold.preimage_boundary e,
    TopManifold.boundary_complexClosedBall]
  rfl

/-- The closed disc without some points of its boundary circle is contractible. -/
theorem contractibleSpace_notMem_of_disc (e : S ≃ₜ closedBall (0 : ℂ) 1)
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) : ContractibleSpace {x : S // x ∉ (↑M : Set S)} := by
  have hM : ∀ p ∈ M, ‖(e p : ℂ)‖ = 1 := fun p hp => (mem_boundary_iff_norm_eq_one e p).1 (hbd p hp)
  let f : {x : S // x ∉ (↑M : Set S)} → ℂ := fun x => e x.1
  have hf : Topology.IsEmbedding f :=
    Topology.IsEmbedding.subtypeVal.comp (e.isEmbedding.comp Topology.IsEmbedding.subtypeVal)
  have hr : range f = {z | ‖z‖ ≤ 1 ∧ ∀ p ∈ M, (e p : ℂ) ≠ z} := by
    ext z
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨mem_closedBall_zero_iff.1 (e x.1).2, fun p hp h =>
        x.2 (e.injective (Subtype.ext h) ▸ hp)⟩
    · rintro ⟨hz, h⟩
      refine ⟨⟨e.symm ⟨z, mem_closedBall_zero_iff.2 hz⟩, fun hm => h _ hm ?_⟩, ?_⟩ <;> simp [f]
  have hK : StarConvex ℝ 0 (range f) := by
    rw [hr]
    rintro z ⟨hz, h⟩ a b ha hb hab
    have hbz : ‖b • z‖ = b * ‖z‖ := by rw [norm_smul, Real.norm_of_nonneg hb]
    rw [smul_zero, zero_add]
    refine ⟨hbz.trans_le (by nlinarith [norm_nonneg z]), fun p hp hpz => h p hp ?_⟩
    have h1 : b * ‖z‖ = 1 := by rw [← hbz, ← hpz, hM p hp]
    obtain rfl : b = 1 := by nlinarith [norm_nonneg z]
    rw [hpz, one_smul]
  have := hK.contractibleSpace (hr ▸ ⟨0, by simp, fun p hp h => by simpa [h] using hM p hp⟩)
  exact hf.toHomeomorph.contractibleSpace

/-- A disc with marked points on its boundary has no essential loops. -/
theorem isEmpty_essentialLoop_of_disc (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1))
    (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S) : IsEmpty (EssentialLoop (𝓡∂ 2) M) := by
  obtain ⟨e⟩ := hd
  have : ContractibleSpace ↥((↑M : Set S)ᶜ) := contractibleSpace_notMem_of_disc e hbd
  refine ⟨fun ℓ => ?_⟩
  induction ℓ using Quot.ind with
  | mk L =>
    obtain ⟨L, f, -, -, hf, h⟩ := L
    let g : C(Circle, ↥((↑M : Set S)ᶜ)) := ⟨fun z => ⟨f z, (hf z).1⟩, by fun_prop⟩
    exact h g (fun _ => rfl) ((id_nullhomotopic _).comp_left g)

variable [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]

/-- **The triangle.** A disc with three marked points on its boundary is one ideal triangle, without
arcs: the three boundary segments and the Euler characteristic leave none. -/
theorem nonempty_realisation_of_triangle (o : Manifold.Orientation (𝓡∂ 2) S)
    (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hM : M.card = 3) (T : Fin 0 → Arc (𝓡∂ 2) M) : Nonempty (Realisation o T) := by
  obtain ⟨e⟩ := hd
  obtain ⟨p, hp⟩ := Finset.card_pos.1 (by omega : 0 < M.card)
  -- the boundary circle is connected
  have hconn : IsPreconnected ((𝓡∂ 2).boundary S) := by
    have h : (𝓡∂ 2).boundary S = e ⁻¹' (Subtype.val ⁻¹' sphere (0 : ℂ) 1) := by
      ext x
      exact (mem_boundary_iff_norm_eq_one e x).trans mem_sphere_zero_iff_norm.symm
    rw [h, ← e.image_symm]
    refine IsPreconnected.image ?_ _ e.symm.continuous.continuousOn
    rw [← Topology.IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
      inter_eq_right.2 sphere_subset_closedBall]
    exact isPreconnected_sphere (by rw [Complex.rank_real_complex]; norm_num) 0 1
  obtain ⟨F, E, lam, hlam⟩ := exists_idealTriangulation_isSmooth_of_boundary_nonempty o
    ⟨p, hbd p hp⟩ M.finite_toSet (fun y hy => ⟨p, hconn.subset_connectedComponentIn hy le_rfl
      (hbd p hp), hp⟩) (fun _ _ => by rw [ncard_coe_finset, hM]) (unmarked M) rfl
  obtain ⟨n, m, k, L, hb, hpos, -⟩ := exists_labelledTriangles_of_isSmooth lam hlam
  have : IsManifold (𝓡∂ 2) 1 S := .of_le (n := ∞) (by simp)
  have := contractibleSpace_notMem_of_disc e hbd
  let L' : Surface.IdealTriangulation {x : S // x ∉ (↑M : Set S)} (Fin m) (Fin n ⊕ Fin k) := L
  have : Fact (SideLeTwo L'.side) := ⟨L'.side_le_two⟩
  have h1 := L'.card_faces_add_two_of_contractibleSpace
  have h2 : _ = Nat.card {e // L'.IsBoundaryEdge e} :=
    (IdealRealization.ncard_inter_boundary M.finite_toSet
      (M.finite_toSet.isClosed.isOpen_compl.isOpenEmbedding_subtypeVal.comp
        L'.toHomeomorph.isOpenEmbedding)
      ((L'.toHomeomorph.surjective.range_comp Subtype.val).trans Subtype.range_coe_subtype)).trans
      IdealRealization.card_isBoundarySide_eq_card_existsUnique
  have h3 := L'.three_mul_card_faces
  have h4 : n ≤ Nat.card {e // ¬ L'.IsBoundaryEdge e} := by
    have := Nat.card_le_card_of_injective (fun i : Fin n => (⟨Sum.inl i, fun h => by
      simpa using (hb _).1 h⟩ : {e // ¬ L'.IsBoundaryEdge e}))
      fun i j h => Sum.inl_injective (congrArg Subtype.val h)
    rwa [Nat.card_fin] at this
  rw [inter_eq_left.2 hbd, ncard_coe_finset, hM] at h2
  obtain rfl : n = 0 := by omega
  exact ⟨⟨m, k, L, hb, fun i => i.elim0, hpos⟩⟩

/-- A disc with three marked points on its boundary has no arcs. -/
theorem isEmpty_arc_of_triangle (o : Manifold.Orientation (𝓡∂ 2) S)
    (hd : Nonempty (S ≃ₜ closedBall (0 : ℂ) 1)) (hbd : ∀ p ∈ M, p ∈ (𝓡∂ 2).boundary S)
    (hM : M.card = 3) : IsEmpty (Arc (𝓡∂ 2) M) := by
  obtain ⟨R⟩ := nonempty_realisation_of_triangle o hd hbd hM Fin.elim0
  refine ⟨fun a => ?_⟩
  obtain ⟨i, -⟩ := R.isIdealTriangulation.2.2 a (by rintro _ ⟨i, -⟩; exact i.elim0)
  exact i.elim0

end MarkedSurface
