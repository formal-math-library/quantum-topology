import Canon.Other.Proofs.Lemmas.Topology.Schoenflies
import Canon.Other.Proofs.Knot.Sphere.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Irreducible
import Mathlib.Analysis.Complex.Basic
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# The sides of a collared sphere in the 3-sphere

Each component of the complement of a collared 2-sphere in the 3-sphere is open and simply
connected, being an open ball by the generalised Schoenflies theorem, and the sphere cuts the
3-sphere into exactly two of them.

## Main results

* `Canon.isSimplyConnected_connectedComponentIn_compl_sphere`
* `Canon.isOpen_connectedComponentIn_compl_sphere`
-/

noncomputable section

open Set Metric Topology
open scoped Manifold

namespace Canon

variable {c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree} (hc : IsOpenEmbedding c)

/-- The middle of a collar. -/
private def middle (c : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × ℝ → SphereThree) :
    Set SphereThree :=
  range fun u => c (u, 0)

include hc

/-- A side of a collared sphere that misses a point off it: an open simply connected preconnected
set whose closure adds only points of the sphere, and whose complement off the sphere is
preconnected and contains the point. -/
private theorem exists_side {q : SphereThree} (hq : q ∉ middle c) :
    ∃ B : Set SphereThree, IsOpen B ∧ IsSimplyConnected B ∧ q ∉ B ∧ closure B ⊆ B ∪ middle c ∧
      Disjoint B (middle c) ∧ IsPreconnected ((B ∪ middle c)ᶜ) := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 4)) = 3 + 1) := ⟨by simp⟩
  -- a shorter collar misses the point
  obtain ⟨δ, hδ, hδq⟩ : ∃ δ > 0, ∀ u, ∀ t ∈ Ioo (-1 : ℝ) 1, c (u, δ * t) ≠ q := by
    by_cases h : q ∈ range c
    · obtain ⟨⟨u, t⟩, rfl⟩ := h
      have ht : t ≠ 0 := fun h0 => hq ⟨u, by simp [h0]⟩
      refine ⟨|t|, abs_pos.2 ht, fun v s hs he => ?_⟩
      have := congrArg Prod.snd (hc.injective he)
      simp only at this
      have hs' : |s| < 1 := abs_lt.2 hs
      have : |t| * |s| = |t| := by rw [← abs_of_pos (abs_pos.2 ht), ← abs_mul, this]; simp
      nlinarith [abs_pos.2 ht]
    · exact ⟨1, one_pos, fun u t _ he => h ⟨_, he⟩⟩
  let e := stereographic' 3 q
  have ht : e.target = univ := stereographic'_target q
  have hi : IsOpenEmbedding e.symm :=
    e.symm.isOpenEmbedding (by rw [e.symm_source, ht])
  have hr : range e.symm = {q}ᶜ := by
    rw [← image_univ, ← ht, e.symm_image_target_eq_source, stereographic'_source]
  let d : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 × Ioo (-1 : ℝ) 1 → EuclideanSpace ℝ (Fin 3) :=
    fun p => e (c (p.1, δ * (p.2 : ℝ)))
  have hd : e.symm ∘ d = c ∘ fun p => (p.1, δ * (p.2 : ℝ)) := funext fun p =>
    e.left_inv (by rw [stereographic'_source]; exact hδq p.1 p.2 p.2.2)
  have hde : IsOpenEmbedding d := by
    refine IsOpenEmbedding.of_comp d hi ?_
    rw [hd]
    exact hc.comp (IsOpenEmbedding.id.prodMap
      ((Homeomorph.mulLeft₀ δ hδ.ne').isOpenEmbedding.comp
        isOpen_Ioo.isOpenEmbedding_subtypeVal))
  obtain ⟨B, hBc, hfr, hin, hout, hcl, φ, hφ⟩ :=
    exists_ball_of_collar one_lt_rank_euclideanSpace_three hde
  have hmid : e.symm '' frontier B = middle c := by
    rw [hfr, ← range_comp]
    refine congrArg range (funext fun u => ?_)
    simpa using congrFun hd (u, ⟨0, by simp⟩)
  have hBint : B = interior B ∪ frontier B := by
    rw [← closure_eq_interior_union_frontier, hBc.isClosed.closure_eq]
  have hsplit : e.symm '' B = e.symm '' interior B ∪ middle c := by
    rw [← hmid, ← image_union, ← hBint]
  refine ⟨e.symm '' interior B, hi.isOpenMap _ isOpen_interior, ?_, ?_, ?_, ?_, ?_⟩
  · refine hi.isEmbedding.isSimplyConnected_image.2 ?_
    have hball : IsSimplyConnected (ball (0 : EuclideanSpace ℝ (Fin 3)) 1) := by
      have := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) 1).contractibleSpace ⟨0, by simp⟩
      exact SimplyConnectedSpace.ofContractible _
    have himage : (fun v => (φ.symm v).1) '' {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (v : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 1} = interior B := by
      ext x
      constructor
      · rintro ⟨v, hv, rfl⟩
        refine ((hBint ▸ (φ.symm v).2 : (φ.symm v).1 ∈ interior B ∪ frontier B)).resolve_right
          fun hf => ?_
        have := (hφ (φ.symm v)).2 hf
        rw [φ.apply_symm_apply] at this
        exact absurd this (mem_ball_zero_iff.1 hv).ne
      · intro hx
        refine ⟨φ ⟨x, interior_subset hx⟩, mem_ball_zero_iff.2 (lt_of_le_of_ne
          (mem_closedBall_zero_iff.1 (φ _).2) fun he => ?_), by simp⟩
        exact ((hφ _).1 he).2 hx
    rw [← himage]
    refine (IsEmbedding.subtypeVal.comp φ.symm.isEmbedding).isSimplyConnected_image.2 ?_
    refine IsEmbedding.subtypeVal.isSimplyConnected_image.1 ?_
    have hval : ((↑) '' {v : closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1 |
        (v : EuclideanSpace ℝ (Fin 3)) ∈ ball 0 1} : Set (EuclideanSpace ℝ (Fin 3))) = ball 0 1 :=
      ext fun v => ⟨fun ⟨w, hw, e⟩ => e ▸ hw,
        fun hv => ⟨⟨v, ball_subset_closedBall hv⟩, hv, rfl⟩⟩
    exact hval.symm ▸ hball
  · rintro ⟨x, -, hx⟩
    exact (hr ▸ mem_range_self x : e.symm x ∈ ({q} : Set SphereThree)ᶜ) hx
  · refine (closure_minimal (image_mono interior_subset) ?_).trans hsplit.subset
    exact (hBc.image hi.continuous).isClosed
  · rw [← hmid]
    exact (disjoint_image_iff hi.injective).2 disjoint_interior_frontier
  · rw [← hsplit]
    -- the outside of the ball, closed up by the point
    obtain ⟨R, hR⟩ := hBc.isBounded.subset_closedBall (0 : EuclideanSpace ℝ (Fin 3))
    have hne : (e.symm '' Bᶜ).Nonempty := by
      obtain ⟨v, hv⟩ := NormedSpace.exists_lt_norm ℝ (EuclideanSpace ℝ (Fin 3)) R
      exact ⟨_, v, fun h => absurd (mem_closedBall_zero_iff.1 (hR h)) (not_le.2 hv), rfl⟩
    refine (hout.image _ hi.continuous.continuousOn).subset_closure ?_ ?_
    · rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, hxy⟩
      exact hx (hi.injective hxy ▸ hy)
    · intro x hx
      by_cases hxq : x = q
      · subst hxq
        by_contra hn
        obtain ⟨y, hy⟩ := hne
        have hop : IsOpen (e.symm '' Bᶜ) := hi.isOpenMap _ hBc.isClosed.isOpen_compl
        have hcpl : IsCompact (closure (e.symm '' Bᶜ)) := isClosed_closure.isCompact
        have hsub : closure (e.symm '' Bᶜ) ⊆ range e.symm := fun z hz => by
          rw [hr]; rintro rfl; exact hn hz
        have hpre : IsCompact (e.symm ⁻¹' closure (e.symm '' Bᶜ)) := by
          refine hi.isEmbedding.isCompact_iff.2 ?_
          rwa [image_preimage_eq_of_subset hsub]
        have : IsCompact (univ : Set (EuclideanSpace ℝ (Fin 3))) :=
          (hBc.union hpre).of_isClosed_subset isClosed_univ fun z _ => by
            by_cases hz : z ∈ B
            · exact Or.inl hz
            · exact Or.inr (subset_closure ⟨z, hz, rfl⟩)
        exact NormedSpace.unbounded_univ ℝ (EuclideanSpace ℝ (Fin 3)) this.isBounded
      · obtain ⟨y, rfl⟩ : x ∈ range e.symm := by rw [hr]; exact hxq
        exact subset_closure ⟨y, fun hy => hx ⟨y, hy, rfl⟩, rfl⟩

/-- A component off a collared sphere in the 3-sphere is one of the sides. -/
private theorem exists_component_eq {x : SphereThree} (hx : x ∉ middle c) :
    ∃ q ∉ middle c, ∃ B : Set SphereThree, IsOpen B ∧ IsSimplyConnected B ∧ q ∉ B ∧
      connectedComponentIn (middle c)ᶜ x = B := by
  obtain ⟨B, hBo, hBs, hxB, hBcl, hBd, hA⟩ := exists_side hc hx
  obtain ⟨q, hqB⟩ := hBs.isPathConnected.nonempty
  have hq : q ∉ middle c := fun h => hBd.notMem_of_mem_left hqB h
  obtain ⟨B', hB'o, hB's, hqB', hB'cl, hB'd, hA'⟩ := exists_side hc hq
  have comp : ∀ {C : Set SphereThree}, IsOpen C → IsPreconnected C → Disjoint C (middle c) →
      closure C ⊆ C ∪ middle c → ∀ z ∈ C, connectedComponentIn (middle c)ᶜ z = C :=
    fun {C} hCo hCp hCd hCc z hz => by
      refine (subset_antisymm ?_ (hCp.subset_connectedComponentIn hz hCd.subset_compl_right))
      refine isPreconnected_connectedComponentIn.subset_left_of_subset_union hCo
        isClosed_closure.isOpen_compl (disjoint_left.2 fun w hw hw' => hw' (subset_closure hw))
        (fun w hw => ?_) ⟨z, mem_connectedComponentIn (hCd.notMem_of_mem_left hz), hz⟩
      by_cases hwC : w ∈ closure C
      · exact Or.inl ((hCc hwC).resolve_right (connectedComponentIn_subset _ _ hw))
      · exact Or.inr hwC
  refine ⟨q, hq, B', hB'o, hB's, hqB', ?_⟩
  have hB : connectedComponentIn (middle c)ᶜ q = B :=
    comp hBo hBs.isPathConnected.isConnected.isPreconnected hBd hBcl q hqB
  refine comp hB'o hB's.isPathConnected.isConnected.isPreconnected hB'd hB'cl x ?_
  by_contra hxB'
  have hqA : q ∈ (B' ∪ middle c)ᶜ := fun h => h.elim hqB' hq
  have : (B' ∪ middle c)ᶜ ⊆ connectedComponentIn (middle c)ᶜ q :=
    hA'.subset_connectedComponentIn hqA fun w hw h => hw (Or.inr h)
  rw [hB] at this
  exact hxB (this fun h => h.elim hxB' hx)

/-- A component off a collared sphere in the 3-sphere is simply connected. -/
theorem isSimplyConnected_connectedComponentIn_compl_sphere {x : SphereThree}
    (hx : x ∉ range fun u => c (u, 0)) :
    IsSimplyConnected (connectedComponentIn (range fun u => c (u, 0))ᶜ x) := by
  obtain ⟨-, -, B, -, hB, -, h⟩ := exists_component_eq hc hx
  exact h ▸ hB

/-- A component off a collared sphere in the 3-sphere is open. -/
theorem isOpen_connectedComponentIn_compl_sphere {x : SphereThree}
    (hx : x ∉ range fun u => c (u, 0)) :
    IsOpen (connectedComponentIn (range fun u => c (u, 0))ᶜ x) := by
  obtain ⟨-, -, B, hB, -, -, h⟩ := exists_component_eq hc hx
  exact h ▸ hB

end Canon
