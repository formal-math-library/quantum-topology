import Canon.Other.Proofs.Lemmas.Manifold.Collar
import Canon.Other.Proofs.Lemmas.Manifold.ProductLine
import Canon.Other.Proofs.Manifold.ThreeManifold.EmbeddedSurface
import Mathlib.Topology.Metrizable.Urysohn
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-!
# Product neighbourhoods of two-sided surfaces in topological 3-manifolds

A two-sided surface has a product neighbourhood whose narrower slabs are closed in the manifold,
even when it is not compact. The product neighbourhood of a properly embedded surface meets the
interior of the manifold over the interior of the surface.

## Main results

* `Canon.IsTwoSided.exists_closed_slabs`;
* `Canon.IsProperlyEmbeddedSurface.product_mem_manifoldInterior_iff`;
* `Canon.manifoldInterior_manifoldInterior`.
-/

noncomputable section

open Set Filter Topology Metric TopologicalSpace
open scoped unitInterval

namespace Canon

variable {M : Type*} [TopologicalSpace M] {S : Set M}

/-- A two-sided closed subset of a manifold has a product neighbourhood in which every slab
narrower than the whole is closed in the manifold. -/
theorem IsTwoSided.exists_closed_slabs {n : ℕ} [NeZero n]
    (hM : IsTopologicalManifoldWithBoundary n M) (hS : IsClosed S) (h2 : IsTwoSided S) :
    ∃ c : S × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ (∀ x : S, c (x, ⟨0, by simp⟩) = x) ∧
      ∀ a < 1, IsClosed (c '' {p | |(p.2 : ℝ)| ≤ a}) := by
  have := hM.t2Space
  have := hM.secondCountable
  have := hM.locallyCompactSpace
  let := TopologicalSpace.metrizableSpaceMetric M
  obtain ⟨c, hc, hmid⟩ := h2
  have hSc : S ⊆ range c := fun x hx => ⟨_, hmid ⟨x, hx⟩⟩
  obtain ⟨V, hV, hSV, hVc⟩ := normal_exists_closure_subset hS hc.isOpen_range hSc
  let j : S × Ioo (-1 : ℝ) 1 → S × ℝ := Prod.map id Subtype.val
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  set A : Set (S × ℝ) := j '' (c ⁻¹' V)
  have hA : IsClosed Aᶜ := (hj.isOpenMap _ (hV.preimage hc.continuous)).isClosed_compl
  let d : S → ℝ := fun s => infDist ((s, 0) : S × ℝ) Aᶜ
  have hne : ∀ s : S, ((s, 1) : S × ℝ) ∈ Aᶜ := fun s ⟨p, _, hp⟩ =>
    absurd (congrArg Prod.snd hp) p.2.2.2.ne
  have hd : Continuous d := (continuous_infDist_pt _).comp (by fun_prop)
  have hd0 : ∀ s, 0 < d s := fun s => by
    refine (hA.notMem_iff_infDist_pos ⟨_, hne s⟩).1 fun h => h ⟨(s, ⟨0, by simp⟩), ?_, rfl⟩
    show c (s, ⟨0, _⟩) ∈ V
    rw [hmid]
    exact hSV s.2
  have hd1 : ∀ s, d s ≤ 1 := fun s => (infDist_le_dist_of_mem (hne s)).trans (by simp)
  have hlt : ∀ (s : S) (t : Ioo (-1 : ℝ) 1), d s * t ∈ Ioo (-1 : ℝ) 1 := fun s t => by
    rw [mem_Ioo, ← abs_lt, abs_mul, abs_of_pos (hd0 s)]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hd1 s)).trans_lt (abs_lt.2 t.2)
  let τ : S × Ioo (-1 : ℝ) 1 → S × Ioo (-1 : ℝ) 1 := fun p => (p.1, ⟨d p.1 * p.2, hlt p.1 p.2⟩)
  let scale : S × ℝ ≃ₜ S × ℝ :=
    { toFun := fun p => (p.1, d p.1 * p.2)
      invFun := fun p => (p.1, (d p.1)⁻¹ * p.2)
      left_inv := fun p => Prod.ext rfl (by simp [(hd0 p.1).ne'])
      right_inv := fun p => Prod.ext rfl (by simp [(hd0 p.1).ne'])
      continuous_toFun := by fun_prop
      continuous_invFun := continuous_fst.prodMk
        (((hd.comp continuous_fst).inv₀ fun p => (hd0 p.1).ne').mul continuous_snd) }
  have hτ : IsOpenEmbedding τ :=
    hj.of_comp τ (scale.isOpenEmbedding.comp hj)
  refine ⟨c ∘ τ, hc.comp hτ, fun x => ?_, fun a ha => ?_⟩
  · rw [show (c ∘ τ) (x, ⟨0, by simp⟩) = c (x, ⟨0, by simp⟩) from
      congrArg c (Prod.ext rfl (Subtype.ext (mul_zero _)))]
    exact hmid x
  · set B : Set (S × Ioo (-1 : ℝ) 1) := {p | |(p.2 : ℝ)| ≤ a * d p.1}
    have hB : IsClosed B := isClosed_le (by fun_prop) (by fun_prop)
    have himage : τ '' {p | |(p.2 : ℝ)| ≤ a} = B := by
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        show |d q.1 * q.2| ≤ a * d q.1
        rw [abs_mul, abs_of_pos (hd0 _), mul_comm a]
        exact mul_le_mul_of_nonneg_left hq (hd0 _).le
      · intro hp
        have h : |(d p.1)⁻¹ * p.2| ≤ a := by
          rw [abs_mul, abs_of_pos (inv_pos.2 (hd0 _)), inv_mul_le_iff₀ (hd0 _), mul_comm]
          exact hp
        exact ⟨(p.1, ⟨(d p.1)⁻¹ * p.2, abs_lt.1 (h.trans_lt ha)⟩), h,
          Prod.ext rfl (Subtype.ext (by simp [τ, (hd0 p.1).ne']))⟩
    rw [image_comp, himage]
    have hBV : c '' B ⊆ V := by
      rintro _ ⟨⟨s, t⟩, hp, rfl⟩
      by_contra h
      have hmem : ((s, (t : ℝ)) : S × ℝ) ∈ Aᶜ := fun ⟨q, hq, e⟩ => by
        rw [show q = (s, t) from hj.injective e] at hq
        exact h hq
      have : d s ≤ |(t : ℝ)| := (infDist_le_dist_of_mem hmem).trans
        (by simp [Prod.dist_eq])
      nlinarith [hd0 s, (show |(t : ℝ)| ≤ a * d s from hp)]
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨p, rfl⟩ := hVc (closure_mono hBV hx)
    rw [← mem_preimage, ← hc.isEmbedding.closure_eq_preimage_closure_image, hB.closure_eq] at hx
    exact mem_image_of_mem c hx

/-- A product neighbourhood of a surface meets the interior of the manifold exactly over the
interior of the surface. -/
theorem IsProperlyEmbeddedSurface.product_mem_manifoldInterior_iff
    (hS : IsProperlyEmbeddedSurface S) {c : S × Ioo (-1 : ℝ) 1 → M} (hc : IsOpenEmbedding c)
    (p : S × Ioo (-1 : ℝ) 1) :
    c p ∈ manifoldInterior 3 M ↔ p.1 ∈ manifoldInterior 2 S := by
  have : Nonempty (S × Ioo (-1 : ℝ) 1) := ⟨p⟩
  have hj : IsOpenEmbedding (Prod.map id Subtype.val : S × Ioo (-1 : ℝ) 1 → S × ℝ) :=
    IsOpenEmbedding.id.prodMap isOpen_Ioo.isOpenEmbedding_subtypeVal
  have h1 := OpenPartialHomeomorph.mem_manifoldInterior_iff (n := 3)
    (hc.toOpenPartialHomeomorph c) (x := p) (by simp)
  have h2 := OpenPartialHomeomorph.mem_manifoldInterior_iff (n := 3)
    (hj.toOpenPartialHomeomorph _) (x := p) (by simp)
  simp only [IsOpenEmbedding.toOpenPartialHomeomorph_apply] at h1 h2
  rw [← h1, h2]
  exact not_iff_not.1 (hS.isSurface.mem_manifoldBoundary_prod_real_iff (p := (p.1, (p.2 : ℝ))))

/-- Every point of the interior of a manifold is interior in it. -/
theorem manifoldInterior_manifoldInterior (n : ℕ) :
    manifoldInterior n (manifoldInterior n M) = univ := eq_univ_of_forall fun x => by
  obtain ⟨e, he⟩ := x.2
  let U : Opens M := ⟨manifoldInterior n M, isOpen_manifoldInterior⟩
  exact ⟨(U.openPartialHomeomorphSubtypeCoe ⟨x⟩).trans e, trivial, he⟩

end Canon

end
