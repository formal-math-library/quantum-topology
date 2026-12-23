import Canon.Other.Proofs.Lemmas.Manifold.Bordism.Cycle
import Canon.Other.Proofs.Lemmas.Manifold.Cup.Evaluation
import Canon.Other.Proofs.Lemmas.Topology.SingularHomology.Prism

/-!
# The signature of a bordism is unique

Any two fundamental cycles of a 4-dimensional bordism differ by a boundary and a chain in the
collars with boundary in the boundary, which retracts onto the boundary. So they give one form on
relative cocycles, and one signature.
-/

noncomputable section

open Module Set Topology
open scoped Manifold

namespace Canon.Bordism

variable {X Y : ClosedOrientedManifold 3} (W : Bordism X Y)

/-- The zero section of the collars lies in the boundary. -/
theorem collars_zero_mem_boundary (q : X.carrier ⊕ Y.carrier) :
    W.collars (q, 0) ∈ (collarModel 3).boundary W.carrier := by
  rw [W.boundary_eq]
  rcases q with x | y
  · exact Or.inl ⟨(x, 0), rfl, rfl⟩
  · exact Or.inr ⟨(y, 0), rfl, rfl⟩

/-- Points of the boundary lie at height zero in the collars. -/
theorem exists_collars_zero_eq {w : W.carrier} (hw : w ∈ (collarModel 3).boundary W.carrier) :
    ∃ q, W.collars (q, 0) = w := by
  rw [W.boundary_eq] at hw
  rcases hw with ⟨⟨x, t⟩, ht, rfl⟩ | ⟨⟨y, t⟩, ht, rfl⟩ <;> cases ht
  exacts [⟨Sum.inl x, rfl⟩, ⟨Sum.inr y, rfl⟩]

/-- A chain in the collars with boundary in the boundary is, up to a boundary, one in the
boundary. -/
theorem exists_eq_boundary_add_of_collars {n : ℕ} {w : singularChains W.carrier (n + 1)}
    (hw : w ∈ chainsWithin (range W.collars) (n + 1))
    (hb : singularBoundary W.carrier n w ∈ chainsWithin ((collarModel 3).boundary W.carrier) n) :
    ∃ e v, v ∈ chainsWithin ((collarModel 3).boundary W.carrier) (n + 1) ∧
      w = singularBoundary W.carrier (n + 1) e + v := by
  let g : C(range W.collars, (X.carrier ⊕ Y.carrier) × EuclideanHalfSpace 1) :=
    W.isOpenEmbedding_collars.isEmbedding.toHomeomorph.symm
  have hg : W.collars.comp g = subtypeInclusion (range W.collars) :=
    ContinuousMap.ext fun p ↦ congrArg Subtype.val
      (W.isOpenEmbedding_collars.isEmbedding.toHomeomorph.apply_symm_apply p)
  let K : C(range W.collars × ℝ, W.carrier) :=
    W.collars.comp ⟨fun q ↦ ((g q.1).1,
      Manifold.halfLineMk (q.2 * Manifold.halfLineCoord (g q.1).2)),
      (continuous_fst.comp (g.continuous.comp continuous_fst)).prodMk
        (Manifold.continuous_halfLineMk.comp (continuous_snd.mul
          (Manifold.continuous_halfLineCoord.comp
            (continuous_snd.comp (g.continuous.comp continuous_fst)))))⟩
  set u := chainRestriction (range W.collars) (n + 1) w
  have hu : pushChain (subtypeInclusion (range W.collars)) (n + 1) u = w :=
    pushChain_chainRestriction hw
  have hdu : singularBoundary (range W.collars) n u ∈
      chainsWithin (Subtype.val ⁻¹' (collarModel 3).boundary W.carrier) n := by
    have e : singularBoundary (range W.collars) n u =
        chainRestriction (range W.collars) n (singularBoundary W.carrier n w) := by
      rw [← hu, ← pushChain_singularBoundary, chainRestriction_pushChain]
    rw [e]
    refine map_mem_of_mem_chainsOf _ (fun σ hσ ↦ ?_) hb
    rw [chainRestriction, evalChain_toChain]
    split_ifs with h
    · exact toChain_mem_chainsOf (by rintro _ ⟨t, rfl⟩; exact hσ ⟨t, rfl⟩)
    · exact zero_mem _
  let i1 : C(range W.collars, range W.collars × ℝ) :=
    (ContinuousMap.id _).prodMk (ContinuousMap.const _ 1)
  let i0 : C(range W.collars, range W.collars × ℝ) :=
    (ContinuousMap.id _).prodMk (ContinuousMap.const _ (0 : ℝ))
  have h1 : K.comp i1 = subtypeInclusion (range W.collars) := by
    refine ContinuousMap.ext fun p ↦ ?_
    show W.collars ((g p).1, Manifold.halfLineMk (1 * Manifold.halfLineCoord (g p).2)) = _
    rw [one_mul, Manifold.halfLineMk_coord]
    exact DFunLike.congr_fun hg p
  refine ⟨pushChain K (n + 2) (prismChain _ 1 (n + 1) u),
    pushChain (K.comp i0) (n + 1) u +
      pushChain K (n + 1) (prismChain _ 1 n (singularBoundary (range W.collars) n u)),
    add_mem (pushChain_mem _ (fun p ↦ ?_) u)
      (pushChain_mem_chainsWithin K ?_ (prismChain_mem_chainsWithin 1 hdu)), ?_⟩
  · show W.collars ((g p).1, Manifold.halfLineMk (0 * Manifold.halfLineCoord (g p).2)) ∈ _
    rw [zero_mul, Manifold.halfLineMk_of_nonpos le_rfl]
    exact W.collars_zero_mem_boundary _
  · rintro ⟨p, t⟩ ⟨hp, -⟩
    obtain ⟨q, hq⟩ := W.exists_collars_zero_eq hp
    have hgp : g p = (q, 0) := W.isOpenEmbedding_collars.injective
      ((DFunLike.congr_fun hg p).trans hq.symm)
    show W.collars ((g p).1, Manifold.halfLineMk (t * Manifold.halfLineCoord (g p).2)) ∈ _
    rw [hgp]
    simp only [Manifold.halfLineCoord_zero, mul_zero, Manifold.halfLineMk_of_nonpos le_rfl]
    exact W.collars_zero_mem_boundary _
  · have hP := congrArg (pushChain K (n + 1))
      (singularBoundary_prismChain (X := range W.collars) 1 u)
    rw [pushChain_singularBoundary, map_sub, map_sub, ← pushChain_comp, ← pushChain_comp,
      show K.comp ((ContinuousMap.id _).prodMk (ContinuousMap.const _ (1 : ℝ))) = _ from h1,
      hu] at hP
    rw [hP]
    abel

/-- A chain of top degree with boundary in the boundary that is null at every interior point is,
up to a boundary, a chain in the boundary. -/
theorem exists_eq_boundary_add {z : singularChains W.carrier 4}
    (hz : singularBoundary W.carrier 3 z ∈ chainsWithin ((collarModel 3).boundary W.carrier) 3)
    (hloc : ∀ x, (collarModel 3).IsInteriorPoint x → IsNullAway {x} z) :
    ∃ e v, v ∈ chainsWithin ((collarModel 3).boundary W.carrier) 4 ∧
      z = singularBoundary W.carrier 4 e + v := by
  have hsub : (collarModel 3).boundary W.carrier ⊆ (W.away 1)ᶜ := fun w hw h ↦ by
    obtain ⟨q, rfl⟩ := W.exists_collars_zero_eq hw
    exact h ⟨(q, 0), by simp, rfl⟩
  obtain ⟨a, ha⟩ := W.isTopExact_away one_pos 4 z le_rfl
    (isCycleAway_succ.2 (chainsWithin_mono hsub hz))
    fun _ x hx ↦ hloc x (W.isInteriorPoint_of_mem_away one_pos hx)
  obtain ⟨e, v, hv, he⟩ := W.exists_eq_boundary_add_of_collars
    (chainsWithin_mono (by rw [away, compl_compl]; exact image_subset_range _ _) ha)
    (by rwa [map_sub, singularBoundary_boundary, sub_zero])
  exact ⟨a + e, v, hv, by rw [map_add, add_assoc, ← he, add_sub_cancel]⟩

/-- All fundamental cycles give one form on relative cocycles. -/
theorem cupEvaluation_eq {c c' : singularChains W.carrier 4}
    (hc : IsFundamentalCycle W.orientation c) (hc' : IsFundamentalCycle W.orientation c')
    {a b : SingularSimplex W.carrier 2 → ℝ}
    (ha : a ∈ relativeTwoCocycles ((collarModel 3).boundary W.carrier))
    (hb : b ∈ relativeTwoCocycles ((collarModel 3).boundary W.carrier)) :
    cupEvaluation c a b = cupEvaluation c' a b := by
  obtain ⟨e, v, hv, he⟩ := W.exists_eq_boundary_add (z := c' - c)
    (by rw [map_sub]; exact sub_mem hc'.1 hc.1) fun x hx ↦ by
      obtain ⟨σ, s, p, hσ, hp⟩ := hc.2 x hx
      obtain ⟨σ', s', p', hσ', hp'⟩ := hc'.2 x hx
      have hn := hσ'.isNullAway_sub'
        (mem_interior_iff_mem_nhds.1 (ModelWithCorners.isInteriorPoint_iff.1 hx)) hσ
      have h := (show IsNullAway ({x} : Set W.carrier) (c' - s' • σ'.toChain) from ⟨p', hp'⟩).add
        (hn.sub (show IsNullAway ({x} : Set W.carrier) (c - s • σ.toChain) from ⟨p, hp⟩))
      convert h using 1
      abel
  rw [← add_sub_cancel c c', he, cupEvaluation_add, cupEvaluation_add,
    cupEvaluation_singularBoundary ha hb, cupEvaluation_eq_zero_of_mem ha b hv, add_zero, add_zero]

/-- A bordism has at most one signature. -/
theorem hasSignature_unique {k k' : ℤ} (h : HasSignature W.orientation k)
    (h' : HasSignature W.orientation k') : k = k' := by
  obtain ⟨c, hc, V, _, hex, rfl⟩ := h
  obtain ⟨c', hc', V', _, hex', rfl⟩ := h'
  have e : relativeCupForm ((collarModel 3).boundary W.carrier) c' =
      relativeCupForm ((collarModel 3).boundary W.carrier) c :=
    LinearMap.ext fun a ↦ LinearMap.ext fun b ↦ W.cupEvaluation_eq hc' hc a.2 b.2
  simp only [e, formSignature] at hex' ⊢
  rw [le_antisymm (sigPos_le_of_exhausts _ hex') (sigPos_le_of_exhausts _ hex),
    le_antisymm (sigNeg_le_of_exhausts _ hex') (sigNeg_le_of_exhausts _ hex)]

end Canon.Bordism

end
