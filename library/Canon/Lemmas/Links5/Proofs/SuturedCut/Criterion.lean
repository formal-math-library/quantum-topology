/-
A decomposition along a sheet is recognised in the piece.
-/
import Canon.Bridge.Proofs.Sutured.CutSmoothing.Decomposition
import Canon.Bridge.Proofs.Sutured.GoodSurface.Decomposition.CutBoundary
import Canon.Lemmas.Links5.Proofs.SuturedCut.Images
import Canon.Lemmas.Manifold.SmoothDomain

/-!
# A criterion for decompositions along a sheet

Let the sutured manifold `(M, γ)` be a copy of a piece, and let `S` be a sheet of it.  A map of
`(M', γ')` onto the cut with corners that carries the parts of the boundary to those of the edge
shows that `(M', γ')` is the decomposition of `(M, γ)` along `S`.

## Main results

* `Links5.SuturedCut.isDecomposition_of_map`
-/

open scoped Manifold ContDiff Topology
open Set Function Sutured Canon.Sutured

noncomputable section

namespace Links5.SuturedCut

variable {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) N]
  [IsManifold (𝓡 3) ∞ N] {oN : Manifold.Orientation (𝓡 3) N}
  {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] [CompactSpace M] [T2Space M] {o : Manifold.Orientation (𝓡∂ 3) M}
  {γ : SuturedManifold o}

/-- A copy is a local diffeomorphism in the interior. -/
theorem isLocalDiffeomorphAt_of_isSideCopy {h s : N → ℝ} {e : M → N} (he : γ.IsSideCopy oN h s e)
    {x : M} (hx : (𝓡∂ 3).IsInteriorPoint x) : IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ e x := by
  refine Manifold.isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) hx
    (.of_forall he.contMDiff) ?_
  let L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) := mfderiv (𝓡∂ 3) (𝓡 3) e x
  exact ⟨he.injective_mfderiv x,
    (LinearMap.injective_iff_surjective (f := L.toLinearMap)).1 (he.injective_mfderiv x)⟩

/-- The band about the corners is the same from both sides. -/
theorem cornerBand_neg {N : Type*} (h s u g : N → ℝ) (m : ℝ → ℝ) (ε δ : ℝ) :
    cornerBand h (-s) (fun x => -u x) g m ε δ = cornerBand h s u g m ε δ := by
  ext x
  simp only [cornerBand, mem_ofPred_eq, Pi.neg_apply, neg_lt_zero, neg_pos, neg_le_neg_iff, le_neg]
  rw [or_comm]

/-- What is outside the two parts above and below the new sutures. -/
theorem edge_diff_uppers {N : Type*} {h s u g : N → ℝ} {m : ℝ → ℝ} {ε δ : ℝ} (hm : StrictMono m)
    (hm0 : 0 < m 0) (hε : 0 < ε) (hδ : 0 < δ)
    (hu : ∀ x ∈ cornerEdge h g m ε, m 0 * g x ≤ 4 * ε → u x ≠ 0) :
    cornerEdge h g m ε \ (upper s u g (m 0) ε δ ∪ upper (-s) (fun x => -u x) g (m 0) ε δ) =
      {x | h x = 0 ∧ |s x| ≤ δ} ∩ cornerCut h g m ε ∪ cornerBand h s u g m ε δ := by
  have h1 := diff_eq_upper (s := s) hm hm0 hε hδ hu
  have h2 := diff_eq_upper (s := -s) (u := fun x => -u x) hm hm0 hε hδ
    fun x hx hx' => neg_ne_zero.2 (hu x hx hx')
  rw [cornerBand_neg] at h2
  simp only [Pi.neg_apply, abs_neg] at h2
  rw [← sdiff_inter_self_eq_sdiff, union_inter_distrib_right, ← h1, ← h2, ← union_sdiff_distrib]
  ext x
  constructor
  · rintro ⟨hx, hxu⟩
    by_contra hx'
    refine hxu ⟨?_, hx'⟩
    rcases hx.2 with h0 | h0
    · rcases le_total δ (s x) with h3 | h3
      · exact Or.inl (Or.inl ⟨⟨h0, h3⟩, hx.1⟩)
      · rcases le_total (s x) (-δ) with h4 | h4
        · exact Or.inr (Or.inl ⟨⟨h0, le_neg.1 h4⟩, hx.1⟩)
        · exact absurd (Or.inl ⟨⟨h0, abs_le.2 ⟨h4, h3⟩⟩, hx.1⟩) hx'
    · have hg : m 0 * g x ≤ 4 * ε := by
        have h3 : 0 < m (h x) := hm0.trans_le (hm.monotone hx.1.1)
        have h4 : 0 < g x := pos_of_mul_pos_left (h0 ▸ hε) h3.le
        nlinarith [hm.monotone hx.1.1]
      rcases (hu x hx hg).lt_or_gt with h3 | h3
      · exact Or.inl (Or.inr ⟨hx.1.1, h3, h0⟩)
      · exact Or.inr (Or.inr ⟨hx.1.1, neg_lt_zero.2 h3, h0⟩)
  · refine fun hx => ⟨?_, fun h => h.2 hx⟩
    rcases hx with hx | hx
    exacts [⟨hx.2, Or.inl hx.1.1⟩, hx.1]

/-- **A criterion for decompositions along a sheet.**  A map `Ψ` of `M'` onto the cut with corners
that carries the parts of the boundary to those of the edge, and agrees somewhere in every component
with a smooth map that preserves the orientation. -/
theorem isDecomposition_of_map [T2Space N] {P : Piece N} {φ : N → ℂ} (hφ : P.IsSheet φ) {e : M → N}
    (he : γ.IsSideCopy oN P.height P.sign e) {S : DecomposingSurface γ} {m : ℝ → ℝ} {ε δ : ℝ}
    (hS : IsSheetTube S P φ e m ε) (hm : StrictMono m) (hε : 0 < ε) (hεm : 4 * ε < m 0)
    (hδ : 0 < δ) (heA : e '' γ.annuli = {y | P.height y = 0 ∧ |P.sign y| ≤ δ})
    (heP : e '' γ.rPlus = {y | P.height y = 0 ∧ δ ≤ P.sign y})
    (heM : e '' γ.rMinus = {y | P.height y = 0 ∧ P.sign y ≤ -δ})
    {M' : Type} [TopologicalSpace M'] [ChartedSpace (EuclideanHalfSpace 3) M']
    [IsManifold (𝓡∂ 3) ∞ M'] [CompactSpace M'] [T2Space M'] {o' : Manifold.Orientation (𝓡∂ 3) M'}
    {γ' : SuturedManifold o'} (hγ' : γ'.tori = ∅) {f Ψ : M' → N}
    (hf : ∀ x, (𝓡∂ 3).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡 3) ∞ f x)
    (hfo : ∀ x, (𝓡∂ 3).IsInteriorPoint x → o'.PreservesAt oN f x)
    (hfP : ∀ x, 0 < P.height (f x))
    (hΨ : Continuous Ψ) (hΨi : Injective Ψ)
    (hΨr : range Ψ = cornerCut P.height (Piece.cutGauge φ) m ε)
    (hΨB : Ψ '' (𝓡∂ 3).boundary M' = cornerEdge P.height (Piece.cutGauge φ) m ε)
    (hΨA : Ψ '' γ'.annuli = cornerEdge P.height (Piece.cutGauge φ) m ε \
      (upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) (m 0) ε δ ∪
        upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) (m 0) ε δ))
    (hΨP : Ψ '' γ'.rPlus = closure (upper P.sign (fun x => (φ x).im) (Piece.cutGauge φ) (m 0) ε δ ∩
      cornerEdge P.height (Piece.cutGauge φ) m ε))
    (hΨM : Ψ '' γ'.rMinus =
      closure (upper (-P.sign) (fun x => -(φ x).im) (Piece.cutGauge φ) (m 0) ε δ ∩
        cornerEdge P.height (Piece.cutGauge φ) m ε))
    {K : Set M'} (hK : IsClosed K) (hKf : ∀ p ∈ K, (𝓡∂ 3).IsInteriorPoint p → Ψ =ᶠ[𝓝 p] f)
    (hKm : ∀ x ∈ (𝓡∂ 3).interior M',
      ∃ z ∈ connectedComponentIn ((𝓡∂ 3).interior M') x, K ∈ 𝓝 z)
    {d : corners P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ ×
      Icc (-1 : ℝ) 1 → N} (hd : Continuous d) (hdi : Injective d)
    (hd0 : ∀ z, d (z, ⟨0, by norm_num⟩) = z)
    (hdr : range d = cornerBand P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ)
    (hdδ : ∀ p, |P.sign (d p)| = δ → |P.sign p.1| = δ) :
    S.IsDecomposition γ' := by
  have hm0 : 0 < m 0 := by linarith
  have hecl := he.contMDiff.continuous.isClosedEmbedding he.isEmbedding.injective
  have heq : ∀ {A B : Set M}, e '' A = e '' B → A = B := fun h =>
    he.isEmbedding.injective.image_injective h
  have hint : ∀ x, (𝓡∂ 3).IsInteriorPoint x ↔ 0 < P.height (e x) := fun x => by
    rw [show (𝓡∂ 3).IsInteriorPoint x ↔ x ∈ (𝓡∂ 3).interior M from .rfl,
      ← ModelWithCorners.compl_boundary, mem_compl_iff, ← he.isEmbedding.injective.mem_set_image,
      he.image_boundary]
    exact ⟨fun h => (he.range_eq.subset (mem_range_self x)).lt_of_ne' h, fun h => h.ne'⟩
  -- the map seen in `M`
  choose F hF using fun x => he.range_eq.superset (hΨr.subset (mem_range_self x)).1
  have hFe : e ∘ F = Ψ := funext hF
  have himg : ∀ A, e '' (F '' A) = Ψ '' A := fun A => by rw [← image_comp, hFe]
  have hFc : Continuous F := he.isEmbedding.continuous_iff.2 (hFe ▸ hΨ)
  have hFi : Injective F := .of_comp (hFe ▸ hΨi)
  -- the smooth map seen in `M`
  choose H hH using fun x => he.range_eq.superset (hfP x).le
  have hHe : e ∘ H = f := funext hH
  have hHi : ∀ x, (𝓡∂ 3).IsInteriorPoint (H x) := fun x => (hint _).2 (hH x ▸ hfP x)
  have hHl : ∀ x, (𝓡∂ 3).IsInteriorPoint x → IsLocalDiffeomorphAt (𝓡∂ 3) (𝓡∂ 3) ∞ H x :=
    fun x hx => Manifold.isLocalDiffeomorphAt_of_comp_left he.isEmbedding.injective
      (isLocalDiffeomorphAt_of_isSideCopy he (hHi x)) (hHe ▸ hf x hx)
  have hHo : ∀ x, (𝓡∂ 3).IsInteriorPoint x → o'.PreservesAt o H x := fun x hx =>
    .of_comp_left (g := e) (he.preservesAt _ (hHi x)) (hHe ▸ hfo x hx)
      (he.contMDiff.mdifferentiable (by simp) _) ((hHl x hx).mdifferentiableAt (by simp))
  -- the parts of the edge
  have hcut := image_cut hφ he hS hm hε hεm
  obtain ⟨hside, hside'⟩ := image_side hφ he hS hm hε hεm
  have hu : ∀ x ∈ cornerEdge P.height (Piece.cutGauge φ) m ε, m 0 * Piece.cutGauge φ x ≤ 4 * ε →
      (φ x).im ≠ 0 := fun x hx hx' h0 => by
    obtain ⟨h1, h2⟩ := cutGauge_eq hφ hx.1.1
    rw [h0, zero_pow two_ne_zero, add_zero, sq_eq_one_iff] at h2
    rcases h2 with h2 | h2
    · have h3 := hx.1.2
      rw [h1, h2] at h3
      linarith
    · rw [h1, h2] at hx'
      linarith
  have hA := edge_diff_uppers (s := P.sign) hm hm0 hε hδ hu
  have hP := diff_eq_upper (s := P.sign) hm hm0 hε hδ hu
  have hM := diff_eq_upper (s := -P.sign) (u := fun x => -(φ x).im) hm hm0 hε hδ
    fun x hx hx' => neg_ne_zero.2 (hu x hx hx')
  rw [cornerBand_neg] at hM
  simp only [Pi.neg_apply, abs_neg, le_neg (a := δ), neg_lt_zero] at hM
  refine S.isDecomposition_of_eventuallyEq (h := H)
    (fun x hx => (hHl x hx).contMDiffAt.contMDiffWithinAt)
    (fun p hp v hv => hv.map_preservesAt (hHo p hp)) hFc hFi
    (heq (by rw [← image_univ, himg, image_univ, hΨr, hcut])) hK
    (fun p hp hpi => (hKf p hp hpi).mono fun q hq => he.isEmbedding.injective <| by
      rw [hF, hH, hq]) hKm ?_
  -- the band
  have hcor : e '' ((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) =
      corners P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ := by
    rw [image_union, image_inter he.isEmbedding.injective, image_inter he.isEmbedding.injective,
      hside, hside', heP, heM]
    ext x
    simp only [corners, mem_union, mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro (⟨⟨-, h1, h2⟩, h3, h4⟩ | ⟨⟨-, h1, h2⟩, h3, h4⟩)
      · exact ⟨h3, by rw [← h2, h3, mul_comm], Or.inl ⟨h1, h4⟩⟩
      · exact ⟨h3, by rw [← h2, h3, mul_comm], Or.inr ⟨h1, h4⟩⟩
    · rintro ⟨h1, h2, h3⟩
      rw [h1, mul_comm]
      exact h3.imp (fun h3 => ⟨⟨le_rfl, h3.1, h2⟩, rfl, h3.2⟩)
        fun h3 => ⟨⟨le_rfl, h3.1, h2⟩, rfl, h3.2⟩
  have hdh : ∀ p, 0 ≤ P.height (d p) := fun p => (hdr.subset (mem_range_self p)).1.1.1
  let c : ↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) × Icc (-1 : ℝ) 1 →
      corners P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ × Icc (-1 : ℝ) 1 :=
    Prod.map (fun z => ⟨e z, hcor.subset (mem_image_of_mem e z.2)⟩) id
  have hc : Continuous c :=
    ((he.isEmbedding.continuous.comp continuous_subtype_val).subtype_mk _).prodMap continuous_id
  choose b hb using fun p => he.range_eq.superset (hdh (c p))
  have hbe : e ∘ b = d ∘ c := funext hb
  have hcs : Surjective c := by
    refine Surjective.prodMap (fun z => ?_) surjective_id
    obtain ⟨x, hx, hxz⟩ := hcor.superset z.2
    exact ⟨⟨x, hx⟩, Subtype.ext hxz⟩
  have hbr : e '' range b =
      cornerBand P.height P.sign (fun x => (φ x).im) (Piece.cutGauge φ) m ε δ := by
    rw [← range_comp, hbe, hcs.range_comp, hdr]
  have hcpt : CompactSpace ↥((S.side 1 ∩ γ.rMinus) ∪ (S.side (-1) ∩ γ.rPlus)) :=
    isCompact_iff_compactSpace.1 (((S.isCompact_side 1).inter_right γ.isClosed_rMinus).union
      ((S.isCompact_side (-1)).inter_right γ.isClosed_rPlus))
  have hann : ((γ.annuli ∪ γ.tori) ∩ S.cut) ∪ range b = F '' γ'.annuli := heq <| by
    rw [he.tori_eq, union_empty, image_union, image_inter he.isEmbedding.injective, heA, hcut, hbr,
      himg, hΨA, hA]
  refine ⟨b, (Continuous.isClosedEmbedding ?_ ?_).isEmbedding, fun z => ?_, fun a ha => ?_, ?_,
    by rw [hγ', union_empty, hann], ?_, ?_⟩
  · exact he.isEmbedding.continuous_iff.2 (hbe ▸ hd.comp hc)
  · refine .of_comp (f := e) (hbe ▸ hdi.comp (Injective.prodMap (fun z z' h => ?_) injective_id))
    exact Subtype.ext (he.isEmbedding.injective (congrArg Subtype.val h))
  · exact he.isEmbedding.injective ((hb _).trans (hd0 _))
  · have h1 := heA.subset (mem_image_of_mem e ha)
    rw [hb] at h1
    have h2 := hdδ (c a) (h1.2.antisymm (le_abs.2 ((hdr.subset (mem_range_self (c a))).2.2.2.elim
      (fun h => Or.inr (le_neg.1 h.2)) fun h => Or.inl h.2)))
    exact he.isEmbedding.injective.mem_set_image.1 (heA.superset ⟨(c a).1.2.1, h2.le⟩)
  · rw [← image_subset_image_iff he.isEmbedding.injective, hbr, himg, hΨB]
    exact fun x hx => hx.1
  · refine heq ?_
    rw [himg, hΨP, ← hecl.closure_image_eq, image_sdiff he.isEmbedding.injective, hann, himg, hΨA,
      hA, image_union, image_inter he.isEmbedding.injective, heP, hcut, hside, hP]
  · refine heq ?_
    rw [himg, hΨM, ← hecl.closure_image_eq, image_sdiff he.isEmbedding.injective, hann, himg, hΨA,
      hA, image_union, image_inter he.isEmbedding.injective, heM, hcut, hside', hM]

end Links5.SuturedCut

end
