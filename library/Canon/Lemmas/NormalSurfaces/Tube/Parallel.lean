/-
Tubes between parallel discs in almost normal surfaces.
-/
import Canon.Lemmas.NormalSurfaces.Tube.Piece

/-!
# Parallel tubes

The special piece of an almost normal surface is the one component of its trace that is no normal
disc.  A tubed piece with parallel discs meets every edge in no point or in two, and so it is
neither an octagon nor a tubed piece with discs of two types.  Hence a surface whose special piece
meets some edge once has no tube between parallel discs.

## Main results

* `NormalSurfaces.IsParallelTubedPiece.not_edge_once`: an edge is never met once.
* `NormalSurfaces.not_hasParallelTube_of_edge_once`: the criterion.
-/

open Set NormalSurface TetrahedralGluing

namespace NormalSurfaces

variable {A B A' B' : Set (stdSimplex ℝ (Fin 4))}

/-- A tubed piece with parallel discs is a tubed piece. -/
theorem IsParallelTubedPiece.isTubedPiece (h : IsParallelTubedPiece A) : IsTubedPiece A := by
  obtain ⟨φ, π, c, d, r, hφ, hdata, -, rfl⟩ := h
  exact ⟨φ, π, c, d, r, hφ, hdata, rfl⟩

/-- A tubed piece is connected. -/
theorem IsTubedPiece.isPreconnected (h : IsTubedPiece A) : IsPreconnected A := by
  obtain ⟨φ, π, c, d, r, -, hdata, rfl⟩ := h
  exact (isPreconnected_tubedModel hdata).image _ φ.continuous.continuousOn

/-- A tubed piece is closed. -/
theorem IsTubedPiece.isClosed (h : IsTubedPiece A) : IsClosed A := by
  obtain ⟨φ, π, c, d, r, -, -, rfl⟩ := h
  have hc := continuous_affineValue c
  have hd := continuous_affineValue d
  have hk : ∀ k, Continuous fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) k :=
    fun k => (continuous_apply k).comp continuous_subtype_val
  have hρ : Continuous (tubeRadiusSq π r) := by
    unfold tubeRadiusSq
    exact (((hk _).sub continuous_const).pow 2).add (((hk _).sub continuous_const).pow 2)
  exact φ.isClosedMap _ ((((isClosed_eq hc continuous_const).union
    (isClosed_eq hd continuous_const)).inter (isClosed_le continuous_const hρ)).union
      ((isClosed_eq hρ continuous_const).inter (isClosed_le (hc.mul hd) continuous_const)))

/-- An octagon is closed. -/
theorem IsOctagon.isClosed (h : IsOctagon A) : IsClosed A := by
  obtain ⟨π, φ, -, rfl⟩ := h
  have hk : ∀ k, Continuous fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) k :=
    fun k => (continuous_apply k).comp continuous_subtype_val
  refine φ.isClosedMap _ (isClosed_eq ?_ continuous_const)
  unfold octagonValue
  exact (((((hk _).pow 2).add ((hk _).pow 2)).sub ((hk _).pow 2)).sub ((hk _).pow 2)).sub
    (continuous_const.mul (((hk _).mul (hk _)).sub ((hk _).mul (hk _))))

/-- Pairwise disjoint normal discs form a closed set. -/
theorem IsNormalPieces.isClosed (h : IsNormalPieces B) : IsClosed B := by
  obtain ⟨F, hF, -, hnd, rfl⟩ := h
  rw [sUnion_eq_biUnion]
  exact hF.isClosed_biUnion fun D hD => (hnd D hD).isClosed

/-- A connected set that meets an edge twice lies in no union of pairwise disjoint normal
discs. -/
theorem not_subset_of_isNormalPieces (hB : IsNormalPieces B) (hA : IsPreconnected A) {a b : Fin 4}
    (hab : a ≠ b) (htwice : ¬ (A ∩ edgeOf a b).Subsingleton) : ¬ A ⊆ B := by
  obtain ⟨F, hF, hdisj, hnd, rfl⟩ := hB
  intro hsub
  rcases (A ∩ edgeOf a b).eq_empty_or_nonempty with e | ⟨p, hp, -⟩
  · exact htwice (e ▸ subsingleton_empty)
  obtain ⟨E, hE, hpE⟩ := hsub hp
  have hother : IsClosed (⋃₀ (F \ {E})) := by
    rw [sUnion_eq_biUnion]
    exact (hF.subset sdiff_subset).isClosed_biUnion fun G hG => (hnd G hG.1).isClosed
  have hcover : A ⊆ E ∪ ⋃₀ (F \ {E}) := fun y hy => by
    obtain ⟨G, hG, hyG⟩ := hsub hy
    by_cases hGE : G = E
    · exact Or.inl (hGE ▸ hyG)
    · exact Or.inr ⟨G, ⟨hG, hGE⟩, hyG⟩
  have hAE : A ⊆ E := by
    by_contra hne
    obtain ⟨y, hy, hyE⟩ := Set.not_subset.1 hne
    obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 hA E _ (hnd E hE).isClosed hother hcover
      ⟨p, hp, hpE⟩ ⟨y, hy, (hcover hy).resolve_left hyE⟩
    obtain ⟨G, hG, hzG⟩ := hz.2
    exact Set.disjoint_left.1 (hdisj hE hG.1 fun e => hG.2 e.symm) hz.1 hzG
  exact htwice (((hnd E hE).inter_edgeOf_subsingleton hab).anti (inter_subset_inter_left _ hAE))

/-- The piece that is no disc is a whole component: it lies in the piece of any other
decomposition. -/
theorem subset_piece (hA : IsPreconnected A) {a b : Fin 4} (hab : a ≠ b)
    (htwice : ¬ (A ∩ edgeOf a b).Subsingleton) (hA' : IsClosed A') (hB' : IsNormalPieces B')
    (hdis : Disjoint A' B') (hsub : A ⊆ A' ∪ B') : A ⊆ A' := by
  by_contra hne
  obtain ⟨y, hy, hyA'⟩ := Set.not_subset.1 hne
  rcases (A ∩ A').eq_empty_or_nonempty with e | hmeet
  · exact not_subset_of_isNormalPieces hB' hA hab htwice fun x hx =>
      (hsub hx).resolve_left fun h => eq_empty_iff_forall_notMem.1 e x ⟨hx, h⟩
  · obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 hA A' B' hA' (IsNormalPieces.isClosed hB')
      hsub hmeet ⟨y, hy, (hsub hy).resolve_left hyA'⟩
    exact Set.disjoint_left.1 hdis hz.1 hz.2

/-- **No edge meets a tubed piece with parallel discs in a single point.** -/
theorem IsParallelTubedPiece.not_edge_once (h : IsParallelTubedPiece A) {a b : Fin 4}
    (hab : a ≠ b) (hne : (A ∩ edgeOf a b).Nonempty) : ¬ (A ∩ edgeOf a b).Subsingleton := by
  obtain ⟨φ, π, c, d, r, hφ, hdata, hpar, rfl⟩ := h
  obtain ⟨hcd, -, -, -, -, hapart, -⟩ := id hdata
  have hbd : ∀ x ∈ edgeOf a b, x ∈ simplexBoundary := fun x hx => by
    obtain ⟨k, hka, hkb⟩ := (by decide : ∀ a b : Fin 4, ∃ k, k ≠ a ∧ k ≠ b) a b
    exact ⟨k, hx k hka hkb⟩
  have htr : ∀ x ∈ edgeOf a b,
      (x ∈ tubedModel π c d r ↔ affineValue c x = 0 ∨ affineValue d x = 0) := fun x hx => by
    have e := Set.ext_iff.1 (tubedModel_inter_simplexBoundary hdata) x
    simp only [mem_inter_iff, hbd x hx, and_true, mem_ofPred_eq] at e
    exact e
  have hsign : c a * c b < 0 ↔ d a * d b < 0 := by
    have ha := hpar a
    have hb := hpar b
    rcases lt_or_gt_of_ne (hcd a).1 with h1 | h1 <;> rcases lt_or_gt_of_ne (hcd a).2 with h2 | h2 <;>
      rcases lt_or_gt_of_ne (hcd b).1 with h3 | h3 <;>
      rcases lt_or_gt_of_ne (hcd b).2 with h4 | h4 <;>
      simp [h1, h1.not_gt, h2, h2.not_gt, h3, h3.not_gt, h4, h4.not_gt] at ha hb ⊢ <;>
      constructor <;> intro _ <;> nlinarith
  rw [hφ.image_inter_edgeOf] at hne ⊢
  obtain ⟨_, x, ⟨hx, hxe⟩, rfl⟩ := hne
  have hc := zero_inter_edgeOf_nonempty_iff (fun i => (hcd i).1) hab
  have hd := zero_inter_edgeOf_nonempty_iff (fun i => (hcd i).2) hab
  have hboth : c a * c b < 0 := by
    rcases (htr x hxe).1 hx with e | e
    · exact hc.1 ⟨x, e, hxe⟩
    · exact hsign.2 (hd.1 ⟨x, e, hxe⟩)
  obtain ⟨y, hy, hye⟩ := hc.2 hboth
  obtain ⟨z, hz, hze⟩ := hd.2 (hsign.1 hboth)
  intro hsub
  have e := φ.injective (hsub ⟨y, ⟨(htr y hye).2 (Or.inl hy), hye⟩, rfl⟩
    ⟨z, ⟨(htr z hze).2 (Or.inr hz), hze⟩, rfl⟩)
  exact hapart y hy (e ▸ hz)

variable {τ : Type*} {g : TetrahedralGluing τ} {S : Set g.space}

/-- **A surface whose special piece meets some edge in a single point has no tube between
parallel discs.** -/
theorem not_hasParallelTube_of_edge_once {t₀ : τ} (hA : IsOctagon A ∨ IsTubedPiece A)
    (honce : ∃ a b : Fin 4, a ≠ b ∧ (A ∩ edgeOf a b).Nonempty ∧ (A ∩ edgeOf a b).Subsingleton)
    (hB : IsNormalPieces B) (hAB : Disjoint A B) (hpart : g.tetrahedronPart t₀ S = A ∪ B)
    (hrest : ∀ t, t ≠ t₀ → IsNormalPieces (g.tetrahedronPart t S)) : ¬ g.HasParallelTube S := by
  rintro ⟨t, A', hA', hsub', hrest'⟩
  have ht' := IsParallelTubedPiece.isTubedPiece hA'
  obtain ⟨a', b', hab', htwice'⟩ := ht'.exists_edge_twice
  by_cases ht : t = t₀
  · subst ht
    obtain ⟨a, b, hab, htwice⟩ : ∃ a b : Fin 4, a ≠ b ∧ ¬ (A ∩ edgeOf a b).Subsingleton := by
      rcases hA with hA | hA
      · obtain ⟨π, hπ⟩ := hA
        exact ⟨_, _, π.injective.ne (by decide), hπ.two_le_edge.1⟩
      · exact hA.exists_edge_twice
    have hconn : IsPreconnected A := hA.elim (·.isPreconnected) IsTubedPiece.isPreconnected
    have hcl : IsClosed A := hA.elim IsOctagon.isClosed IsTubedPiece.isClosed
    have hle : A' ⊆ A := subset_piece (IsTubedPiece.isPreconnected ht') hab' htwice' hcl hB hAB
      (hsub'.trans hpart.subset)
    have hne' : A'.Nonempty := nonempty_iff_ne_empty.2 fun e => htwice' (by simp [e])
    have e : A = A' := by
      refine Subset.antisymm (fun x hx => ?_) hle
      by_contra hx'
      have hxS : x ∈ g.tetrahedronPart t S := hpart.symm.subset (Or.inl hx)
      obtain ⟨z, -, hz, hz'⟩ := isPreconnected_closed_iff.1 hconn A' _
        (IsTubedPiece.isClosed ht') hrest'
        (fun y hy => (em (y ∈ A')).imp id fun h => ⟨hpart.symm.subset (Or.inl hy), h⟩)
        (hne'.mono fun y hy => ⟨hle hy, hy⟩) ⟨x, hx, hxS, hx'⟩
      exact hz'.2 hz
    subst e
    obtain ⟨a, b, hab, hne, hsub⟩ := honce
    exact IsParallelTubedPiece.not_edge_once hA' hab hne hsub
  · exact not_subset_of_isNormalPieces (hrest t ht) (IsTubedPiece.isPreconnected ht') hab' htwice'
      hsub' 

/-- A surface that is almost normal with an octagon has no tube. -/
theorem not_hasParallelTube_of_isOctagonalAlmostNormalSurface
    (h : g.IsOctagonalAlmostNormalSurface S) : ¬ g.HasParallelTube S := by
  obtain ⟨t₀, A, B, hA, hB, hAB, hpart, hrest⟩ := h
  obtain ⟨π, hπ⟩ := id hA
  refine not_hasParallelTube_of_edge_once (Or.inl hA) ?_ hB hAB hpart hrest
  obtain ⟨x, hx, hu⟩ := hπ.once_edge (i := 0) (j := 2) (Or.inl rfl) (Or.inl rfl)
  exact ⟨π 0, π 2, π.injective.ne (by decide), ⟨x, hx⟩,
    fun y hy z hz => (hu y hy).trans (hu z hz).symm⟩

/-- In an almost normal surface without such a tube the tubed piece has discs of two types. -/
theorem not_isParallelTubedPiece (hpar : ¬ g.HasParallelTube S) {t₀ : τ}
    (hB : IsNormalPieces B) (hAB : Disjoint A B) (hpart : g.tetrahedronPart t₀ S = A ∪ B) :
    ¬ IsParallelTubedPiece A :=
  fun h => hpar ⟨t₀, A, h, subset_union_left.trans hpart.symm.subset,
    by rw [hpart, Set.union_sdiff_cancel_left hAB.le_bot]; exact IsNormalPieces.isClosed hB⟩

end NormalSurfaces
