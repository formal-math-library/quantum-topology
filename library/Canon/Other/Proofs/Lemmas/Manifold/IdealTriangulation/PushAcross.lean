import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.EdgeDiamond
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.LensArc
import Canon.Other.Proofs.Lemmas.Manifold.Supported.Isotopy
import Canon.Other.Proofs.Lemmas.Topology.Plane.PushBelow

/-!
# Pushing a part of a face across an edge

In the diamond chart of an interior edge the part of a sector under a graph over the edge is pushed
into the sector on the other side by an isotopy supported in the star of the edge. The isotopy fixes
the points of a given closed set outside that other sector, when the set misses the part.

## Main results

* `Canon.IdealTriangulation.exists_pushAcross`
-/

noncomputable section

open Set

namespace Canon.IdealTriangulation

variable {S : MarkedSurface} (T : IdealTriangulation S) {f : Fin T.numFaces} {k : Fin 3}
  {q : Fin T.numFaces × Fin 3}

/-- A diamond chart with the sector along the side `k` of the face `f` above the diameter has the
sector of the other side below it. -/
lemma mem_sector_iff_im_neg (hq : T.side q.1 q.2 = T.side f k) (hne : q ≠ (f, k))
    {G : ℂ → S.carrier} (hGi : InjOn G openDiamond)
    (hGimg : G '' openDiamond = T.edgeStar (T.side f k))
    (hup : ∀ z ∈ diamond, 0 ≤ z.im → G z = T.face f (diamondPoint k id z.re z.im)) {z : ℂ}
    (hz : z ∈ openDiamond) : G z ∈ T.face q.1 '' stdTriangleSector q.2 ↔ z.im < 0 := by
  have hsub : openDiamond ⊆ diamond := interior_diamond ▸ interior_subset
  constructor
  · rintro ⟨w, hw, e⟩
    refine lt_of_not_ge fun hi => ?_
    rw [hup z (hsub hz) hi] at e
    have hle : |z.re| + z.im < 1 := by simpa [openDiamond, abs_of_nonneg hi] using hz
    rcases hi.eq_or_lt with h0 | hpos
    · rw [← h0, add_zero] at hle
      rw [← h0, diamondPoint_zero k hle.le] at e
      refine disjoint_left.1 (T.edge_face_disjoint (T.side f k) q.1) ?_ (mem_image_of_mem _ hw.1)
      rw [e]
      refine (T.face_side f k).mapsTo (sidePath_image k ▸ mem_image_of_mem _ ?_)
      simp only [id]
      constructor <;> linarith [abs_lt.1 hle]
    · have hs := (diamondPoint_mem_sector_iff k (bijOn_id _) (.inl ⟨rfl, rfl⟩) hle.le hpos).2 hle
      obtain ⟨e₁, e₂⟩ := T.eq_of_face_eq_interior (stdTriangleInterior_subset hw.1) hs.1 e
      rw [e₂] at hw
      exact hne (Prod.ext e₁ (stdTriangleSector_inj hs
        (stdTriangleSector_subset_closedSector _ hw)).symm)
  · intro hi
    rcases hGimg.subset (mem_image_of_mem G hz) with h | h
    · obtain ⟨y, hy, e⟩ := (T.face_side f k).surjOn h
      rw [← sidePath_image] at hy
      obtain ⟨s, hs, rfl⟩ := hy
      have hX : |2 * s - 1| < 1 := abs_lt.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
      have hm : ((2 * s - 1 : ℝ) : ℂ) ∈ openDiamond := by simpa [openDiamond] using hX
      have hGX : G ((2 * s - 1 : ℝ) : ℂ) = T.face f (sidePath k s) := by
        rw [hup _ (hsub hm) (by simp), Complex.ofReal_re, Complex.ofReal_im,
          diamondPoint_zero k hX.le]
        congr 2; simp only [id]; ring
      have := congrArg Complex.im (hGi hz hm (e.symm.trans hGX.symm))
      simp at this
      linarith
    · obtain ⟨p, hp, w, hw, e⟩ := mem_iUnion₂.1 h
      rcases TriangleGluing.incidences_eq_or_eq_or_eq (G := T.gluing) (a := (f, k)) (b := q)
        (c := p) rfl hq hp with h' | h' | h'
      · exact absurd h'.symm hne
      · subst h'
        obtain ⟨x, τ, hle, hτ, rfl⟩ := exists_diamondPoint_eq k (bijOn_id (Icc (0 : ℝ) 1))
          (stdTriangleSector_subset_closedSector k hw)
        have hτpos : 0 < τ := by
          refine hτ.lt_of_ne fun e' => ?_
          have := mem_stdTriangleInterior_iff_coord.1 hw.1 (k + 2)
          rw [(stdTriangleCoord_diamondPoint k rfl).2.2, ← e'] at this
          linarith
        have hlt := (diamondPoint_mem_sector_iff k (bijOn_id _) (.inl ⟨rfl, rfl⟩) hle hτpos).1 hw
        have hz' : (⟨x, τ⟩ : ℂ) ∈ openDiamond := by simpa [openDiamond, abs_of_pos hτpos] using hlt
        have := congrArg Complex.im (hGi hz' hz ((hup _ (hsub hz') hτ).trans e))
        simp only at this
        linarith
      · subst h'
        exact ⟨w, hw, e⟩

/-- **Push across an edge**: the part of a sector under the graph of `h` over an interval of the
edge goes into the sector of the other side by an isotopy, which fixes the points of the closed set
`K` outside that sector when `K` misses the part. -/
theorem exists_pushAcross (hq : T.side q.1 q.2 = T.side f k) (hne : q ≠ (f, k))
    {K : Set S.carrier} (hK : IsClosed K) {α β : ℝ} (hαβ : α < β)
    {h : ℝ → ℝ} (hh : Continuous h) (h₀ : h α = 0) (h₁ : h β = 0)
    (hmem : ∀ x ∈ Ioo α β, 0 ≤ h x ∧ |x| + h x < 1)
    (hfree : ∀ x ∈ Ioo α β, ∀ y ∈ Icc 0 (h x), T.face f (diamondPoint k id x y) ∉ K) :
    ∃ ψ : S.carrier ≃ₜ S.carrier, MarkedSurface.IsIsotopicToId ψ ∧
      (∀ x ∈ K, x ∉ T.face q.1 '' stdTriangleSector q.2 → ψ x = x) ∧
      MapsTo ψ (T.face q.1 '' stdTriangleSector q.2) (T.face q.1 '' stdTriangleSector q.2) ∧
      ∀ x ∈ Ioo α β, ∀ y ∈ Icc 0 (h x),
        ψ (T.face f (diamondPoint k id x y)) ∈ T.face q.1 '' stdTriangleSector q.2 := by
  have hint : (T.edge (T.side f k)).IsInterior := by
    refine (T.edge _).isInterior_or_isBoundary.resolve_right fun hb => ?_
    obtain ⟨a, ha⟩ := ncard_eq_one.1 (T.ncard_boundary _ hb)
    exact hne ((mem_singleton_iff.1 (ha.subset (show q ∈ _ from hq))).trans
      (mem_singleton_iff.1 (ha.subset (show (f, k) ∈ _ from rfl))).symm)
  obtain ⟨G, hG, hGi, hGimg, hoff, hup⟩ := T.exists_edgeDiamond hint
  have hsub : openDiamond ⊆ diamond := interior_diamond ▸ interior_subset
  have hside := fun {z : ℂ} (hz : z ∈ openDiamond) =>
    T.mem_sector_iff_im_neg hq hne hGi hGimg hup hz
  have hup' : ∀ x ∈ Ioo α β, ∀ y ∈ Icc 0 (h x), (⟨x, y⟩ : ℂ) ∈ openDiamond ∧
      G ⟨x, y⟩ = T.face f (diamondPoint k id x y) := fun x hx y hy => by
    have hz : (⟨x, y⟩ : ℂ) ∈ openDiamond := by
      have := (hmem x hx).2
      show |x| + |y| < 1
      rw [abs_of_nonneg hy.1]
      linarith [hy.2]
    exact ⟨hz, hup _ (hsub hz) hy.1⟩
  obtain ⟨H, hH, hHb, hH₀, hfix, hU, hneg, hpush⟩ := exists_pushBelow
    (D := openDiamond) (U := diamond ∩ G ⁻¹' K ∩ {z | 0 ≤ z.im})
    (interior_diamond ▸ isOpen_interior) ⟨2, by simp [openDiamond]⟩
    ((hG.preimage_isClosed_of_isClosed isCompact_diamond.isClosed hK).inter
      (isClosed_le continuous_const Complex.continuous_im))
    hαβ hh h₀ h₁ (fun x hx => (hmem x hx).1) (fun x hx y hy => (hup' x hx y hy).1)
    fun x hx y hy hu => hfree x hx y hy ((hup' x hx y hy).2 ▸ hu.1.2)
  obtain ⟨ψ, hψ, hψo, hψG⟩ := exists_isIsotopicToId_of_supported isCompact_diamond hsub hG hGi
    (hGimg ▸ T.isOpen_edgeStar _) (hGimg ▸ hoff) hH hHb hH₀ hfix fun u z hz hm =>
      absurd hm (T.notMem_marked_of_mem_edgeStar (hGimg ▸ mem_image_of_mem G hz))
  have hD : ∀ z ∈ openDiamond, H 1 z ∈ openDiamond := fun z hz => by_contra fun hn =>
    hn (by rwa [(hHb 1).1 (hfix 1 _ hn)])
  refine ⟨ψ, hψ, fun x hx hq' => ?_, fun x hx => ?_, fun x hx y hy => ?_⟩
  · by_cases hs : x ∈ G '' openDiamond
    · obtain ⟨z, hz, rfl⟩ := hs
      have hi : 0 ≤ z.im := not_lt.1 fun hi => hq' ((hside hz).2 hi)
      rw [hψG z (hsub hz), hU z ⟨⟨hsub hz, hx⟩, hi⟩ hi]
    · exact hψo x hs
  · obtain ⟨z, hz, rfl⟩ : x ∈ G '' openDiamond :=
      hGimg ▸ .inr (mem_iUnion₂.2 ⟨q, hq, hx⟩)
    rw [hψG z (hsub hz)]
    exact (hside (hD z hz)).2 (hneg z ((hside hz).1 hx))
  · obtain ⟨hz, e⟩ := hup' x hx y hy
    rw [← e, hψG _ (hsub hz)]
    exact (hside (hD _ hz)).2 (hpush _ hz hx hy.2)

end Canon.IdealTriangulation

end
