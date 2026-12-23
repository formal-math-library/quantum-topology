/-
The type of every surface that Seifert's algorithm builds from a connected diagram.
-/
import Canon.Diagram.Reduced
import Canon.Diagram.SeifertCircles
import Canon.Lemmas.Diagram.CircleCard
import Canon.Lemmas.Knot.SeifertMatrixDisc
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Canon.Lemmas.Knot.SpanTypeLink
import Canon.Lemmas.SingularHomology.EulerBands
import Canon.Lemmas.StandardForms.AlexanderBreadth.ComponentGraph
import Canon.Lemmas.Surface.TypeEuler
import Canon.StandardForms.AlexanderBreadth

/-!
# Every surface of Seifert's algorithm is connected, of the expected genus

In disc–band position over a connected diagram, two components of the link which meet in the
diagram are joined by a band, and every disc meets the link or a band.  So the surface is
connected, and the count of discs and bands is its Euler characteristic, which gives the genus.

## Main results

* `StandardForms.AlexanderBreadth.exists_type_of_isSeifertAlgorithmSurface`: the surface is a
  connected Seifert surface of genus `g` with `2 g + n + s = c + 2`.
-/

open Set
open scoped Manifold ContDiff

namespace StandardForms.AlexanderBreadth

open Diagram Knot AlgebraicTopology
open Diagram.PlaneDiagram (lift square)

variable {n : ℕ}

/-- **Every surface of Seifert's algorithm from a connected diagram** is a connected Seifert
surface of a genus `g` with `2 g + n + s = c + 2`, for `c` crossings and `s` Seifert circles. -/
theorem exists_type_of_isSeifertAlgorithmSurface {D : PD} {o : D.Orientation}
    {L : Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) n} {F : Set (EuclideanSpace ℝ (Fin 3))}
    (hn : 0 < n) (hD : D.IsConnected) (hF : IsSeifertAlgorithmSurface D o L F) :
    ∃ g : ℕ, IsConnectedSeifertSurface L F g ∧
      2 * g + n + D.numSeifertCircles o = D.numCrossings + 2 := by
  obtain ⟨⟨ν, hs, he, hν, hν1, hor⟩, Φ, L', P, hΦ, hL', hproj, hpres, ε, φ, w, Δ, β, hε, hwin,
    hwd, hflat, hΔ, hΔd, hΔz, hcirc, hβ, hFeq⟩ := hF
  obtain ⟨ψ, -, -, hψ⟩ := hΦ.exists_family
  obtain rfl : ψ 1 = Φ := hψ
  set G := ψ 1
  -- the crossings
  obtain ⟨comp, par, -, -, -, -, hbij, -, -⟩ := id hpres
  let eX : D.Crossing ≃ P.crossings := (Equiv.Set.univ _).symm.trans hbij.equiv
  have hX : Finite P.crossings := Finite.of_equiv _ eX
  have hsq : IsCompact square := isCompact_Icc.prod isCompact_Icc
  -- the ends of the bands lie in the discs, and the bands meet the discs in them only
  have harc : ∀ x, (fun q => lift q 0) '' smoothingArcs (φ x) (w x) ⊆ ⋃ k, range (Δ k) :=
    fun x => ((image_mono ((subset_iUnion (fun x => smoothingArcs (φ x) (w x)) x).trans
      subset_union_right)).trans hcirc.ge).trans (iUnion_mono fun k => image_subset_range _ _)
  have hend : ∀ x, ∀ p ∈ square, β x p ∈ ⋃ k, range (Δ k) ↔ |p.2| = 1 := by
    intro x p hp
    obtain ⟨-, -, hpos, h1, h2, -⟩ := hβ x
    refine ⟨fun h => ?_, fun h => ?_⟩
    · obtain ⟨k, z, hz⟩ := mem_iUnion.1 h
      obtain ⟨-, hle, hzero⟩ := hpos p hp
      have hge := (hΔz k z).1
      rw [hz] at hge
      exact hzero (by rcases hε with rfl | rfl <;> linarith)
    · refine harc x ?_
      rw [smoothingArcs, image_union, image_image, image_image, ← h1, ← h2]
      exact ((abs_eq zero_le_one).1 h).imp (fun h => ⟨p, ⟨hp.1, h⟩, rfl⟩)
        fun h => ⟨p, ⟨hp.1, h⟩, rfl⟩
  have hinj : ∀ x y, ∀ p ∈ square, ∀ q ∈ square, β x p = β y q → x = y ∧ p = q := by
    intro x y p hp q hq h
    obtain rfl : x = y := by_contra fun hne => Set.disjoint_left.1 (hwd hne)
      ((hβ x).2.2.1 p hp).1 (h ▸ ((hβ y).2.2.1 q hq).1)
    exact ⟨rfl, (hβ x).2.1 hp hq h⟩
  -- the link and the bands are connected
  have hLF : ∀ i, range (L' i) ⊆ G '' F := by
    rintro i _ ⟨t, rfl⟩
    rw [hL']
    have hmem : L i t ∈ L.carrier := mem_iUnion.2 ⟨i, mem_range_self t⟩
    exact mem_image_of_mem _ (mem_of_isSurfaceWithEdgeAt (he _ hmem) hmem)
  have hβF : ∀ x, β x '' square ⊆ G '' F := fun x =>
    hFeq ▸ (subset_iUnion (fun x => β x '' square) x).trans subset_union_right
  have hΔF : ∀ k, range (Δ k) ⊆ G '' F := fun k =>
    hFeq ▸ (subset_iUnion (fun k => range (Δ k)) k).trans subset_union_left
  have hβc : ∀ x, IsPreconnected (β x '' square) := fun x =>
    (isPreconnected_Icc.prod isPreconnected_Icc).image _ (hβ x).1
  have hLc : ∀ i, IsPreconnected (range (L' i)) := fun i =>
    isPreconnected_range (L'.contMDiff i).continuous
  have hbranch : ∀ (x : P.crossings) i s, P i s = (x : EuclideanSpace ℝ (Fin 2)) →
      L' i s ∈ β x '' square := by
    intro x i s h
    have hmem : L' i s ∈ L'.carrier ∩ vertProj ⁻¹' (φ x '' square) := by
      refine ⟨mem_iUnion.2 ⟨i, mem_range_self s⟩, (0, 0), by simp [square], ?_⟩
      rw [(hwin x).2.2.1, ← h]
      exact hproj.1 i s
    obtain ⟨-, -, -, -, -, h3⟩ := hβ x
    rw [← h3] at hmem
    obtain ⟨p, hp, hpe⟩ := hmem
    refine ⟨p, ⟨?_, hp.2⟩, hpe⟩
    rcases hp.1 with h | h <;> rw [h] <;> norm_num
  have hcomp : ∀ i j, ∃ T ⊆ G '' F, IsPreconnected T ∧ range (L' i) ⊆ T ∧ range (L' j) ⊆ T := by
    intro i j
    induction eqvGen_components_of_presents hD hpres i j with
    | refl a => exact ⟨_, hLF a, hLc a, subset_rfl, subset_rfl⟩
    | symm _ _ _ ih =>
      obtain ⟨T, h1, h2, h3, h4⟩ := ih
      exact ⟨T, h1, h2, h4, h3⟩
    | trans i j k _ _ ih₁ ih₂ =>
      obtain ⟨T, h1, h2, h3, h4⟩ := ih₁
      obtain ⟨T', h1', h2', h3', h4'⟩ := ih₂
      exact ⟨T ∪ T', union_subset h1 h1', h2.union _ (h4 (mem_range_self 0))
        (h3' (mem_range_self 0)) h2', h3.trans subset_union_left, h4'.trans subset_union_right⟩
    | rel i j h =>
      obtain ⟨s, t, hst⟩ := h
      by_cases hsame : SameParam i j s t
      · obtain rfl := hsame.1
        exact ⟨_, hLF i, hLc i, subset_rfl, subset_rfl⟩
      · let x : P.crossings := ⟨P i s, i, j, s, t, rfl, hst.symm, hsame⟩
        refine ⟨range (L' i) ∪ β x '' square ∪ range (L' j),
          union_subset (union_subset (hLF i) (hβF x)) (hLF j), ?_,
          subset_union_left.trans subset_union_left, subset_union_right⟩
        exact ((hLc i).union _ (mem_range_self s) (hbranch x i s rfl) (hβc x)).union _
          (Or.inr (hbranch x j t hst.symm)) (mem_range_self t) (hLc j)
  have hcL : ∀ p ∈ L'.carrier, ∃ T ⊆ G '' F, IsPreconnected T ∧ L' ⟨0, hn⟩ 0 ∈ T ∧ p ∈ T := by
    intro p hp
    obtain ⟨i, t, rfl⟩ := mem_iUnion.1 hp
    obtain ⟨T, h1, h2, h3, h4⟩ := hcomp ⟨0, hn⟩ i
    exact ⟨T, h1, h2, h3 (mem_range_self 0), h4 (mem_range_self t)⟩
  have hcβ : ∀ x, ∀ p ∈ β x '' square,
      ∃ T ⊆ G '' F, IsPreconnected T ∧ L' ⟨0, hn⟩ 0 ∈ T ∧ p ∈ T := by
    intro x p hp
    obtain ⟨i, -, s, -, hs', -⟩ := x.2
    obtain ⟨T, h1, h2, h3, h4⟩ := hcL (L' i s) (mem_iUnion.2 ⟨i, mem_range_self s⟩)
    exact ⟨T ∪ β x '' square, union_subset h1 (hβF x),
      h2.union _ h4 (hbranch x i s hs') (hβc x), Or.inl h3, Or.inr hp⟩
  -- so is the surface, since every disc meets the link or a band
  have hGF : IsPreconnected (G '' F) := by
    refine isPreconnected_of_forall (L' ⟨0, hn⟩ 0) fun p hp => ?_
    rcases hFeq.le hp with hp | hp
    · obtain ⟨k, hp⟩ := mem_iUnion.1 hp
      obtain ⟨T, h1, h2, h3, h4⟩ : ∃ T ⊆ G '' F, IsPreconnected T ∧ L' ⟨0, hn⟩ 0 ∈ T ∧
          Δ k ⟨1, by simp⟩ ∈ T := by
        have hz : Δ k ⟨1, by simp⟩ ∈ ⋃ l, Δ l '' {u | ‖(u : ℂ)‖ = 1} :=
          mem_iUnion.2 ⟨k, _, by simp, rfl⟩
        rw [hcirc] at hz
        obtain ⟨q, ⟨hq, hout⟩ | hq, hqz⟩ := hz
        · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hq
          refine hcL _ (mem_iUnion.2 ⟨j, s, ?_⟩)
          have h0 : L' j s 2 = 0 := hflat _ (mem_iUnion.2 ⟨j, mem_range_self s⟩) fun x hx =>
            hout (mem_iUnion.2 ⟨x, by rwa [hproj.1 j s]⟩)
          rw [← hqz]
          ext m
          fin_cases m <;> simp [lift, hproj.1 j s, vertProj, h0]
        · obtain ⟨x, hq⟩ := mem_iUnion.1 hq
          refine hcβ x _ ?_
          obtain ⟨-, -, -, h1, h2, -⟩ := hβ x
          have h := mem_image_of_mem (fun q => lift q 0) hq
          rw [smoothingArcs, image_union, image_image, image_image, ← h1, ← h2, ← image_union] at h
          refine hqz ▸ image_mono (union_subset ?_ ?_) h
          · exact prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num))
          · exact prod_mono subset_rfl (singleton_subset_iff.2 (by norm_num))
      have : PreconnectedSpace (Metric.closedBall (0 : ℂ) 1) :=
        isPreconnected_iff_preconnectedSpace.1 (convex_closedBall _ _).isPreconnected
      exact ⟨T ∪ range (Δ k), union_subset h1 (hΔF k), Or.inl h3, Or.inr hp,
        h2.union _ h4 (mem_range_self _) (isPreconnected_range (hΔ k).continuous)⟩
    · obtain ⟨x, hp⟩ := mem_iUnion.1 hp
      obtain ⟨T, h1, h2, h3, h4⟩ := hcβ x p hp
      exact ⟨T, h1, h3, h4, h2⟩
  have hFG : F = G.symm '' (G '' F) := by
    rw [image_image]
    simp
  have : CompactSpace (Metric.closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  have hdc : ∀ k, IsCompact (range (Δ k)) := fun k => isCompact_range (hΔ k).continuous
  have hcompact : IsCompact (G '' F) := by
    rw [hFeq]
    exact (isCompact_iUnion hdc).union
      (isCompact_iUnion fun x => hsq.image_of_continuousOn (hβ x).1)
  have hspan : IsOrientedSpan L F ν :=
    ⟨hFG ▸ hcompact.image G.symm.continuous,
      ⟨⟨_, (mem_of_isSurfaceWithEdgeAt (he _ (mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self 0⟩))
        (mem_iUnion.2 ⟨⟨0, hn⟩, mem_range_self 0⟩))⟩,
        hFG ▸ hGF.image _ G.symm.continuous.continuousOn⟩, hs, he, hν.continuous.continuousOn, hν1,
      fun γ u hγ hd => (hor γ u hγ hd).1⟩
  obtain ⟨g, hg⟩ := hspan.exists_isOfType_link
  -- the count of discs and bands
  have hball : ContractibleSpace (Metric.closedBall (0 : ℂ) 1) :=
    (convex_closedBall _ _).contractibleSpace ⟨0, by simp⟩
  have hχ := eulerCharacteristic_of_bands_subset (β := β) (fun k => (hdc k).isClosed)
    (fun k => (hΔ k).toHomeomorph.symm.contractibleSpace) hΔd (fun x => (hβ x).1) hinj hFeq hend
  have e : F ≃ₜ ↥(G '' F) := G.toHomeomorph.image F
  rw [← eulerCharacteristic_eq_of_homeomorph e, hg.eulerCharacteristic_eq_of_compact.2,
    ← Nat.card_congr eX, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, PD.card_circle,
    Fintype.card_fin] at hχ
  refine ⟨g, ⟨⟨ν, ⟨g, hg⟩, hs, he, hν, hν1, hor⟩, hg⟩, ?_⟩
  rw [PD.numSeifertCircles]
  omega

end StandardForms.AlexanderBreadth
