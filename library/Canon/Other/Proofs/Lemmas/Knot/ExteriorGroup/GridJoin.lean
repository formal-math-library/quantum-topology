import Canon.Other.Proofs.Lemmas.Braid.CodeSoundness
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.AnnularWord
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Flattening
import Canon.Other.Proofs.Lemmas.Floer.Grid.Cromwell.Tilt
import Canon.Other.Proofs.Lemmas.Knot.GridJoin.Radial
import Canon.Other.Proofs.Lemmas.Knot.GridJoin.Straightening
import Canon.Other.Proofs.Lemmas.Knot.MirrorSurface
import Canon.Other.Proofs.Lemmas.Knot.SphereThree
import Canon.Other.Proofs.Lemmas.Knot.TorusKnotGroup
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.PolygonJoin

/-!
# The complement of a grid link in the join of two cycles

A grid diagram with `n` columns is an arc presentation in the join of two circles: columns are
vertices of one circle, rows of the other, and a marking is the straight arc between them. With one
vertex more on each circle the complement of the link is that of these arcs in the join of two
cycles of `n + 1` vertices, a complex of `(n + 1)²` facets.

## Main definitions

* `Canon.GridDiagram.joinEdges`

## Main results

* `Canon.GridDiagram.nonempty_homeomorph_compl_link`
* `Canon.GridDiagram.nonempty_homeomorph_compl_of_represents`
-/

noncomputable section

open Set Canon.FacetComplex

namespace Canon.GridDiagram

variable {n : ℕ} (G : GridDiagram n)

/-- The arcs of a grid diagram in the join of two cycles: for each column the masks of the edges
to the rows of its two markings. -/
def joinEdges : List ℕ :=
  (List.finRange n).flatMap fun i : Fin n =>
    [maskOf [(i : ℕ), n + 1 + G.X i], maskOf [(i : ℕ), n + 1 + G.O i]]

include G in
/-- A grid diagram has two columns at least. -/
theorem two_le_card : 2 ≤ n := by
  by_contra h
  exact G.O_ne_X ⟨0, G.pos⟩ (Fin.ext (by omega))

/-- The points of the arcs are those of the markings. -/
theorem mem_realization_joinEdges {x : ℕ → ℝ} :
    x ∈ realization (2 * (n + 1)) G.joinEdges ↔ ∃ (i j : Fin n) (s : ℝ),
      (j = G.X i ∨ j = G.O i) ∧ s ∈ Icc (0 : ℝ) 1 ∧ x = edgePoint i (n + 1 + j) s := by
  have hedge : ∀ i j : Fin n, x ∈ cell (2 * (n + 1)) (maskOf [(i : ℕ), n + 1 + j]) ↔
      ∃ s ∈ Icc (0 : ℝ) 1, x = edgePoint i (n + 1 + j) s := fun i j =>
    mem_cell_edge (by omega) (by omega) (by omega)
  constructor
  · rintro ⟨t, ht, hx⟩
    simp only [joinEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false] at ht
    obtain ⟨i, rfl | rfl⟩ := ht
    · obtain ⟨s, hs, h⟩ := (hedge _ _).1 hx
      exact ⟨i, _, s, .inl rfl, hs, h⟩
    · obtain ⟨s, hs, h⟩ := (hedge _ _).1 hx
      exact ⟨i, _, s, .inr rfl, hs, h⟩
  · rintro ⟨i, j, s, hj, hs, h⟩
    refine ⟨_, ?_, (hedge i j).2 ⟨s, hs, h⟩⟩
    simp only [joinEdges, List.mem_flatMap, List.mem_finRange, true_and, List.mem_cons,
      List.not_mem_nil, or_false]
    exact hj.elim (fun h => ⟨i, .inl (h ▸ rfl)⟩) fun h => ⟨i, .inr (h ▸ rfl)⟩

/-- The edge from a column to a row lies in the join. -/
theorem edgePoint_mem_joinFacets (i j : Fin n) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    edgePoint i (n + 1 + j) s ∈ realization (2 * (n + 1)) (joinFacets n) := by
  obtain ⟨h0, hz, h1⟩ := (mem_cell_edge (N := 2 * (n + 1)) (a := (i : ℕ)) (b := n + 1 + j)
    (by omega) (by omega) (by omega)).2 ⟨s, hs, rfl⟩
  refine ⟨maskOf [(i : ℕ), ((i : ℕ) + 1) % (n + 1), n + 1 + j, n + 1 + ((j : ℕ) + 1) % (n + 1)],
    ?_, h0, fun k hk => hz k fun h => hk ⟨h.1, testBit_maskOf.2 ?_⟩, h1⟩
  · simp only [joinFacets, List.mem_flatMap, List.mem_map, List.mem_range]
    exact ⟨i, by omega, j, by omega, rfl⟩
  · have := testBit_maskOf.1 h.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this ⊢
    tauto

/-- An arc of the join seen in `ℝ⁴` is a marking in the plane at height `-1`. -/
theorem joinPoint_edgePoint (i j : Fin n) (s : ℝ) :
    joinPoint n (edgePoint i (n + 1 + j) s) =
      !₂[markPoint i j s 0, markPoint i j s 1, markPoint i j s 2, -1] := by
  have hA : polygonPoint n (edgePoint i (n + 1 + j) s) = ((i : ℕ) * (1 - s), 1 - s) := by
    have h : ∀ k ≤ n, edgePoint i (n + 1 + j) s k =
        if k = (i : ℕ) then 1 - s else 0 := fun k hk => by
      simp [edgePoint, show k ≠ n + 1 + j by omega]
    rw [polygonPoint_congr h]
    simp [polygonPoint, i.isLt, i.isLt.ne']
  have hB : polygonPoint n (fun k => edgePoint i (n + 1 + j) s (n + 1 + k)) = ((j : ℕ) * s, s) := by
    have h : ∀ k ≤ n, edgePoint i (n + 1 + j) s (n + 1 + k) = if k = (j : ℕ) then s else 0 :=
      fun k _ => by simp [edgePoint, show n + 1 + k ≠ (i : ℕ) by omega]
    rw [polygonPoint_congr h]
    simp [polygonPoint, j.isLt, j.isLt.ne']
  ext k
  fin_cases k <;> simp [joinPoint, hA, hB, markPoint] <;> ring

/-- **The complement of a grid link** is the join of two cycles less the arcs of the markings. -/
theorem nonempty_homeomorph_compl_link :
    Nonempty (↥(G.link.sphereImage)ᶜ ≃ₜ ↥(realization (2 * (n + 1)) (joinFacets n) \
      realization (2 * (n + 1)) G.joinEdges)) := by
  obtain ⟨Ω, hΩ⟩ := SphereThree.exists_homeomorph_extend G.straightening
  obtain ⟨Pr, hPr⟩ := SphereThree.exists_homeomorph_radialProjection (2 * (n : ℝ) + 1)
    (by positivity)
  obtain ⟨e, he⟩ := exists_homeomorph_joinFacets G.two_le_card
  set Φ := (Ω.trans Pr).trans e
  have hmark : ∀ (i j : Fin n) (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1),
      (e (Pr (toSphereThree (markPoint i j s))) : ℕ → ℝ) = edgePoint i (n + 1 + j) s := by
    intro i j s hs
    have hnorm : ‖markPoint i j s‖ ≤ 2 * (n : ℝ) + 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_le_left (by positivity), Fin.sum_univ_three]
      simp [markPoint, abs_of_nonneg (sub_nonneg.2 hs.2), abs_of_nonneg hs.1]
      have hi : (i : ℝ) ≤ n := by exact_mod_cast i.isLt.le
      have hj : (j : ℝ) ≤ n := by exact_mod_cast j.isLt.le
      nlinarith [mul_le_mul (show 1 - s ≤ 1 by linarith [hs.1]) hi (by positivity) zero_le_one,
        mul_le_mul hs.2 hj (by positivity) zero_le_one,
        mul_nonneg (sub_nonneg.2 hs.2) (i : ℕ).cast_nonneg (α := ℝ),
        mul_nonneg hs.1 (j : ℕ).cast_nonneg (α := ℝ), hs.1, hs.2]
    exact congrArg Subtype.val (he _ ⟨_, edgePoint_mem_joinFacets i j hs⟩
      (√(1 + ‖markPoint i j s‖ ^ 2)) (Real.sqrt_pos.2 (by positivity)) (by
        rw [joinPoint_edgePoint, hPr _ hnorm,
          smul_inv_smul₀ (Real.sqrt_pos.2 (by positivity)).ne']))
  have hΦ : ∀ p, Φ (toSphereThree p) = e (Pr (toSphereThree (G.straightening p))) := fun p => by
    simp [Φ, hΩ]
  have key : ∀ v, v ∈ G.link.sphereImage ↔
      (Φ v : ℕ → ℝ) ∈ realization (2 * (n + 1)) G.joinEdges := by
    intro v
    constructor
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨i, j, s, hj, hs, h⟩ := G.straightening_image_link ▸
        mem_image_of_mem G.straightening hp
      exact G.mem_realization_joinEdges.2 ⟨i, j, s, hj, hs, by rw [hΦ, h, hmark i j s hs]⟩
    · intro h
      obtain ⟨i, j, s, hj, hs, h⟩ := G.mem_realization_joinEdges.1 h
      obtain ⟨p, hp, hpq⟩ : markPoint i j s ∈ G.straightening '' G.link.image :=
        G.straightening_image_link ▸ ⟨i, j, s, hj, hs, rfl⟩
      exact ⟨p, hp, Φ.injective (Subtype.ext (by rw [hΦ, hpq, hmark i j s hs, h]))⟩
  have hc : ∀ v, v ∈ (G.link.sphereImage)ᶜ ↔ Φ v ∈
      {x : realization (2 * (n + 1)) (joinFacets n) |
        (x : ℕ → ℝ) ∉ realization (2 * (n + 1)) G.joinEdges} := fun v => not_congr (key v)
  refine ⟨(Φ.subtype hc).trans ?_⟩
  exact {
    toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
    invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl
    continuous_toFun := by fun_prop
    continuous_invFun := by fun_prop }

/-- The complement of every link which a diagram Reidemeister equivalent to the closed word of a
grid diagram represents is the complement of the arcs of the grid diagram. -/
theorem nonempty_homeomorph_compl_of_represents {D : LinkDiagram}
    (hD : G.closureWord.closureDiagram.ReidemeisterEquiv D) {L : Link} (h : D.Represents L) :
    Nonempty (↥(L.sphereImage)ᶜ ≃ₜ ↥(realization (2 * (n + 1)) (joinFacets n) \
      realization (2 * (n + 1)) G.joinEdges)) := by
  obtain ⟨κ, hκ⟩ := exists_isSmallTilt
  obtain ⟨B, e, hB, hiso⟩ := G.exists_link_annularCurve (L := G.link)
    (e := Fintype.equivFin G.Component)
    ⟨.refl, fun _ => .id, fun c t => by
      change _ = G.componentCurve _ t
      exact (congrArg (G.componentCurve · t) (Equiv.symm_apply_apply _ c)).symm⟩ hκ
  obtain ⟨f, -, hf⟩ := (hiso.trans (hD.isIsotopic_of_represents
    (G.represents_closureWord hB hκ) h)).symm.areAmbientIsotopic_sphereImage
  obtain ⟨g⟩ := nonempty_compl_homeomorph_of_image f hf
  exact G.nonempty_homeomorph_compl_link.map g.trans

/-- The same for the reverse and the mirror images. -/
theorem nonempty_homeomorph_compl_of_represents_or {D : LinkDiagram}
    (hD : G.closureWord.closureDiagram.ReidemeisterEquiv D) {K L : Link}
    (hL : L = K ∨ L = K.reverse ∨ L = K.mirror ∨ L = K.reverse.mirror) (h : D.Represents L) :
    Nonempty (↥(K.sphereImage)ᶜ ≃ₜ ↥(realization (2 * (n + 1)) (joinFacets n) \
      realization (2 * (n + 1)) G.joinEdges)) := by
  obtain ⟨g⟩ := G.nonempty_homeomorph_compl_of_represents hD h
  obtain ⟨f⟩ : Nonempty (↥(K.sphereImage)ᶜ ≃ₜ ↥(L.sphereImage)ᶜ) := by
    have hr : K.reverse.sphereImage = K.sphereImage := K.sphereImage_reverseComponents _
    rcases hL with rfl | rfl | rfl | rfl
    · exact ⟨.refl _⟩
    · rw [hr]; exact ⟨.refl _⟩
    · exact nonempty_compl_homeomorph_of_image sphereFlip K.sphereImage_mirror.symm
    · exact nonempty_compl_homeomorph_of_image sphereFlip
        (by rw [Link.sphereImage_mirror, hr])
  exact ⟨f.trans g⟩

end Canon.GridDiagram

end
