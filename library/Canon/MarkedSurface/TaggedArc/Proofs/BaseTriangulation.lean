/-
A smooth ideal triangulation of every bordered surface with marked points.
-/
import Canon.Bridge.Proofs.Surface.IdealTriangulationExceptional
import Canon.Lemmas.Surface.IdealRealization.SmoothExists
import Canon.Lemmas.Surface.PuncturedComplement
import Canon.Lemmas.Surface.StandardCup
import Canon.Topology.Surface.MarkedSurface.Bordered

/-!
# A base triangulation of a bordered surface with marked points

Every smooth bordered surface with marked points `(S, M)` in the sense of Fomin, Shapiro and
Thurston has an ideal triangulation of `S` without `M` which is smooth and compatible with the
orientation.  It is the triangulation from which flips start.

For a surface without boundary the complement of `M` is a punctured surface of negative Euler
characteristic, and the classification of punctured surfaces applies.  For a surface with
boundary one point of `M` is kept on every boundary circle together with all punctures, and the
other marked points are removed by subdividing triangles; this fails only for a disc without
punctures, which is the closed half-plane without boundary points, triangulated as a polygon.

## Main results

* `MarkedSurface.exists_idealTriangulation_isSmooth_of_boundary_eq_empty`: the closed case.
* `MarkedSurface.exists_idealTriangulation_isSmooth_of_boundary_nonempty`: the case with boundary.
* `MarkedSurface.IsBordered.exists_idealTriangulation_isSmooth`: the statement.
-/

open scoped Manifold ContDiff
open Set TopologicalSpace Topology Module Surface

universe u

noncomputable section

namespace MarkedSurface

variable {S : Type u} [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]

/-- A smooth oriented surface of type `(g, 0, n)` of negative Euler characteristic, in any
universe, has a smooth ideal triangulation. -/
theorem exists_idealTriangulation_isSmooth_of_isOfType {X : Type u} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 2) X] [IsManifold (𝓡∂ 2) ∞ X]
    (o : Manifold.Orientation (𝓡∂ 2) X) {g n : ℕ} (hX : IsOfType X g 0 n) (hn : 0 < n)
    (h : 2 < 2 * g + n) :
    ∃ (F E : Type) (lam : IdealTriangulation X F E), lam.IsSmooth (𝓡∂ 2) o := by
  obtain ⟨F, E, hF, hE, side, hs, hsurj, hnb, hconn, hcusp, hcardF, -, hχ⟩ :=
    IdealRealization.exists_modelPattern g n hn h
  have : Fact (SideLeTwo side) := ⟨hs⟩
  have : Nonempty F := Fintype.card_pos_iff.1 (by omega)
  have hb : ∀ f k, ¬ IdealRealization.IsBoundarySide side f k := by
    intro f k hfk
    obtain ⟨q, hq, hqs⟩ := hnb (f, k)
    exact hq (hfk q hqs)
  obtain ⟨K, _, _, _, oK, P, j, _, _, hbd, hP, hj, hr, hPcard⟩ :=
    IdealRealization.exists_isOpenEmbedding_compl (side := side) hb
  obtain ⟨γ, hR⟩ := exists_isOfType_of_isOpenEmbedding_compl oK hbd hP hj hr
  rw [hPcard, hcusp] at hR
  obtain rfl : g = γ := hX.genus_eq_of_punctured hR (by
    rw [hX.eulerCharacteristic_eq_of_punctured, hχ])
  obtain ⟨Φ, hΦ⟩ := exists_diffeomorph_of_isOfType_punctured
    (IdealRealization.orientation (side := side)) o hR hX
  exact ⟨F, E,
    (IdealTriangulation.ofSideEquiv side (Equiv.refl F) inferInstance hsurj hs).congr
      Φ.toHomeomorph,
    (IdealTriangulation.isSmooth_ofSideEquiv (ε := Equiv.refl F) inferInstance
      hsurj).congr_diffeomorph Φ hΦ⟩

/-- A compact connected smooth oriented surface without boundary, minus a non-empty finite set
which is not one, two or three points of a sphere, has a smooth ideal triangulation. -/
theorem exists_idealTriangulation_isSmooth_of_boundary_eq_empty
    (o : Manifold.Orientation (𝓡∂ 2) S) (hbd : (𝓡∂ 2).boundary S = ∅) {P : Set S} (hfin : P.Finite)
    (hne : P.Nonempty)
    (hsphere : Nonempty (S ≃ₜ Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) → 3 < P.ncard)
    (U : Opens S) (hU : (U : Set S) = Pᶜ) :
    ∃ (F E : Type) (lam : IdealTriangulation U F E),
      lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U) := by
  obtain ⟨x⟩ : Nonempty S := inferInstance
  obtain ⟨g, hg⟩ := exists_isOfType_connectedComponent_of_boundary_eq_empty o hbd x
  have hS : IsOfType S g 0 0 :=
    hg.of_homeomorph ((Homeomorph.setCongr (PreconnectedSpace.connectedComponent_eq_univ x)).trans
      (Homeomorph.Set.univ S))
  have hUtype : IsOfType U g 0 P.ncard :=
    (hS.compl_of_closed hfin).of_homeomorph (Homeomorph.setCongr hU.symm)
  have hn : 0 < P.ncard := (Set.ncard_pos hfin).2 hne
  refine exists_idealTriangulation_isSmooth_of_isOfType (o.restrictOpens U) hUtype hn ?_
  rcases Nat.eq_zero_or_pos g with rfl | hg0
  · obtain ⟨D, Q, hD, -, -, hQ, ⟨e⟩⟩ := hS
    have hset : ((⋃ j : Fin 0, D j '' Metric.ball 0 1) ∪ (Q : Set (standard 0)))ᶜ = Set.univ := by
      rw [Finset.card_eq_zero.1 hQ]
      simp
    have hstd : standard 0 = Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := by
      ext q
      simp only [standard, Finset.univ_eq_empty, Finset.prod_empty, mul_one, mem_ofPred_eq,
        mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three,
        Real.norm_eq_abs, sq_abs]
      constructor <;> intro h <;> linarith
    have := hsphere ⟨e.trans ((Homeomorph.setCongr hset).trans
      ((Homeomorph.Set.univ (standard 0)).trans (Homeomorph.setCongr hstd)))⟩
    omega
  · omega

/-- A compact connected smooth oriented surface with boundary, minus a finite set which meets
every boundary circle and is not, in a disc, one or two boundary points without interior points,
has a smooth ideal triangulation. -/
theorem exists_idealTriangulation_isSmooth_of_boundary_nonempty
    (o : Manifold.Orientation (𝓡∂ 2) S) (hbd : ((𝓡∂ 2).boundary S).Nonempty) {P : Set S}
    (hfin : P.Finite)
    (hP : ∀ y ∈ (𝓡∂ 2).boundary S,
      (connectedComponentIn ((𝓡∂ 2).boundary S) y ∩ P).Nonempty)
    (hdisc : Nonempty (S ≃ₜ Metric.closedBall (0 : ℂ) 1) → P ∩ (𝓡∂ 2).interior S = ∅ →
      3 ≤ P.ncard)
    (U : Opens S) (hU : (U : Set S) = Pᶜ) :
    ∃ (F E : Type) (lam : IdealTriangulation U F E),
      lam.IsSmooth (𝓡∂ 2) (o.restrictOpens U) := by
  obtain ⟨B, hBP, hPB, hB⟩ := exists_marked_subset hP
  have hBfin := hfin.subset hBP
  by_cases htype : IsOfType ↥((𝓡∂ 2).interior S \ P) 0 0 1
  · have htypeB : IsOfType ↥((𝓡∂ 2).interior S \ B) 0 0 1 := by
      rwa [interior_diff_eq_of_subset hBP hPB]
    let w : Orientation ℝ (EuclideanSpace ℝ (Fin 2))
        (Fin (finrank ℝ (EuclideanSpace ℝ (Fin 2)))) :=
      ((finBasis ℝ (EuclideanSpace ℝ (Fin 2)))).orientation
    let oH := Manifold.Orientation.ofModel (𝓡∂ 2) w
    obtain ⟨Z, V, Φ, hZ, hZb, hZc, hV, hΦ⟩ :=
      exists_diffeomorph_halfPlane_compl o oH hfin hbd hP htype U hU
    obtain ⟨g, hg⟩ := exists_isOfType_interior_diff_of_marked o hBfin hB
    have hB1 : B.ncard = 1 := by
      have h1 := hg.eulerCharacteristic_eq_of_punctured
      rw [htypeB.eulerCharacteristic_eq_of_punctured, hg.genus_unique htypeB] at h1
      push_cast at h1
      omega
    obtain ⟨b, rfl⟩ := Set.ncard_eq_one.1 hB1
    have hbb : b ∈ (𝓡∂ 2).boundary S := by
      obtain ⟨y, hy⟩ := hbd
      obtain ⟨x, ⟨hxy, rfl⟩, -⟩ := hB y hy
      exact connectedComponentIn_subset _ _ hxy
    have hbi : b ∉ (𝓡∂ 2).interior S :=
      ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint b).1 hbb
    -- the surface is a disc
    obtain ⟨oB, p, W, e, hW, hp, hpre, -⟩ := exists_diffeomorph_halfPlane_closedBall oH
    have hpi : p ∉ (𝓡∂ 2).interior (Manifold.ClosedBall 2) :=
      ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint p).1 hp
    have : ConnectedSpace (Manifold.ClosedBall 2) :=
      isConnected_iff_connectedSpace.1 ((convex_closedBall _ _).isConnected
        ⟨0, Metric.mem_closedBall_self zero_le_one⟩)
    have : CompactSpace (Manifold.ClosedBall 2) :=
      isCompact_iff_compactSpace.1 (isCompact_closedBall 0 1)
    obtain ⟨ψ⟩ := nonempty_homeomorph_interior_of_diffeomorph_opens e hW
    obtain ⟨Ψ, -, -⟩ := exists_diffeomorph_image_eq_of_marked o oB (finite_singleton b)
      (finite_singleton p) hB
      (fun y hy => ⟨p, ⟨by rw [hpre.connectedComponentIn hy]; exact hp, rfl⟩, fun x hx => hx.2⟩)
      (by rw [singleton_inter_eq_empty.2 hbi, singleton_inter_eq_empty.2 hpi, ncard_empty,
        ncard_empty])
      (nonempty_homeomorph_of_isOfType htypeB (isOfType_interior_halfPlane.of_homeomorph ψ))
    have hplane : Manifold.ClosedBall 2 ≃ₜ Metric.closedBall (0 : ℂ) 1 :=
      (Complex.orthonormalBasisOneI.repr.symm.toHomeomorph).subtype fun x => by
        simp only [mem_closedBall_zero_iff]
        rw [LinearIsometryEquiv.coe_toHomeomorph, LinearIsometryEquiv.norm_map]
    have hint : P ∩ (𝓡∂ 2).interior S = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx => hbi ((hPB hx : x = b) ▸ hx.2)
    have h3 := hdisc ⟨Ψ.toHomeomorph.trans hplane⟩ hint
    obtain ⟨F, E, lam, hlam⟩ := exists_idealTriangulation_isSmooth_halfPlane_compl w hZ hZb
      (by omega) V hV
    exact ⟨F, E, lam.congr Φ.symm.toHomeomorph, hlam.congr_diffeomorph Φ.symm
      (hΦ.of_inverse Φ.apply_symm_apply (Φ.contMDiff.mdifferentiable (by simp))
        (Φ.symm.contMDiff.mdifferentiable (by simp)))⟩
  · exact exists_idealTriangulation_isSmooth_compl_of_marked_subset o hfin hbd hBP hPB hB
      (by rwa [interior_diff_eq_of_subset hBP hPB]) U hU

/-- The complement of the marked points, as an open subset of the surface. -/
def unmarked (M : Finset S) : Opens S :=
  ⟨(↑M)ᶜ, M.finite_toSet.isClosed.isOpen_compl⟩

/-- **A base triangulation.**  Every smooth bordered surface with marked points, in the sense of
Fomin, Shapiro and Thurston, has an ideal triangulation of the complement of the marked points
which is smooth and compatible with the orientation. -/
theorem IsBordered.exists_idealTriangulation_isSmooth
    [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (h : IsBordered o M) :
    ∃ (F E : Type) (lam : IdealTriangulation (unmarked M) F E),
      lam.IsSmooth (𝓡∂ 2) (o.restrictOpens (unmarked M)) := by
  rcases ((𝓡∂ 2).boundary S).eq_empty_or_nonempty with hbd | hbd
  · refine exists_idealTriangulation_isSmooth_of_boundary_eq_empty o hbd M.finite_toSet
      (by simpa using h.nonempty) (fun hs => ?_) (unmarked M) rfl
    have h1 := h.card_notMem_of_sphere hs
    have h2 := Finset.card_pos.2 h.nonempty
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at h1
    rw [Set.ncard_coe_finset]
    omega
  · refine exists_idealTriangulation_isSmooth_of_boundary_nonempty o hbd M.finite_toSet
      (fun y hy => ?_) (fun hd hint => ?_) (unmarked M) rfl
    · obtain ⟨p, hp, hpc⟩ := h.exists_mem_connectedComponentIn y hy
      exact ⟨p, hpc, hp⟩
    · have hsub : (M : Set S) ∩ (𝓡∂ 2).boundary S = M := by
        refine inter_eq_left.2 fun x hx => ?_
        by_contra hxb
        have h1 : x ∈ (M : Set S) ∩ (𝓡∂ 2).interior S := ⟨hx, by
          rw [← ModelWithCorners.compl_boundary]
          exact hxb⟩
        rw [hint] at h1
        exact h1
      have h2 := Finset.card_pos.2 h.nonempty
      rw [Set.ncard_coe_finset]
      by_contra hlt
      rcases (show M.card = 1 ∨ M.card = 2 by omega) with h1 | h1
      · have h3 := h.one_lt_ncard_of_monogon hd (by rw [hsub, Set.ncard_coe_finset, h1])
        rw [hint, Set.ncard_empty] at h3
        omega
      · exact h.ncard_ne_zero_of_digon hd (by rw [hsub, Set.ncard_coe_finset, h1])
          (by rw [hint, Set.ncard_empty])

end MarkedSurface
