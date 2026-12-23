/-
A loop of the open rim that dies in the manifold makes the rim test succeed in the tower.
-/
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.SheetClass
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.ListRim

/-!
# The rim test finds compressions

Without involutions in the fundamental group a closed curve off marked lines of the boundary that
is null-homotopic in the manifold and not in the boundary gives a disc that the rim test finds, in
the list or in one of its double covers.

## Main results

* `NormalSurfaces.Haken.listRimTest_of_hasOddRim`.
* `NormalSurfaces.Haken.isPassingRim_eq_false_of_loop`.
-/

open Set Topology Canon Canon.TriangleSurface Manifold3

namespace NormalSurfaces.Haken

variable {d : ℕ × List (List ℕ)} {z : List (ℕ × ℕ)}

/-- A disc with odd rim off marked lines passes the rim test when there is no involution. -/
theorem listRimTest_of_hasOddRim (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1)
    (hz : Subtype.val ⁻¹' avoidedLines (d.1 + 1) z ⊆ manifoldBoundary 3 (tetrahedraSpace d))
    (h : HasOddRim (tetrahedraSpace d) (avoidedLines (d.1 + 1) z)) : listRimTest d z = true := by
  obtain ⟨w, hw, hP⟩ := exists_oddPattern_listTriangulation_off hX.1 hz h
  exact listRimTest_of_oddPattern hd hX (fun x g hg χ => by rw [hno x g hg, map_one]) hw hP

open scoped Classical in
/-- **A closed curve off the marked lines that dies in the manifold and not in the boundary fails
the rim test** when the fundamental group has no involution. -/
theorem isPassingRim_eq_false_of_loop (hd : IsTetrahedronList d)
    (hX : IsOrientableManifold 3 (tetrahedraSpace d)) [ConnectedSpace (tetrahedraSpace d)]
    (hno : ∀ (x : tetrahedraSpace d) (g : FundamentalGroup (tetrahedraSpace d) x),
      g * g = 1 → g = 1)
    (hz : Subtype.val ⁻¹' avoidedLines (d.1 + 1) z ⊆ manifoldBoundary 3 (tetrahedraSpace d))
    {γ : C(Circle, manifoldBoundary 3 (tetrahedraSpace d))}
    (hγz : ∀ t, ((γ t).1 : Fin (d.1 + 1) → ℝ) ∉ avoidedLines (d.1 + 1) z)
    (hγ : ¬ γ.Nullhomotopic)
    (hnull : ((⟨Subtype.val, continuous_subtype_val⟩ :
      C(manifoldBoundary 3 (tetrahedraSpace d), tetrahedraSpace d)).comp γ).Nullhomotopic) :
    isPassingRim d z = false := by
  suffices ∃ q ∈ markedTowerList d z, listRimTest q.1 q.2 = true by
    obtain ⟨q, hq, ht⟩ := this
    simp only [isPassingRim, Bool.not_eq_false', List.any_eq_true]
    exact ⟨q, hq, ht⟩
  rcases exists_hasOddRim_or_class_off hd hX hγz hγ hnull with h | ⟨c, hc, hne, hall⟩
  · exact ⟨(d, z), mem_markedTowerList.2 (Or.inl rfl), listRimTest_of_hasOddRim hd hX hno hz h⟩
  have := hX.1.locallyPathConnectedSpace
  have : PathConnectedSpace (tetrahedraSpace d) := pathConnectedSpace_iff_connectedSpace.2 ‹_›
  obtain ⟨x⟩ := (inferInstance : Nonempty (tetrahedraSpace d))
  obtain ⟨s₀, hs₀, hbit⟩ := exists_bitVector_eq hd hc
  have hs₀' := (List.mem_filter.1 hs₀).2
  have hon : ∀ t ∈ boundaryTriangles (topFaces (finite_faces_spanComplex (F := memberSets d)) 3),
      ∀ a ∈ t, ∀ b ∈ t, bitVector d s₀ a b = c a b := fun t ht a ha b hb =>
    have htV := subset_unitVertices t ((mem_boundaryTriangles_topFaces _).1 ht).1
    hbit a (htV ha) b (htV hb)
  have hagree : ∀ γ : Path x x, (∀ t, γ t ∈ (univ : Set (tetrahedraSpace d))) →
      sheetHom hs₀' x (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk γ)) =
        (sheetTransport hs₀').toFun γ := fun γ _ => sheetHom_mk hs₀' γ
  have hU := pathConnectedSpace_iff_univ.1 ‹PathConnectedSpace (tetrahedraSpace d)›
  obtain ⟨s, hs, hconn, hcov, hclass⟩ := exists_cover_of_hom hd
    (ne_one_of_class hd hX.1 hs₀' hon hne hU (mem_univ x) (subset_univ _) hagree)
  obtain ⟨φ, hφ⟩ := hclass hs₀' hX.1 hU (mem_univ x) (subset_univ _) hagree
  have hs' := (List.mem_filter.1 hs).2
  refine ⟨_, mem_markedTowerList.2 (Or.inr ⟨s, hs, Or.inl rfl⟩), listRimTest_of_hasOddRim
    (isTetrahedronList_coverList hd s) (isOrientableManifold_coverList hd hs' hX)
    (fun y g hg => ?_) (fun y hy => ?_) (hall s hs' ⟨φ, fun t ht a ha b hb =>
      (hφ t ht a ha b hb).trans (by rw [hon t ht a ha b hb])⟩)⟩
  · obtain ⟨F, hF, -⟩ := hcov y
    exact hF (((hno x (F g) (by rw [← map_mul, hg, map_one]))).trans (map_one F).symm)
  · obtain ⟨p, hp, -, hlines⟩ := exists_isCoveringMap_openRim (z := z) hd hs'
    rw [manifoldBoundary_eq_preimage (n := 3) hp]
    exact hz ((hlines y).1 hy)

end NormalSurfaces.Haken
