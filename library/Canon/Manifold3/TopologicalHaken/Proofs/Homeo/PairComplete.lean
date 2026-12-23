/-
Piecewise linearly homeomorphic patterned 3-manifolds have certificates of this.
-/
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete
import Canon.Manifold3.TopologicalHaken.Proofs.Homeo.PairTest

/-!
# Completeness of the test of homeomorphisms of patterned spaces

A piecewise affine bijection of two listed 3-manifolds is linear on a pair of subdivisions.  When
it carries one pattern onto another, so does the correspondence of their vertices moved to
rational points, as these have the supports of the vertices.

## Main results

* `NormalSurfaces.Haken.exists_pairTest_eq_true`: the certificate.
-/

open Set Geometry Canon Manifold3 AbstractSimplicialComplex NormalSurface

namespace NormalSurfaces.Haken

/-- Some face of a pattern holds four rational points exactly when the pattern holds the centre of
four points with the same supports. -/
theorem any_liesIn_iff_midpoint_mem {n : ℕ} {P : List (List ℕ)} {w : ℕ → Fin (n + 1) → ℝ}
    {i j k o : ℕ} (hT : ∀ u ∈ [i, j, k, o], 0 < totalNat P u)
    (hw : ∀ u ∈ [i, j, k, o], w u ∈ stdSimplex ℝ (Fin (n + 1)))
    (hsupp : ∀ u ∈ [i, j, k, o], ∀ v, PLEncoding.point n P u v = 0 ↔ w u v = 0)
    (Γ : List (List ℕ)) :
    (Γ.any fun e => liesIn n P e [i, j, k, o]) = true ↔
      midpoint ℝ (midpoint ℝ (w i) (w j)) (midpoint ℝ (w k) (w o)) ∈ tetrahedraSpace (n, Γ) := by
  have hz : ∀ u ∈ [i, j, k, o], ∀ v : Fin (n + 1), entryNat P u v = 0 ↔ w u v = 0 := fun u hu v => by
    rw [← hsupp u hu v, show PLEncoding.point n P u v = (entryNat P u v : ℝ) / totalNat P u from rfl,
      div_eq_zero_iff, Nat.cast_eq_zero, or_iff_left (Nat.cast_pos.2 (hT u hu)).ne']
  have hmem : midpoint ℝ (midpoint ℝ (w i) (w j)) (midpoint ℝ (w k) (w o)) ∈
      stdSimplex ℝ (Fin (n + 1)) :=
    (convex_stdSimplex ℝ _).midpoint_mem
      ((convex_stdSimplex ℝ _).midpoint_mem (hw i (by simp)) (hw j (by simp)))
      ((convex_stdSimplex ℝ _).midpoint_mem (hw k (by simp)) (hw o (by simp)))
  rw [mem_tetrahedraSpace_list, List.any_eq_true]
  simp only [hmem, true_and, liesIn, List.all_eq_true, allBelow_iff, Bool.or_eq_true,
    decide_eq_true_iff, List.idxOf_lt_length_iff]
  refine exists_congr fun e => and_congr_right fun _ => ⟨fun h v hv => ?_, fun h u hu v hv => ?_⟩
  · by_contra hve
    have h' : ∀ u ∈ [i, j, k, o], w u v = 0 := fun u hu =>
      (hz u hu v).1 ((h u hu v v.isLt).resolve_left hve)
    simp [midpoint_eq_smul_add, h' i (by simp), h' j (by simp), h' k (by simp), h' o (by simp)]
      at hv
  · refine or_iff_not_imp_left.2 fun hve => (hz u hu ⟨v, hv⟩).2 ?_
    have h0 := not_imp_comm.1 (h ⟨v, hv⟩) hve
    simp only [midpoint_eq_smul_add, invOf_eq_inv, Pi.smul_apply, Pi.add_apply, smul_eq_mul] at h0
    have hi := (hw i (by simp)).1 ⟨v, hv⟩
    have hj := (hw j (by simp)).1 ⟨v, hv⟩
    have hk := (hw k (by simp)).1 ⟨v, hv⟩
    have ho := (hw o (by simp)).1 ⟨v, hv⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
    rcases hu with rfl | rfl | rfl | rfl <;> linarith

/-- **A piecewise affine bijection that carries one pattern onto another has a certificate.** -/
theorem exists_pairTest_eq_true {p q : (ℕ × List (List ℕ)) × List (List ℕ)}
    (hp : IsTetrahedronList p.1) (hq : IsTetrahedronList q.1)
    (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace p.1))
    {f : (Fin (p.1.1 + 1) → ℝ) → Fin (q.1.1 + 1) → ℝ}
    (hf : IsPiecewiseAffineBijOn f (tetrahedraSpace p.1) (tetrahedraSpace q.1))
    (hpat : ∀ x ∈ tetrahedraSpace p.1,
      f x ∈ tetrahedraSpace (q.1.1, q.2) ↔ x ∈ tetrahedraSpace (p.1.1, p.2)) :
    ∃ a, pairTest p q a = true := by
  classical
  have hsc : (spanComplex (memberSets p.1)).space = tetrahedraSpace p.1 := space_spanComplex_members
  have hsd : (spanComplex (memberSets q.1)).space = tetrahedraSpace q.1 := space_spanComplex_members
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary finite_faces_spanComplex
    (hM.toOther.of_homeomorph (Homeomorph.setCongr hsc).symm)
  rw [← hsc, ← hsd] at hf
  obtain ⟨K₁, K₁', hK₁, hsub₁, hK₁', hsub₁', hinj, hfaces, haff⟩ :=
    exists_subdivisions finite_faces_spanComplex finite_faces_spanComplex hf
  have hPL : IsPLManifoldSet 3 K₁.space := hsub₁.space_eq.symm ▸ hX
  obtain ⟨vs, L, hvs, hvs', hlt, h4, hpair, hL, hL'⟩ :=
    exists_indexList hK₁ hPL (f := f) (hsub₁.space_eq.symm ▸ hinj)
  obtain ⟨P, -, hP, -, -, -, -, hsupp⟩ := exists_rationalMotion hK₁ (hsub₁.space_eq.trans hsc)
    (fun s hs => exists_subset_memberFace hsub₁ hs) hvs hlt hL
  obtain ⟨P', -, hP', -, -, -, -, hsupp'⟩ := exists_rationalMotion hK₁' (hsub₁'.space_eq.trans hsd)
    (fun s hs => exists_subset_memberFace hsub₁' hs) hvs'
    (L := L) (fun l hl j hj => (List.length_map f).symm ▸ hlt l hl j hj)
    fun s => by rw [hfaces]; exact hL' s
  obtain ⟨W, hW⟩ := exists_isSubdivisionCert hp hP h4 hpair
  obtain ⟨W', hW'⟩ := exists_isSubdivisionCert hq hP' h4 hpair
  refine ⟨(P, P', L, W, W'), ?_⟩
  simp only [pairTest, homeoTest, hW, hW', Bool.true_and, keepsPattern, List.all_eq_true,
    decide_eq_true_iff]
  intro l hl i hi j hj k hk o ho
  have hu : ∀ u ∈ [i, j, k, o], u ∈ l := by simp [hi, hj, hk, ho]
  set w : ℕ → Fin (p.1.1 + 1) → ℝ := fun u => vs.getD u 0
  have hget : ∀ u ∈ l, (vs.map f).getD u 0 = f (w u) := fun u hu => by
    simp [w, hlt l hl u hu]
  set s : Finset (Fin (p.1.1 + 1) → ℝ) := ([i, j, k, o].map w).toFinset
  have hs : s ∈ K₁.faces := (hL s).2 ⟨⟨w i, by simp [s]⟩, l, hl, fun z hz => by
    obtain ⟨u, hu', rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hz)
    exact ⟨u, hu u hu', rfl⟩⟩
  have hws : ∀ u ∈ [i, j, k, o], w u ∈ convexHull ℝ (s : Set (Fin (p.1.1 + 1) → ℝ)) := fun u hu =>
    subset_convexHull ℝ _ (Finset.mem_coe.2 (List.mem_toFinset.2 (List.mem_map_of_mem hu)))
  have hx := (convex_convexHull ℝ _).midpoint_mem
    ((convex_convexHull ℝ _).midpoint_mem (hws i (by simp)) (hws j (by simp)))
    ((convex_convexHull ℝ _).midpoint_mem (hws k (by simp)) (hws o (by simp)))
  have hxX : midpoint ℝ (midpoint ℝ (w i) (w j)) (midpoint ℝ (w k) (w o)) ∈
      tetrahedraSpace p.1 :=
    hsc ▸ hsub₁.space_eq ▸ K₁.convexHull_subset_space hs hx
  obtain ⟨g, hg⟩ := haff s hs
  have hfx : f (midpoint ℝ (midpoint ℝ (w i) (w j)) (midpoint ℝ (w k) (w o))) =
      midpoint ℝ (midpoint ℝ (f (w i)) (f (w j))) (midpoint ℝ (f (w k)) (f (w o))) := by
    rw [hg hx, hg (hws i (by simp)), hg (hws j (by simp)), hg (hws k (by simp)),
      hg (hws o (by simp))]
    exact (g.toAffineMap.map_midpoint _ _).trans
      (congrArg₂ (midpoint ℝ) (g.toAffineMap.map_midpoint _ _) (g.toAffineMap.map_midpoint _ _))
  have hvX : ∀ u ∈ [i, j, k, o], w u ∈ tetrahedraSpace p.1 := fun u hu =>
    hsc ▸ hsub₁.space_eq ▸ K₁.convexHull_subset_space hs (hws u hu)
  have hstd : ∀ {c : ℕ × List (List ℕ)} {x : Fin (c.1 + 1) → ℝ}, x ∈ tetrahedraSpace c →
      x ∈ stdSimplex ℝ (Fin (c.1 + 1)) := fun hx => (mem_tetrahedraSpace_list.1 hx).1
  have h1 := any_liesIn_iff_midpoint_mem
    (fun u hu' => Nat.cast_pos.1 (total_pos_and_sum_point hW
      (((of_isSubdivisionCert hW).2.1 l hl).2.1 u (hu u hu'))).1)
    (fun u hu' => hstd (hvX u hu')) (fun u hu' => hsupp l hl u (hu u hu')) p.2
  have h2 := any_liesIn_iff_midpoint_mem (w := fun u => f (w u))
    (fun u hu' => Nat.cast_pos.1 (total_pos_and_sum_point hW'
      (((of_isSubdivisionCert hW').2.1 l hl).2.1 u (hu u hu'))).1)
    (fun u hu' => hstd (hsd ▸ hf.bijOn.mapsTo (hsc.symm ▸ hvX u hu')))
    (fun u hu' v => (hsupp' l hl u (hu u hu') v).trans (by rw [hget u (hu u hu')])) q.2
  rw [← hfx, hpat _ hxX] at h2
  exact Bool.eq_iff_iff.2 (h1.trans h2.symm)

end NormalSurfaces.Haken
