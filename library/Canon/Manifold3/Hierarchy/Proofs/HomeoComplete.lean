/-
Homeomorphic listed 3-manifolds have certificates of homeomorphisms.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Hierarchy.HomeoCert
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.Bijection
import Canon.Manifold3.Hierarchy.Proofs.HomeoComplete.RationalMotion
import Canon.Manifold3.TopologicalHaken.Proofs.BoundaryTest.ListedBoundary
import Canon.Manifold3.TopologicalHaken.Proofs.CoverTest.CoverSpace

/-!
# Completeness of the test of homeomorphisms

Listed 3-manifolds with boundary that are homeomorphic are piecewise linearly homeomorphic, so
they have subdivisions with one list of tetrahedra.  Their vertices move to rational points, and
the moved subdivisions pass the test of certificates.

Route: the piecewise linear bijection comes from the capped complexes, the rest is a perturbation.

## Main results

* `NormalSurfaces.Haken.exists_homeoTest_eq_true`.
-/

open Set Geometry Canon Manifold3 AbstractSimplicialComplex

namespace NormalSurfaces.Haken

/-- The faces of a subdivision of a listed complex lie in the faces of its members. -/
theorem exists_subset_memberFace {c : ℕ × List (List ℕ)}
    {K : SimplicialComplex ℝ (Fin (c.1 + 1) → ℝ)}
    (h : IsSubdivision K (spanComplex (memberSets c))) {s : Finset (Fin (c.1 + 1) → ℝ)}
    (hs : s ∈ K.faces) :
    ∃ l ∈ c.2, (s : Set (Fin (c.1 + 1) → ℝ)) ⊆ closedFace (memberFace c l) := by
  obtain ⟨_, ⟨u, ⟨-, q, ⟨l, hl, rfl⟩, huq⟩, rfl⟩, hsu⟩ := h.exists_face s hs
  refine ⟨l, hl, fun x hx => ?_⟩
  have hxu := hsu hx
  rw [Canon.convexHull_map_unitVertex] at hxu
  exact ⟨hxu.1, fun v hv => hxu.2 v fun hvu => hv (huq hvu)⟩

open scoped Classical in
/-- The tetrahedra of a subdivided manifold are listed by the numbers of their vertices, and so
are those of its image under an injection. -/
theorem exists_indexList {n m : ℕ} {K : SimplicialComplex ℝ (Fin n → ℝ)}
    (hK : K.faces.Finite) (hPL : IsPLManifoldSet 3 K.space) {f : (Fin n → ℝ) → Fin m → ℝ}
    (hf : InjOn f K.space) :
    ∃ (vs : List (Fin n → ℝ)) (L : List (List ℕ)), vs.Nodup ∧ (vs.map f).Nodup ∧
      (∀ l ∈ L, ∀ j ∈ l, j < vs.length) ∧ (∀ l ∈ L, l.length = 4 ∧ l.Nodup) ∧
      L.Pairwise (fun a b => a.toFinset ≠ b.toFinset) ∧
      (∀ s, s ∈ K.faces ↔ s.Nonempty ∧ ∃ l ∈ L,
        (s : Set (Fin n → ℝ)) ⊆ (fun j => vs.getD j 0) '' {j | j ∈ l}) ∧
      ∀ s, (∃ t ∈ K.faces, t.image f = s) ↔ s.Nonempty ∧ ∃ l ∈ L,
        (s : Set (Fin m → ℝ)) ⊆ (fun j => (vs.map f).getD j 0) '' {j | j ∈ l} := by
  set vs : List (Fin n → ℝ) := (hK.toFinset.biUnion id).toList
  have hvs : vs.Nodup := Finset.nodup_toList _
  have hmem : ∀ s ∈ K.faces, ∀ v ∈ s, v ∈ vs := fun s hs v hv =>
    Finset.mem_toList.2 (Finset.mem_biUnion.2 ⟨s, hK.mem_toFinset.2 hs, hv⟩)
  have hvspace : ∀ v ∈ vs, v ∈ K.space := fun v hv => by
    obtain ⟨s, hs, hvs'⟩ := Finset.mem_biUnion.1 (Finset.mem_toList.1 hv)
    exact K.convexHull_subset_space (hK.mem_toFinset.1 hs)
      (subset_convexHull ℝ _ (Finset.mem_coe.2 hvs'))
  have hvs' : (vs.map f).Nodup :=
    hvs.map_on fun x hx y hy h => hf (hvspace x hx) (hvspace y hy) h
  set L : List (List ℕ) := (topFaces hK 3).toList.map fun q => q.toList.map (vs.idxOf ·)
  have htop : ∀ q ∈ topFaces hK 3, q ∈ K.faces ∧ q.card = 4 := fun q hq =>
    (mem_topFaces hK).1 hq
  have hidx : ∀ q ∈ topFaces hK 3, ∀ v ∈ q, vs.idxOf v < vs.length := fun q hq v hv =>
    List.idxOf_lt_length_iff.2 (hmem q (htop q hq).1 v hv)
  have hmemL : ∀ l, l ∈ L ↔ ∃ q ∈ topFaces hK 3, q.toList.map (vs.idxOf ·) = l := fun l => by
    simp [L]
  have hlt : ∀ l ∈ L, ∀ j ∈ l, j < vs.length := fun l hl j hj => by
    obtain ⟨q, hq, rfl⟩ := (hmemL l).1 hl
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hj
    exact hidx q hq v (Finset.mem_toList.1 hv)
  have hget : ∀ q ∈ topFaces hK 3,
      (fun j => vs.getD j 0) '' {j | j ∈ q.toList.map (vs.idxOf ·)} = (q : Set _) ∧
      (fun j => (vs.map f).getD j 0) '' {j | j ∈ q.toList.map (vs.idxOf ·)} =
        f '' (q : Set _) := by
    intro q hq
    have hset : {j | j ∈ q.toList.map (vs.idxOf ·)} = (vs.idxOf ·) '' (q : Set _) := by
      ext j
      simp
    rw [hset, image_image, image_image]
    have hv : ∀ v ∈ q, vs.getD (vs.idxOf v) 0 = v ∧
        (vs.map f).getD (vs.idxOf v) 0 = f v := fun v hv => by
      have hlen : vs.idxOf v < (vs.map f).length := by simpa using hidx q hq v hv
      rw [List.getD_eq_getElem _ _ (hidx q hq v hv), List.getD_eq_getElem _ _ hlen,
        List.getElem_map, List.getElem_idxOf]
      exact ⟨rfl, rfl⟩
    exact ⟨(image_congr fun v hvq => (hv v hvq).1).trans (image_id' _),
      image_congr fun v hvq => (hv v hvq).2⟩
  have hinjIdx : ∀ x ∈ vs, ∀ y ∈ vs, vs.idxOf x = vs.idxOf y → x = y := fun x hx _ _ h =>
    (List.idxOf_inj hx).1 h
  have h4 : ∀ l ∈ L, l.length = 4 ∧ l.Nodup := fun l hl => by
    obtain ⟨q, hq, rfl⟩ := (hmemL l).1 hl
    refine ⟨by simp [(htop q hq).2], q.nodup_toList.map_on fun x hx y hy => hinjIdx x
      (hmem q (htop q hq).1 x (Finset.mem_toList.1 hx)) y
      (hmem q (htop q hq).1 y (Finset.mem_toList.1 hy))⟩
  have hpair : L.Pairwise fun a b => a.toFinset ≠ b.toFinset := by
    refine List.pairwise_map.2 ((Finset.nodup_toList _).pairwise_of_forall_ne
      fun q hq q' hq' hne he => hne ?_)
    rw [Finset.mem_toList] at hq hq'
    have he' : q.image (vs.idxOf ·) = q'.image (vs.idxOf ·) := by
      ext j
      simpa using Finset.ext_iff.1 he j
    refine Finset.ext fun v => ⟨fun hv => ?_, fun hv => ?_⟩
    · obtain ⟨w, hw, hwv⟩ := Finset.mem_image.1 (he' ▸ Finset.mem_image_of_mem (vs.idxOf ·) hv)
      exact hinjIdx w (hmem q' (htop q' hq').1 w hw) v (hmem q (htop q hq).1 v hv) hwv ▸ hw
    · obtain ⟨w, hw, hwv⟩ :=
        Finset.mem_image.1 (he'.symm ▸ Finset.mem_image_of_mem (vs.idxOf ·) hv)
      exact hinjIdx w (hmem q (htop q hq).1 w hw) v (hmem q' (htop q' hq').1 v hv) hwv ▸ hw
  refine ⟨vs, L, hvs, hvs', hlt, h4, hpair, fun s => ⟨fun hs => ?_, ?_⟩, fun s => ⟨?_, ?_⟩⟩
  · obtain ⟨q, hq, hsq⟩ := exists_topFace_superset hK hPL hs
    exact ⟨K.nonempty_of_mem_faces hs, _, (hmemL _).2 ⟨q, hq, rfl⟩,
      (hget q hq).1 ▸ Finset.coe_subset.2 hsq⟩
  · rintro ⟨hne, l, hl, hsl⟩
    obtain ⟨q, hq, rfl⟩ := (hmemL l).1 hl
    rw [(hget q hq).1, Finset.coe_subset] at hsl
    exact K.down_closed (htop q hq).1 hsl hne
  · rintro ⟨t, ht, rfl⟩
    obtain ⟨q, hq, htq⟩ := exists_topFace_superset hK hPL ht
    refine ⟨(K.nonempty_of_mem_faces ht).image f, _, (hmemL _).2 ⟨q, hq, rfl⟩, ?_⟩
    rw [(hget q hq).2, Finset.coe_image]
    exact image_mono (Finset.coe_subset.2 htq)
  · rintro ⟨hne, l, hl, hsl⟩
    obtain ⟨q, hq, rfl⟩ := (hmemL l).1 hl
    rw [(hget q hq).2] at hsl
    obtain ⟨t, htq, rfl⟩ := Finset.subset_set_image_iff.1 hsl
    exact ⟨t, K.down_closed (htop q hq).1 (Finset.coe_subset.1 htq)
      (Finset.image_nonempty.1 hne), rfl⟩

/-- **Homeomorphic listed 3-manifolds pass the test with some certificate.** -/
theorem exists_homeoTest_eq_true {c d : ℕ × List (List ℕ)} (hc : IsTetrahedronList c)
    (hd : IsTetrahedronList d) (hM : TopManifold.IsTopologicalManifold 3 (tetrahedraSpace c))
    (e : tetrahedraSpace c ≃ₜ tetrahedraSpace d) : ∃ cert, homeoTest c d cert = true := by
  classical
  have hsc : (spanComplex (memberSets c)).space = tetrahedraSpace c := space_spanComplex_members
  have hsd : (spanComplex (memberSets d)).space = tetrahedraSpace d := space_spanComplex_members
  have hX := isPLManifoldSet_of_isTopologicalManifoldWithBoundary finite_faces_spanComplex
    (hM.toOther.of_homeomorph (Homeomorph.setCongr hsc).symm)
  have hX' := isPLManifoldSet_of_isTopologicalManifoldWithBoundary finite_faces_spanComplex
    (hM.toOther.of_homeomorph (e.trans (Homeomorph.setCongr hsd).symm))
  obtain ⟨f, hf⟩ := exists_piecewiseAffine_bijOn hX hX'
    ((Homeomorph.setCongr hsc).trans (e.trans (Homeomorph.setCongr hsd).symm))
  obtain ⟨K₁, K₁', hK₁, hsub₁, hK₁', hsub₁', hinj, hfaces, -⟩ :=
    exists_subdivisions finite_faces_spanComplex finite_faces_spanComplex hf
  have hPL : IsPLManifoldSet 3 K₁.space := hsub₁.space_eq.symm ▸ hX
  obtain ⟨vs, L, hvs, hvs', hlt, h4, hpair, hL, hL'⟩ :=
    exists_indexList hK₁ hPL (f := f) (hsub₁.space_eq.symm ▸ hinj)
  obtain ⟨P, hP⟩ := exists_isRationalSubdivision hK₁ (hsub₁.space_eq.trans hsc)
    (fun s hs => exists_subset_memberFace hsub₁ hs) hvs hlt hL
  obtain ⟨P', hP'⟩ := exists_isRationalSubdivision hK₁' (hsub₁'.space_eq.trans hsd)
    (fun s hs => exists_subset_memberFace hsub₁' hs) hvs'
    (L := L) (fun l hl j hj => (List.length_map f).symm ▸ hlt l hl j hj)
    fun s => by rw [hfaces]; exact hL' s
  obtain ⟨W, hW⟩ := exists_isSubdivisionCert hc hP h4 hpair
  obtain ⟨W', hW'⟩ := exists_isSubdivisionCert hd hP' h4 hpair
  exact ⟨(P, P', L, W, W'), by simp [homeoTest, hW, hW']⟩

end NormalSurfaces.Haken
