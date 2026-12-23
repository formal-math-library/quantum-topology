/-
The double of a listed manifold with boundary as a gluing of two copies of its tetrahedra.
-/
import Canon.Bridge.Proofs.Manifold.Topological
import Canon.Lemmas.NormalSurfaces.Haken.Retriangulate.LabelledNumbers
import Canon.Lemmas.TopManifold.Double
import Canon.Lemmas.TopManifold.LocalConnectivity
import Canon.Lemmas.Topology.TetrahedralGluing.EndPair
import Canon.Lemmas.Triangulation.Realization
import Canon.Manifold3.SphereRecognition.Proofs.ListedGluing
import Canon.Other.Proofs.Lemmas.Manifold.PL.BoundaryTriangles

/-!
# The double of a triangulated manifold as a gluing

Tetrahedra with labelled corners fill a connected 3-manifold with boundary.  Take two copies of
each, glue a face to the other tetrahedron of its copy through that triangle where there is one,
and to its mirror face where there is none.  The space of this gluing is the double of the
manifold, and no edge is reversed.

## Main results

* `NormalSurfaces.Haken.Hierarchy.exists_doubleGluing`.
-/

open Set Function Topology AbstractSimplicialComplex TopManifold
open NormalSurfaces.Retriangulate

namespace NormalSurfaces.Haken.Hierarchy

variable {m N : ℕ} {V : Fin m → Fin 4 → Fin N}

/-- The tetrahedron `t` in the first or in the second copy. -/
def sideCopy (k : Bool) (t : Fin m) : Fin (m + m) :=
  bif k then Fin.natAdd m t else Fin.castAdd m t

/-- The copy of a doubled tetrahedron and the tetrahedron that it copies. -/
def sideOf : Fin (m + m) → Bool × Fin m :=
  Fin.addCases (fun t => (false, t)) fun t => (true, t)

/-- A copy remembers its side and its tetrahedron. -/
@[simp]
theorem sideOf_sideCopy (k : Bool) (t : Fin m) : sideOf (sideCopy k t) = (k, t) := by
  cases k <;> simp only [sideOf, sideCopy, cond_true, cond_false, Fin.addCases_left,
    Fin.addCases_right]

/-- A doubled tetrahedron is the copy of its tetrahedron on its side. -/
@[simp]
theorem sideCopy_sideOf (u : Fin (m + m)) : sideCopy (sideOf u).1 (sideOf u).2 = u := by
  induction u using Fin.addCases with
  | left t => simp only [sideOf, sideCopy, cond_false, Fin.addCases_left]
  | right t => simp only [sideOf, sideCopy, cond_true, Fin.addCases_right]

variable (V) in
/-- The labels of the corners of the doubled tetrahedra. -/
def doubleLabels (u : Fin (m + m)) : Fin 4 → Fin N :=
  V (sideOf u).2

/-- Both copies keep the labels. -/
@[simp]
theorem doubleLabels_sideCopy (k : Bool) (t : Fin m) : doubleLabels V (sideCopy k t) = V t := by
  simp [doubleLabels]

/-- Both copies keep the labels of a tetrahedron. -/
theorem tetraSet_doubleLabels (u : Fin (m + m)) :
    tetraSet (doubleLabels V) u = tetraSet V (sideOf u).2 :=
  rfl

/-- Both copies keep the labels of a face. -/
theorem triangleSet_doubleLabels (u : Fin (m + m)) (a : Fin 4) :
    triangleSet (doubleLabels V) u a = triangleSet V (sideOf u).2 a :=
  rfl

variable (V) in
/-- A further tetrahedron has the labels of this face. -/
def HasOther (t : Fin m) (a : Fin 4) : Prop :=
  ∃ j, j ≠ t ∧ triangleSet V t a ⊆ tetraSet V j

variable (V) in
/-- The doubled tetrahedron across a face: in the same copy, or the mirror tetrahedron if the
face has no further tetrahedron. -/
def IsAcross (u : Fin (m + m)) (a : Fin 4) (u' : Fin (m + m)) : Prop :=
  u' ≠ u ∧ triangleSet (doubleLabels V) u a ⊆ tetraSet (doubleLabels V) u' ∧
    ((sideOf u').1 = (sideOf u).1 ∨ (sideOf u').2 = (sideOf u).2 ∧ ¬HasOther V (sideOf u).2 a)

variable (hV : ∀ t, Injective (V t))
  (hone : ∀ t a j j', j ≠ t → j' ≠ t → triangleSet V t a ⊆ tetraSet V j →
    triangleSet V t a ⊆ tetraSet V j' → j = j')

include hone in
/-- One tetrahedron lies across each face. -/
theorem existsUnique_isAcross (u : Fin (m + m)) (a : Fin 4) : ∃! u', IsAcross V u a u' := by
  obtain ⟨k, t, rfl⟩ : ∃ k t, sideCopy k t = u := ⟨_, _, sideCopy_sideOf u⟩
  by_cases h : HasOther V t a
  · obtain ⟨j, hj, hsub⟩ := h
    refine ⟨sideCopy k j, ⟨fun e => hj (by simpa using congrArg (fun v => (sideOf v).2) e),
      by simpa [tetraSet_doubleLabels, triangleSet_doubleLabels] using hsub,
      Or.inl (by simp)⟩, fun u' ⟨hne, hsub', hd⟩ => ?_⟩
    rw [triangleSet_doubleLabels, tetraSet_doubleLabels, sideOf_sideCopy] at hsub'
    rw [sideOf_sideCopy] at hd
    rcases hd with hd | ⟨-, hd⟩
    · refine (sideCopy_sideOf u').symm.trans ?_
      rw [hd, hone t a _ j (fun e => hne (by rw [← sideCopy_sideOf u', hd, e])) hj hsub' hsub]
    · exact absurd ⟨j, hj, hsub⟩ hd
  · refine ⟨sideCopy (!k) t, ⟨fun e => ?_, ?_, Or.inr ⟨by simp, by simpa using h⟩⟩,
      fun u' ⟨hne, hsub', hd⟩ => ?_⟩
    · have := congrArg (fun v => (sideOf v).1) e
      simp at this
    · simpa [tetraSet_doubleLabels, triangleSet_doubleLabels] using triangleSet_subset t a
    · rw [triangleSet_doubleLabels, tetraSet_doubleLabels, sideOf_sideCopy] at hsub'
      rw [sideOf_sideCopy] at hd
      rcases hd with hd | ⟨hd, -⟩
      · exact absurd ⟨_, fun e => hne (by rw [← sideCopy_sideOf u', hd, e]), hsub'⟩ h
      · refine (sideCopy_sideOf u').symm.trans ?_
        have hk : (sideOf u').1 ≠ k := fun e => hne (by rw [← sideCopy_sideOf u', hd, e])
        rw [hd, Bool.eq_not.2 hk]

include hV in
/-- The tetrahedron across a face has this one across the matching face. -/
theorem isAcross_symm {u u' : Fin (m + m)} {a : Fin 4} {σ : Equiv.Perm (Fin 4)}
    (h : IsAcross V u a u')
    (hσ : ∀ b, b ≠ a → doubleLabels V u' (σ b) = doubleLabels V u b) :
    IsAcross V u' (σ a) u := by
  obtain ⟨hne, -, hd⟩ := h
  refine ⟨hne.symm, fun v hv => ?_, ?_⟩
  · obtain ⟨b, hb, rfl⟩ := (mem_triangleSet _).1 hv
    refine (mem_tetraSet _).2 ⟨σ⁻¹ b, ?_⟩
    rw [← hσ _ fun e => hb (Equiv.Perm.inv_eq_iff_eq.1 e)]
    simp
  rcases hd with hd | ⟨hd, hno⟩
  · exact Or.inl hd.symm
  · obtain rfl : σ = 1 := perm_eq_of_match hV (i := (sideOf u).2) (j := (sideOf u).2)
      (fun b hb => by simpa [doubleLabels, hd] using hσ b hb) fun b _ => rfl
    exact Or.inr ⟨hd.symm, by rwa [hd]⟩

include hV hone in
/-- The two copies of the tetrahedra make a gluing: a face goes to the other tetrahedron of its
copy, or, if there is none, to its mirror face by the identity of the corners. -/
theorem exists_doublePairing :
    ∃ g : TetrahedralGluing (Fin (m + m)), IsPairingOf (doubleLabels V) g ∧
      (∀ k t a j, j ≠ t → triangleSet V t a ⊆ tetraSet V j →
        (g.partner (sideCopy k t, a)).1 = sideCopy k j) ∧
      (∀ k t a, ¬HasOther V t a →
        g.partner (sideCopy k t, a) = (sideCopy (!k) t, a) ∧
          g.vertexMap (sideCopy k t, a) = 1) ∧
      ∀ u a, IsAcross V u a (g.partner (u, a)).1 := by
  obtain ⟨g, hg, hacross⟩ := exists_isPairingOf_of_choice (V := doubleLabels V)
    (fun u => hV _) (fun u a u' h => ⟨h.1, h.2.1⟩) (existsUnique_isAcross hone)
    fun u a u' σ h hσ => isAcross_symm hV h hσ
  have huniq : ∀ u a u', IsAcross V u a u' → (g.partner (u, a)).1 = u' := fun u a u' h =>
    (existsUnique_isAcross hone u a).unique (hacross u a) h
  refine ⟨g, hg, fun k t a j hj hsub => huniq _ _ _ ⟨fun e => hj ?_, ?_, Or.inl (by simp)⟩,
    fun k t a h => ?_, hacross⟩
  · simpa using congrArg (fun v => (sideOf v).2) e
  · simpa [tetraSet_doubleLabels, triangleSet_doubleLabels] using hsub
  · have h1 : (g.partner (sideCopy k t, a)).1 = sideCopy (!k) t := by
      refine huniq _ _ _ ⟨fun e => ?_, ?_, Or.inr ⟨by simp, by simpa using h⟩⟩
      · have := congrArg (fun v => (sideOf v).1) e
        simp at this
      · simpa [tetraSet_doubleLabels, triangleSet_doubleLabels] using triangleSet_subset t a
    have h2 : g.vertexMap (sideCopy k t, a) = 1 :=
      perm_eq_of_match hV (i := t) (j := t) (fun b hb => by
        simpa [h1, doubleLabels] using (hg (sideCopy k t) a).2 b hb) fun b _ => rfl
    refine ⟨Prod.ext h1 ?_, h2⟩
    rw [← g.vertexMap_self, h2]
    rfl

/-- Weights on the labels are those of the placing. -/
theorem toRealisation_eq_placeMap (t : Fin m) (z : stdSimplex ℝ (Fin 4)) :
    IsPairingOf.toRealisation V ⟨t, z⟩ = placeMap V t z := by
  funext v
  simp [IsPairingOf.toRealisation_apply, placeMap, Pi.single_apply, eq_comm]

include hV in
/-- The placed tetrahedron is the closed simplex on its labels. -/
theorem image_placeMap_eq_closedFace (t : Fin m) :
    (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ = closedFace (tetraSet V t) := by
  refine subset_antisymm ?_ fun w hw => ?_
  · rintro _ ⟨z, -, rfl⟩
    show placeMap V t z ∈ _
    rw [← toRealisation_eq_placeMap]
    exact IsPairingOf.toRealisation_mem ⟨t, z⟩
  · obtain ⟨z, hz⟩ := IsPairingOf.exists_toRealisation_eq hV hw
    exact ⟨z, trivial, (toRealisation_eq_placeMap t z).symm.trans hz⟩

variable (V) in
/-- The complex of the tetrahedra with the given labels. -/
noncomputable abbrev tetraSpan : Geometry.SimplicialComplex ℝ (Fin N → ℝ) :=
  spanComplex (Set.range (tetraSet V))

/-- The placed tetrahedra fill the space of their complex. -/
theorem space_tetraSetComplex :
    (tetraSpan V).space = ⋃ t, closedFace (tetraSet V t) :=
  space_spanComplex.trans Set.biUnion_range

section Manifold

variable (hset : Injective (tetraSet V)) (hM : IsTopologicalManifold 3 (tetraSpan V).space)

include hV hset hM in
/-- The degree of a triangle of a manifold: at most one further tetrahedron has it, and there is
none exactly when the triangle lies in the boundary. -/
theorem degree_triangle :
    (∀ t a j j', j ≠ t → j' ≠ t → triangleSet V t a ⊆ tetraSet V j →
      triangleSet V t a ⊆ tetraSet V j' → j = j') ∧
    (∀ t a, ¬HasOther V t a → ∀ x : (tetraSpan V).space,
      (x : Fin N → ℝ) ∈ closedFace (triangleSet V t a) → x ∈ boundary 3 (tetraSpan V).space) ∧
    ∀ x ∈ boundary 3 (tetraSpan V).space, ∃ t a, ¬HasOther V t a ∧
      (x : Fin N → ℝ) ∈ closedFace (triangleSet V t a) := by
  classical
  have hK := finite_faces_spanComplex (F := Set.range (tetraSet V))
  have hPL := Canon.isPLManifoldSet_of_isTopologicalManifoldWithBoundary hK hM.toOther
  set A : Fin m → Fin 4 → Finset (Fin m) := fun t a =>
    Finset.univ.filter fun j => triangleSet V t a ⊆ tetraSet V j
  have hdeg : ∀ t a, Canon.TriangleSurface.degree (Canon.topFaces hK 3)
      ((triangleSet V t a).map Canon.unitVertex) = (A t a).card := fun t a => by
    have e : (Canon.topFaces hK 3).filter ((triangleSet V t a).map Canon.unitVertex ⊆ ·) =
        (A t a).image fun j => (tetraSet V j).map Canon.unitVertex := by
      ext q
      simp only [Finset.mem_filter, mem_topFaces_tetraSet hV, Finset.mem_image, A,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨j, rfl⟩, hj⟩
        exact ⟨j, Finset.map_subset_map.1 hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨⟨j, rfl⟩, Finset.map_subset_map.2 hj⟩
    have hi : Injective fun j => (tetraSet V j).map Canon.unitVertex :=
      (Finset.map_injective _).comp hset
    rw [Canon.TriangleSurface.degree, e, Finset.card_image_of_injective (A t a) hi]
  have hmem : ∀ t a, t ∈ A t a := fun t a =>
    Finset.mem_filter.2 ⟨Finset.mem_univ t, triangleSet_subset t a⟩
  refine ⟨fun t a j j' hj hj' h h' => ?_, fun t a hno x hx => ?_, fun x hx => ?_⟩
  · have hr := map_mem_faces_tetraSet (Finset.card_pos.1 (by
      rw [card_triangleSet hV]; norm_num)) (triangleSet_subset (V := V) t a)
    obtain ⟨p, hp⟩ := Canon.openFace_nonempty ((tetraSpan V).nonempty_of_mem_faces hr)
    obtain ⟨U, f, hf, hpU⟩ := hPL p (Canon.openFace_subset_space hr hp)
    obtain ⟨-, h2, -⟩ := Canon.card_filter_topFaces hK hf hr
      (by rw [Finset.card_map, card_triangleSet hV]) hp hpU
    by_contra hne
    have h3 : 2 < (A t a).card := Finset.two_lt_card_iff.2
      ⟨t, j, j', hmem t a, Finset.mem_filter.2 ⟨Finset.mem_univ j, h⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ j', h'⟩, hj.symm, hj'.symm, hne⟩
    rw [← Canon.TriangleSurface.degree, hdeg] at h2
    omega
  · rw [hM.boundary_eq_other, ← Canon.mem_plBoundary_iff_mem_manifoldBoundary hPL]
    refine Canon.convexHull_subset_plBoundary hK hPL (t := (triangleSet V t a).map Canon.unitVertex)
      (Canon.TriangleSurface.mem_boundaryTriangles.2
        ⟨by rw [Finset.card_map, card_triangleSet hV], ?_⟩) ?_
    · rw [hdeg, Finset.card_eq_one]
      refine ⟨t, Finset.eq_singleton_iff_unique_mem.2 ⟨hmem t a, fun j hj => ?_⟩⟩
      exact not_not.1 fun hne => hno ⟨j, hne, (Finset.mem_filter.1 hj).2⟩
    · rw [Canon.convexHull_map_unitVertex]
      exact ⟨hx.1, hx.2⟩
  · rw [hM.boundary_eq_other, ← Canon.mem_plBoundary_iff_mem_manifoldBoundary hPL] at hx
    obtain ⟨s, hs, hxs⟩ := Canon.exists_face_mem_openFace (tetraSpan V) hx.1
    obtain ⟨u, hu, hsu⟩ := Canon.exists_boundaryTriangle_superset hK hPL hs hxs hx
    obtain ⟨h3, hd⟩ := Canon.TriangleSurface.mem_boundaryTriangles.1 hu
    obtain ⟨q, hq⟩ := Finset.card_pos.1 (show 0 < ((Canon.topFaces hK 3).filter (u ⊆ ·)).card by
      rw [← Canon.TriangleSurface.degree, hd]; exact one_pos)
    obtain ⟨hq, huq⟩ := Finset.mem_filter.1 hq
    obtain ⟨t, rfl⟩ := (mem_topFaces_tetraSet hV).1 hq
    obtain ⟨w, hw, rfl⟩ := Finset.subset_map_iff.1 huq
    rw [Finset.card_map] at h3
    obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (tetraSet V t \ w).card = 1 by
      rw [Finset.card_sdiff, Finset.inter_eq_left.2 hw, h3, card_tetraSet hV])
    obtain ⟨hvt, hvw⟩ := Finset.mem_sdiff.1 (hv ▸ Finset.mem_singleton_self v)
    obtain ⟨a, rfl⟩ := (mem_tetraSet V).1 hvt
    obtain rfl : w = triangleSet V t a := by
      refine Finset.eq_of_subset_of_card_le (fun b hb => ?_) (by rw [card_triangleSet hV, h3])
      obtain ⟨c, rfl⟩ := (mem_tetraSet V).1 (hw hb)
      exact (mem_triangleSet V).2 ⟨c, fun e => hvw (e ▸ hb), rfl⟩
    refine ⟨t, a, fun ⟨j, hj, hjs⟩ => ?_, ?_⟩
    · rw [hdeg, Finset.card_eq_one] at hd
      obtain ⟨i, hi⟩ := hd
      have h1 := hmem t a
      have h2 : j ∈ A t a := Finset.mem_filter.2 ⟨Finset.mem_univ j, hjs⟩
      rw [hi] at h1 h2
      exact hj ((Finset.mem_singleton.1 h2).trans (Finset.mem_singleton.1 h1).symm)
    · have := convexHull_mono (𝕜 := ℝ) (Finset.coe_subset.2 hsu)
        (Canon.openFace_subset_convexHull _ hxs)
      rw [Canon.convexHull_map_unitVertex] at this
      exact ⟨this.1, this.2⟩

variable {g : TetrahedralGluing (Fin (m + m))} (hg : IsPairingOf (doubleLabels V) g)
  (hsame : ∀ k t a j, j ≠ t → triangleSet V t a ⊆ tetraSet V j →
    (g.partner (sideCopy k t, a)).1 = sideCopy k j)

include hV hset hM hg hsame in
/-- Forgetting the copy has a continuous section onto each of the two copies. -/
theorem exists_fold_sections :
    ∃ (fold : C(g.space, (tetraSpan V).space))
      (sec : Bool → C((tetraSpan V).space, g.space)),
      (∀ k t z, (fold (Quot.mk g.Glued ⟨sideCopy k t, z⟩) : Fin N → ℝ) = placeMap V t z) ∧
      (∀ k t z, sec k (fold (Quot.mk g.Glued ⟨sideCopy k t, z⟩)) =
        Quot.mk g.Glued ⟨sideCopy k t, z⟩) ∧
      (∀ k x, fold (sec k x) = x) ∧ range (sec false) ∪ range (sec true) = univ := by
  classical
  have hmem : ∀ p : Σ _ : Fin (m + m), stdSimplex ℝ (Fin 4),
      IsPairingOf.toRealisation (doubleLabels V) p ∈ (tetraSpan V).space := fun p => by
    rw [space_tetraSetComplex, mem_iUnion]
    have h := IsPairingOf.toRealisation_mem (V := doubleLabels V) p
    rw [tetraSet_doubleLabels] at h
    exact ⟨(sideOf p.1).2, h⟩
  have hfc : Continuous fun p : Σ _ : Fin (m + m), stdSimplex ℝ (Fin 4) =>
      IsPairingOf.toRealisation (doubleLabels V) p := by
    refine continuous_sigma fun i => ?_
    unfold IsPairingOf.toRealisation
    exact continuous_subtype_val.comp (stdSimplex.continuous_map (doubleLabels V i))
  let F : g.space → (tetraSpan V).space := Quot.lift (fun p => ⟨_, hmem p⟩)
    fun p q h => Subtype.ext (hg.toRealisation_eq_of_glued h)
  have hF : Continuous F := continuous_quot_lift _ (hfc.subtype_mk hmem)
  let fold : C(g.space, (tetraSpan V).space) := ⟨F, hF⟩
  have hfold : ∀ k t z,
      (fold (Quot.mk g.Glued ⟨sideCopy k t, z⟩) : Fin N → ℝ) = placeMap V t z := fun k t z => by
    show IsPairingOf.toRealisation (doubleLabels V) ⟨sideCopy k t, z⟩ = _
    rw [← toRealisation_eq_placeMap]
    funext v
    simp only [IsPairingOf.toRealisation_apply, doubleLabels_sideCopy]
  let half : Bool → (Σ _ : Fin m, stdSimplex ℝ (Fin 4)) → g.space := fun k p =>
    Quot.mk g.Glued ⟨sideCopy k p.1, p.2⟩
  have hhalf : ∀ k, Continuous (half k) := fun k => continuous_quot_mk.comp
    (continuous_sigma fun t => continuous_sigmaMk (σ := fun _ : Fin (m + m) => stdSimplex ℝ (Fin 4))
      (i := sideCopy k t))
  have hwd : ∀ k p p', fold (half k p) = fold (half k p') → half k p = half k p' := by
    rintro k ⟨t, z⟩ ⟨t', z'⟩ h
    have hVd : ∀ u, Injective (doubleLabels V u) := fun u => hV _
    have h' : IsPairingOf.toRealisation (doubleLabels V) ⟨sideCopy k t, z⟩ =
        IsPairingOf.toRealisation (doubleLabels V) ⟨sideCopy k t', z'⟩ :=
      congrArg (fun x : (tetraSpan V).space => x.1) h
    refine hg.mk_eq_of_toRealisation_eq hVd (sideCopy k) (fun i a j hji hsub =>
      hsame k i a j (fun e => hji (congrArg _ e))
        (by simpa [tetraSet_doubleLabels, triangleSet_doubleLabels] using hsub))
      (fun i j s hs hi hj => ?_) h'
    simp only [tetraSet_doubleLabels, sideOf_sideCopy] at hi hj ⊢
    exact reflTransGen_tetraSet hV hset hM.toOther i j s hs hi hj
  let q : (Σ _ : Fin m, stdSimplex ℝ (Fin 4)) → (tetraSpan V).space :=
    fun p => fold (half false p)
  have hqs : Surjective q := fun x => by
    obtain ⟨t, ht⟩ := mem_iUnion.1 (space_tetraSetComplex.subset x.2)
    obtain ⟨z, hz⟩ := IsPairingOf.exists_toRealisation_eq hV ht
    exact ⟨⟨t, z⟩, Subtype.ext ((hfold false t z).trans
      ((toRealisation_eq_placeMap t z).symm.trans hz))⟩
  have hqc : Continuous q := fold.continuous.comp (hhalf false)
  have hq : IsQuotientMap q := hqc.isClosedMap.isQuotientMap hqc hqs
  have hfq : ∀ k p, fold (half k p) = q p := fun k p =>
    Subtype.ext ((hfold k p.1 p.2).trans (hfold false p.1 p.2).symm)
  let sec : Bool → C((tetraSpan V).space, g.space) := fun k =>
    ⟨fun x => half k (surjInv hqs x), hq.continuous_iff.2 ((hhalf k).congr fun p =>
      hwd k p _ (by rw [hfq, hfq, surjInv_eq hqs]))⟩
  have hsecfold : ∀ k p, sec k (fold (half k p)) = half k p := fun k p =>
    hwd k _ p (by rw [hfq k (surjInv hqs _), surjInv_eq hqs])
  refine ⟨fold, sec, hfold, fun k t z => hsecfold k ⟨t, z⟩,
    fun k x => (hfq k _).trans (surjInv_eq hqs x), eq_univ_of_forall fun P => ?_⟩
  induction P using Quot.ind with
  | mk p =>
    obtain ⟨u, z⟩ := p
    obtain ⟨k, t, rfl⟩ : ∃ k t, sideCopy k t = u := ⟨_, _, sideCopy_sideOf u⟩
    cases k
    · exact Or.inl ⟨_, hsecfold false ⟨t, z⟩⟩
    · exact Or.inr ⟨_, hsecfold true ⟨t, z⟩⟩

include hV in
/-- The two sections meet exactly over the boundary. -/
theorem sections_eq_iff
    (hbd : ∀ t a, ¬HasOther V t a → ∀ x : (tetraSpan V).space,
      (x : Fin N → ℝ) ∈ closedFace (triangleSet V t a) → x ∈ boundary 3 (tetraSpan V).space)
    (hbd' : ∀ x ∈ boundary 3 (tetraSpan V).space, ∃ t a, ¬HasOther V t a ∧
      (x : Fin N → ℝ) ∈ closedFace (triangleSet V t a))
    (hmirror : ∀ k t a, ¬HasOther V t a →
      g.partner (sideCopy k t, a) = (sideCopy (!k) t, a) ∧ g.vertexMap (sideCopy k t, a) = 1)
    (hacross : ∀ u a, IsAcross V u a (g.partner (u, a)).1)
    {fold : C(g.space, (tetraSpan V).space)} {sec : Bool → C((tetraSpan V).space, g.space)}
    (hfold : ∀ k t z, (fold (Quot.mk g.Glued ⟨sideCopy k t, z⟩) : Fin N → ℝ) = placeMap V t z)
    (hsecfold : ∀ k t z, sec k (fold (Quot.mk g.Glued ⟨sideCopy k t, z⟩)) =
      Quot.mk g.Glued ⟨sideCopy k t, z⟩)
    (hsec : ∀ k x, fold (sec k x) = x) (x y : (tetraSpan V).space) :
    sec false x = sec true y ↔ x = y ∧ x ∈ boundary 3 (tetraSpan V).space := by
  classical
  constructor
  · intro h
    obtain rfl : x = y := by rw [← hsec false x, h, hsec]
    refine ⟨rfl, not_not.1 fun hx => ?_⟩
    -- off the boundary the copy of a point is well defined
    let copy : g.space → Option Bool := Quot.lift
      (fun p => if fold (Quot.mk g.Glued p) ∈ boundary 3 (tetraSpan V).space then none
        else some (sideOf p.1).1)
      fun p p' h => by
        rw [← Quot.sound h]
        split_ifs with hbp
        · rfl
        obtain ⟨a, hza, hp', -⟩ := h
        rcases (hacross p.1 a).2.2 with he | ⟨-, hno⟩
        · rw [← hp', he]
        · refine absurd (hbd _ a hno _ ?_) hbp
          have e : (fold (Quot.mk g.Glued p) : Fin N → ℝ) = placeMap V (sideOf p.1).2 p.2 := by
            obtain ⟨u, z⟩ := p
            rw [← hfold (sideOf u).1 (sideOf u).2 z, sideCopy_sideOf]
          rw [e, ← toRealisation_eq_placeMap]
          refine ⟨(IsPairingOf.toRealisation_mem _).1, fun v hv => ?_⟩
          by_cases hvt : v ∈ tetraSet V (sideOf p.1).2
          · obtain ⟨b, rfl⟩ := (mem_tetraSet V).1 hvt
            obtain rfl : b = a := not_not.1 fun hne => hv ((mem_triangleSet V).2 ⟨b, hne, rfl⟩)
            exact (IsPairingOf.toRealisation_apply_vertex hV ⟨_, p.2⟩ b).trans hza
          · exact (IsPairingOf.toRealisation_mem ⟨_, p.2⟩).2 v hvt
    have hc : ∀ k, copy (sec k x) = some k := fun k => by
      obtain ⟨t, ht⟩ := mem_iUnion.1 (space_tetraSetComplex.subset x.2)
      obtain ⟨z, hz⟩ := IsPairingOf.exists_toRealisation_eq hV ht
      have e : fold (Quot.mk g.Glued ⟨sideCopy k t, z⟩) = x :=
        Subtype.ext ((hfold k t z).trans ((toRealisation_eq_placeMap t z).symm.trans hz))
      rw [← e, hsecfold]
      show (if _ then _ else _) = _
      rw [if_neg (by rwa [e]), sideOf_sideCopy]
    have := (hc false).symm.trans ((congrArg copy h).trans (hc true))
    simp at this
  · rintro ⟨rfl, hx⟩
    obtain ⟨t, a, hno, hxt⟩ := hbd' x hx
    obtain ⟨z, hz⟩ := IsPairingOf.exists_toRealisation_eq hV
      (closedFace_mono (triangleSet_subset t a) hxt)
    have hza : z a = 0 := by
      refine (IsPairingOf.toRealisation_apply_vertex hV ⟨t, z⟩ a).symm.trans ?_
      rw [hz]
      refine hxt.2 _ fun h => ?_
      obtain ⟨b, hb, e⟩ := (mem_triangleSet V).1 h
      exact hb (hV t e)
    have hxz : ∀ k, fold (Quot.mk g.Glued ⟨sideCopy k t, z⟩) = x := fun k =>
      Subtype.ext ((hfold k t z).trans ((toRealisation_eq_placeMap t z).symm.trans hz))
    have hglue : (Quot.mk g.Glued ⟨sideCopy false t, z⟩ : g.space) =
        Quot.mk g.Glued ⟨sideCopy true t, z⟩ := Quot.sound
      ⟨a, hza, congrArg Prod.fst (hmirror false t a hno).1, fun c => by
        rw [(hmirror false t a hno).2]; rfl⟩
    rw [← hsecfold false t z, ← hsecfold true t z, hxz, hxz] at hglue
    exact hglue

end Manifold

/-- **The double of a triangulated manifold with boundary is the space of a gluing of two copies
of its tetrahedra.**  The map `fold` forgets the copy, and `i₀`, `i₁` are its sections onto the
two copies, which meet in the boundary. -/
theorem exists_doubleGluing (hV : ∀ t, Injective (V t))
    (hset : ∀ t u, range (V t) = range (V u) → t = u) {X : Set (Fin N → ℝ)}
    (hX : X = ⋃ t, (fun z : stdSimplex ℝ (Fin 4) => placeMap V t z) '' univ)
    (hM : IsTopologicalManifold 3 X) [ConnectedSpace X] (hb : (boundary 3 X).Nonempty) :
    ∃ (g : TetrahedralGluing (Fin (m + m))) (fold : C(g.space, X)) (i₀ i₁ : C(X, g.space)),
      g.HasNoReversedEdge ∧ PathConnectedSpace g.space ∧ IsClosedManifold 3 g.space ∧
      SemilocallySimplyConnected g.space ∧
      (∀ t a j, j ≠ t → triangleSet V t a ⊆ tetraSet V j →
        (g.partner (Fin.castAdd m t, a)).1 = Fin.castAdd m j ∧
          (g.partner (Fin.natAdd m t, a)).1 = Fin.natAdd m j) ∧
      (∀ t a, (∀ j, j ≠ t → ¬triangleSet V t a ⊆ tetraSet V j) →
        g.partner (Fin.castAdd m t, a) = (Fin.natAdd m t, a) ∧
          g.vertexMap (Fin.castAdd m t, a) = 1) ∧
      (∀ t z, (fold (Quot.mk g.Glued ⟨Fin.castAdd m t, z⟩) : Fin N → ℝ) = placeMap V t z ∧
        (fold (Quot.mk g.Glued ⟨Fin.natAdd m t, z⟩) : Fin N → ℝ) = placeMap V t z) ∧
      (∀ t z, i₀ (fold (Quot.mk g.Glued ⟨Fin.castAdd m t, z⟩)) =
          Quot.mk g.Glued ⟨Fin.castAdd m t, z⟩ ∧
        i₁ (fold (Quot.mk g.Glued ⟨Fin.natAdd m t, z⟩)) =
          Quot.mk g.Glued ⟨Fin.natAdd m t, z⟩) ∧
      (∀ x, fold (i₀ x) = x ∧ fold (i₁ x) = x) ∧ range i₀ ∪ range i₁ = univ ∧
      ∀ x y, i₀ x = i₁ y ↔ x = y ∧ x ∈ boundary 3 X := by
  classical
  have hset' : Injective (tetraSet V) := fun t u h => hset t u (by
    simpa [tetraSet] using congrArg (fun s : Finset (Fin N) => (s : Set (Fin N))) h)
  obtain rfl : X = (tetraSpan V).space := by
    rw [hX, space_tetraSetComplex]
    exact iUnion_congr fun t => image_placeMap_eq_closedFace hV t
  obtain ⟨hone, hbd, hbd'⟩ := degree_triangle hV hset' hM
  obtain ⟨g, hg, hsame, hmirror, hacross⟩ := exists_doublePairing hV hone
  obtain ⟨fold, sec, hfold, hsecfold, hsec, hrange⟩ :=
    exists_fold_sections hV hset' hM hg hsame
  have hiff := sections_eq_iff hV hbd hbd' hmirror hacross hfold hsecfold hsec
  have : CompactSpace (tetraSpan V).space :=
    isCompact_iff_compactSpace.1 (space_tetraSetComplex (V := V) ▸ isCompact_iUnion fun t =>
      image_placeMap_eq_closedFace hV t ▸
        isCompact_univ.image ((placeMap V t).continuous_of_finiteDimensional.comp
          continuous_subtype_val))
  have := g.t2Space_space
  have hemb : ∀ k, IsClosedEmbedding (sec k) := fun k =>
    (sec k).continuous.isClosedEmbedding (LeftInverse.injective (hsec k))
  have hcl : IsClosedManifold 3 g.space :=
    isClosedManifold_of_glued hM (hemb false) (hemb true) hrange hiff
  have hrev : g.HasNoReversedEdge := fun u i j hij h => by
    have h' := congrArg (Quot.lift
      (fun x : Fin (m + m) × Fin 4 × Fin 4 => (doubleLabels V x.1 x.2.1, doubleLabels V x.1 x.2.2))
      (by
        rintro x _ ⟨a, hi, hj, rfl⟩
        exact Prod.ext ((hg x.1 a).2 _ hi.symm).symm ((hg x.1 a).2 _ hj.symm).symm)) h
    exact hij (hV _ (congrArg Prod.fst h'))
  have hpath : PathConnectedSpace g.space := by
    have := hM.pathConnectedSpace
    obtain ⟨x, hx⟩ := hb
    rw [pathConnectedSpace_iff_univ, ← hrange]
    exact (isPathConnected_range (sec false).continuous).union
      (isPathConnected_range (sec true).continuous)
      ⟨sec false x, ⟨x, rfl⟩, x, ((hiff x x).2 ⟨rfl, hx⟩).symm⟩
  refine ⟨g, fold, sec false, sec true, hrev, hpath, hcl,
    (isClosedManifold_iff_isTopologicalManifold.1 hcl).1.semilocallySimplyConnected,
    fun t a j hj h => ⟨hsame false t a j hj h, hsame true t a j hj h⟩,
    fun t a h => hmirror false t a fun ⟨j, hj, hjs⟩ => h j hj hjs,
    fun t z => ⟨hfold false t z, hfold true t z⟩,
    fun t z => ⟨hsecfold false t z, hsecfold true t z⟩,
    fun x => ⟨hsec false x, hsec true x⟩, hrange, hiff⟩

end NormalSurfaces.Haken.Hierarchy
