import Canon.Other.Proofs.Lemmas.Manifold.Torsion.SimplicialCells
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StarExactness
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.CylinderAdjacency
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.SingularManifold
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.VertexStar
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedExterior.Orientation

/-!
# Exactness above the simplices of a triangulated closed three-manifold

The simplices of a triangulated three-manifold without boundary satisfy the hypotheses of
`Canon.isExactAbove_cofaces`: two tetrahedra at a triangle, connected stars, potentials on the
links of the vertices. With the simplicial incidences an orientation gives the cycle of signs on
the tetrahedra.

## Main results

* `Canon.Triangulation.isSphereLinked`
* `Canon.Triangulation.exists_isExactAbove`
-/

noncomputable section

open Finset

namespace Canon

section Incidence

variable {V : Type} [Fintype V] [LinearOrder V]

omit [Fintype V] in
/-- The incidence number of a facet by the vertex it leaves out. -/
theorem simplexIncidence_erase {s : Finset V} {w : V} (hw : w ∈ s) :
    simplexIncidence (s.erase w) s = (-1) ^ (s.filter (· < w)).card := by
  rw [simplexIncidence, Finset.sum_eq_single_of_mem w (by simp [hw])]
  intro v hv hne
  exact absurd ((Finset.erase_inj s (Finset.mem_filter.1 hv).1).1 (Finset.mem_filter.1 hv).2) hne

variable {σ : Type*} [Fintype σ] {face : σ → Finset V} {deg : σ → ℕ}

omit [Fintype σ] [Fintype V] in
/-- Simplices with a nonzero incidence are a facet and its simplex. -/
theorem subset_of_simplexIncidence_ne_zero (hcard : ∀ s, (face s).card = deg s + 1) {r s : σ}
    (h : simplexIncidence (face r) (face s) ≠ 0) : face r ⊆ face s ∧ deg s = deg r + 1 := by
  obtain ⟨v, hv, e⟩ := exists_erase_of_simplexIncidence_ne_zero h
  refine ⟨e ▸ Finset.erase_subset _ _, ?_⟩
  have := Finset.card_erase_add_one hv
  rw [e, hcard, hcard] at this
  omega

omit [Fintype σ] [Fintype V] in
/-- The incidence of a facet squares to one. -/
theorem simplexIncidence_mul_self (hcard : ∀ s, (face s).card = deg s + 1) {r s : σ}
    (h : face r ⊆ face s) (hd : deg s = deg r + 1) :
    simplexIncidence (face r) (face s) * simplexIncidence (face r) (face s) = 1 := by
  obtain ⟨w, hw, hwr⟩ := Finset.exists_of_ssubset (h.ssubset_of_ne fun e => by
    have := hcard r
    rw [e, hcard] at this
    omega)
  rw [show face r = (face s).erase w from Finset.eq_of_subset_of_card_le
    (fun z hz => Finset.mem_erase.2 ⟨fun e => hwr (e ▸ hz), h hz⟩)
    (by rw [Finset.card_erase_of_mem hw, hcard, hcard]; omega),
    simplexIncidence_erase hw, ← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- The incidences of simplices closed under nonempty parts square to zero. -/
theorem simplexIncidence_sum_mul_faces (hinj : Function.Injective face)
    (hdown : ∀ s A, A ⊆ face s → A.Nonempty → ∃ q, face q = A) (r s : σ) :
    ∑ t, simplexIncidence (face r) (face t) * simplexIncidence (face t) (face s) = 0 :=
  simplexIncidence_sum_mul face hinj r s fun _ _ hts hc =>
    hdown s _ hts (Finset.card_pos.1 (by omega))

end Incidence

namespace Triangulation

variable {M : Type*} [TopologicalSpace M] (T : Triangulation M)

/-- The simplices of a triangulated three-manifold without boundary form a pseudomanifold with
trivially linked vertices. -/
theorem isSphereLinked (hM : IsTopologicalManifoldWithBoundary 3 M)
    (hb : manifoldBoundary 3 M = ∅) {σ : Type*} [Fintype σ]
    (face : σ → Finset (Fin T.numVertices)) (deg : σ → ℕ) (hinj : Function.Injective face)
    (hcard : ∀ s, (face s).card = deg s + 1)
    (hrange : ∀ A, (∃ q, face q = A) ↔ A ∈ T.complex.faces) : IsSphereLinked face deg := by
  classical
  have hX := T.isPLManifoldSet_geometricComplex hM
  have hmem : ∀ s, face s ∈ T.complex.faces := fun s => (hrange _).1 ⟨s, rfl⟩
  have htet : ∀ {t}, deg t = 3 ↔ face t ∈ T.tetraComplex.tets := fun {t} => by
    rw [T.mem_tets]
    exact ⟨fun h => ⟨hmem t, by rw [hcard, h]⟩, fun h => by have := hcard t; omega⟩
  have hlift : ∀ {F}, F ∈ T.tetraComplex.tets → ∃ t, face t = F ∧ deg t = 3 := fun {F} hF => by
    obtain ⟨t, rfl⟩ := (hrange F).2 (T.mem_tets.1 hF).1
    exact ⟨t, rfl, htet.2 hF⟩
  have hexists : ∀ s A, A ⊆ face s → A.Nonempty → ∃ q, face q = A := fun s A hA hne =>
    (hrange A).2 ((T.complex.isRelLowerSet_faces (hmem s)).2 hA hne)
  refine
    { injective := hinj
      card_face := hcard
      exists_face := hexists
      exists_top := fun s => ?_
      deg_le := fun s => by
        have := card_le_four hX (hmem s)
        rw [hcard] at this
        omega
      card_top := fun r hr => ?_
      adjAbove := fun s t t' ht ht' hst hst' => ?_
      exists_potential := fun v φ hφ => ?_ }
  · obtain ⟨F, hF, hsF⟩ := exists_tet_superset hX (hmem s)
    obtain ⟨t, rfl, ht⟩ := hlift hF
    exact ⟨t, hsF, ht⟩
  · rw [← T.card_tetsAt_eq_two hM hb (hmem r) (by rw [hcard, hr]),
      ← Finset.card_image_of_injective _ hinj]
    congr 1
    ext F
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
      TetraComplex.tetsAt]
    exact ⟨fun ⟨t, ⟨hrt, ht⟩, h⟩ => h ▸ ⟨htet.1 ht, hrt⟩, fun ⟨hF, hrF⟩ => by
      obtain ⟨t, rfl, ht⟩ := hlift hF
      exact ⟨t, ⟨hrF, ht⟩, rfl⟩⟩
  · have hwalk : ∀ {F : Finset (Fin T.numVertices)},
        Relation.ReflTransGen (Bistellar.StarAdj T.tetraComplex.tets (face s)) (face t) F →
          ∀ u, face u = F → Relation.ReflTransGen (AdjAbove face deg s) t u := by
      intro F h
      induction h with
      | refl => exact fun u hu => hinj hu ▸ .refl
      | @tail F F' _ hstep ih =>
        intro u hu
        obtain ⟨hF, hF', hsF, hsF', hc⟩ := hstep
        obtain ⟨w, hw, hw3⟩ := hlift hF
        obtain ⟨r, hr⟩ := hexists w (F ∩ F') (hw ▸ Finset.inter_subset_left)
          (Finset.card_pos.1 (by omega))
        refine (ih w hw).tail ⟨r, ?_, hr ▸ Finset.subset_inter hsF hsF',
          hr ▸ hw ▸ Finset.inter_subset_left, hr ▸ hu ▸ Finset.inter_subset_right, hw3,
          htet.2 (hu ▸ hF')⟩
        have := hcard r
        rw [hr, hc] at this
        omega
    have h4 := Finset.card_le_card hst
    rw [hcard, hcard, ht] at h4
    have hs := hcard s
    obtain h | h | h | h : deg s = 0 ∨ deg s = 1 ∨ deg s = 2 ∨ deg s = 3 := by omega
    · obtain ⟨v, hv⟩ := Finset.card_eq_one.1 (show (face s).card = 1 by omega)
      refine hwalk (F := face t') ?_ t' rfl
      rw [hv] at hst hst' ⊢
      exact T.reflTransGen_starAdj_vertex hM (htet.1 ht) (htet.1 ht')
        (Finset.singleton_subset_iff.1 hst) (Finset.singleton_subset_iff.1 hst')
    · exact hwalk (T.reflTransGen_starAdj hM (by omega) (htet.1 ht) (htet.1 ht') hst hst') t' rfl
    · exact .single ⟨s, h, subset_rfl, hst, hst', ht, ht'⟩
    · have e : ∀ u, deg u = 3 → face s ⊆ face u → s = u := fun u hu hsu =>
        hinj (Finset.eq_of_subset_of_card_le hsu (by rw [hcard, hcard]; omega))
      rw [← e t ht hst, ← e t' ht' hst']
  · by_cases hv : ∃ t, deg t = 3 ∧ v ∈ face t
    swap
    · exact ⟨0, fun t ht hvt => absurd ⟨t, ht, hvt⟩ hv⟩
    have hK := T.finite_faces_geometricComplex
    have hL : ∀ q, q ∈ linkTriangles hK (unitVertex v) ↔
        ∃ t, deg t = 3 ∧ v ∈ face t ∧ ((face t).erase v).map unitVertex = q := fun q => by
      simp only [T.linkTriangles_geometricComplex, Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨_, ⟨F, ⟨hF, hvF⟩, rfl⟩, rfl⟩
        obtain ⟨t, rfl, ht⟩ := hlift hF
        exact ⟨t, ht, hvF, rfl⟩
      · rintro ⟨t, ht, hvt, rfl⟩
        exact ⟨_, ⟨_, ⟨htet.1 ht, hvt⟩, rfl⟩, rfl⟩
    have : Nonempty (Fin T.numVertices) := ⟨v⟩
    let back := Function.invFun (unitVertex : Fin T.numVertices → Fin T.numVertices → ℝ)
    have hback : ∀ a, back (unitVertex a) = a :=
      fun a => Function.leftInverse_invFun unitVertex.injective a
    obtain ⟨ψ, hψ⟩ := exists_potential_linkTriangles hK
      (isManifoldVertex_of_manifold hK (hM.of_homeomorph T.spaceHomeo.symm))
      (show ({unitVertex v} : Finset (Fin T.numVertices → ℝ)) ∈ T.geometricComplex.faces from
        ⟨{v}, T.complex.singleton_mem v, Finset.map_singleton _ _⟩)
      (fun a b => φ (back a) (back b)) fun q hq a ha b hb x hx => by
        obtain ⟨t, ht, hvt, rfl⟩ := (hL q).1 hq
        obtain ⟨a, ha', rfl⟩ := Finset.mem_map.1 ha
        obtain ⟨b, hb', rfl⟩ := Finset.mem_map.1 hb
        obtain ⟨x, hx', rfl⟩ := Finset.mem_map.1 hx
        simp only [hback]
        exact hφ t ht hvt a ha' b hb' x hx'
    refine ⟨fun a => ψ (unitVertex a), fun t ht hvt a ha b hb => ?_⟩
    have h := hψ _ ((hL _).2 ⟨t, ht, hvt, rfl⟩) _ (Finset.mem_map_of_mem _ ha) _
      (Finset.mem_map_of_mem _ hb)
    simpa only [hback] using h

/-- With the simplicial incidences and the signs of an orientation, the simplices of a triangulated
orientable three-manifold without boundary are exact above each of them. -/
theorem exists_isExactAbove (hor : IsOrientableManifold 3 M) (hb : manifoldBoundary 3 M = ∅)
    {σ : Type*} [Fintype σ] (face : σ → Finset (Fin T.numVertices)) (deg : σ → ℕ)
    (hinj : Function.Injective face) (hcard : ∀ s, (face s).card = deg s + 1)
    (hrange : ∀ A, (∃ q, face q = A) ↔ A ∈ T.complex.faces) :
    ∃ o : σ → ℤ, IsExactAbove (fun r s => face r ⊂ face s) deg 3
      (fun r s => simplexIncidence (face r) (face s)) o := by
  classical
  have hS := T.isSphereLinked hor.1 hb face deg hinj hcard hrange
  have hfacet : ∀ r s, simplexIncidence (face r) (face s) ≠ 0 →
      face r ⊆ face s ∧ deg s = deg r + 1 := fun r s h =>
    subset_of_simplexIncidence_ne_zero hcard h
  obtain ⟨ε, hε⟩ := T.exists_isOrientation_of_injective hor continuous_id Function.injective_id
  let o : σ → ℤ := fun s => if deg s = 3 then (-1) ^ (ε (face s)).val else 0
  refine ⟨o, isExactAbove_cofaces hS hfacet (fun r s => simplexIncidence_mul_self hcard)
    (simplexIncidence_sum_mul_faces hinj hS.exists_face) (fun h => (ite_ne_right_iff.1 h).1)
    (fun {s} hs => ?_) fun r => ?_⟩
  · simp only [o, if_pos hs]
    exact isUnit_one.neg.pow _
  by_cases hr : deg r = 2
  swap
  · refine Finset.sum_eq_zero fun t _ => of_not_not fun h => hr ?_
    have h1 := (hfacet r t (left_ne_zero_of_mul h)).2
    have h2 := (ite_ne_right_iff.1 (right_ne_zero_of_mul h)).1
    omega
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.1 (hS.card_top r hr)
  have hmem : ∀ t, t ∈ ({a, b} : Finset σ) ↔ face r ⊆ face t ∧ deg t = 3 := fun t => by
    rw [← heq, Finset.mem_filter]
    exact and_iff_right (Finset.mem_univ t)
  obtain ⟨hra, ha⟩ := (hmem a).1 (by simp)
  obtain ⟨hrb, hb'⟩ := (hmem b).1 (by simp)
  rw [← Finset.sum_subset (Finset.subset_univ {a, b}) (fun t _ ht => of_not_not fun h => ht ?_),
    Finset.sum_pair hab]
  swap
  · exact (hmem t).2 ⟨(hfacet r t (left_ne_zero_of_mul h)).1,
      (ite_ne_right_iff.1 (right_ne_zero_of_mul h)).1⟩
  have hX := T.isPLManifoldSet_geometricComplex hor.1
  have htets : ∀ t, deg t = 3 → face t ∈ T.tetraComplex.tets := fun t ht =>
    T.mem_tets.2 ⟨(hrange _).1 ⟨t, rfl⟩, by rw [hcard, ht]⟩
  have hsum := hε (face r) ((mem_triangles_iff hX).2 ⟨(hrange _).1 ⟨r, rfl⟩, by rw [hcard, hr]⟩)
    (face a) (Finset.mem_filter.2 ⟨htets a ha, hra⟩) (face b)
    (Finset.mem_filter.2 ⟨htets b hb', hrb⟩) fun e => hab (hinj e)
  have hsign : ∀ t, deg t = 3 → face r ⊆ face t → simplexIncidence (face r) (face t) =
      (-1) ^ (TetraComplex.faceSign (face t) (face r)).val := fun t ht hrt => by
    obtain ⟨w, hw, hwr⟩ := Finset.exists_of_ssubset (hS.ssubset hrt (by omega))
    have e : face r = (face t).erase w := Finset.eq_of_subset_of_card_le
      (fun z hz => Finset.mem_erase.2 ⟨fun e => hwr (e ▸ hz), hrt hz⟩)
      (by rw [Finset.card_erase_of_mem hw, hcard, hcard]; omega)
    rw [TetraComplex.faceSign, e, Finset.sdiff_erase hw, Finset.sdiff_self, insert_empty_eq,
      Finset.sum_singleton, Finset.sum_boole, simplexIncidence_erase hw, ZMod.val_natCast,
      ← neg_one_pow_eq_pow_mod_two, Finset.filter_erase, Finset.erase_eq_of_notMem (by simp)]
  simp only [o, if_pos ha, if_pos hb', hsign a ha hra, hsign b hb' hrb, ← pow_add]
  have key : ∀ p q p' q' : ZMod 2, p + q + (p' + q') = 1 →
      (-1 : ℤ) ^ (q.val + p.val) + (-1) ^ (q'.val + p'.val) = 0 := by decide
  exact key _ _ _ _ hsum

end Triangulation

end Canon
