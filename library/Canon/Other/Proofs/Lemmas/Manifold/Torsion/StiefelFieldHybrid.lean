import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BarycentreRegions
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.StiefelFieldSubdivision
import Mathlib.Topology.UrysohnsLemma

/-!
# Zeros of the mixed fields of a subdivision

Every mixture of the singular field of a triangulation with that of a linear subdivision vanishes
only in compact sets about the barycentres. The same holds for minus the singular field and the
field of a subdivision along flags, and a mixture that keeps minus the field near a set of vertices
vanishes only about the barycentres of the simplices not spanned by that set.

## Main results

* `Canon.SmoothTriangulation.exists_regions_mixField`;
* `Canon.SmoothTriangulation.exists_regions_hybrid`.
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff unitInterval

namespace Canon.SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [Nonempty M] [T2Space M] (T T' : SmoothTriangulation n M)

omit [Nonempty M] [T2Space M] in
/-- A zero of the field of a simplex has all its non-zero coordinates equal. -/
theorem eq_of_simplexField_eq_zero {V : Type*} [Fintype V] {y : V → ℝ} (h : simplexField y = 0)
    {i j : V} (hi : y i ≠ 0) (hj : y j ≠ 0) : y i = y j := by
  have hi' := (mul_eq_zero.1 (congrFun h i)).resolve_left hi
  have hj' := (mul_eq_zero.1 (congrFun h j)).resolve_left hj
  linarith

/-- Mixtures of the singular field and the field of a subdivision vanish only in disjoint compact
sets about the barycentres, at points of the open simplices. -/
theorem exists_regions_mixField (hn : 2 ≤ n) (p : Fin T'.numVertices → Fin T.numVertices → ℝ)
    (hp : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
        T'.homeo x = T.homeo y) :
    ∃ U A : Finset (Fin T.numVertices) → Set M,
      (∀ s ∈ T.complex.faces, IsOpen (U s) ∧ ContractibleSpace (U s) ∧ IsCompact (A s) ∧
        A s ⊆ U s ∧ IsPreconnected (U s \ A s) ∧
        (∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p}))) ∧
        (∀ x y : geometricRealization T.complex, T.homeo x ∈ A s → ∀ t ∈ Icc (0 : ℝ) 1,
          (y : Fin T.numVertices → ℝ) = t • simplexBarycentre s + (1 - t) • x.1 →
            T.homeo y ∈ A s) ∧ U s ⊆ T.barycentreStar s ∧
        ∀ q ∉ A s, ∃ U' ⊆ U s, IsOpen U' ∧ ContractibleSpace U' ∧ A s ⊆ U' ∧ q ∉ U' ∧
          ∃ p ∈ A s, Nonempty (↥(U' \ A s) ≃ₜ ↥(U' \ {p}))) ∧
      T.complex.faces.PairwiseDisjoint U ∧
      ∀ q, ∀ a ∈ Icc (0 : ℝ) 1, T.mixField T' p 1 a q = 0 →
        ∃ s ∈ T.complex.faces,
          (∀ i, i ∈ s ↔ (T.homeo.symm q).1 i ≠ 0) ∧ q ∈ A s := by
  classical
  choose c hc hcp using fun s' : {s // s ∈ T'.complex.faces} =>
    T.exists_face_of_subdivision T' p hp s'.2
  choose d hd hmargin using fun s' => exists_margin_convex_simplexField p s'.1 (c s') (hcp s')
  obtain ⟨δ, hδ, hδd⟩ := exists_pos_le d hd
  obtain ⟨U, A, hUA, hdis, hcover⟩ := T.toTriangulation.exists_regions_collar hn hδ
  refine ⟨U, A, hUA, hdis, fun q a ha hq => ?_⟩
  obtain ⟨-, -, -, hz⟩ := T.mixField_spec T' p hp 1
  obtain ⟨s', hs', hx⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  obtain ⟨y, hy, hyq⟩ := hp (T'.homeo.symm q)
  rw [T'.homeo.apply_symm_apply] at hyq
  have h0 := hz a q hq s' hs' _ hx (by rw [← hy, T.extend_apply, hyq])
  obtain ⟨s, hs, hys, hA⟩ := hcover y fun i ⟨hi0, hiδ⟩ => by
    rw [hy] at hi0 hiδ
    have hi : i ∈ c ⟨s', hs'⟩ := by
      by_contra hn
      exact hi0.ne' ((sum_smul_mem_closedSimplex_of_mem (hcp ⟨s', hs'⟩) hx).2 i hn)
    exact (hmargin ⟨s', hs'⟩ _ hx i hi hi0 (hiδ.trans_le (hδd _)) a ha).ne'
      (by simpa using congrFun h0 i)
  obtain ⟨y', hy', he⟩ := (hUA s hs).2.2.2.2.2.2.2.1 ((hUA s hs).2.2.2.1 hA)
  obtain rfl := T.homeo.injective he
  refine ⟨s, hs, fun i => ?_, hyq ▸ hA⟩
  rw [hyq, T.homeo.symm_apply_apply]
  exact ⟨fun hi => (hy' i hi).1.ne', fun hi => by_contra fun h => hi (hys.2 i h)⟩

/-- For a subdivision along flags and a set `C` of vertices, some cut-off `χ` is zero where the
greatest coordinate exceeds all those outside `C` by a margin and one where one of them comes close
to it, and every mixture of minus the singular field and the field of the subdivision below `χ`
vanishes only in the subcomplex spanned by `C` and in disjoint compact sets about the barycentres
of the other simplices, at points of their dual blocks. -/
theorem exists_regions_hybrid [CompactSpace M] (hn : 2 ≤ n)
    (p : Fin T'.numVertices → Fin T.numVertices → ℝ)
    (hp : ∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin T'.numVertices → ℝ) v • p v ∧
        T'.homeo x = T.homeo y)
    (hord : ∀ s' ∈ T'.complex.faces, ∀ i j,
      (∀ v ∈ s', p v i ≤ p v j) ∨ ∀ v ∈ s', p v j ≤ p v i)
    (C : Finset (Fin T.numVertices)) :
    ∃ (U A : Finset (Fin T.numVertices) → Set M) (θ : ℝ) (χ : C(M, ℝ)), 0 < θ ∧
      θ ≤ 1 / (4 * T.numVertices) ∧
      (∀ q, χ q ∈ Icc (0 : ℝ) 1) ∧
      (∀ x : geometricRealization T.complex,
        (∀ j ∉ C, ∃ i, x.1 j + 2 * θ ≤ x.1 i) → χ (T.homeo x) = 0) ∧
      (∀ x : geometricRealization T.complex,
        (∃ j ∉ C, ∀ i, x.1 i ≤ x.1 j + θ) → χ (T.homeo x) = 1) ∧
      (∀ s ∈ T.complex.faces, IsOpen (U s) ∧ ContractibleSpace (U s) ∧ IsCompact (A s) ∧
        A s ⊆ U s ∧ IsPreconnected (U s \ A s) ∧
        (∃ p ∈ A s, Nonempty (↥(U s \ A s) ≃ₜ ↥(U s \ {p}))) ∧
        (∀ x y : geometricRealization T.complex, T.homeo x ∈ A s → ∀ t ∈ Icc (0 : ℝ) 1,
          (y : Fin T.numVertices → ℝ) = t • simplexBarycentre s + (1 - t) • x.1 →
            T.homeo y ∈ A s) ∧ U s ⊆ T.barycentreStar s ∧
        ∀ q ∉ A s, ∃ U' ⊆ U s, IsOpen U' ∧ ContractibleSpace U' ∧ A s ⊆ U' ∧ q ∉ U' ∧
          ∃ p ∈ A s, Nonempty (↥(U' \ A s) ≃ₜ ↥(U' \ {p}))) ∧
      T.complex.faces.PairwiseDisjoint U ∧
      ∀ (x : geometricRealization T.complex) (t : ℝ), t ∈ Icc (0 : ℝ) 1 →
        T.mixField T' p (-1) (t * χ (T.homeo x)) (T.homeo x) = 0 →
        (∀ i ∉ C, x.1 i = 0) ∨ ∃ s ∈ T.complex.faces, ¬s ⊆ C ∧
          (∀ i, i ∈ s ↔ ∀ j, x.1 j ≤ x.1 i) ∧ T.homeo x ∈ A s := by
  classical
  choose c hc hcp using fun s' : {s // s ∈ T'.complex.faces} =>
    T.exists_face_of_subdivision T' p hp s'.2
  choose d hd hmargin using fun s' => exists_margin_convex_neg_simplexField p s'.1 (c s') (hcp s')
    (hord _ s'.2)
  obtain ⟨δ₀, hδ₀, hδd₀⟩ := exists_pos_le d hd
  have hN : (0 : ℝ) < T.numVertices := by
    obtain ⟨t, ht, -⟩ := mem_iUnion₂.1 (T.homeo.symm (Classical.arbitrary M)).2
    obtain ⟨i, -⟩ := (T.complex.isRelLowerSet_faces ht).1
    exact_mod_cast i.pos
  obtain ⟨δ, hδ, hδd, hδN⟩ : ∃ δ > 0, (∀ i, δ ≤ d i) ∧ δ ≤ 1 / (2 * T.numVertices) :=
    ⟨min δ₀ (1 / (2 * T.numVertices)), lt_min hδ₀ (by positivity),
      fun i => (min_le_left _ _).trans (hδd₀ i), min_le_right _ _⟩
  obtain ⟨U, A, hUA, hdis, hcover⟩ := T.toTriangulation.exists_regions_dualCollar hn hδ
  -- the cut-off
  have hev : ∀ i, Continuous fun x : geometricRealization T.complex => x.1 i := fun i =>
    (continuous_apply i).comp continuous_subtype_val
  have hcl₀ : IsClosed {x : geometricRealization T.complex |
      ∀ j ∉ C, ∃ i, x.1 j + 2 * (δ / 2) ≤ x.1 i} := by
    simp only [ofPred_forall, ofPred_exists]
    exact isClosed_iInter fun j => isClosed_iInter fun _ => isClosed_iUnion_of_finite fun i =>
      isClosed_le ((hev j).add continuous_const) (hev i)
  have hcl₁ : IsClosed {x : geometricRealization T.complex |
      ∃ j ∉ C, ∀ i, x.1 i ≤ x.1 j + δ / 2} := by
    have e : {x : geometricRealization T.complex | ∃ j ∉ C, ∀ i, x.1 i ≤ x.1 j + δ / 2} =
        ⋃ j : {j // j ∉ C}, ⋂ i, {x | x.1 i ≤ x.1 j.1 + δ / 2} := by
      ext x; simp
    rw [e]
    exact isClosed_iUnion_of_finite fun j => isClosed_iInter fun i =>
      isClosed_le (hev i) ((hev j.1).add continuous_const)
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_continuous_zero_one_of_isClosed
    (T.homeo.isClosedMap _ hcl₀) (T.homeo.isClosedMap _ hcl₁)
    ((disjoint_image_iff T.homeo.injective).2 (Set.disjoint_left.2 fun x h0 ⟨j, hj, h1⟩ => by
      obtain ⟨i, hi⟩ := h0 j hj
      linarith [h1 i]))
  refine ⟨U, A, δ / 2, χ, half_pos hδ, ?_, hχI, fun x hx => hχ0 (mem_image_of_mem _ hx),
    fun x hx => hχ1 (mem_image_of_mem _ hx), hUA, hdis, fun x t ht hq => ?_⟩
  · calc δ / 2 ≤ 1 / (2 * (T.numVertices : ℝ)) / 2 := by linarith
      _ = 1 / (4 * T.numVertices) := by ring
  set q := T.homeo x with hqdef
  by_cases hC : ∀ i ∉ C, x.1 i = 0
  · exact Or.inl hC
  refine Or.inr ?_
  obtain ⟨-, -, -, hz⟩ := T.mixField_spec T' p hp (-1)
  obtain ⟨s', hs', hx'⟩ := mem_iUnion₂.1 (T'.homeo.symm q).2
  obtain ⟨y, hy, hyq⟩ := hp (T'.homeo.symm q)
  rw [T'.homeo.apply_symm_apply] at hyq
  have hyx : y = x := T.homeo.injective hyq.symm
  subst hyx
  have h0 := hz _ q hq s' hs' _ hx' (by rw [← hy, T.extend_apply])
  have ha : t * χ q ∈ Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg ht.1 (hχI q).1, mul_le_one₀ ht.2 (hχI q).1 (hχI q).2⟩
  have hgap : ∀ i j, (∀ w, y.1 w ≤ y.1 i) → y.1 j < y.1 i → δ ≤ y.1 i - y.1 j := by
    intro i j hmax hji
    by_contra hlt
    rw [hy] at hmax hji hlt
    refine (hmargin ⟨s', hs'⟩ _ hx' i j hmax hji ((not_le.1 hlt).trans_le (hδd _)) _ ha).ne' ?_
    have hi := congrFun h0 i
    have hj := congrFun h0 j
    simp only [Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hi hj
    linarith
  obtain ⟨s, hs, hmax, hA⟩ := hcover y hgap
  refine ⟨s, hs, fun hsC => hC fun i hi => ?_, hmax, hA⟩
  -- all greatest coordinates lie in `C`: there the mixture is minus the singular field
  obtain ⟨m, hm⟩ := (T.complex.isRelLowerSet_faces hs).1
  have hlt : ∀ j, j ∉ s → y.1 j < y.1 m := fun j hj =>
    ((hmax m).1 hm j).lt_of_ne fun e => hj ((hmax j).2 fun w => ((hmax m).1 hm w).trans_eq e.symm)
  have hχq : χ q = 0 := hχ0 (mem_image_of_mem _ fun j hj => ⟨m, by
    linarith [hgap m j ((hmax m).1 hm) (hlt j fun h => hj (hsC h))]⟩)
  rw [hχq, mul_zero] at h0
  by_contra hne
  simp only [sub_zero, one_smul, zero_smul, add_zero, neg_smul, neg_eq_zero, ← hy] at h0
  have hm0 : y.1 m ≠ 0 := fun e => by
    obtain ⟨r, -, hr⟩ := mem_iUnion₂.1 y.2
    exact hne (le_antisymm (((hmax m).1 hm i).trans_eq e) (hr.1.1 i))
  exact (hlt i fun h => hi (hsC h)).ne (eq_of_simplexField_eq_zero h0 hne hm0)

end Canon.SmoothTriangulation

end
