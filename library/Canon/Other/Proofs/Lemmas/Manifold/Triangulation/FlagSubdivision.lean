import Canon.Other.Proofs.Lemmas.Manifold.FlagTriangulation
import Canon.Other.Proofs.Lemmas.Manifold.Triangulation.SmoothSubdivision

/-!
# The barycentric subdivision of a smooth triangulation

The chains of faces of a complex are a complex whose realisation is that of the complex, a chain
going to the simplex on the barycentres of its faces. Read through a smooth triangulation this is
again a smooth triangulation, its cells subdivide those of the triangulation, and the faces within
a given set of vertices span the full subcomplex on that set.

## Main results

* `Canon.eq_zero_of_sum_smul_simplexBarycentre_eq_zero`: barycentres along a chain are independent;
* `Canon.exists_chain_realization`;
* `Canon.SmoothTriangulation.exists_flagSubdivision`.
-/

noncomputable section

open Set Function Topology
open scoped Manifold

namespace Canon

variable {V : Type*} [Fintype V] [DecidableEq V] {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [DecidableEq ι] in
/-- Weights on the members of a family of sets as weights on sets. -/
theorem exists_weights_simplexBarycentre {F : ι → Finset V} (hinj : Injective F)
    (hne : ∀ i, (F i).Nonempty) {a : ι → ℝ} (ha : ∀ i, 0 ≤ a i)
    (hc : ∀ i j, a i ≠ 0 → a j ≠ 0 → F i ⊆ F j ∨ F j ⊆ F i) :
    ∃ A : Finset V → ℝ, (∀ S, 0 ≤ A S) ∧ IsChain (· ⊆ ·) {S | A S ≠ 0} ∧ A ∅ = 0 ∧
      (∀ i, A (F i) = a i) ∧
      ∑ S, A S • simplexBarycentre S = ∑ i, a i • simplexBarycentre (F i) := by
  classical
  refine ⟨fun S => ∑ i with F i = S, a i, fun S => Finset.sum_nonneg fun i _ => ha i, ?_, ?_,
    fun i => ?_, ?_⟩
  · intro S hS S' hS' _
    obtain ⟨i, hi, hai⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS
    obtain ⟨j, hj, haj⟩ := Finset.exists_ne_zero_of_sum_ne_zero hS'
    rw [← (Finset.mem_filter.1 hi).2, ← (Finset.mem_filter.1 hj).2]
    exact hc i j hai haj
  · exact Finset.sum_eq_zero fun i hi => absurd (Finset.mem_filter.1 hi).2 (hne i).ne_empty
  · show ∑ j with F j = F i, a j = a i
    exact Finset.sum_eq_single i (fun j hj hji => absurd (hinj (Finset.mem_filter.1 hj).2) hji)
      fun h => absurd (Finset.mem_filter.2 ⟨Finset.mem_univ i, (rfl : F i = F i)⟩) h
  · simp only [Finset.sum_smul]
    rw [← Finset.sum_fiberwise Finset.univ F fun i => a i • simplexBarycentre (F i)]
    exact Finset.sum_congr rfl fun S _ => Finset.sum_congr rfl fun i hi => by
      rw [(Finset.mem_filter.1 hi).2]

omit [DecidableEq ι] in
/-- Weights on a chain of non-empty sets are fixed by the point they give. -/
theorem eq_of_sum_smul_simplexBarycentre_comp {F : ι → Finset V} (hinj : Injective F)
    (hne : ∀ i, (F i).Nonempty) {a b : ι → ℝ} (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (hca : ∀ i j, a i ≠ 0 → a j ≠ 0 → F i ⊆ F j ∨ F j ⊆ F i)
    (hcb : ∀ i j, b i ≠ 0 → b j ≠ 0 → F i ⊆ F j ∨ F j ⊆ F i)
    (h : ∑ i, a i • simplexBarycentre (F i) = ∑ i, b i • simplexBarycentre (F i)) : a = b := by
  obtain ⟨A, hA, hA', hA₀, hAa, hAs⟩ := exists_weights_simplexBarycentre hinj hne ha hca
  obtain ⟨B, hB, hB', hB₀, hBb, hBs⟩ := exists_weights_simplexBarycentre hinj hne hb hcb
  have e := eq_of_sum_smul_simplexBarycentre hA hB hA' hB' hA₀ hB₀ (hAs.trans (h.trans hBs.symm))
  funext i
  rw [← hAa, ← hBb, e]

omit [DecidableEq ι] in
/-- The barycentres of a chain of non-empty sets are linearly independent. -/
theorem eq_zero_of_sum_smul_simplexBarycentre_eq_zero {F : ι → Finset V} (hinj : Injective F)
    (hne : ∀ i, (F i).Nonempty) {w : ι → ℝ}
    (hc : ∀ i j, w i ≠ 0 → w j ≠ 0 → F i ⊆ F j ∨ F j ⊆ F i)
    (h : ∑ i, w i • simplexBarycentre (F i) = 0) : w = 0 := by
  have hs : ∀ {r : ℝ}, max r 0 ≠ 0 → r ≠ 0 := fun hr e => hr (by simp [e])
  have hs' : ∀ {r : ℝ}, max (-r) 0 ≠ 0 → r ≠ 0 := fun hr e => hr (by simp [e])
  have e := eq_of_sum_smul_simplexBarycentre_comp hinj hne (a := fun i => max (w i) 0)
    (b := fun i => max (-w i) 0) (fun i => le_max_right _ _) (fun i => le_max_right _ _)
    (fun i j hi hj => hc i j (hs hi) (hs hj)) (fun i j hi hj => hc i j (hs' hi) (hs' hj)) <| by
      rw [← sub_eq_zero, ← Finset.sum_sub_distrib, ← h]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← sub_smul]
      congr 1
      rcases le_total (w i) 0 with hi | hi <;> simp [hi]
  funext i
  have hi := congrFun e i
  rcases le_total (w i) 0 with h' | h' <;> simp_all

omit [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V] in
/-- A finite non-empty chain of sets has a greatest member. -/
theorem exists_forall_subset_of_chain {F : ι → Finset V} {s : Finset ι} (hs : s.Nonempty)
    (hc : ∀ i ∈ s, ∀ j ∈ s, F i ⊆ F j ∨ F j ⊆ F i) : ∃ t ∈ s, ∀ i ∈ s, F i ⊆ F t := by
  obtain ⟨t, ht, hmax⟩ := s.exists_max_image (fun i => (F i).card) hs
  refine ⟨t, ht, fun i hi => (hc i hi t ht).elim id fun h => ?_⟩
  rw [Finset.eq_of_subset_of_card_le h (hmax i hi)]

/-- The realisation of the complex of chains of faces of a complex is that of the complex. -/
theorem exists_chain_realization (K : AbstractSimplicialComplex V) :
    ∃ (N : ℕ) (F : Fin N → Finset V) (C : AbstractSimplicialComplex (Fin N))
      (e : geometricRealization C ≃ₜ geometricRealization K),
      Injective F ∧ range F = K.faces ∧
      (∀ s, s ∈ C.faces ↔ s.Nonempty ∧ ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v) ∧
      ∀ x, (e x : V → ℝ) = ∑ v, (x : Fin N → ℝ) v • simplexBarycentre (F v) := by
  classical
  let P : Finset (Finset V) := Finset.univ.filter fun s => s ∈ K.faces
  let F : Fin P.card → Finset V := fun v => (P.equivFin.symm v).1
  have hinj : Injective F := Subtype.val_injective.comp P.equivFin.symm.injective
  have hF : ∀ v, F v ∈ K.faces := fun v => (Finset.mem_filter.1 (P.equivFin.symm v).2).2
  have hne : ∀ v, (F v).Nonempty := fun v => (K.isRelLowerSet_faces (hF v)).1
  have hsurj : ∀ s ∈ K.faces, ∃ v, F v = s := fun s hs =>
    ⟨P.equivFin ⟨s, Finset.mem_filter.2 ⟨Finset.mem_univ s, hs⟩⟩, by simp [F]⟩
  let C : AbstractSimplicialComplex (Fin P.card) :=
    { faces := {s | s.Nonempty ∧ ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v}
      isRelLowerSet_faces := fun {s} hs =>
        ⟨hs.1, fun t hts ht => ⟨ht, fun v hv w hw => hs.2 v (hts hv) w (hts hw)⟩⟩
      singleton_mem := fun v => ⟨Finset.singleton_nonempty v, by simp⟩ }
  have hmaps : ∀ x ∈ geometricRealization C,
      ∑ v, x v • simplexBarycentre (F v) ∈ geometricRealization K := fun x hx => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    obtain ⟨t, -, htmax⟩ := exists_forall_subset_of_chain hs.1 hs.2
    refine mem_iUnion₂.2 ⟨F t, hF t, ⟨(convex_stdSimplex ℝ V).sum_mem (fun v _ => hxs.1.1 v)
      hxs.1.2 fun v _ => (simplexBarycentre_mem_stdSimplex (hne v)).1, fun k hk => ?_⟩⟩
    rw [Finset.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v ∈ s
    · simp [simplexBarycentre, show k ∉ F v from fun h => hk (htmax v hv h)]
    · simp [hxs.2 v hv]
  have hchain : ∀ x ∈ geometricRealization C, ∀ v w, x v ≠ 0 → x w ≠ 0 →
      F v ⊆ F w ∨ F w ⊆ F v := fun x hx v w hv hw => by
    obtain ⟨s, hs, hxs⟩ := mem_iUnion₂.1 hx
    exact hs.2 v (by_contra fun h => hv (hxs.2 v h)) w (by_contra fun h => hw (hxs.2 w h))
  have hnn : ∀ x ∈ geometricRealization C, ∀ v, (0 : ℝ) ≤ x v := fun x hx v => by
    obtain ⟨s, -, hxs⟩ := mem_iUnion₂.1 hx
    exact hxs.1.1 v
  let G : geometricRealization C → geometricRealization K := fun x =>
    ⟨∑ v, (x : Fin P.card → ℝ) v • simplexBarycentre (F v), hmaps x x.2⟩
  have hG : Continuous G := Continuous.subtype_mk (continuous_finsetSum _ fun v _ =>
    ((continuous_apply v).comp continuous_subtype_val).smul continuous_const) _
  have hbij : Bijective G := by
    refine ⟨fun x y h => Subtype.ext ?_, fun y => ?_⟩
    · exact eq_of_sum_smul_simplexBarycentre_comp hinj hne (hnn x x.2) (hnn y y.2)
        (hchain x x.2) (hchain y y.2) (congrArg Subtype.val h)
    obtain ⟨t, ht, hyt⟩ := mem_iUnion₂.1 y.2
    obtain ⟨a, ha, hc, hsupp, hsum⟩ := exists_sum_smul_simplexBarycentre hyt.1.1
    have hface : ∀ S, a S ≠ 0 → ∃ v, F v = S := fun S hS => hsurj S
      ((K.isRelLowerSet_faces ht).2 (fun k hk => by
        by_contra h
        exact (hsupp S hS).2 k hk (hyt.2 k h)) (hsupp S hS).1)
    let x : Fin P.card → ℝ := fun v => a (F v)
    have hsumx : ∑ v, x v • simplexBarycentre (F v) = (y : V → ℝ) := by
      refine Eq.trans ?_ hsum
      rw [← Finset.sum_image (f := fun S => a S • simplexBarycentre S) hinj.injOn]
      refine Finset.sum_subset (Finset.subset_univ _) fun S _ hS => ?_
      rw [show a S = 0 from by_contra fun h => hS (by
        obtain ⟨v, rfl⟩ := hface S h
        exact Finset.mem_image_of_mem F (Finset.mem_univ v)), zero_smul]
    have hx1 : ∑ v, x v = 1 := by
      rw [← hyt.1.2, ← hsumx]
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun v _ => by
        rw [← Finset.mul_sum, (simplexBarycentre_mem_stdSimplex (hne v)).1.2, mul_one]
    let s := Finset.univ.filter fun v => x v ≠ 0
    have hs : s ∈ C.faces := by
      refine ⟨?_, fun v hv w hw => ?_⟩
      · obtain ⟨v, -, hv⟩ := Finset.exists_ne_zero_of_sum_ne_zero (hx1.trans_ne one_ne_zero)
        exact ⟨v, Finset.mem_filter.2 ⟨Finset.mem_univ v, hv⟩⟩
      · exact hc.total (Finset.mem_filter.1 hv).2 (Finset.mem_filter.1 hw).2
    exact ⟨⟨x, mem_iUnion₂.2 ⟨s, hs, ⟨fun v => ha _, hx1⟩, fun v hv => by simpa [s] using hv⟩⟩,
      Subtype.ext hsumx⟩
  have hcpt : CompactSpace (geometricRealization C) :=
    isCompact_iff_compactSpace.1 ((Set.toFinite C.faces).isCompact_biUnion fun s _ =>
      (isCompact_stdSimplex ℝ _).of_isClosed_subset (isClosed_closedSimplex s) fun x hx => hx.1)
  refine ⟨P.card, F, C, Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective G hbij) hG,
    hinj, ?_, fun _ => Iff.rfl, fun _ => rfl⟩
  ext s
  exact ⟨fun ⟨v, hv⟩ => hv ▸ hF v, hsurj s⟩

namespace SmoothTriangulation

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) 1 M] [T2Space M] [CWComplex (univ : Set M)] (T : SmoothTriangulation n M)

/-- The barycentric subdivision of a smooth triangulation: its vertices are at the barycentres of
all faces, its simplices are the chains, its barycentric cells subdivide those of the
triangulation, and the faces within a set of vertices span the subcomplex on that set. -/
theorem exists_flagSubdivision (hT : T.IsCellStructure) :
    ∃ (T' : SmoothTriangulation n M) (X' : CellularSubdivision M)
      (F : Fin T'.numVertices → Finset (Fin T.numVertices)),
      (letI := X'.cw; T'.IsBarycentricCellStructure) ∧
      (∀ x : geometricRealization T'.complex, ∃ y : geometricRealization T.complex,
        (y : Fin T.numVertices → ℝ) =
            ∑ v, (x : Fin T'.numVertices → ℝ) v • simplexBarycentre (F v) ∧
          T'.homeo x = T.homeo y) ∧
      (∀ v, (F v).Nonempty) ∧ Injective F ∧ range F = T.complex.faces ∧
      (∀ s, s ∈ T'.complex.faces ↔ s.Nonempty ∧ ∀ v ∈ s, ∀ w ∈ s, F v ⊆ F w ∨ F w ⊆ F v) ∧
      ∀ Q : Finset (Fin T.numVertices),
        T'.simplex (Finset.univ.filter fun v => F v ⊆ Q) = T.simplex Q := by
  classical
  obtain ⟨N, F, C, e, hinj, hrange, hC, he⟩ := exists_chain_realization T.complex
  have hF : ∀ v, F v ∈ T.complex.faces := fun v => hrange ▸ mem_range_self v
  have hne : ∀ v, (F v).Nonempty := fun v => (T.complex.isRelLowerSet_faces (hF v)).1
  have hh : ∀ x : geometricRealization C, ∃ y : geometricRealization T.complex,
      (y : Fin T.numVertices → ℝ) = ∑ v, (x : Fin N → ℝ) v • simplexBarycentre (F v) ∧
        (e.trans T.homeo) x = T.homeo y := fun x => ⟨e x, he x, rfl⟩
  obtain ⟨⟨T₁, hc, hd⟩, hT'⟩ := T.exists_smooth_of_linear C (e.trans T.homeo)
    (fun v => simplexBarycentre (F v))
    (fun s hs => by
      obtain ⟨hs₁, hs₂⟩ := (hC s).1 hs
      obtain ⟨t, -, htmax⟩ := exists_forall_subset_of_chain hs₁ hs₂
      exact ⟨F t, hF t, fun v hv =>
        closedSimplex_mono (htmax v hv) (simplexBarycentre_mem_stdSimplex (hne v))⟩) hh
    fun s hs w _ hws hzero => eq_zero_of_sum_smul_simplexBarycentre_eq_zero hinj hne
      (fun v u hv hu => ((hC s).1 hs).2 v (by_contra fun h => hv (hws v h)) u
        (by_contra fun h => hu (hws u h))) hzero
  obtain rfl : T₁ = ⟨N, C, e.trans T.homeo⟩ := hT'
  let T' : SmoothTriangulation n M := ⟨⟨N, C, e.trans T.homeo⟩, hc, hd⟩
  obtain ⟨X', hX'⟩ := T.exists_cellularSubdivision hT T' fun s hs => by
    obtain ⟨hs₁, hs₂⟩ := (hC s).1 hs
    obtain ⟨t, hts, htmax⟩ := exists_forall_subset_of_chain hs₁ hs₂
    refine ⟨F t, hF t, ?_⟩
    rintro _ ⟨x, ⟨hx, hpos⟩, rfl⟩
    have hoff : ∀ k ∉ F t, ∀ v, (x : Fin N → ℝ) v * simplexBarycentre (F v) k = 0 := by
      intro k hk v
      by_cases hv : v ∈ s
      · simp [simplexBarycentre, show k ∉ F v from fun h => hk (htmax v hv h)]
      · rw [show (x : Fin N → ℝ) v = 0 from hx.2 v hv, zero_mul]
    refine ⟨e x, ⟨⟨?_, fun k hk => ?_⟩, fun k hk => ?_⟩, rfl⟩
    · obtain ⟨u, -, hu⟩ := mem_iUnion₂.1 (e x).2
      exact hu.1
    · rw [he, Finset.sum_apply]
      exact Finset.sum_eq_zero fun v _ => hoff k hk v
    · rw [he, Finset.sum_apply]
      refine lt_of_lt_of_le (mul_pos (hpos t hts) ?_) (Finset.single_le_sum
        (f := fun v => (x : Fin N → ℝ) v * simplexBarycentre (F v) k)
        (fun v _ => mul_nonneg (hx.1.1 v) ((simplexBarycentre_mem_stdSimplex (hne v)).1.1 k))
        (Finset.mem_univ t))
      exact (simplexBarycentre_mem_openSimplex (hne t)).2 k hk
  refine ⟨T', X', F, hX', hh, hne, hinj, hrange, hC, fun Q => ?_⟩
  have key : ∀ x : geometricRealization C,
      (x : Fin N → ℝ) ∈ closedSimplex (Finset.univ.filter fun v => F v ⊆ Q) ↔
        (e x : Fin T.numVertices → ℝ) ∈ closedSimplex Q := by
    intro x
    obtain ⟨u, -, hu⟩ := mem_iUnion₂.1 x.2
    obtain ⟨u', -, hu'⟩ := mem_iUnion₂.1 (e x).2
    have hterm : ∀ k v, (0 : ℝ) ≤ (x : Fin N → ℝ) v * simplexBarycentre (F v) k := fun k v =>
      mul_nonneg (hu.1.1 v) ((simplexBarycentre_mem_stdSimplex (hne v)).1.1 k)
    refine ⟨fun h => ⟨hu'.1, fun k hk => ?_⟩, fun h => ⟨hu.1, fun v hv => ?_⟩⟩
    · rw [he, Finset.sum_apply]
      refine Finset.sum_eq_zero fun v _ => ?_
      by_cases hv : F v ⊆ Q
      · simp [simplexBarycentre, show k ∉ F v from fun h => hk (hv h)]
      · simp [h.2 v (by simp [hv])]
    · obtain ⟨k, hk, hkQ⟩ := Finset.not_subset.1
        (show ¬F v ⊆ Q from fun h' => hv (by simp [h']))
      have h0 := h.2 k hkQ
      rw [he, Finset.sum_apply] at h0
      exact (mul_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun v _ => hterm k v).1 h0 v
        (Finset.mem_univ v))).resolve_right
          ((simplexBarycentre_mem_openSimplex (hne v)).2 k hk).ne'
  ext m
  constructor
  · rintro ⟨x, hx, rfl⟩
    exact ⟨e x, (key x).1 hx, rfl⟩
  · rintro ⟨y, hy, rfl⟩
    exact ⟨e.symm y, (key _).2 (by rw [e.apply_symm_apply]; exact hy),
      congrArg T.homeo (e.apply_symm_apply y)⟩

end SmoothTriangulation

end Canon

end
