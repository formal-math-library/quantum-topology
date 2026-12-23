/-
A simplicial complex in a vector space as a listed complex.
-/
import Canon.Lemmas.NormalSurfaces.Conjugacy.Interface
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.LinearAlgebra.AffineSpace.Independent
import Mathlib.Topology.Homeomorph.Lemmas

/-!
# Complexes in a vector space as listed complexes

A finite family of affinely independent sets of points, the hulls of two of which meet in the hull
of the common points, is the complex of a list: number the points, and send a point with barycentric
coordinates to its combination.  The labels are as many as the points and one more.

## Main results

* `LowDimensionalTopology.Tower.exists_listedComplex`: the list, the numbering and the homeomorphism.
-/

open Set Manifold3 NormalSurfaces.Conjugacy

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- Two families of weights of affinely independent points with one combination are equal. -/
theorem weights_eq {s : Finset V} (hs : AffineIndependent ℝ ((↑) : s → V)) {w w' : V → ℝ}
    (h1 : ∑ v ∈ s, w v = ∑ v ∈ s, w' v) (h2 : ∑ v ∈ s, w v • v = ∑ v ∈ s, w' v • v) :
    ∀ v ∈ s, w v = w' v := fun v hv => by
  have h := affineIndependent_iff.1 hs Finset.univ (fun x => w x - w' x)
    (by rw [Finset.univ_eq_attach, Finset.sum_attach s fun x => w x - w' x,
      Finset.sum_sub_distrib, h1, sub_self])
    (by
      rw [Finset.univ_eq_attach, Finset.sum_attach s fun x => (w x - w' x) • x]
      simp only [sub_smul, Finset.sum_sub_distrib, h2, sub_self])
    ⟨v, hv⟩ (Finset.mem_univ _)
  linarith

open scoped Classical in
/-- **A complex in a vector space is a listed complex.** -/
theorem exists_listedComplex (T : Finset (Finset V))
    (hind : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → V))
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
      convexHull ℝ ((s : Set V) ∩ u)) :
    ∃ (c : ℕ × List (List ℕ)) (p : ℕ → V), c.1 = (T.biUnion id).card ∧
      (∀ m ∈ c.2, (∀ k ∈ m, k < c.1) ∧ ∃ s ∈ T, ∀ v, v ∈ s ↔ ∃ k ∈ m, p k = v) ∧
      (∀ s ∈ T, ∃ m ∈ c.2, ∀ v, v ∈ s ↔ ∃ k ∈ m, p k = v) ∧
      (InjOn p (Iio c.1)) ∧
      ∃ e : tetrahedraSpace c ≃ₜ ↥(⋃ s ∈ T, convexHull ℝ (s : Set V)),
        ∀ x, (e x : V) = ∑ i : Fin (c.1 + 1), (x : Fin (c.1 + 1) → ℝ) i • p i := by
  set W := T.biUnion id with hW
  set n := W.card with hn
  set ε := W.equivFin
  let idx : V → ℕ := fun v => if hv : v ∈ W then (ε ⟨v, hv⟩ : ℕ) else n
  let p : ℕ → V := fun k => if hk : k < n then (ε.symm ⟨k, hk⟩ : V) else 0
  have hidx : ∀ v ∈ W, idx v < n ∧ p (idx v) = v := fun v hv => by
    have h1 : idx v < n := by simp only [idx, dif_pos hv]; exact Fin.is_lt _
    refine ⟨h1, ?_⟩
    simp only [idx, dif_pos hv, p]
    rw [dif_pos (Fin.is_lt _)]
    simp
  have hinj : InjOn p (Iio n) := fun j hj k hk h => by
    simp only [p, dif_pos (show j < n from hj), dif_pos (show k < n from hk)] at h
    simpa using congrArg Fin.val (ε.symm.injective (Subtype.ext h))
  have hsub : ∀ s ∈ T, s ⊆ W := fun s hs => Finset.subset_biUnion_of_mem id hs
  let lab : Finset V → List ℕ := fun s => s.toList.map idx
  set c : ℕ × List (List ℕ) := (n, T.toList.map lab)
  have hlab : ∀ s ∈ T, ∀ v, v ∈ s ↔ ∃ k ∈ lab s, p k = v := fun s hs v => by
    simp only [lab, List.mem_map, Finset.mem_toList]
    refine ⟨fun h => ⟨idx v, ⟨v, h, rfl⟩, (hidx v (hsub s hs h)).2⟩, ?_⟩
    rintro ⟨k, ⟨u, hu, rfl⟩, rfl⟩
    rwa [(hidx u (hsub s hs hu)).2]
  refine ⟨c, p, rfl, fun m hm => ?_, fun s hs =>
    ⟨lab s, List.mem_map.2 ⟨s, Finset.mem_toList.2 hs, rfl⟩, hlab s hs⟩, hinj, ?_⟩
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
    rw [Finset.mem_toList] at hs
    refine ⟨fun k hk => ?_, s, hs, hlab s hs⟩
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hk
    exact (hidx v (hsub s hs (Finset.mem_toList.1 hv))).1
  -- the coordinates at a point
  let at' : V → Fin (n + 1) := fun v => ⟨min (idx v) n, Nat.lt_succ_of_le (min_le_right _ _)⟩
  have hat : ∀ s ∈ T, ∀ v ∈ s, (at' v : ℕ) = idx v ∧ p (at' v) = v := fun s hs v hv => by
    have h := hidx v (hsub s hs hv)
    have e : (at' v : ℕ) = idx v := min_eq_left h.1.le
    exact ⟨e, by rw [e]; exact h.2⟩
  have hatinj : ∀ s ∈ T, InjOn at' (s : Set V) := fun s hs v hv u hu h => by
    rw [← (hat s hs v hv).2, ← (hat s hs u hu).2, h]
  have himg : ∀ s ∈ T, ∀ i : Fin (n + 1), i ∉ s.image at' → (i : ℕ) ∉ lab s := by
    intro s hs i hi hm
    refine hi ?_
    obtain ⟨v, hv, he⟩ := List.mem_map.1 hm
    rw [Finset.mem_toList] at hv
    exact Finset.mem_image.2 ⟨v, hv, Fin.ext ((hat s hs v hv).1.trans he)⟩
  have hsum : ∀ s ∈ T, ∀ x : Fin (n + 1) → ℝ, (∀ i : Fin (n + 1), (i : ℕ) ∉ lab s → x i = 0) →
      ∑ i, x i = ∑ v ∈ s, x (at' v) := fun s hs x hf => by
    rw [← Finset.sum_image (hatinj s hs)]
    exact (Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hf i (himg s hs i hi)).symm
  set F : (Fin (n + 1) → ℝ) → V := fun x => ∑ i, x i • p i with hF
  -- on a face
  have hface : ∀ s ∈ T, ∀ x : Fin (n + 1) → ℝ, x ∈ stdSimplex ℝ (Fin (n + 1)) →
      (∀ i : Fin (n + 1), (i : ℕ) ∉ lab s → x i = 0) →
      (∑ v ∈ s, x (at' v) = 1) ∧ ∑ v ∈ s, x (at' v) • v = F x := fun s hs x hx h0 => by
    refine ⟨(hsum s hs x h0).symm.trans hx.2, ?_⟩
    simp only [F]
    refine .trans ?_ (Finset.sum_subset (Finset.subset_univ (s.image at')) fun i _ hi => by
      rw [h0 i (himg s hs i hi), zero_smul])
    rw [Finset.sum_image (hatinj s hs)]
    exact Finset.sum_congr rfl fun v hv => by rw [(hat s hs v hv).2]
  have hmem : ∀ x : Fin (n + 1) → ℝ, x ∈ tetrahedraSpace c ↔ ∃ s ∈ T,
      x ∈ stdSimplex ℝ (Fin (n + 1)) ∧ ∀ i : Fin (n + 1), (i : ℕ) ∉ lab s → x i = 0 := fun x => by
    rw [mem_tetrahedraSpace (c := c)]
    simp [c]
  have hmaps : ∀ x ∈ tetrahedraSpace c, F x ∈ ⋃ s ∈ T, convexHull ℝ (s : Set V) := fun x hx => by
    obtain ⟨s, hs, hx, h0⟩ := (hmem x).1 hx
    obtain ⟨h1, h2⟩ := hface s hs x hx h0
    exact mem_iUnion₂.2 ⟨s, hs,
      Finset.mem_convexHull'.2 ⟨fun v => x (at' v), fun v _ => hx.1 _, h1, h2⟩⟩
  let G : tetrahedraSpace c → ↥(⋃ s ∈ T, convexHull ℝ (s : Set V)) := fun x =>
    ⟨F x, hmaps x x.2⟩
  have hG : Continuous G := Continuous.subtype_mk (by fun_prop) _
  have hbij : Function.Bijective G := by
    refine ⟨fun x y hxy => Subtype.ext ?_, fun ⟨z, hz⟩ => ?_⟩
    · obtain ⟨s, hs, hx, hx0⟩ := (hmem x.1).1 x.2
      obtain ⟨u, hu, hy, hy0⟩ := (hmem y.1).1 y.2
      obtain ⟨hx1, hx2⟩ := hface s hs _ hx hx0
      obtain ⟨hy1, hy2⟩ := hface u hu _ hy hy0
      have he : F x.1 = F y.1 := congrArg Subtype.val hxy
      have hz := hint s hs u hu ⟨Finset.mem_convexHull'.2 ⟨_, fun v _ => hx.1 _, hx1, hx2⟩,
        he ▸ Finset.mem_convexHull'.2 ⟨_, fun v _ => hy.1 _, hy1, hy2⟩⟩
      rw [← Finset.coe_inter] at hz
      obtain ⟨w, -, hw1, hw2⟩ := Finset.mem_convexHull'.1 hz
      let w' : V → ℝ := fun v => if v ∈ s ∩ u then w v else 0
      have hw' : ∀ r : Finset V, s ∩ u ⊆ r →
          ∑ v ∈ r, w' v = 1 ∧ ∑ v ∈ r, w' v • v = F x.1 := fun r hr =>
        ⟨(Finset.sum_subset hr fun v _ hv => if_neg hv).symm.trans
          ((Finset.sum_congr rfl fun v hv => if_pos hv).trans hw1),
         (Finset.sum_subset hr fun v _ hv => by simp only [w', if_neg hv, zero_smul]).symm.trans
          ((Finset.sum_congr rfl fun v hv => by simp only [w', if_pos hv]).trans hw2)⟩
      have ex := weights_eq (hind s hs) (hx1.trans (hw' s Finset.inter_subset_left).1.symm)
        (hx2.trans (hw' s Finset.inter_subset_left).2.symm)
      have ey := weights_eq (hind u hu) (hy1.trans (hw' u Finset.inter_subset_right).1.symm)
        ((hy2.trans he.symm).trans (hw' u Finset.inter_subset_right).2.symm)
      have key : ∀ (z : Fin (n + 1) → ℝ) (r : Finset V), r ∈ T →
          (∀ i : Fin (n + 1), (i : ℕ) ∉ lab r → z i = 0) → s ∩ u ⊆ r →
          (∀ v ∈ r, z (at' v) = w' v) →
          z = fun i : Fin (n + 1) => if (i : ℕ) < n then w' (p i) else 0 := by
        intro z r hr h0 hsr h
        funext i
        by_cases hi : (i : ℕ) ∈ lab r
        · obtain ⟨v, hv, he⟩ := List.mem_map.1 hi
          rw [Finset.mem_toList] at hv
          have h' := hat r hr v hv
          obtain rfl : at' v = i := Fin.ext (h'.1.trans he)
          rw [h v hv, if_pos (h'.1 ▸ (hidx v (hsub r hr hv)).1), h'.2]
        · rw [h0 i hi]
          split_ifs with hlt
          · refine (if_neg fun hm => hi ?_).symm
            obtain ⟨k, hk, hpk⟩ := (hlab r hr (p i)).1 (hsr hm)
            obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hk
            rw [← hinj (hidx v (hsub r hr (Finset.mem_toList.1 hv))).1 hlt hpk]
            exact hk
          · rfl
      rw [key x.1 s hs hx0 Finset.inter_subset_left ex,
        key y.1 u hu hy0 Finset.inter_subset_right ey]
    · obtain ⟨s, hs, hzs⟩ := mem_iUnion₂.1 hz
      obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1 hzs
      let x : Fin (n + 1) → ℝ := fun i => if (i : ℕ) ∈ lab s then w (p i) else 0
      have hxv : ∀ v ∈ s, x (at' v) = w v := fun v hv => by
        simp only [x, (hat s hs v hv).2]
        exact if_pos ((hat s hs v hv).1 ▸ List.mem_map_of_mem (Finset.mem_toList.2 hv))
      have h0 : ∀ i : Fin (n + 1), (i : ℕ) ∉ lab s → x i = 0 := fun i hi => if_neg hi
      have hx : x ∈ stdSimplex ℝ (Fin (n + 1)) := ⟨fun i => by
        simp only [x]
        split_ifs with hi
        · exact hw0 _ ((hlab s hs _).2 ⟨_, hi, rfl⟩)
        · rfl, (hsum s hs x h0).trans ((Finset.sum_congr rfl hxv).trans hw1)⟩
      refine ⟨⟨x, (hmem x).2 ⟨s, hs, hx, h0⟩⟩, Subtype.ext ?_⟩
      show F x = z
      rw [← (hface s hs x hx h0).2, ← hw2]
      exact Finset.sum_congr rfl fun v hv => by rw [hxv v hv]
  have : CompactSpace (tetrahedraSpace c) := isCompact_iff_compactSpace.1
    ((List.finite_toSet c.2).isCompact_biUnion fun l _ => by
      refine (isCompact_stdSimplex ℝ _).of_isClosed_subset ?_ fun _ h => h.1
      simp only [AbstractSimplicialComplex.closedFace, ofPred_and, ofPred_forall]
      exact (isClosed_stdSimplex ℝ _).inter
        (isClosed_iInter fun v => isClosed_iInter fun _ =>
          isClosed_eq (continuous_apply v) continuous_const))
  exact ⟨(isHomeomorph_iff_continuous_bijective.2 ⟨hG, hbij⟩).homeomorph G, fun x => rfl⟩

end LowDimensionalTopology.Tower
