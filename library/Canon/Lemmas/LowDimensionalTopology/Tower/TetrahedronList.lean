/-
The four-point simplices of a complex as a list of tetrahedra.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ListedComplex
import Canon.Lemmas.NormalSurfaces.Conjugacy.EdgeImage
import Canon.Manifold3.SphereRecognition

/-!
# Complexes as lists of tetrahedra

Numbering the vertices from one turns affinely independent four-point simplices meeting in common
faces into a list of tetrahedra, whose space of weights goes linearly and one to one onto their
union.  A point in two simplices has its weights in their common face, so every subcomplex is a
union of faces.

## Main results

* `LowDimensionalTopology.Tower.exists_tetrahedronList_numbered`, `LowDimensionalTopology.Tower.exists_tetrahedronList`.
-/

open Set Function NormalSurfaces NormalSurfaces.Conjugacy Manifold3

noncomputable section

namespace LowDimensionalTopology.Tower

variable {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]

open scoped Classical in
/-- Simplices of four points as a list over the numbers of their vertices from one, with the linear
map that takes a number to its point. -/
theorem exists_numbering (T : Finset (Finset W)) (h4 : ∀ s ∈ T, s.card = 4) :
    ∃ (d : ℕ × List (List ℕ)) (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] W) (at' : W → Fin (d.1 + 1))
      (lab : Finset W → List ℕ),
      IsTetrahedronList d ∧ d.1 ≤ 4 * T.card ∧ d.2.length = T.card ∧
      (∀ m, m ∈ d.2 ↔ ∃ s ∈ T, lab s = m) ∧
      (∀ s ∈ T, InjOn at' (s : Set W)) ∧
      (∀ s ∈ T, ∀ i : Fin (d.1 + 1), (i : ℕ) ∈ lab s ↔ i ∈ s.image at') ∧
      ∀ s ∈ T, ∀ v ∈ s, P (Pi.single (at' v) 1) = v := by
  -- vertices numbered from one
  set Vs := T.biUnion id
  set n := Vs.card
  let num : W → ℕ := fun v => if hv : v ∈ Vs then (Vs.equivFin ⟨v, hv⟩ : ℕ) + 1 else 0
  let pt : ℕ → W := fun k =>
    if hk : 1 ≤ k ∧ k ≤ n then (Vs.equivFin.symm ⟨k - 1, by omega⟩ : W) else 0
  have hnum : ∀ v ∈ Vs, (1 ≤ num v ∧ num v ≤ n) ∧ pt (num v) = v := fun v hv => by
    have h1 : 1 ≤ num v ∧ num v ≤ n := by
      have := (Vs.equivFin ⟨v, hv⟩).isLt
      simp only [num, dif_pos hv]
      omega
    refine ⟨h1, ?_⟩
    simp only [pt, dif_pos h1]
    simp [num, dif_pos hv]
  have hsub : ∀ s ∈ T, s ⊆ Vs := fun s hs => Finset.subset_biUnion_of_mem id hs
  let lab : Finset W → List ℕ := fun s => s.toList.map num
  set d : ℕ × List (List ℕ) := (n, T.toList.map lab) with hd
  have hlist : IsTetrahedronList d := fun l hl => by
    obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hl
    rw [Finset.mem_toList] at hs
    refine ⟨by simp [lab, h4 s hs], List.Nodup.map_on (fun a ha b hb hab => ?_)
      s.nodup_toList, fun v hv => ?_⟩
    · rw [← (hnum a (hsub s hs (Finset.mem_toList.1 ha))).2,
        ← (hnum b (hsub s hs (Finset.mem_toList.1 hb))).2, hab]
    · obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hv
      exact (hnum a (hsub s hs (Finset.mem_toList.1 ha))).1
  let at' : W → Fin (d.1 + 1) := fun v => Fin.ofNat _ (num v)
  have hat : ∀ v ∈ Vs, (at' v : ℕ) = num v := fun v hv =>
    Nat.mod_eq_of_lt (Nat.lt_succ_of_le (hnum v hv).1.2)
  refine ⟨d, ∑ i : Fin (d.1 + 1), (LinearMap.proj i).smulRight (pt i), at', lab, hlist, ?_,
    by simp [hd], fun m => ⟨fun hm => ?_, fun ⟨s, hs, h⟩ => h ▸ List.mem_map_of_mem
      (Finset.mem_toList.2 hs)⟩, fun s hs a ha b hb hab => ?_, fun s hs i => ?_,
    fun s hs v hv => ?_⟩
  · rw [mul_comm, ← smul_eq_mul]
    exact Finset.card_biUnion_le.trans (Finset.sum_le_card_nsmul _ _ _ fun s hs => (h4 s hs).le)
  · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hm
    exact ⟨s, Finset.mem_toList.1 hs, rfl⟩
  · rw [← (hnum a (hsub s hs ha)).2, ← (hnum b (hsub s hs hb)).2, ← hat a (hsub s hs ha),
      ← hat b (hsub s hs hb), hab]
  · simp only [lab, List.mem_map, Finset.mem_toList, Finset.mem_image]
    exact exists_congr fun v => and_congr_right fun hv =>
      ⟨fun h => Fin.ext ((hat v (hsub s hs hv)).trans h),
        fun h => (hat v (hsub s hs hv)).symm.trans (congrArg Fin.val h)⟩
  · simp [Pi.single_apply, hat v (hsub s hs hv), (hnum v (hsub s hs hv)).2]

open scoped Classical in
/-- **A complex as a list of tetrahedra, with the label of every vertex.** -/
theorem exists_tetrahedronList_numbered (T : Finset (Finset W)) (h4 : ∀ s ∈ T, s.card = 4)
    (hind : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → W))
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set W) ∩ convexHull ℝ (u : Set W) ⊆
      convexHull ℝ ((s : Set W) ∩ u)) :
    ∃ (d : ℕ × List (List ℕ)) (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] W) (at' : W → Fin (d.1 + 1)),
      (∀ m ∈ d.2, ∃ s ∈ T, ∀ i : Fin (d.1 + 1), (i : ℕ) ∈ m ↔ i ∈ s.image at') ∧
      (∀ s ∈ T, ∃ m ∈ d.2, ∀ i : Fin (d.1 + 1), (i : ℕ) ∈ m ↔ i ∈ s.image at') ∧
      (∀ s ∈ T, ∀ v ∈ s, P (Pi.single (at' v) 1) = v) ∧
      IsTetrahedronList d ∧ d.1 ≤ 4 * T.card ∧ d.2.length = T.card ∧
      InjOn P (tetrahedraSpace d) ∧
      P '' tetrahedraSpace d = ⋃ s ∈ T, convexHull ℝ (s : Set W) ∧
      (∀ m ∈ d.2, ∃ s ∈ T, (∀ u ∈ faceSet d.1 m, P u ∈ convexHull ℝ (s : Set W)) ∧
        convexHull ℝ (s : Set W) ⊆ P '' faceSet d.1 m) ∧
      ∀ r : Finset W, (∀ s ∈ T, convexHull ℝ (s : Set W) ∩ convexHull ℝ (r : Set W) ⊆
          convexHull ℝ ((s : Set W) ∩ r)) →
        ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d, (∀ i, u i = 0 → v i = 0) →
          P u ∈ convexHull ℝ (r : Set W) → P v ∈ convexHull ℝ (r : Set W) := by
  let H : Finset W → Set W := fun s => convexHull ℝ (s : Set W)
  obtain ⟨d, P, at', lab, hlist, hcard, hlen, hmem, hinj, hlab, hvert⟩ := exists_numbering T h4
  have hspace : tetrahedraSpace d = ⋃ s ∈ T, faceSet d.1 (lab s) := by
    ext y
    simp only [mem_tetrahedraSpace, mem_iUnion, mem_faceSet]
    constructor
    · rintro ⟨m, hm, hy⟩
      obtain ⟨s, hs, rfl⟩ := (hmem m).1 hm
      exact ⟨s, hs, hy⟩
    · rintro ⟨s, hs, hy⟩
      exact ⟨lab s, (hmem _).2 ⟨s, hs, rfl⟩, hy⟩
  have hzero : ∀ s ∈ T, ∀ y ∈ faceSet d.1 (lab s), ∀ i, i ∉ s.image at' → y i = 0 :=
    fun s hs y hy i hi => (mem_faceSet.1 hy).2 i fun hm => hi ((hlab s hs i).1 hm)
  have hsum : ∀ s ∈ T, ∀ y ∈ faceSet d.1 (lab s),
      ∑ v ∈ s, y (at' v) = 1 ∧ ∑ v ∈ s, y (at' v) • v = P y := by
    intro s hs y hy
    constructor
    · rw [← Finset.sum_image (f := y) (hinj s hs), ← (mem_faceSet.1 hy).1.2]
      exact Finset.sum_subset (Finset.subset_univ _) fun i _ hi => hzero s hs y hy i hi
    · conv_rhs => rw [pi_eq_sum_univ' y, map_sum]
      rw [← Finset.sum_subset (Finset.subset_univ (s.image at')) fun i _ hi => by
        rw [hzero s hs y hy i hi, zero_smul, map_zero], Finset.sum_image (hinj s hs)]
      exact Finset.sum_congr rfl fun v hv => by rw [map_smul, hvert s hs v hv]
  have hmemH : ∀ s ∈ T, ∀ y ∈ faceSet d.1 (lab s), P y ∈ H s := fun s hs y hy =>
    Finset.mem_convexHull'.2 ⟨fun v => y (at' v), fun v _ => (mem_faceSet.1 hy).1.1 _,
      (hsum s hs y hy).1, (hsum s hs y hy).2⟩
  -- a point in two simplices is weighted in their meeting
  have hkey : ∀ r : Finset W, (∀ s ∈ T, H s ∩ H r ⊆ convexHull ℝ ((s : Set W) ∩ r)) →
      ∀ s ∈ T, ∀ y ∈ faceSet d.1 (lab s), P y ∈ H r → ∀ v ∈ s, v ∉ r → y (at' v) = 0 := by
    intro r hr s hs y hy hyr v hv hvr
    have hmeet := hr s hs ⟨hmemH s hs y hy, hyr⟩
    rw [← Finset.coe_inter] at hmeet
    obtain ⟨w, -, hw1, hw2⟩ := Finset.mem_convexHull'.1 hmeet
    have h := weights_eq (hind s hs)
      (w := fun a => y (at' a)) (w' := fun a => if a ∈ s ∩ r then w a else 0)
      ((hsum s hs y hy).1.trans (by
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left, hw1]))
      ((hsum s hs y hy).2.trans (by
        simp only [ite_smul, zero_smul]
        rw [Finset.sum_ite_mem, Finset.inter_eq_right.2 Finset.inter_subset_left, hw2])) v hv
    simpa [hvr] using h
  have honto : ∀ s ∈ T, H s ⊆ P '' faceSet d.1 (lab s) := by
    intro s hs z hz
    obtain ⟨w, hw0, hw1, hw2⟩ := Finset.mem_convexHull'.1 hz
    let y : Fin (d.1 + 1) → ℝ := ∑ v ∈ s, w v • Pi.single (at' v) (1 : ℝ)
    have hyv : ∀ v ∈ s, y (at' v) = w v := fun v hv => by
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single v
        (fun u hu hne => by
          rw [Pi.single_eq_of_ne fun e => hne (hinj s hs hu hv e.symm), mul_zero])
        (fun h => absurd hv h)]
      simp
    have hy : y ∈ faceSet d.1 (lab s) := by
      refine mem_faceSet.2 ⟨(convex_stdSimplex ℝ _).sum_mem hw0 hw1 fun v _ =>
        single_mem_stdSimplex ℝ _, fun i hi => ?_⟩
      simp only [y, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      refine Finset.sum_eq_zero fun v hv => ?_
      simp [show i ≠ at' v from fun e => hi ((hlab s hs i).2 (e ▸ Finset.mem_image_of_mem _ hv))]
    exact ⟨y, hy, by
      rw [← (hsum s hs y hy).2, ← hw2]
      exact Finset.sum_congr rfl fun v hv => by rw [hyv v hv]⟩
  refine ⟨d, P, at', fun m hm => ?_, fun s hs => ⟨_, (hmem _).2 ⟨s, hs, rfl⟩, hlab s hs⟩, hvert,
    hlist, hcard, hlen, ?_, ?_, fun m hm => ?_, fun r hr u hu v hv huv hur => ?_⟩
  · obtain ⟨s, hs, rfl⟩ := (hmem m).1 hm
    exact ⟨s, hs, hlab s hs⟩
  · rw [hspace]
    intro y hy y' hy' he
    obtain ⟨s, hs, hys⟩ := mem_iUnion₂.1 hy
    obtain ⟨u, hu, hyu⟩ := mem_iUnion₂.1 hy'
    have hyu0 : ∀ i : Fin (d.1 + 1), (i : ℕ) ∉ lab s → y' i = 0 := fun i hi => by
      by_cases hiu : (i : ℕ) ∈ lab u
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ((hlab u hu i).1 hiu)
        exact hkey s (fun r hr => hint r hr s hs) u hu y' hyu (he ▸ hmemH s hs y hys) v hv
          fun hvs => hi ((hlab s hs _).2 (Finset.mem_image_of_mem _ hvs))
      · exact (mem_faceSet.1 hyu).2 i hiu
    have hys' : y' ∈ faceSet d.1 (lab s) := mem_faceSet.2 ⟨(mem_faceSet.1 hyu).1, hyu0⟩
    have h := weights_eq (hind s hs) (w := fun a => y (at' a)) (w' := fun a => y' (at' a))
      ((hsum s hs y hys).1.trans (hsum s hs y' hys').1.symm)
      ((hsum s hs y hys).2.trans (he.trans (hsum s hs y' hys').2.symm))
    funext i
    by_cases hi : (i : ℕ) ∈ lab s
    · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 ((hlab s hs i).1 hi)
      exact h v hv
    · rw [(mem_faceSet.1 hys).2 i hi, hyu0 i hi]
  · rw [hspace, image_iUnion₂]
    exact iUnion₂_congr fun s hs =>
      subset_antisymm (image_subset_iff.2 (hmemH s hs)) (honto s hs)
  · obtain ⟨s, hs, rfl⟩ := (hmem m).1 hm
    exact ⟨s, hs, hmemH s hs, honto s hs⟩
  · rw [hspace] at hu hv
    obtain ⟨s, hs, hus⟩ := mem_iUnion₂.1 hu
    obtain ⟨_, -, hv'⟩ := mem_iUnion₂.1 hv
    have hvs : v ∈ faceSet d.1 (lab s) :=
      mem_faceSet.2 ⟨(mem_faceSet.1 hv').1, fun i hi => huv i ((mem_faceSet.1 hus).2 i hi)⟩
    refine convexHull_mono (Finset.coe_subset.2 (Finset.inter_subset_right (s₁ := s) (s₂ := r)))
      (Finset.mem_convexHull'.2 ⟨fun a => v (at' a), fun a _ => (mem_faceSet.1 hvs).1.1 _, ?_, ?_⟩)
    all_goals
      first
      | rw [← (hsum s hs v hvs).1]
      | rw [← (hsum s hs v hvs).2]
      refine Finset.sum_subset Finset.inter_subset_left fun a ha hna => ?_
      have := huv _ (hkey r hr s hs u hus hur a ha fun har => hna (Finset.mem_inter.2 ⟨ha, har⟩))
      simp [this]

open scoped Classical in
/-- **A complex as a list of tetrahedra.** -/
theorem exists_tetrahedronList (T : Finset (Finset W)) (h4 : ∀ s ∈ T, s.card = 4)
    (hind : ∀ s ∈ T, AffineIndependent ℝ ((↑) : s → W))
    (hint : ∀ s ∈ T, ∀ u ∈ T, convexHull ℝ (s : Set W) ∩ convexHull ℝ (u : Set W) ⊆
      convexHull ℝ ((s : Set W) ∩ u)) :
    ∃ (d : ℕ × List (List ℕ)) (P : (Fin (d.1 + 1) → ℝ) →ₗ[ℝ] W),
      IsTetrahedronList d ∧ d.1 ≤ 4 * T.card ∧ d.2.length = T.card ∧
      InjOn P (tetrahedraSpace d) ∧
      P '' tetrahedraSpace d = ⋃ s ∈ T, convexHull ℝ (s : Set W) ∧
      (∀ m ∈ d.2, ∃ s ∈ T, (∀ u ∈ faceSet d.1 m, P u ∈ convexHull ℝ (s : Set W)) ∧
        convexHull ℝ (s : Set W) ⊆ P '' faceSet d.1 m) ∧
      ∀ r : Finset W, (∀ s ∈ T, convexHull ℝ (s : Set W) ∩ convexHull ℝ (r : Set W) ⊆
          convexHull ℝ ((s : Set W) ∩ r)) →
        ∀ u ∈ tetrahedraSpace d, ∀ v ∈ tetrahedraSpace d, (∀ i, u i = 0 → v i = 0) →
          P u ∈ convexHull ℝ (r : Set W) → P v ∈ convexHull ℝ (r : Set W) := by
  obtain ⟨d, P, -, -, -, -, h⟩ := exists_tetrahedronList_numbered T h4 hind hint
  exact ⟨d, P, h⟩

end LowDimensionalTopology.Tower
