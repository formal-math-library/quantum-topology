/-
The points of a polyhedron with listed triangles that have disc neighbourhoods.
-/
import Canon.Lemmas.FurtherTheory.ShadowFrames.ListedTriangles
import Canon.Lemmas.FurtherTheory.ShadowStateSum.LinearCharts
import Canon.Lemmas.FurtherTheory.ShadowStateSum.SimpleComplex.Faces
import Canon.Lemmas.Topology.PiecewiseLinear.DiscKind
import Canon.Lemmas.Topology.PiecewiseLinear.SingularPointCriterion
import Canon.Lemmas.Topology.SpineModels.Realisation

/-!
# Disc points of polyhedra with listed triangles

A finite set of triples of numbers spans a polyhedron on the basis vectors, which may have a
boundary.  The inner points of its triangles have disc neighbourhoods, and those of an edge have
them exactly if the edge lies in two triangles.  No vertex of another edge has one.

## Main definitions

* `StatementNotions.ShadowLinks.listed`: the polyhedron.
* `StatementNotions.ShadowLinks.labels`: the labels of the face round a point.

## Main results

* `StatementNotions.ShadowLinks.mem_discPoints_iff`: the points with disc neighbourhoods.
-/

noncomputable section

open Set Topology Filter Geometry Geometry.SimplicialComplex SpineModel SpineModels

namespace StatementNotions.ShadowLinks

variable {n : ℕ}

/-- The sets of labels of the triangles and of their faces. -/
def cells (Δ : Finset (Finset (Fin n))) : PreAbstractSimplicialComplex (Fin n) where
  faces := {u | u.Nonempty ∧ ∃ t ∈ Δ, u ⊆ t}
  isRelLowerSet_faces := fun {_} hs => ⟨hs.1, fun _ hts ht =>
    ⟨ht, hs.2.imp fun _ h => ⟨h.1, hts.trans h.2⟩⟩⟩

/-- The polyhedron of the listed triangles, on the basis vectors. -/
def listed (Δ : Finset (Finset (Fin n))) : SimplicialComplex ℝ (Fin n → ℝ) :=
  realise (cells Δ)

/-- The polyhedron has the listed triangles. -/
theorem isListed_listed (Δ : Finset (Finset (Fin n))) :
    FurtherTheory.ShadowFrames.IsListed (listed Δ) Δ corner :=
  ⟨corner_injective, fun _ => mem_faces_realise_iff⟩

/-- The polyhedron has finitely many faces. -/
theorem finite_faces_listed (Δ : Finset (Finset (Fin n))) : (listed Δ).faces.Finite :=
  finite_faces_realise _

/-- The labels of the coordinates of a point that are not zero. -/
def labels (x : Fin n → ℝ) : Finset (Fin n) :=
  Finset.univ.filter fun i => x i ≠ 0

/-- The labels of a point are those of its coordinates that are not zero. -/
theorem mem_labels {x : Fin n → ℝ} {i : Fin n} : i ∈ labels x ↔ x i ≠ 0 := by
  simp [labels]

/-- The number of triangles at a face. -/
def degree (Δ : Finset (Finset (Fin n))) (u : Finset (Fin n)) : ℕ :=
  (Δ.filter fun t => u ⊆ t).card

/-- The faces with disc neighbourhoods: the triangles, and the edges in two triangles. -/
def IsInner (Δ : Finset (Finset (Fin n))) (u : Finset (Fin n)) : Prop :=
  u ∈ Δ ∨ u.card = 2 ∧ degree Δ u = 2

instance (Δ : Finset (Finset (Fin n))) : DecidablePred (IsInner Δ) :=
  fun _ => inferInstanceAs (Decidable (_ ∨ _))

variable {Δ : Finset (Finset (Fin n))} {x : Fin n → ℝ}

/-- The points of the polyhedron. -/
theorem mem_space_listed : x ∈ (listed Δ).space ↔
    (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∃ t ∈ Δ, labels x ⊆ t := by
  rw [listed, mem_space_realise_iff]
  refine and_congr_right fun h0 => and_congr_right fun h1 => ?_
  change (labels x).Nonempty ∧ _ ↔ _
  refine and_iff_right ?_
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have h2 : ∀ i, x i = 0 := fun i => by
    by_contra hi
    exact Finset.notMem_empty i (h ▸ mem_labels.2 hi)
  simp [h2] at h1

/-- A point of the polyhedron with one label is a vertex. -/
theorem labels_eq_singleton_iff {i : Fin n} (hx : x ∈ (listed Δ).space) :
    labels x = {i} ↔ x = corner i := by
  obtain ⟨-, h1, -⟩ := mem_space_listed.1 hx
  constructor
  · intro h
    have h0 : ∀ j, j ≠ i → x j = 0 := fun j hj => by
      by_contra hn
      exact hj (by simpa [h] using mem_labels.2 hn)
    rw [Finset.sum_eq_single i (fun j _ hj => h0 j hj) (by simp)] at h1
    ext j
    by_cases hj : j = i
    · subst hj; simp [corner, h1]
    · simp [corner, hj, h0 j hj]
  · rintro rfl
    ext j
    simp [mem_labels, corner, Pi.single_apply]

section Disc

variable {i j k l : Fin n}

/-- The coordinates of a combination of four basis vectors. -/
theorem combination_apply (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (a b c d : ℝ) :
    let z := a • corner i + b • corner j + c • corner k + d • (corner l : Fin n → ℝ)
    z i = a ∧ z j = b ∧ z k = c ∧ z l = d ∧ (∀ m, m ≠ i → m ≠ j → m ≠ k → m ≠ l → z m = 0) ∧
      ∑ m, z m = a + b + c + d := by
  refine ⟨?_, ?_, ?_, ?_, fun m h1 h2 h3 h4 => ?_, ?_⟩
  · simp [corner, hij, hik, hil]
  · simp [corner, hij.symm, hjk, hjl]
  · simp [corner, hik.symm, hjk.symm, hkl]
  · simp [corner, hil.symm, hjl.symm, hkl.symm]
  · simp [corner, h1, h2, h3, h4]
  · simp [corner, Finset.sum_add_distrib, ← Finset.mul_sum]

/-- **A point of the disc kind.**  The faces round the point lie in one triangle or in two triangles
with a common edge. -/
theorem kind_disc_listed (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l)
    (hkl : k ≠ l) (hx : x ∈ (listed Δ).space) (hi : x i ≠ 0) (hj : x j ≠ 0)
    (hs : labels x ⊆ {i, j, k})
    (hstar : ∀ t ∈ Δ, labels x ⊆ t → t ⊆ {i, j, k} ∨ t ⊆ {i, j, l}) (hk : {i, j, k} ∈ Δ)
    (hl : x k = 0 → {i, j, l} ∈ Δ) : IsPLPointOfKind (listed Δ).space disc x := by
  obtain ⟨h0, h1, -⟩ := mem_space_listed.1 hx
  have hi : 0 < x i := (h0 i).lt_of_ne' hi
  have hj : 0 < x j := (h0 j).lt_of_ne' hj
  have hoff : ∀ m, m ≠ i → m ≠ j → m ≠ k → x m = 0 := fun m h1 h2 h3 => by
    by_contra h
    simpa [h1, h2, h3] using hs (mem_labels.2 h)
  have three : ∀ z : Fin n → ℝ, ∀ p : Fin n, i ≠ p → j ≠ p →
      (∀ m, m ≠ i → m ≠ j → m ≠ p → z m = 0) → ∑ m, z m = z i + z j + z p := by
    intro z p hip hjp hz
    rw [← Finset.sum_subset (Finset.subset_univ {i, j, p}) fun m _ hm => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
      exact hz m hm.1 hm.2.1 hm.2.2, Finset.sum_insert (by simp [hij, hip]),
      Finset.sum_pair hjp]
    ring
  have hsum := (three x k hik hjk hoff).symm.trans h1
  set δ := min (min (x i) (x j)) (if x k = 0 then 1 else x k) / 4 with hδ
  have hk0 : 0 < if x k = 0 then 1 else x k := by
    split_ifs with h
    exacts [one_pos, (h0 k).lt_of_ne' h]
  have hδ0 : 0 < δ := by positivity
  have hδi : 4 * δ ≤ x i := by
    rw [hδ]; linarith [min_le_left (min (x i) (x j)) (if x k = 0 then 1 else x k),
      min_le_left (x i) (x j)]
  have hδj : 4 * δ ≤ x j := by
    rw [hδ]; linarith [min_le_left (min (x i) (x j)) (if x k = 0 then 1 else x k),
      min_le_right (x i) (x j)]
  have hδk : x k = 0 ∨ 4 * δ ≤ x k := by
    by_cases h : x k = 0
    · exact .inl h
    · right
      rw [hδ, if_neg h]; linarith [min_le_right (min (x i) (x j)) (x k)]
  let co (m : Fin n) : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj m
  let total : (Fin n → ℝ) →ₗ[ℝ] ℝ := ∑ m, co m
  let S := co i - co j - (x i - x j) • total
  let U := co k - co l - x k • total
  let L := [δ • total - S, δ • total + S, δ • total - U, δ • total + U, co i - δ • total,
    co j - δ • total]
  have ev : ∀ {z : Fin n → ℝ}, ∑ m, z m = 1 → total z = 1 ∧ S z = z i - z j - (x i - x j) ∧
      U z = z k - z l - x k := fun {z} h => by
    have : total z = 1 := by simpa [total, co] using h
    exact ⟨this, by simp [S, co, this], by simp [U, co, this]⟩
  have hL : ∀ {z : Fin n → ℝ}, ∑ m, z m = 1 → ((∀ ℓ ∈ L, 0 ≤ ℓ z) ↔
      |z i - z j - (x i - x j)| ≤ δ ∧ |z k - z l - x k| ≤ δ ∧ δ ≤ z i ∧ δ ≤ z j) := fun {z} h => by
    obtain ⟨e1, e2, e3⟩ := ev h
    simp only [L, List.forall_mem_cons, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, e1, e2, e3, smul_eq_mul, mul_one, co, LinearMap.proj_apply, abs_le,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, sub_nonneg]
    constructor
    · rintro ⟨h1, h2, h3, h4, h5, h6⟩
      exact ⟨⟨by linarith, h1⟩, ⟨by linarith, h3⟩, h5, h6⟩
    · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩
      exact ⟨h2, by linarith, h4, by linarith, h5, h6⟩
  let Φ : (Fin n → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) := LinearMap.pi ![δ⁻¹ • S, δ⁻¹ • U, 0]
  have hΦ : ∀ z, Φ z = ![δ⁻¹ * S z, δ⁻¹ * U z, 0] := fun z => by
    ext m; fin_cases m <;> simp [Φ]
  -- the points near `x`, by their coordinates
  have hz : ∀ z ∈ (listed Δ).space, δ ≤ z i → δ ≤ z j → |z k - z l - x k| ≤ δ →
      (z k = 0 ∨ z l = 0) ∧ ∀ m, m ≠ i → m ≠ j → m ≠ k → m ≠ l → z m = 0 := by
    intro z hzX hzi hzj hzk
    obtain ⟨z0, -, t, ht, hzt⟩ := mem_space_listed.1 hzX
    have hsub : labels x ⊆ labels z := fun m hm => by
      have := hs hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rw [mem_labels] at hm ⊢
      rcases this with rfl | rfl | rfl
      · linarith
      · linarith
      · have h4 := hδk.resolve_left hm
        have := (abs_le.1 hzk).1
        linarith [z0 l]
    rcases hstar t ht (hsub.trans hzt) with h | h
    · have h' := hzt.trans h
      refine ⟨.inr ?_, fun m h1 h2 h3 _ => ?_⟩ <;> by_contra hn
      · simpa [hil.symm, hjl.symm, hkl.symm] using h' (mem_labels.2 hn)
      · simpa [h1, h2, h3] using h' (mem_labels.2 hn)
    · have h' := hzt.trans h
      refine ⟨.inl ?_, fun m h1 h2 _ h3 => ?_⟩ <;> by_contra hn
      · simpa [hik.symm, hjk.symm, hkl] using h' (mem_labels.2 hn)
      · simpa [h1, h2, h3] using h' (mem_labels.2 hn)
  refine FurtherTheory.isPLPointOfKind_of_halfSpaces (finite_faces_listed Δ) L Φ ⟨?_, ?_, ?_⟩ hx ?_
    ?_
  · rintro z ⟨hzX, hzL⟩
    have h1 := (mem_space_listed.1 hzX).2.1
    obtain ⟨h2, h3, -, -⟩ := (hL h1).1 hzL
    obtain ⟨-, e2, e3⟩ := ev h1
    rw [hΦ]
    refine ⟨rfl, ?_, ?_⟩
    · simpa [e2, abs_mul, abs_of_pos hδ0, inv_mul_le_iff₀ hδ0] using h2
    · simpa [e3, abs_mul, abs_of_pos hδ0, inv_mul_le_iff₀ hδ0] using h3
  · rintro z ⟨hzX, hzL⟩ w ⟨hwX, hwL⟩ e
    have hz1 := (mem_space_listed.1 hzX).2.1
    have hw1 := (mem_space_listed.1 hwX).2.1
    obtain ⟨-, h3, h4, h5⟩ := (hL hz1).1 hzL
    obtain ⟨-, h3', h4', h5'⟩ := (hL hw1).1 hwL
    obtain ⟨hzkl, hzo⟩ := hz z hzX h4 h5 h3
    obtain ⟨hwkl, hwo⟩ := hz w hwX h4' h5' h3'
    rw [hΦ, hΦ] at e
    have e0 := mul_left_cancel₀ (inv_ne_zero hδ0.ne') (congrFun e 0)
    have e1 := mul_left_cancel₀ (inv_ne_zero hδ0.ne') (congrFun e 1)
    rw [(ev hz1).2.1, (ev hw1).2.1] at e0
    rw [(ev hz1).2.2, (ev hw1).2.2] at e1
    have z0 := (mem_space_listed.1 hzX).1
    have w0 := (mem_space_listed.1 hwX).1
    have hkk : z k = w k ∧ z l = w l := by
      have := z0 k; have := z0 l; have := w0 k; have := w0 l
      rcases hzkl with h | h <;> rcases hwkl with h' | h' <;> constructor <;> linarith
    have sum4 : ∀ z : Fin n → ℝ, (∀ m, m ≠ i → m ≠ j → m ≠ k → m ≠ l → z m = 0) →
        ∑ m, z m = z i + z j + z k + z l := fun z hz => by
      rw [← Finset.sum_subset (Finset.subset_univ {i, j, k, l}) fun m _ hm => by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hm
        exact hz m hm.1 hm.2.1 hm.2.2.1 hm.2.2.2, Finset.sum_insert (by simp [hij, hik, hil]),
        Finset.sum_insert (by simp [hjk, hjl]), Finset.sum_pair hkl]
      ring
    rw [sum4 z hzo] at hz1
    rw [sum4 w hwo] at hw1
    ext m
    by_cases h1 : m = i
    · subst h1; linarith [hkk.1, hkk.2]
    by_cases h2 : m = j
    · subst h2; linarith [hkk.1, hkk.2]
    by_cases h3 : m = k
    · subst h3; exact hkk.1
    by_cases h4 : m = l
    · subst h4; exact hkk.2
    rw [hzo m h1 h2 h3 h4, hwo m h1 h2 h3 h4]
  · rintro y ⟨hy2, hy0, hy1⟩
    set σ := x i - x j + δ * y 0 with hσ
    set τ := x k + δ * y 1 with hτ
    have b0 : |δ * y 0| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ0]; exact mul_le_of_le_one_right hδ0.le hy0
    have b1 : |δ * y 1| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ0]; exact mul_le_of_le_one_right hδ0.le hy1
    have habs : |τ| ≤ x k + δ := (abs_add_le _ _).trans (by rw [abs_of_nonneg (h0 k)]; linarith)
    rw [abs_le] at b0 b1
    set z : Fin n → ℝ := ((1 - |τ| + σ) / 2) • corner i + ((1 - |τ| - σ) / 2) • corner j +
      (max τ 0) • corner k + (max (-τ) 0) • corner l with hzdef
    obtain ⟨zi, zj, zk, zl, zo, zs⟩ := combination_apply hij hik hil hjk hjl hkl
      ((1 - |τ| + σ) / 2) ((1 - |τ| - σ) / 2) (max τ 0) (max (-τ) 0)
    rw [← hzdef] at zi zj zk zl zo zs
    have hmax : max τ 0 - max (-τ) 0 = τ ∧ max τ 0 + max (-τ) 0 = |τ| := by
      rcases le_total 0 τ with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
    have hs1 : ∑ m, z m = 1 := by rw [zs]; linarith [hmax.2]
    have hzi : δ ≤ z i := by rw [zi]; linarith
    have hzj : δ ≤ z j := by rw [zj]; linarith
    have hzX : z ∈ (listed Δ).space := by
      refine mem_space_listed.2 ⟨fun m => ?_, hs1, ?_⟩
      · by_cases h1 : m = i
        · subst h1; linarith
        by_cases h2 : m = j
        · subst h2; linarith
        by_cases h3 : m = k
        · subst h3; rw [zk]; exact le_max_right _ _
        by_cases h4 : m = l
        · subst h4; rw [zl]; exact le_max_right _ _
        rw [zo m h1 h2 h3 h4]
      · rcases le_or_gt 0 τ with h | h
        · refine ⟨_, hk, fun m hm => ?_⟩
          rw [mem_labels] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra! hn
          refine hm ?_
          by_cases h4 : m = l
          · subst h4; rw [zl]; simp [h]
          · exact zo m hn.1 hn.2.1 hn.2.2 h4
        · refine ⟨_, hl (hδk.resolve_right fun h' => by linarith), fun m hm => ?_⟩
          rw [mem_labels] at hm
          simp only [Finset.mem_insert, Finset.mem_singleton]
          by_contra! hn
          refine hm ?_
          by_cases h4 : m = k
          · subst h4; rw [zk]; simp [h.le]
          · exact zo m hn.1 hn.2.1 h4 hn.2.2
    have eS : z i - z j - (x i - x j) = δ * y 0 := by rw [zi, zj, hσ]; ring
    have eU : z k - z l - x k = δ * y 1 := by rw [zk, zl, hmax.1, hτ]; ring
    refine ⟨z, ⟨hzX, (hL hs1).2 ⟨?_, ?_, hzi, hzj⟩⟩, ?_⟩
    · rw [eS]; exact abs_le.2 b0
    · rw [eU]; exact abs_le.2 b1
    · rw [hΦ, (ev hs1).2.1, (ev hs1).2.2, eS, eU, inv_mul_cancel_left₀ hδ0.ne',
        inv_mul_cancel_left₀ hδ0.ne']
      ext m; fin_cases m
      exacts [rfl, rfl, hy2.symm]
  · have hl0 : x l = 0 := hoff l hil.symm hjl.symm hkl.symm
    rw [hΦ, (ev h1).2.1, (ev h1).2.2, hl0]
    ext m; fin_cases m <;> simp
  · have hl0 : x l = 0 := hoff l hil.symm hjl.symm hkl.symm
    obtain ⟨e1, e2, e3⟩ := ev h1
    simp only [L, List.forall_mem_cons, LinearMap.sub_apply, LinearMap.add_apply,
      LinearMap.smul_apply, e1, e2, e3, hl0, smul_eq_mul, mul_one, co, LinearMap.proj_apply,
      List.not_mem_nil, false_imp_iff, implies_true, and_true, sub_self, sub_zero, add_zero]
    exact ⟨hδ0, hδ0, hδ0, hδ0, by linarith, by linarith⟩

end Disc

section Singular

variable {i j k l m : Fin n}

/-- **No disc at an edge in three triangles.** -/
theorem notMem_discPoints_of_three (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k)
    (hjl : j ≠ l) (hkl : k ≠ l) (hmi : m ≠ i) (hmj : m ≠ j) (hmk : m ≠ k) (hml : m ≠ l)
    (hk : {i, j, k} ∈ Δ) (hl : {i, j, l} ∈ Δ) (hm : {i, j, m} ∈ Δ) (hx : x ∈ (listed Δ).space)
    (hs : labels x = {i, j}) : x ∉ discPoints (listed Δ).space := by
  obtain ⟨h0, h1, -⟩ := mem_space_listed.1 hx
  have hi : 0 < x i := (h0 i).lt_of_ne' (mem_labels.1 (by simp [hs]))
  have hj : 0 < x j := (h0 j).lt_of_ne' (mem_labels.1 (by simp [hs]))
  have hoff : ∀ p, p ≠ i → p ≠ j → x p = 0 := fun p h1 h2 => by
    by_contra h
    simpa [h1, h2] using hs.subset (mem_labels.2 h)
  have hsum : x i + x j = 1 := by
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ {i, j}) fun p _ hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact hoff p hp.1 hp.2, Finset.sum_pair hij]
  have hxe : x = x i • corner i + x j • corner j + (0 : ℝ) • corner k + (0 : ℝ) • corner l := by
    obtain ⟨e1, e2, e3, e4, e5, -⟩ := combination_apply hij hik hil hjk hjl hkl (x i) (x j) 0 0
    ext p
    by_cases h1 : p = i
    · subst h1; exact e1.symm
    by_cases h2 : p = j
    · subst h2; exact e2.symm
    by_cases h3 : p = k
    · subst h3; rw [e3, hoff _ h1 h2]
    by_cases h4 : p = l
    · subst h4; rw [e4, hoff _ h1 h2]
    rw [e5 p h1 h2 h3 h4, hoff p h1 h2]
  set δ := min (x i) (x j) / 2 with hδ
  have hδ0 : 0 < δ := by positivity
  have hδi : 2 * δ ≤ x i := by rw [hδ]; linarith [min_le_left (x i) (x j)]
  have hδj : 2 * δ ≤ x j := by rw [hδ]; linarith [min_le_right (x i) (x j)]
  let φ : (Fin 2 → ℝ) → Fin n → ℝ := fun u =>
    (x i + δ * u 0 - δ * |u 1| / 2) • corner i + (x j - δ * u 0 - δ * |u 1| / 2) • corner j +
      (δ * max (u 1) 0) • corner k + (δ * max (-u 1) 0) • corner l
  have ev := fun u : Fin 2 → ℝ => combination_apply hij hik hil hjk hjl hkl
    (x i + δ * u 0 - δ * |u 1| / 2) (x j - δ * u 0 - δ * |u 1| / 2) (δ * max (u 1) 0)
      (δ * max (-u 1) 0)
  have hmax : ∀ t : ℝ, max t 0 - max (-t) 0 = t ∧ max t 0 + max (-t) 0 = |t| := fun t => by
    rcases le_total 0 t with h | h <;> simp [h, abs_of_nonneg, abs_of_nonpos]
  have hφ0 : φ 0 = x := by
    refine Eq.trans ?_ hxe.symm
    simp [φ]
  refine notMem_discPoints_of_branching fun V hV => ⟨φ, ?_, ?_, ?_, ?_, ?_⟩
  · exact Continuous.continuousOn (by fun_prop)
  · intro u _ v _ e
    obtain ⟨a1, a2, a3, a4, -⟩ := ev u
    obtain ⟨b1, b2, b3, b4, -⟩ := ev v
    have e3 : δ * max (u 1) 0 = δ * max (v 1) 0 := a3.symm.trans ((congrFun e k).trans b3)
    have e4 : δ * max (-u 1) 0 = δ * max (-v 1) 0 := a4.symm.trans ((congrFun e l).trans b4)
    have e1 := a1.symm.trans ((congrFun e i).trans b1)
    have h1 : u 1 = v 1 := by
      rw [← (hmax (u 1)).1, ← (hmax (v 1)).1, mul_left_cancel₀ hδ0.ne' e3,
        mul_left_cancel₀ hδ0.ne' e4]
    rw [h1] at e1
    have h0 : u 0 = v 0 := mul_left_cancel₀ hδ0.ne' (by linarith)
    ext p; fin_cases p
    exacts [h0, h1]
  · intro u hu
    have u0 := abs_le.2 ⟨hu.1 0, hu.2 0⟩
    have u1 := abs_le.2 ⟨hu.1 1, hu.2 1⟩
    simp only [Pi.one_apply] at u0 u1
    have b0 : |δ * u 0| ≤ δ := by
      rw [abs_mul, abs_of_pos hδ0]; exact mul_le_of_le_one_right hδ0.le u0
    have b1 : δ * |u 1| ≤ δ := mul_le_of_le_one_right hδ0.le u1
    rw [abs_le] at b0
    obtain ⟨a1, a2, a3, a4, a5, a6⟩ := ev u
    refine mem_space_listed.2 ⟨fun p => ?_, ?_, ?_⟩
    · by_cases h1 : p = i
      · subst h1; exact le_of_le_of_eq (by linarith) a1.symm
      by_cases h2 : p = j
      · subst h2; exact le_of_le_of_eq (by linarith) a2.symm
      by_cases h3 : p = k
      · subst h3; exact le_of_le_of_eq (by positivity) a3.symm
      by_cases h4 : p = l
      · subst h4; exact le_of_le_of_eq (by positivity) a4.symm
      exact (a5 p h1 h2 h3 h4).symm.le
    · refine a6.trans ?_
      have := congrArg (δ * ·) (hmax (u 1)).2
      simp only [mul_add] at this
      linarith
    · rcases le_total 0 (u 1) with h | h
      · refine ⟨_, hk, fun p hp => ?_⟩
        rw [mem_labels] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hn
        refine hp ?_
        by_cases h4 : p = l
        · subst h4; exact a4.trans (by simp [h])
        · exact a5 p hn.1 hn.2.1 hn.2.2 h4
      · refine ⟨_, hl, fun p hp => ?_⟩
        rw [mem_labels] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hn
        refine hp ?_
        by_cases h4 : p = k
        · subst h4; exact a3.trans (by simp [h])
        · exact a5 p hn.1 hn.2.1 h4 hn.2.2
  · rw [hφ0]
    exact mem_of_mem_nhds hV
  · rw [hφ0]
    have hmem : ∀ t ∈ Ioo (0 : ℝ) 1, x + t • (corner m - x) ∈
        (listed Δ).space \ φ '' Icc (-1) 1 := by
      rintro t ⟨t0, t1⟩
      have e : ∀ p, (x + t • (corner m - x)) p = (1 - t) * x p + if p = m then t else 0 := by
        intro p
        by_cases h : p = m
        · subst h; simp [corner]; ring
        · simp [corner, h]; ring
      refine ⟨mem_space_listed.2 ⟨fun p => ?_, ?_, _, hm, fun p hp => ?_⟩, ?_⟩
      · rw [e]
        have := mul_nonneg (sub_nonneg.2 t1.le) (h0 p)
        split_ifs <;> linarith
      · simp only [e, Finset.sum_add_distrib, ← Finset.mul_sum, h1]
        simp
      · rw [mem_labels, e] at hp
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra! hn
        exact hp (by simp [hoff p hn.1 hn.2.1, hn.2.2])
      · rintro ⟨u, -, hu⟩
        have := (ev u).2.2.2.2.1 m hmi hmj hmk hml
        have h2 := congrFun hu m
        rw [e, if_pos rfl, hoff m hmi hmj] at h2
        have h3 : φ u m = 0 := this
        rw [h3] at h2
        linarith
    have hlim : Tendsto (fun t : ℝ => x + t • (corner m - x)) (𝓝[>] 0) (𝓝 x) := by
      have : Continuous fun t : ℝ => x + t • (corner m - x) := by fun_prop
      simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
    refine mem_closure_of_tendsto hlim ?_
    filter_upwards [Ioo_mem_nhdsGT (zero_lt_one (α := ℝ))] with t ht using hmem t ht

/-- No point has a disc neighbourhood near which two functions tell the points apart and one of them
is smallest at the point. -/
theorem notMem_discPoints_of_half {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {X : Set E}
    {x : E} {V : Set E} (hV : V ∈ 𝓝[X] x) {π : E → Fin 2 → ℝ} (hπ : Continuous π)
    (hinj : InjOn π (V ∩ X)) (hle : ∀ y ∈ V ∩ X, π x 1 ≤ π y 1) : x ∉ discPoints X := by
  rintro ⟨-, f, hf, hf0, hsub, -⟩
  have h00 : (0 : Fin 3 → ℝ) ∈ disc := by simp [disc]
  let ι : (Fin 2 → ℝ) → Fin 3 → ℝ := fun u => ![u 0, u 1, 0]
  have hι : MapsTo ι (Icc (-1) 1) disc := fun u hu =>
    ⟨rfl, abs_le.2 ⟨hu.1 0, hu.2 0⟩, abs_le.2 ⟨hu.1 1, hu.2 1⟩⟩
  have hι0 : ι 0 = 0 := by ext m; fin_cases m <;> rfl
  have hιc : Continuous ι := by fun_prop
  have hfi : ContinuousOn (f ∘ ι) (Icc (-1) 1) := hf.continuousOn.comp hιc.continuousOn hι
  have hI : Icc (-1 : Fin 2 → ℝ) 1 ∈ 𝓝 0 := pi_Icc_mem_nhds (fun _ => by simp) fun _ => by simp
  have hmaps : MapsTo (f ∘ ι) (Icc (-1) 1) X := fun u hu => hsub (mem_image_of_mem f (hι hu))
  have h0I : (0 : Fin 2 → ℝ) ∈ Icc (-1 : Fin 2 → ℝ) 1 := mem_of_mem_nhds hI
  have hfx : (f ∘ ι) 0 = x := by simp [hι0, hf0]
  have hU : (f ∘ ι) ⁻¹' V ∩ Icc (-1) 1 ∈ 𝓝 (0 : Fin 2 → ℝ) := by
    have h := (hfi 0 h0I).tendsto_nhdsWithin hmaps
    rw [hfx] at h
    have h' := h hV
    rw [nhdsWithin_eq_nhds.2 hI] at h'
    exact inter_mem h' hI
  set U := (f ∘ ι) ⁻¹' V ∩ Icc (-1 : Fin 2 → ℝ) 1
  have hmU : ∀ u ∈ U, (f ∘ ι) u ∈ V ∩ X := fun u hu => ⟨hu.1, hmaps hu.2⟩
  have hint := Brouwer.mem_interior_image_of_injOn (s := U) (f := π ∘ f ∘ ι) rfl
    (hπ.comp_continuousOn (hfi.mono inter_subset_right)) (fun u hu v hv e => by
      have := hf.1 (hι hu.2) (hι hv.2) (hinj (hmU u hu) (hmU v hv) e)
      ext m; fin_cases m
      exacts [congrFun this 0, congrFun this 1]) (mem_interior_iff_mem_nhds.2 hU)
  rw [Function.comp_apply, hfx] at hint
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), π x - t • ![0, 1] ∈ (π ∘ f ∘ ι) '' U := by
    have hc : Continuous fun t : ℝ => π x - t • (![0, 1] : Fin 2 → ℝ) := by fun_prop
    refine nhdsWithin_le_nhds (hc.continuousAt.preimage_mem_nhds ?_)
    simpa using mem_interior_iff_mem_nhds.1 hint
  obtain ⟨t, ⟨u, hu, e⟩, ht⟩ := (hev.and self_mem_nhdsWithin).exists
  have h1 := hle _ (hmU u hu)
  have h2 := congrFun e 1
  simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, Matrix.cons_val_one,
    Matrix.cons_val_zero, smul_eq_mul, mul_one] at h1 h2
  have h3 : (0 : ℝ) < t := ht
  linarith

/-- **No disc at a free edge.** -/
theorem notMem_discPoints_of_free (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (hstar : ∀ t ∈ Δ, i ∈ t → j ∈ t → t = {i, j, k}) (hs : labels x = {i, j}) :
    x ∉ discPoints (listed Δ).space := by
  have hi : x i ≠ 0 := mem_labels.1 (by simp [hs])
  have hj : x j ≠ 0 := mem_labels.1 (by simp [hs])
  have hk : x k = 0 := by
    by_contra h
    simpa [hik.symm, hjk.symm] using hs.subset (mem_labels.2 h)
  have hV : {z : Fin n → ℝ | z i ≠ 0 ∧ z j ≠ 0} ∈ 𝓝[(listed Δ).space] x := by
    refine mem_nhdsWithin_of_mem_nhds (IsOpen.mem_nhds ?_ ⟨hi, hj⟩)
    exact (isOpen_ne_fun (continuous_apply i) continuous_const).inter
      (isOpen_ne_fun (continuous_apply j) continuous_const)
  have key : ∀ z ∈ {z : Fin n → ℝ | z i ≠ 0 ∧ z j ≠ 0} ∩ (listed Δ).space,
      (∀ m, m ≠ i → m ≠ j → m ≠ k → z m = 0) ∧ z i + z j + z k = 1 := by
    rintro z ⟨⟨hzi, hzj⟩, hz⟩
    obtain ⟨-, h1, t, ht, hzt⟩ := mem_space_listed.1 hz
    obtain rfl := hstar t ht (hzt (mem_labels.2 hzi)) (hzt (mem_labels.2 hzj))
    have h0 : ∀ m, m ≠ i → m ≠ j → m ≠ k → z m = 0 := fun m h1 h2 h3 => by
      by_contra h
      simpa [h1, h2, h3] using hzt (mem_labels.2 h)
    refine ⟨h0, ?_⟩
    rw [← h1, ← Finset.sum_subset (Finset.subset_univ {i, j, k}) fun p _ hp => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
      exact h0 p hp.1 hp.2.1 hp.2.2, Finset.sum_insert (by simp [hij, hik]), Finset.sum_pair hjk]
    ring
  refine notMem_discPoints_of_half hV (π := fun z => ![z i, z k]) (by fun_prop) ?_ ?_
  · intro z hz w hw e
    obtain ⟨z0, z1⟩ := key z hz
    obtain ⟨w0, w1⟩ := key w hw
    have e0 : z i = w i := congrFun e 0
    have e1 : z k = w k := congrFun e 1
    ext m
    by_cases h1 : m = i
    · subst h1; exact e0
    by_cases h2 : m = j
    · subst h2; linarith
    by_cases h3 : m = k
    · subst h3; exact e1
    rw [z0 m h1 h2 h3, w0 m h1 h2 h3]
  · intro z hz
    simpa [hk] using (mem_space_listed.1 hz.2).1 k

end Singular

/-- The inner points of an edge. -/
theorem mem_space_edge {i j : Fin n} {s : Finset (Fin n)} (hs : s ∈ Δ) (hi : i ∈ s) (hj : j ∈ s)
    (hij : i ≠ j) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
    (corner i : Fin n → ℝ) + r • (corner j - corner i) ∈ (listed Δ).space ∧
      labels ((corner i : Fin n → ℝ) + r • (corner j - corner i)) = {i, j} := by
  have e : ∀ m, ((corner i : Fin n → ℝ) + r • (corner j - corner i)) m =
      (if m = i then 1 - r else 0) + if m = j then r else 0 := fun m => by
    by_cases h1 : m = i
    · subst h1; simp [corner, hij]; ring
    · by_cases h2 : m = j
      · subst h2; simp [corner, h1]
      · simp [corner, h1, h2]
  have hl : labels ((corner i : Fin n → ℝ) + r • (corner j - corner i)) = {i, j} := by
    ext m
    rw [mem_labels, e, Finset.mem_insert, Finset.mem_singleton]
    by_cases h1 : m = i
    · subst h1; simp [hij, sub_ne_zero, hr.2.ne']
    · by_cases h2 : m = j
      · subst h2; simp [h1, hr.1.ne']
      · simp [h1, h2]
  refine ⟨mem_space_listed.2 ⟨fun m => ?_, ?_, s, hs, ?_⟩, hl⟩
  · rw [e]
    have := hr.1; have := hr.2
    split_ifs <;> linarith
  · simp [e, Finset.sum_add_distrib]
  · rw [hl]
    simp [Finset.insert_subset_iff, hi, hj]

/-- **The disc points** are the inner points of the triangles and of the edges in two triangles, if
each vertex lies on another edge. -/
theorem mem_discPoints_iff (hn : 4 ≤ n) (hΔ : ∀ t ∈ Δ, t.card = 3)
    (hv : ∀ t ∈ Δ, ∀ i ∈ t, ∃ s ∈ Δ, ∃ j ∈ s, i ∈ s ∧ i ≠ j ∧ degree Δ {i, j} ≠ 2) :
    x ∈ discPoints (listed Δ).space ↔ x ∈ (listed Δ).space ∧ IsInner Δ (labels x) := by
  have edge : ∀ x ∈ (listed Δ).space, ∀ i j, i ≠ j → labels x = {i, j} →
      (x ∈ discPoints (listed Δ).space ↔ degree Δ {i, j} = 2) := by
    intro x hx i j hij hs
    have third : ∀ t ∈ Δ, {i, j} ⊆ t → ∃ k, i ≠ k ∧ j ≠ k ∧ t = {i, j, k} := fun t ht hst => by
      rw [Finset.insert_subset_iff, Finset.singleton_subset_iff] at hst
      obtain ⟨k, hk, hk', rfl⟩ :=
        FurtherTheory.SimpleComplex.exists_eq_triple hij (hΔ t ht) hst.1 hst.2
      exact ⟨k, hk.symm, hk'.symm, rfl⟩
    have hne : (Δ.filter fun t => {i, j} ⊆ t).Nonempty := by
      obtain ⟨-, -, t, ht, hst⟩ := mem_space_listed.1 hx
      exact ⟨t, Finset.mem_filter.2 ⟨ht, hs ▸ hst⟩⟩
    have hpos := hne.card_pos
    constructor
    · intro hd
      by_contra h2
      rcases Nat.lt_or_ge (degree Δ {i, j}) 2 with h | h
      · obtain ⟨t, ht⟩ := Finset.card_eq_one.1
          (show (Δ.filter fun t => {i, j} ⊆ t).card = 1 by unfold degree at h; omega)
        have htm := Finset.mem_filter.1 (ht.symm.subset (Finset.mem_singleton_self t))
        obtain ⟨k, hik, hjk, rfl⟩ := third t htm.1 htm.2
        refine notMem_discPoints_of_free hij hik hjk (fun t ht' hi hj => ?_) hs hd
        exact Finset.mem_singleton.1 (ht.subset (Finset.mem_filter.2 ⟨ht', by
          simp [Finset.insert_subset_iff, hi, hj]⟩))
      · obtain ⟨t₁, h₁, t₂, h₂, t₃, h₃, h₁₂, h₁₃, h₂₃⟩ := Finset.two_lt_card.1
          (show 2 < (Δ.filter fun t => {i, j} ⊆ t).card by unfold degree at h h2; omega)
        rw [Finset.mem_filter] at h₁ h₂ h₃
        obtain ⟨k, hik, hjk, rfl⟩ := third _ h₁.1 h₁.2
        obtain ⟨l, hil, hjl, rfl⟩ := third _ h₂.1 h₂.2
        obtain ⟨m, him, hjm, rfl⟩ := third _ h₃.1 h₃.2
        exact notMem_discPoints_of_three hij hik hil hjk hjl (fun h => h₁₂ (by rw [h])) him.symm
          hjm.symm (fun h => h₁₃ (by rw [h])) (fun h => h₂₃ (by rw [h])) h₁.1 h₂.1 h₃.1 hx hs hd
    · intro h2
      obtain ⟨t₁, t₂, h₁₂, ht⟩ := Finset.card_eq_two.1 h2
      have h₁ := Finset.mem_filter.1 (ht.symm.subset (Finset.mem_insert_self t₁ _))
      have h₂ := Finset.mem_filter.1 (ht.symm.subset (Finset.mem_insert_of_mem
        (Finset.mem_singleton_self t₂)))
      obtain ⟨k, hik, hjk, rfl⟩ := third _ h₁.1 h₁.2
      obtain ⟨l, hil, hjl, rfl⟩ := third _ h₂.1 h₂.2
      refine ⟨hx, kind_disc_listed hij hik hil hjk hjl (fun h => h₁₂ (by rw [h])) hx
        (mem_labels.1 (by simp [hs])) (mem_labels.1 (by simp [hs])) (hs.subset.trans (by
          intro m; simp; tauto)) (fun t ht' hst => ?_) h₁.1 fun _ => h₂.1⟩
      have := ht.subset (Finset.mem_filter.2 ⟨ht', hs ▸ hst⟩)
      rw [Finset.mem_insert, Finset.mem_singleton] at this
      exact this.imp (fun h => h.subset) fun h => h.subset
  constructor
  · intro hd
    have hx := hd.1
    obtain ⟨-, h1, t, ht, hst⟩ := mem_space_listed.1 hx
    refine ⟨hx, ?_⟩
    have hne : (labels x).Nonempty := by
      by_contra h
      rw [Finset.not_nonempty_iff_eq_empty] at h
      have h2 : ∀ i, x i = 0 := fun i => by
        by_contra hi
        exact Finset.notMem_empty i (h ▸ mem_labels.2 hi)
      simp [h2] at h1
    have hcard := Finset.card_le_card hst
    rw [hΔ t ht] at hcard
    have hpos := hne.card_pos
    obtain h | h | h : (labels x).card = 1 ∨ (labels x).card = 2 ∨ (labels x).card = 3 := by omega
    · exfalso
      obtain ⟨i, hi⟩ := Finset.card_eq_one.1 h
      obtain ⟨s, hs, j, hjs, his, hij, h2⟩ := hv t ht i (hst (by simp [hi]))
      obtain rfl := (labels_eq_singleton_iff hx).1 hi
      obtain ⟨N, hN, -, -, hNX, hNd⟩ := exists_nhds_kind_disc hd.2
      have hlim : Tendsto (fun r : ℝ => corner i + r • (corner j - corner i)) (𝓝[Ioo 0 1] 0)
          (𝓝[(listed Δ).space] (corner i)) := by
        refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
        · have : Continuous fun r : ℝ => (corner i : Fin n → ℝ) + r • (corner j - corner i) := by
            fun_prop
          simpa using (this.tendsto 0).mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r hr
          exact (mem_space_edge hs his hjs hij hr).1
      have hnb : (𝓝[Ioo (0 : ℝ) 1] 0).NeBot := by
        rw [nhdsWithin_Ioo_eq_nhdsGT one_pos]
        infer_instance
      obtain ⟨r, hrN, hr⟩ := ((hlim.eventually hN).and self_mem_nhdsWithin).exists
      obtain ⟨hrX, hrl⟩ := mem_space_edge hs his hjs hij hr
      exact h2 ((edge _ hrX i j hij hrl).1 ⟨hrX, hNd _ hrN⟩)
    · obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 h
      exact .inr ⟨h, hs ▸ (edge x hx i j hij hs).1 hd⟩
    · exact .inl (Finset.eq_of_subset_of_card_le hst (by rw [hΔ t ht, h]) ▸ ht)
  · rintro ⟨hx, h | ⟨h, h2⟩⟩
    · obtain ⟨i, j, k, hij, hik, hjk, hs⟩ := Finset.card_eq_three.1 (hΔ _ h)
      obtain ⟨l, hl⟩ : ∃ l, l ∉ ({i, j, k} : Finset (Fin n)) := by
        by_contra! hall
        have := Finset.card_le_card (fun l _ => hall l : Finset.univ ⊆ ({i, j, k} : Finset (Fin n)))
        rw [Finset.card_univ, Fintype.card_fin, ← hs, hΔ _ h] at this
        omega
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
      refine ⟨hx, kind_disc_listed hij hik (Ne.symm hl.1) hjk (Ne.symm hl.2.1) (Ne.symm hl.2.2) hx
        (mem_labels.1 (by simp [hs])) (mem_labels.1 (by simp [hs])) hs.subset
        (fun t ht hst => .inl ?_) (hs ▸ h) fun hk => absurd hk (mem_labels.1 (by simp [hs]))⟩
      rw [← hs, Finset.eq_of_subset_of_card_le hst (by rw [hΔ _ h, hΔ _ ht])]
    · obtain ⟨i, j, hij, hs⟩ := Finset.card_eq_two.1 h
      exact (edge x hx i j hij hs).2 (hs ▸ h2)

end StatementNotions.ShadowLinks

end
