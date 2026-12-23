import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Corners
import Canon.Other.Proofs.Lemmas.Manifold.IdealTriangulation.Existence.Star

/-!
# The polygon left by removing a marked point

The faces of a run of corners at a marked point, with the spokes between them, fill the inside of
a polygon whose sides are the sides opposite the point and, for a fan, one arc through the point
along its two outer sides.

## Main results

* `Canon.IdealTriangulation.IsRunAt.exists_cyclePolygon`
* `Canon.IdealTriangulation.IsRunAt.exists_fanPolygon`
* `Canon.exists_polygon_shift`
-/

noncomputable section

open Set
open scoped Topology

namespace Canon

/-- An increasing affine change of parameter carries intervals to intervals. -/
private lemma bijOn_affine {a : ℝ} (ha : 0 < a) (b p q : ℝ) :
    BijOn (fun t => a * t + b) (Ioo p q) (Ioo (a * p + b) (a * q + b)) := by
  refine BijOn.mk (fun t ht => ⟨by nlinarith [ht.1], by nlinarith [ht.2]⟩)
    (fun x _ y _ h => mul_left_cancel₀ ha.ne' (add_right_cancel h)) fun y hy => ?_
  exact ⟨(y - b) / a, ⟨by rw [lt_div_iff₀ ha]; linarith [hy.1],
    by rw [div_lt_iff₀ ha]; linarith [hy.2]⟩, by
      change a * ((y - b) / a) + b = y
      rw [mul_div_cancel₀ _ ha.ne', sub_add_cancel]⟩

/-- A polygon seen from its corner at a later time: its sides and corners come in the same cyclic
order, starting `s` places on. -/
theorem exists_polygon_shift {X : Type*} [TopologicalSpace X] {k : ℕ} (hk : 0 < k)
    {β : ℝ → EuclideanPlane} (hβ : IsRimLoop ((k : ℝ) + 2) β) {G : EuclideanPlane → X}
    (hG : ContinuousOn G stdTriangle) (E : ℕ → Set X)
    (hE : ∀ j < k + 2, BijOn (fun t => G (β t)) (Ioo (j : ℝ) (j + 1)) (E j))
    {s : ℕ} (hs : s < k + 2) :
    ∃ H : EuclideanPlane → X, ContinuousOn H stdTriangle ∧
      (InjOn G stdTriangleInterior → InjOn H stdTriangleInterior) ∧
      H '' stdTriangleInterior = G '' stdTriangleInterior ∧
      (∀ j ≤ k + 2,
        H (polygonRim ((k : ℝ) + 2) j) = G (β (((j + s) % (k + 2) : ℕ) : ℝ))) ∧
      ∀ j < k + 2, BijOn (fun t => H (polygonRim ((k : ℝ) + 2) t)) (Ioo (j : ℝ) (j + 1))
        (E ((j + s) % (k + 2))) := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hL : (k : ℝ) + 2 = ((k + 2 : ℕ) : ℝ) := by push_cast; ring
  have hsL : (s : ℝ) ∈ Icc (0 : ℝ) (k + 2) :=
    ⟨Nat.cast_nonneg s, by rw [hL]; exact_mod_cast hs.le⟩
  obtain ⟨H, hHc, hHe, hHi, hHim⟩ :=
    exists_rim_relabel hG (isRimLoop_polygonRim (by linarith)) (hβ.shift hsL)
  refine ⟨H, hHc, hHi, hHim, fun j hj => ?_, fun j hj => ?_⟩
  · have hj' : (j : ℝ) ≤ k + 2 := by rw [hL]; exact_mod_cast hj
    rw [hHe _ ⟨Nat.cast_nonneg j, hj'⟩]
    rcases lt_trichotomy (j + s) (k + 2) with h | h | h
    · have : (j : ℝ) + s ≤ k + 2 := by rw [hL]; exact_mod_cast h.le
      rw [Nat.mod_eq_of_lt h, if_pos (by linarith)]
      push_cast
      rfl
    · have : (j : ℝ) + s = k + 2 := by rw [hL]; exact_mod_cast h
      rw [h, Nat.mod_self, if_pos (by linarith), this, hβ.closed, Nat.cast_zero]
    · have : (k : ℝ) + 2 < j + s := by rw [hL]; exact_mod_cast h
      rw [Nat.mod_eq_sub_mod h.le, Nat.mod_eq_of_lt (by omega), if_neg (by linarith),
        Nat.cast_sub h.le]
      push_cast
      rfl
  · have hj' : (j : ℝ) + 1 ≤ k + 2 := by rw [hL]; exact_mod_cast hj
    have hmem : ∀ t ∈ Ioo (j : ℝ) (j + 1), t ∈ Icc (0 : ℝ) (k + 2) := fun t ht =>
      ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j], by linarith [ht.2]⟩
    rcases lt_or_ge (j + s) (k + 2) with h | h
    · have h' : (j : ℝ) + s + 1 ≤ k + 2 := by rw [hL]; exact_mod_cast h
      rw [Nat.mod_eq_of_lt h]
      have hb := bijOn_affine one_pos (s : ℝ) j (j + 1)
      rw [show (1 : ℝ) * j + s = ((j + s : ℕ) : ℝ) by push_cast; ring,
        show (1 : ℝ) * (j + 1) + s = ((j + s : ℕ) : ℝ) + 1 by push_cast; ring] at hb
      refine ((hE (j + s) h).comp hb).congr fun t ht => ?_
      simp only [Function.comp_apply, one_mul]
      rw [hHe _ (hmem t ht), if_pos (by linarith [ht.2])]
    · have h' : (k : ℝ) + 2 ≤ j + s := by rw [hL]; exact_mod_cast h
      have hlt : j + s - (k + 2) < k + 2 := by omega
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt hlt]
      have hb := bijOn_affine one_pos ((s : ℝ) - (k + 2)) j (j + 1)
      rw [show (1 : ℝ) * j + ((s : ℝ) - (k + 2)) = ((j + s - (k + 2) : ℕ) : ℝ) by
          rw [Nat.cast_sub h]; push_cast; ring,
        show (1 : ℝ) * (j + 1) + ((s : ℝ) - (k + 2)) = ((j + s - (k + 2) : ℕ) : ℝ) + 1 by
          rw [Nat.cast_sub h]; push_cast; ring] at hb
      refine ((hE _ hlt).comp hb).congr fun t ht => ?_
      simp only [Function.comp_apply, one_mul]
      rw [hHe _ (hmem t ht), if_neg (by linarith [ht.1]), add_sub_assoc]

namespace IdealTriangulation.IsRunAt

variable {S : MarkedSurface} {T : IdealTriangulation S} {v : S.carrier} {k : ℕ}
  {c : ℕ → Fin T.numFaces × Fin 3} {β : ℝ → EuclideanPlane}

/-- A run is at a marked point. -/
lemma mem_marked (h : T.IsRunAt v k c) : v ∈ S.marked := by
  rw [← h.point 0 h.pos, cornerPoint]
  rcases T.edge_ends_eq (c 0).1 (c 0).2 with ⟨-, e⟩ | ⟨-, e⟩ <;> rw [← e]
  exacts [(T.edge _).one_mem, (T.edge _).zero_mem]

/-- A closed run fills the inside of a polygon with the point in it and the opposite sides as
sides. -/
theorem exists_cyclePolygon (h : T.IsRunAt v k c)
    (hcyc : T.gluing.NextCorner (c (k - 1)) (c 0)) (hβ : IsRimLoop (k : ℝ) β) :
    ∃ H : EuclideanPlane → S.carrier, ContinuousOn H stdTriangle ∧ InjOn H stdTriangleInterior ∧
      H '' stdTriangleInterior = insert v ((⋃ j < k, T.face (c j).1 '' stdTriangleInterior) ∪
        ⋃ j < k, (T.edge (T.side (c j).1 (c j).2)).inner) ∧
      (∀ j < k, H (β j) = T.face (c j).1 (stdTriangleVertex ((c j).2 + 2))) ∧
      ∀ j < k, BijOn (fun t => H (β t)) (Ioo (j : ℝ) (j + 1))
        (T.edge (T.side (c j).1 ((c j).2 + 2))).inner := by
  have hk := h.pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨G, hG⟩ := T.exists_fanMap hk h.next h.inj
  have hv : G 0 = v := hG.zero.trans (h.point 0 hk)
  have hvm := h.mem_marked
  have hR := isRimLoop_polygonRim (N := (k : ℝ) + 2) (by linarith)
  set P : ℝ → ℝ → EuclideanPlane := fun r t => r • polygonRim ((k : ℝ) + 2) (t + 1)
  have hmid : ∀ r : ℝ, ∀ t ∈ Icc (0 : ℝ) k, P r t 0 = r * (1 - t / k) ∧ P r t 1 = r * (t / k) :=
    fun r t ht => by
      simp only [P]
      rw [polygonRim_of_mem_middle ⟨by linarith [ht.1], by linarith [ht.2]⟩]
      simp
  have hPt : ∀ r ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) k, P r t ∈ stdTriangle := fun r hr t ht =>
    convex_stdTriangle.smul_mem_of_zero_mem (by simp [stdTriangle])
      (hR.mem ⟨by linarith [ht.1], by linarith [ht.2]⟩).1 hr
  have hPI : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) k, P r t ∈ stdTriangleInterior :=
    fun r hr t ht => by
      obtain ⟨e0, e1⟩ := hmid r t (Ioo_subset_Icc_self ht)
      have hu : t / k < 1 := (div_lt_one (by linarith)).2 ht.2
      have hu0 : 0 < t / k := div_pos ht.1 (by linarith)
      refine ⟨?_, ?_, ?_⟩
      · rw [e0]; exact mul_pos hr.1 (by linarith)
      · rw [e1]; exact mul_pos hr.1 hu0
      · rw [e0, e1]; linarith [hr.2]
  have hP0 : ∀ r : ℝ, P r 0 = r • EuclideanSpace.single 0 1 := fun r => by
    simp [P, polygonRim_of_le_one (le_refl (1 : ℝ))]
  have hfirst : ∀ r ∈ Ioo (0 : ℝ) 1,
      G (P r 0) ∈ (T.edge (T.side (c (k - 1)).1 (c (k - 1)).2)).inner := fun r hr => by
    rw [hP0, ← polygonRim_of_le_one hr.2.le,
      show T.side (c (k - 1)).1 (c (k - 1)).2 = T.side (c 0).1 ((c 0).2 + 1) from hcyc.1.symm]
    exact hG.first.mapsTo hr
  have hFc : ContinuousOn (fun q : ℝ × ℝ => G (P q.1 q.2)) (Icc 0 1 ×ˢ Icc (0 : ℝ) k) :=
    hG.continuousOn.comp (continuousOn_fst.smul (hR.continuousOn.comp
      (continuousOn_snd.add continuousOn_const) fun q hq =>
        ⟨by linarith [hq.2.1], by linarith [hq.2.2]⟩)) fun q hq => hPt _ hq.1 _ hq.2
  obtain ⟨H, hHc, hHe, hHi, hHim⟩ := exists_cone_descend hβ (F := fun r t => G (P r t)) hFc
    (x₀ := v) (fun t _ => by simp [P, hv]) fun r hr => by
      rw [hP0, show P r k = r • EuclideanSpace.single 1 1 by
        simp [P, polygonRim_of_le (show (2 : ℝ) < k + 2 by linarith)
          (show (k : ℝ) + 2 - 1 ≤ k + 1 by linarith), show (k : ℝ) + 2 - (k + 1) = 1 by ring]]
      exact (hG.spokes hcyc r hr).symm
  -- the sides after different corners of a closed run differ
  have hne : ∀ i, i + 1 < k → T.side (c i).1 (c i).2 ≠ T.side (c (k - 1)).1 (c (k - 1)).2 :=
    fun i hi e => by
      obtain ⟨e1, e2⟩ := h.next i hi
      have hd : c (k - 1) ≠ c i := fun e' => by
        have := h.inj (k - 1) (by omega) i (by omega) (congrArg Prod.fst e')
        omega
      have he := T.gluing.eq_of_side_eq (a := c i) (b := ((c (i + 1)).1, (c (i + 1)).2 + 1))
        (c := c (k - 1)) e1 e.symm e2 hd
      have := h.inj (i + 1) hi (k - 1) (by omega) (congrArg Prod.fst he :)
      rw [this] at he
      exact (show ∀ n : Fin 3, n + 1 ≠ n by decide) _ (congrArg Prod.snd he)
  -- the value of the cone at a point: the point, the last spoke, or the inside
  have hcase : ∀ r ∈ Ico (0 : ℝ) 1, ∀ t ∈ Ico (0 : ℝ) k,
      (r = 0 ∧ G (P r t) = v) ∨
      (0 < r ∧ t = 0 ∧ G (P r t) ∈ (T.edge (T.side (c (k - 1)).1 (c (k - 1)).2)).inner) ∨
      (0 < r ∧ 0 < t ∧ G (P r t) ∈ G '' stdTriangleInterior) := fun r hr t ht => by
    rcases hr.1.eq_or_lt with rfl | hr0
    · exact .inl ⟨rfl, by simp [P, hv]⟩
    rcases ht.1.eq_or_lt with rfl | ht0
    · exact .inr (.inl ⟨hr0, rfl, hfirst r ⟨hr0, hr.2⟩⟩)
    · exact .inr (.inr ⟨hr0, ht0, mem_image_of_mem G (hPI r ⟨hr0, hr.2⟩ t ⟨ht0, ht.2⟩)⟩)
  have hin : ∀ x ∈ G '' stdTriangleInterior, x ∉ S.marked ∧
      x ∉ (T.edge (T.side (c (k - 1)).1 (c (k - 1)).2)).inner := fun x hx => by
    rw [hG.image_interior] at hx
    rcases hx with hx | hx
    · obtain ⟨j, -, hj⟩ := mem_iUnion₂.1 hx
      refine ⟨?_, fun hx' => disjoint_left.1 (T.edge_face_disjoint _ _) hx' hj⟩
      obtain ⟨z, hz, rfl⟩ := hj
      exact T.notMem_marked _ z hz
    · obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.1 hx
      refine ⟨?_, fun hx' => disjoint_left.1 (T.edge_disjoint (hne j hj)) hxj hx'⟩
      obtain ⟨u, hu, rfl⟩ := hxj
      exact (T.edge _).notMem_marked u hu
  have hlast : ∀ x ∈ (T.edge (T.side (c (k - 1)).1 (c (k - 1)).2)).inner, x ∉ S.marked := by
    rintro _ ⟨u, hu, rfl⟩
    exact (T.edge _).notMem_marked u hu
  refine ⟨H, hHc, hHi ?_, ?_, fun j hj => ?_, fun j hj => ?_⟩
  · intro r hr r' hr' t ht t' ht' e
    rcases hcase r hr t ht with ⟨rfl, a⟩ | ⟨hr0, rfl, a⟩ | ⟨hr0, ht0, a⟩ <;>
      rcases hcase r' hr' t' ht' with ⟨rfl, b⟩ | ⟨hr0', rfl, b⟩ | ⟨hr0', ht0', b⟩
    · exact ⟨rfl, .inl rfl⟩
    · exact absurd hvm (hlast _ (a ▸ e ▸ b :))
    · exact absurd hvm (hin _ (a ▸ e ▸ b :)).1
    · exact absurd hvm (hlast _ (b ▸ e.symm ▸ a :))
    · refine ⟨?_, .inr rfl⟩
      rw [hP0, hP0, ← polygonRim_of_le_one hr.2.le, ← polygonRim_of_le_one hr'.2.le] at e
      exact hG.first.injOn ⟨hr0, hr.2⟩ ⟨hr0', hr'.2⟩ e
    · exact absurd (e ▸ a) (hin _ b).2
    · exact absurd hvm (hin _ (b ▸ e.symm ▸ a :)).1
    · exact absurd (e.symm ▸ b) (hin _ a).2
    · have e' := hG.injOn (hPI r ⟨hr0, hr.2⟩ t ⟨ht0, ht.2⟩)
        (hPI r' ⟨hr0', hr'.2⟩ t' ⟨ht0', ht'.2⟩) e
      obtain ⟨a0, a1⟩ := hmid r t (Ico_subset_Icc_self ht)
      obtain ⟨b0, b1⟩ := hmid r' t' (Ico_subset_Icc_self ht')
      rw [e'] at a0 a1
      rw [b0] at a0
      rw [b1] at a1
      have er : r = r' := by linarith
      subst er
      exact ⟨rfl, .inr ((div_left_inj' (by linarith : (k : ℝ) ≠ 0)).1
        (mul_left_cancel₀ hr0.ne' a1.symm))⟩
  · rw [hHim]
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨⟨r, t⟩, ⟨hr, ht⟩, rfl⟩
      rcases hcase r hr t ht with ⟨-, a⟩ | ⟨-, -, a⟩ | ⟨-, -, a⟩
      · exact .inl a
      · exact .inr (.inr (mem_iUnion₂.2 ⟨k - 1, by omega, a⟩))
      · refine .inr (?_ : G (P r t) ∈ _)
        rw [hG.image_interior] at a
        exact a.imp id fun a => biUnion_mono (fun j (hj : j + 1 < k) => show j < k by omega)
          (fun _ _ => subset_rfl) a
    · have hz : ∀ z ∈ stdTriangleInterior,
          G z ∈ (fun q : ℝ × ℝ => G (P q.1 q.2)) '' (Ico 0 1 ×ˢ Ico (0 : ℝ) k) := fun z hz => by
        have hs : 0 < z 0 + z 1 := add_pos hz.1 hz.2.1
        set u := z 1 / (z 0 + z 1)
        have hu : u ∈ Ioo (0 : ℝ) 1 :=
          ⟨div_pos hz.2.1 hs, (div_lt_one hs).2 (by linarith [hz.1])⟩
        refine ⟨(z 0 + z 1, u * k), ⟨⟨hs.le, hz.2.2⟩, ?_, ?_⟩, congrArg G ?_⟩
        · exact mul_nonneg hu.1.le (by linarith)
        · exact mul_lt_of_lt_one_left (by linarith) hu.2
        obtain ⟨a0, a1⟩ := hmid (z 0 + z 1) (u * k)
          ⟨mul_nonneg hu.1.le (by linarith), mul_le_of_le_one_left (by linarith) hu.2.le⟩
        have hku : u * k / k = u := mul_div_cancel_right₀ u (by linarith : (k : ℝ) ≠ 0)
        have hzu : (z 0 + z 1) * u = z 1 := mul_div_cancel₀ _ hs.ne'
        rw [hku] at a0 a1
        refine euclideanPlane_ext (a0.trans ?_) (a1.trans hzu)
        rw [mul_sub, hzu, mul_one, add_sub_cancel_right]
      refine insert_subset ⟨(0, 0), ⟨⟨le_rfl, one_pos⟩, le_rfl, by positivity⟩, by simp [P, hv]⟩
        (union_subset ?_ (iUnion₂_subset fun j hj => ?_))
      · intro x hx
        obtain ⟨z, hz', rfl⟩ := hG.image_interior.superset (.inl hx)
        exact hz z hz'
      rcases eq_or_ne (j + 1) k with he | he
      · intro x hx
        rw [show j = k - 1 by omega, show T.side (c (k - 1)).1 (c (k - 1)).2 =
          T.side (c 0).1 ((c 0).2 + 1) from hcyc.1.symm] at hx
        obtain ⟨t, ht, rfl⟩ := hG.first.surjOn hx
        refine ⟨(t, 0), ⟨⟨ht.1.le, ht.2⟩, le_rfl, by positivity⟩, ?_⟩
        simp only [hP0, polygonRim_of_le_one ht.2.le]
      · intro x hx
        obtain ⟨z, hz', rfl⟩ := hG.image_interior.superset
          (.inr (mem_iUnion₂.2 ⟨j, show j + 1 < k by omega, hx⟩))
        exact hz z hz'
  · have hj' : (j : ℝ) ≤ k := by exact_mod_cast hj.le
    have := hHe 1 (right_mem_Icc.2 zero_le_one) j ⟨Nat.cast_nonneg j, hj'⟩
    rw [rimCone_one] at this
    rw [this, ← hG.mark j hj]
    simp [P]
  · have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hb := bijOn_affine one_pos (1 : ℝ) j (j + 1)
    rw [one_mul, show (1 : ℝ) * (j + 1) + 1 = (j : ℝ) + 2 by ring] at hb
    refine ((hG.middle j hj).comp hb).congr fun t ht => ?_
    have := hHe 1 (right_mem_Icc.2 zero_le_one) t
      ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j], by linarith [ht.2]⟩
    rw [rimCone_one] at this
    simp [this, P]

/-- A run with two ends fills the inside of a polygon with the opposite sides as sides and one
more, made of the two outer sides at the point. -/
theorem exists_fanPolygon (h : T.IsRunAt v k c) (hfirst : ∀ d, ¬T.gluing.NextCorner d (c 0))
    (hβ : IsRimLoop ((k : ℝ) + 1) β) :
    ∃ H : EuclideanPlane → S.carrier, ContinuousOn H stdTriangle ∧ InjOn H stdTriangleInterior ∧
      H '' stdTriangleInterior = (⋃ j < k, T.face (c j).1 '' stdTriangleInterior) ∪
        ⋃ j ∈ {j | j + 1 < k}, (T.edge (T.side (c j).1 (c j).2)).inner ∧
      (∀ j < k, H (β j) = T.face (c j).1 (stdTriangleVertex ((c j).2 + 2))) ∧
      H (β k) = T.face (c (k - 1)).1 (stdTriangleVertex (c (k - 1)).2) ∧
      (∀ j < k, BijOn (fun t => H (β t)) (Ioo (j : ℝ) (j + 1))
        (T.edge (T.side (c j).1 ((c j).2 + 2))).inner) ∧
      BijOn (fun t => H (β t)) (Ioo (k : ℝ) (k + 1))
        (insert v ((T.edge (T.side (c (k - 1)).1 (c (k - 1)).2)).inner ∪
          (T.edge (T.side (c 0).1 ((c 0).2 + 1))).inner)) := by
  have hk := h.pos
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  obtain ⟨G, hG⟩ := T.exists_fanMap hk h.next h.inj
  have hv : G 0 = v := hG.zero.trans (h.point 0 hk)
  have hR := isRimLoop_polygonRim (N := (k : ℝ) + 2) (by linarith)
  have hβ' := (hR.shift (s := 1) ⟨zero_le_one, by linarith⟩).comp (L' := (k : ℝ) + 1)
    (by linarith) (μ := fun t => max t (2 * t - k)) (by fun_prop)
    (fun a _ b _ hab => max_lt_max hab (by linarith))
    (max_eq_left (by linarith)) (by rw [max_eq_right (by linarith)]; ring)
  obtain ⟨H, hHc, hHe, hHi, hHim⟩ := exists_rim_relabel hG.continuousOn hβ hβ'
  -- the rim up to the last opposite side, and the last two sides of the fan
  have hlo : ∀ t ∈ Icc (0 : ℝ) k, H (β t) = G (polygonRim ((k : ℝ) + 2) (t + 1)) := fun t ht => by
    rw [hHe t ⟨ht.1, by linarith [ht.2]⟩]
    simp only [Function.comp_apply]
    rw [max_eq_left (by linarith [ht.2]), if_pos (by linarith [ht.2])]
  have hhi : ∀ t ∈ Icc (k : ℝ) (k + 1 / 2),
      H (β t) = G (polygonRim ((k : ℝ) + 2) (2 * t + (1 - k))) := fun t ht => by
    rw [hHe t ⟨by linarith [ht.1], by linarith [ht.2]⟩]
    simp only [Function.comp_apply]
    rw [max_eq_right (by linarith [ht.1]), if_pos (by linarith [ht.2])]
    exact congrArg G (congrArg _ (by ring))
  have htop : ∀ t ∈ Ioc ((k : ℝ) + 1 / 2) (k + 1),
      H (β t) = G (polygonRim ((k : ℝ) + 2) (2 * t + (-2 * k - 1))) := fun t ht => by
    rw [hHe t ⟨by linarith [ht.1], ht.2⟩]
    simp only [Function.comp_apply]
    rw [max_eq_right (by linarith [ht.1]), if_neg (by linarith [ht.1])]
    exact congrArg G (congrArg _ (by ring))
  refine ⟨H, hHc, hHi hG.injOn, hHim.trans hG.image_interior, fun j hj => ?_, ?_,
    fun j hj => ?_, ?_⟩
  · rw [hlo j ⟨Nat.cast_nonneg j, by exact_mod_cast hj.le⟩, hG.mark j hj]
  · rw [hlo k ⟨by linarith, le_rfl⟩, hG.mark_last]
  · have hj' : (j : ℝ) + 1 ≤ k := by exact_mod_cast hj
    have hb := bijOn_affine one_pos (1 : ℝ) j (j + 1)
    rw [one_mul, show (1 : ℝ) * (j + 1) + 1 = (j : ℝ) + 2 by ring] at hb
    refine ((hG.middle j hj).comp hb).congr fun t ht => ?_
    simp [hlo t ⟨by linarith [ht.1, Nat.cast_nonneg (α := ℝ) j], by linarith [ht.2]⟩]
  have hL : BijOn (fun t => H (β t)) (Ioo (k : ℝ) (k + 1 / 2))
      (T.edge (T.side (c (k - 1)).1 (c (k - 1)).2)).inner := by
    have hb := bijOn_affine two_pos (1 - (k : ℝ)) k (k + 1 / 2)
    rw [show 2 * (k : ℝ) + (1 - k) = k + 1 by ring,
      show 2 * ((k : ℝ) + 1 / 2) + (1 - k) = k + 2 by ring] at hb
    exact (hG.last.comp hb).congr fun t ht => (hhi t (Ioo_subset_Icc_self ht)).symm
  have hF : BijOn (fun t => H (β t)) (Ioo ((k : ℝ) + 1 / 2) (k + 1))
      (T.edge (T.side (c 0).1 ((c 0).2 + 1))).inner := by
    have hb := bijOn_affine two_pos (-2 * (k : ℝ) - 1) (k + 1 / 2) (k + 1)
    rw [show 2 * ((k : ℝ) + 1 / 2) + (-2 * k - 1) = 0 by ring,
      show 2 * ((k : ℝ) + 1) + (-2 * k - 1) = 1 by ring] at hb
    exact (hG.first.comp hb).congr fun t ht => (htop t (Ioo_subset_Ioc_self ht)).symm
  have hmid : H (β ((k : ℝ) + 1 / 2)) = v := by
    rw [hhi _ ⟨by linarith, le_rfl⟩, show 2 * ((k : ℝ) + 1 / 2) + (1 - k) = k + 2 by ring,
      polygonRim_self (by linarith), hv]
  have hvm := h.mem_marked
  have hnm : ∀ i, v ∉ (T.edge i).inner := by
    rintro i ⟨u, hu, e⟩
    exact (T.edge i).notMem_marked u hu (e ▸ hvm)
  have hne : T.side (c (k - 1)).1 (c (k - 1)).2 ≠ T.side (c 0).1 ((c 0).2 + 1) := fun e => by
    refine hfirst (c (k - 1)) ⟨e.symm, fun e' => ?_⟩
    have := h.inj 0 hk (k - 1) (by omega) (congrArg Prod.fst e' :)
    rw [← this] at e'
    exact (show ∀ n : Fin 3, n + 1 ≠ n by decide) _ (congrArg Prod.snd e')
  have hd := T.edge_disjoint hne
  have hu : InjOn (fun t => H (β t)) (Ioo (k : ℝ) (k + 1 / 2) ∪ Ioo ((k : ℝ) + 1 / 2) (k + 1)) :=
    (injOn_union (disjoint_left.2 fun t a b => by linarith [a.2, b.1])).2
      ⟨hL.injOn, hF.injOn, fun a ha b hb e =>
        disjoint_left.1 hd (hL.mapsTo ha) (e ▸ hF.mapsTo hb :)⟩
  have hsplit : Ioo (k : ℝ) (k + 1) =
      insert ((k : ℝ) + 1 / 2) (Ioo (k : ℝ) (k + 1 / 2) ∪ Ioo ((k : ℝ) + 1 / 2) (k + 1)) := by
    ext t
    simp only [mem_insert_iff, mem_union, mem_Ioo]
    constructor
    · rintro ⟨a, b⟩
      rcases lt_trichotomy t (k + 1 / 2) with e | e | e
      exacts [.inr (.inl ⟨a, e⟩), .inl e, .inr (.inr ⟨e, b⟩)]
    · rintro (rfl | ⟨a, b⟩ | ⟨a, b⟩) <;> constructor <;> linarith
  have hb := (hL.union hF hu).insert (a := (k : ℝ) + 1 / 2) (by
    show H (β _) ∉ _
    rw [hmid]
    exact fun hv' => hv'.elim (hnm _) (hnm _))
  rw [← hsplit, hmid] at hb
  exact hb

end IdealTriangulation.IsRunAt

end Canon

end
