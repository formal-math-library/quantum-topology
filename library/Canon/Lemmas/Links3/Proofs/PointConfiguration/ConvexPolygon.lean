/-
The cyclic enumerations of a convex polygon list its corners in their cyclic order.
-/
import Canon.Published3.PointConfiguration.ConvexPolygon
import Canon.ThreeDIndex.Invariance.Proofs.Regular.Polygon

/-!
# Cyclic enumerations of convex polygons

`SpineCalculus.Regular.IsCyclicEnum` describes the cyclic order of the corners of a convex polygon
by all its diagonals, `Published3.IsConvexPolygon` by its sides alone.  For three or more points the
two agree.

## Main result

* `Published3.Links.ConvexPolygon.isCyclicEnum_iff`
-/

namespace Published3.Links.ConvexPolygon

open SpineCalculus.Regular Finset
open scoped Classical

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Three independent points of a plane set give coordinates on it. -/
theorem exists_coordinates {s : Set E} (hs : Module.finrank ℝ (vectorSpan ℝ s) = 2) {a b c : E}
    (ha : a ∈ s) (hb : b ∈ s) (hc : c ∈ s) (hli : LinearIndependent ℝ ![b - a, c - a]) :
    ∃ u v : E →ᵃ[ℝ] ℝ, (∀ x ∈ s, x = a + u x • (b - a) + v x • (c - a)) ∧
      0 < area u v a b c := by
  set W := vectorSpan ℝ s
  have hW : ∀ {x}, x ∈ s → x - a ∈ W := fun hx => vsub_mem_vectorSpan ℝ hx ha
  let w : Fin 2 → W := ![⟨b - a, hW hb⟩, ⟨c - a, hW hc⟩]
  have hw : LinearIndependent ℝ w := by
    refine LinearIndependent.of_comp W.subtype ?_
    convert hli using 1
    ext i
    fin_cases i <;> rfl
  let B := basisOfLinearIndependentOfCardEqFinrank hw (by simp [hs])
  have hB : ∀ i, B i = w i := fun i => by simp [B]
  obtain ⟨P, hP⟩ := W.subtype.exists_leftInverse_of_injective W.ker_subtype
  have hP' : ∀ x : W, P x = x := fun x => LinearMap.congr_fun hP x
  let u : Fin 2 → E →ᵃ[ℝ] ℝ := fun i =>
    (B.coord i ∘ₗ P).toAffineMap - AffineMap.const ℝ E (B.coord i (P a))
  have hu : ∀ i {x} (hx : x ∈ s), u i x = B.coord i ⟨x - a, hW hx⟩ := fun i x hx => by
    rw [← hP' ⟨x - a, hW hx⟩]
    simp [u]
  have h0 : (⟨b - a, hW hb⟩ : W) = B 0 := (hB 0).symm
  have h1 : (⟨c - a, hW hc⟩ : W) = B 1 := (hB 1).symm
  refine ⟨u 0, u 1, fun x hx => ?_, ?_⟩
  · have h := congrArg Subtype.val (B.sum_repr ⟨x - a, hW hx⟩)
    rw [Fin.sum_univ_two, hB, hB] at h
    rw [hu 0 hx, hu 1 hx, add_assoc]
    exact eq_add_of_sub_eq' h.symm
  · have ea : ∀ i, u i a = 0 := fun i => by simp [u]
    rw [area, ea, ea, hu 0 hb, hu 1 hb, hu 0 hc, hu 1 hc, h0, h1]
    simp

/-- Two points on a line and one beside it are independent. -/
theorem linearIndependent_of_side {f : E →ᵃ[ℝ] ℝ} {a b c : E} (ha : f a = 0) (hb : f b = 0)
    (hc : 0 < f c) (hab : a ≠ b) : LinearIndependent ℝ ![b - a, c - a] := by
  have hl : ∀ x, f.linear (x - a) = f x := fun x => by
    rw [← vsub_eq_sub, f.linearMap_vsub, ha, vsub_eq_sub, sub_zero]
  refine LinearIndependent.pair_iff.2 fun s t hst => ?_
  have ht : t = 0 := by
    have := congrArg f.linear hst
    rw [map_add, map_smul, map_smul, hl, hl, hb, map_zero, smul_zero, zero_add, smul_eq_mul] at this
    exact (mul_eq_zero.1 this).resolve_right hc.ne'
  rw [ht, zero_smul, add_zero, smul_eq_zero, sub_eq_zero] at hst
  exact ⟨hst.resolve_right hab.symm, ht⟩

/-- An affine function that vanishes at two points of a plane is a multiple of the area of the
triangles on them. -/
theorem mul_area_eq {o p q a b c d : E} {u v : E →ᵃ[ℝ] ℝ}
    (hpt : ∀ x ∈ ({a, b, c, d} : Set E), x = o + u x • (p - o) + v x • (q - o)) {f : E →ᵃ[ℝ] ℝ}
    (ha : f a = 0) (hb : f b = 0) : f c * area u v a b d = f d * area u v a b c := by
  have h : ∀ x ∈ ({a, b, c, d} : Set E),
      f x = f o + u x * f.linear (p - o) + v x * f.linear (q - o) := fun x hx => by
    conv_lhs => rw [hpt x hx, add_assoc, add_comm, ← vadd_eq_add, f.map_vadd]
    simp only [map_add, map_smul, smul_eq_mul, vadd_eq_add]
    ring
  rw [h a (by simp)] at ha
  rw [h b (by simp)] at hb
  rw [h c (by simp), h d (by simp), area, area]
  linear_combination ((u c - u a) * (v d - v a) - (u d - u a) * (v c - v a)) * (hb - ha) +
    ((u b - u a) * (v d - v c) - (u d - u c) * (v b - v a)) * ha

/-- Points of a plane that turn to the left all the time are in cyclic order. -/
theorem isCyclicEnum_of_area_pos {n : ℕ} {e : ℕ → E} {o p q : E} {u v : E →ᵃ[ℝ] ℝ}
    (hpt : ∀ i < n, e i = o + u (e i) • (p - o) + v (e i) • (q - o))
    (hinj : Set.InjOn e (range n : Set ℕ))
    (hpos : ∀ i j k, i < j → j < k → k < n → 0 < area u v (e i) (e j) (e k)) :
    IsCyclicEnum ((range n).image e) n e := by
  refine ⟨hinj, rfl, fun i j k l hij hjk hkl hl => ?_, fun i k hik hk => ?_⟩
  · have ne : ∀ {a b}, a < b → b < n → e a ≠ e b := fun hlt hb he =>
      hlt.ne (hinj (by simp; omega) (by simp; omega) he)
    have hmem : ∀ {a}, a < n → e a ∈ (range n).image e := fun h =>
      mem_image_of_mem e (mem_range.2 h)
    obtain ⟨w, hw, wa, wb, wc, wd⟩ := exists_dependence_area (A := (range n).image e) (u := u)
      (v := v) (o := o) (p := p) (q := q)
      (by
        intro x hx
        obtain ⟨m, hm, rfl⟩ := mem_image.1 hx
        exact hpt m (mem_range.1 hm))
      (hmem (a := i) (by omega)) (hmem (a := j) (by omega)) (hmem (a := k) (by omega)) (hmem hl)
      (by simp [ne hij (by omega), ne (hij.trans hjk) (by omega), ne ((hij.trans hjk).trans hkl) hl,
        ne hjk (by omega), ne (hjk.trans hkl) hl, ne hkl hl])
    exact ⟨w, hw, wa ▸ hpos j k l hjk hkl hl, wb ▸ neg_neg_iff_pos.2 (hpos i k l (hij.trans hjk)
      hkl hl), wc ▸ hpos i j l hij (hjk.trans hkl) hl,
      wd ▸ neg_neg_iff_pos.2 (hpos i j k hij hjk (by omega))⟩
  · obtain ⟨g, hg⟩ := exists_affine_area u v (e i) (e k)
    refine ⟨g, by simp [hg, area], by simp [hg, area], fun j h1 h2 => ?_,
      fun j hj h => ?_⟩
    · rw [hg, area_swap]
      linarith [hpos i j k h1 h2 hk]
    · rw [hg]
      rcases h with h | h
      · rw [area_swap, area_swap_left, neg_neg]
        exact hpos j i k h hik hk
      · exact hpos i k j hik h hj

/-- The sides of a closed polygon: those between a point and the next one, and the last one. -/
theorem exists_side_iff {n : ℕ} (hn : 0 < n) {e : ℕ → E} :
    (∀ i : Fin n, ∃ f : E →ᵃ[ℝ] ℝ, f (e i) = 0 ∧ f (e (finRotate n i)) = 0 ∧
        ∀ j : Fin n, j ≠ i → j ≠ finRotate n i → 0 < f (e j)) ↔
      (∀ i, i + 1 < n → ∃ f : E →ᵃ[ℝ] ℝ, f (e i) = 0 ∧ f (e (i + 1)) = 0 ∧
        ∀ j < n, j ≠ i → j ≠ i + 1 → 0 < f (e j)) ∧
      ∃ f : E →ᵃ[ℝ] ℝ, f (e (n - 1)) = 0 ∧ f (e 0) = 0 ∧
        ∀ j < n, j ≠ n - 1 → j ≠ 0 → 0 < f (e j) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  constructor
  · intro h
    refine ⟨fun i hi => ?_, ?_⟩
    · obtain ⟨f, h0, h1, h2⟩ := h ⟨i, by omega⟩
      rw [finRotate_of_lt (by omega)] at h1 h2
      exact ⟨f, h0, h1, fun j hj hji hji' => h2 ⟨j, hj⟩ (by simpa [Fin.ext_iff] using hji)
        (by simpa [Fin.ext_iff] using hji')⟩
    · obtain ⟨f, h0, h1, h2⟩ := h (Fin.last m)
      rw [finRotate_last] at h1 h2
      exact ⟨f, h0, h1, fun j hj hji hji' => h2 ⟨j, hj⟩ (by simpa [Fin.ext_iff] using hji)
        (by simpa [Fin.ext_iff] using hji')⟩
  · rintro ⟨h, h'⟩ i
    rcases (Fin.le_last i).eq_or_lt with rfl | hi
    · obtain ⟨f, h0, h1, h2⟩ := h'
      rw [finRotate_last]
      exact ⟨f, h0, h1, fun j hji hji' => h2 j j.2 (fun h => hji (Fin.ext h))
        fun h => hji' (Fin.ext h)⟩
    · have hi' : (i : ℕ) < m := hi
      obtain ⟨f, h0, h1, h2⟩ := h i (by omega)
      have hr : finRotate (m + 1) i = ⟨i + 1, by omega⟩ := finRotate_of_lt hi'
      rw [hr]
      exact ⟨f, h0, h1, fun j hji hji' => h2 j j.2 (fun h => hji (Fin.ext h))
        fun h => hji' (Fin.ext h)⟩

/-- **The corners of a convex polygon are in cyclic order.** -/
theorem isCyclicEnum_of_isConvexPolygon {n : ℕ} (hn : 3 ≤ n) {e : ℕ → E}
    (h : IsConvexPolygon fun i : Fin n => e i) : IsCyclicEnum ((range n).image e) n e := by
  obtain ⟨hside, f', hf₁, hf₂, hf'⟩ := (exists_side_iff (by omega)).1 h.exists_side
  have ne : ∀ {i j}, i < j → j < n → e i ≠ e j := fun {i j} hij hj he => by
    rcases eq_or_ne j (i + 1) with rfl | hne
    · rcases Nat.lt_or_ge (i + 2) n with h2 | h2
      · obtain ⟨f, h0, -, hf⟩ := hside (i + 1) h2
        exact (hf i (by omega) (by omega) (by omega)).ne' (he ▸ h0)
      · rw [show i + 1 = n - 1 by omega] at he
        exact (hf' i (by omega) (by omega) (by omega)).ne' (he ▸ hf₁)
    · obtain ⟨f, h0, -, hf⟩ := hside i (by omega)
      exact (hf j hj (by omega) hne).ne' (he ▸ h0)
  have hinj : Set.InjOn e (range n : Set ℕ) := fun i hi j hj he => by
    simp only [coe_range, Set.mem_Iio] at hi hj
    by_contra hne
    rcases lt_or_gt_of_ne hne with h' | h'
    · exact ne h' hj he
    · exact ne h' hi he.symm
  have hmem : ∀ {i}, i < n → e i ∈ Set.range fun i : Fin n => e i := fun hi => ⟨⟨_, hi⟩, rfl⟩
  obtain ⟨u, v, hpt, h012⟩ := exists_coordinates h.finrank_vectorSpan (hmem (i := 0) (by omega))
    (hmem (i := 1) (by omega)) (hmem (i := 2) (by omega)) (by
      obtain ⟨f, h0, h1, hf⟩ := hside 0 (by omega)
      exact linearIndependent_of_side h0 h1 (hf 2 (by omega) (by omega) (by omega))
        (ne one_pos (by omega)))
  have hmul : ∀ {a b c d} {f : E →ᵃ[ℝ] ℝ}, a < n → b < n → c < n → d < n → f (e a) = 0 →
      f (e b) = 0 → 0 < f (e c) → 0 < f (e d) → 0 < area u v (e a) (e b) (e c) →
      0 < area u v (e a) (e b) (e d) := fun {a b c d f} ha hb hc hd fa fb fc fd h => by
    have := mul_area_eq (u := u) (v := v) (c := e c) (d := e d) (fun x hx => hpt x (by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl | rfl | rfl
      exacts [hmem ha, hmem hb, hmem hc, hmem hd])) fa fb
    exact pos_of_mul_pos_right (this ▸ mul_pos fd h) fc.le
  have hrot : ∀ a b c, area u v a b c = area u v b c a := fun a b c => by unfold area; ring
  have hD : ∀ i, i + 1 < n → ∀ j < n, j ≠ i → j ≠ i + 1 →
      0 < area u v (e i) (e (i + 1)) (e j) := by
    intro i
    induction i with
    | zero =>
      intro h1 j hj hj0 hj1
      obtain ⟨f, h0, h1, hf⟩ := hside 0 h1
      exact hmul (by omega) (by omega) (by omega) hj h0 h1 (hf 2 (by omega) (by omega) (by omega))
        (hf j hj hj0 hj1) h012
    | succ i ih =>
      intro h1 j hj hj0 hj1
      obtain ⟨f, h0, h1, hf⟩ := hside (i + 1) h1
      refine hmul (by omega) (by omega) (c := i) (by omega) hj h0 h1
        (hf i (by omega) (by omega) (by omega)) (hf j hj hj0 hj1) ?_
      rw [← hrot]
      exact ih (by omega) (i + 1 + 1) (by omega) (by omega) (by omega)
  refine isCyclicEnum_of_area_pos (fun i hi => hpt _ (hmem hi)) hinj fun i j k hij hjk => ?_
  induction k, hjk using Nat.le_induction with
  | base =>
    intro hk
    rw [hrot]
    exact hD j hk i (by omega) (by omega) (by omega)
  | succ k hjk ih =>
    intro hk
    have hjk' : j < k := hjk
    rcases eq_or_ne j (i + 1) with rfl | hne
    · exact hD i (by omega) _ hk (by omega) (by omega)
    · have a1 := hD i (by omega) j (by omega) (by omega) hne
      have a2 := hD i (by omega) k (by omega) (by omega) (by omega)
      have a3 := hD i (by omega) (k + 1) hk (by omega) (by omega)
      have a4 := hD k hk i (by omega) (by omega) (by omega)
      have a5 := ih (by omega)
      rw [← hrot] at a4
      refine pos_of_mul_pos_right (a := area u v (e i) (e (i + 1)) (e k)) ?_ a2.le
      have : area u v (e i) (e (i + 1)) (e k) * area u v (e i) (e j) (e (k + 1)) =
          area u v (e i) (e (i + 1)) (e j) * area u v (e i) (e k) (e (k + 1)) +
          area u v (e i) (e (i + 1)) (e (k + 1)) * area u v (e i) (e j) (e k) := by
        unfold area; ring
      rw [this]
      positivity

/-- **The cyclic enumerations of a convex polygon** with at least three corners list its corners in
their cyclic order. -/
theorem isCyclicEnum_iff {A : Finset E} {n : ℕ} (hn : 3 ≤ n) {e : ℕ → E} :
    IsCyclicEnum A n e ↔ (range n).image e = A ∧ IsConvexPolygon fun i : Fin n => e i := by
  refine ⟨fun h => ⟨h.image_eq, ?_, (exists_side_iff (by omega)).2 ⟨fun i hi => ?_, ?_⟩⟩,
    fun ⟨hA, h⟩ => hA ▸ isCyclicEnum_of_isConvexPolygon hn h⟩
  · obtain ⟨f, h0, h1, -, hf⟩ := h.side 0 1 one_pos (by omega)
    have hli : LinearIndependent ℝ ![e 1 - e 0, e 2 - e 0] := linearIndependent_of_side h0 h1
      (hf 2 (by omega) (by omega)) (h.ne one_pos (by omega))
    have hspan : vectorSpan ℝ (Set.range fun i : Fin n => e i) =
        Submodule.span ℝ (Set.range ![e 1 - e 0, e 2 - e 0]) := by
      have h0 : e 0 ∈ Set.range fun i : Fin n => e i := ⟨⟨0, by omega⟩, rfl⟩
      rw [vectorSpan_eq_span_vsub_set_right ℝ h0]
      refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨_, ⟨⟨l, hl⟩, rfl⟩, rfl⟩
        have hmem : ∀ i, ![e 1 - e 0, e 2 - e 0] i ∈
            Submodule.span ℝ (Set.range ![e 1 - e 0, e 2 - e 0]) := fun i =>
          Submodule.subset_span ⟨i, rfl⟩
        show e l - e 0 ∈ Submodule.span ℝ (Set.range ![e 1 - e 0, e 2 - e 0])
        rcases Nat.lt_or_ge 2 l with h2 | h2
        · obtain ⟨w, ⟨-, hw, hw'⟩, -, -, -, hwl⟩ := h.crossing 0 1 2 l one_pos one_lt_two h2 hl
          have n01 := h.ne one_pos (show 1 < n by omega)
          have n02 := h.ne two_pos (show 2 < n by omega)
          have n0l := h.ne (two_pos.trans h2) hl
          have n12 := h.ne one_lt_two (show 2 < n by omega)
          have n1l := h.ne (one_lt_two.trans h2) hl
          have n2l := h.ne h2 hl
          rw [sum_insert (by simp [n01, n02, n0l]), sum_insert (by simp [n12, n1l]),
            sum_insert (by simp [n2l]), sum_singleton] at hw hw'
          have hsum : w (e l) • (e l - e 0) =
              -(w (e 1) • (e 1 - e 0) + w (e 2) • (e 2 - e 0)) := by
            have e0 : w (e 0) = -(w (e 1) + w (e 2) + w (e l)) := by linarith
            rw [e0] at hw'
            rw [← sub_eq_zero, ← hw']
            module
          rw [← Submodule.smul_mem_iff _ hwl.ne, hsum]
          exact neg_mem (add_mem (Submodule.smul_mem _ _ (hmem 0))
            (Submodule.smul_mem _ _ (hmem 1)))
        · interval_cases l
          · simp
          · exact hmem 0
          · exact hmem 1
      · rintro _ ⟨i, rfl⟩
        fin_cases i
        · exact ⟨e 1, ⟨⟨1, by omega⟩, rfl⟩, rfl⟩
        · exact ⟨e 2, ⟨⟨2, by omega⟩, rfl⟩, rfl⟩
    rw [hspan, finrank_span_eq_card hli, Fintype.card_fin]
  · obtain ⟨f, h0, h1, -, hf⟩ := h.side i (i + 1) (by omega) hi
    exact ⟨f, h0, h1, fun j hj hji hji' => hf j hj (by omega)⟩
  · obtain ⟨f, h0, h1, hf, -⟩ := h.side 0 (n - 1) (by omega) (by omega)
    exact ⟨-f, by simp [h1], by simp [h0], fun j hj hji hji' => by
      simpa using hf j (by omega) (by omega)⟩

end Published3.Links.ConvexPolygon
