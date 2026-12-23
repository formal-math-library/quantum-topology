/-
A short sliver at a clear vertex is a stabilisation of the right form.
-/
import Canon.Lemmas.PLMarkov.Transverse.Apex
import Canon.Lemmas.PLMarkov.Transverse.EdgeFamilies
import Canon.Lemmas.PLMarkov.Transverse.SliverBraid

/-!
# The geometry of a sliver

Let `Y B` and `B B'` be consecutive edges of a positive embedded polygonal link, `B` a clear
vertex, and let `u` run clockwise at `B`.  The sliver puts the vertices `B - δ • u` and
`apexAt η (B - (δ / 2) • u)` before `B`.  The plane through `B` on which the increment
`s (z - z_B) + cross2 B ·` vanishes (`s = 1` for the contact structure, `s = -1` for its mirror
image) separates the sliver from the edge after `B`, so for small `δ` and then small `η` the
sliver is a stabilisation of the right form, and its sign is `s`.

* `PolyLink.eventually_sliver`: the statement.
-/

open Filter Metric Set Topology

namespace PolyLink

variable {n : ℕ} {P : PolyLink n}

/-- An edge that starts at the start of an edge is that edge. -/
theorem Embedded.edge_eq_of_fst (hP : P.Embedded) {B B' : R3} (h : (B, B') ∈ P.edges)
    {e : R3 × R3} (he : e ∈ P.edges) (he1 : e.1 = B) : e = (B, B') := by
  by_contra hne
  rcases hP.disjoint_or_consecutive he h hne with h1 | h1 | h1
  · exact hP.fst_ne_snd h (he1.symm.trans h1.symm)
  · exact hP.fst_ne_snd he (he1.trans h1.symm)
  · exact h1 e.1 (left_mem_segment ℝ _ _) (he1 ▸ left_mem_segment ℝ _ _)

/-- An edge that ends at the end of an edge is that edge. -/
theorem Embedded.edge_eq_of_snd (hP : P.Embedded) {A B : R3} (h : (A, B) ∈ P.edges)
    {e : R3 × R3} (he : e ∈ P.edges) (he2 : e.2 = B) : e = (A, B) := by
  by_contra hne
  rcases hP.disjoint_or_consecutive he h hne with h1 | h1 | h1
  · exact hP.fst_ne_snd he (h1.symm.trans he2.symm)
  · exact hP.fst_ne_snd h (h1.symm.trans he2)
  · exact h1 e.2 (right_mem_segment ℝ _ _) (he2 ▸ right_mem_segment ℝ _ _)

/-- A compact set that the edges of a family avoid has a closed neighbourhood that they avoid. -/
theorem exists_pos_cthickening_avoid {S : Set R3} (hS : IsCompact S) {Q : R3 × R3 → Prop}
    (h : ∀ e ∈ P.edges, Q e → ∀ x ∈ segment ℝ e.1 e.2, x ∉ S) :
    ∃ ρ > 0, ∀ e ∈ P.edges, Q e → ∀ x ∈ segment ℝ e.1 e.2, x ∉ cthickening ρ S := by
  set F : Set R3 := ⋃ e ∈ {e | e ∈ P.edges ∧ Q e}, segment ℝ e.1 e.2 with hF
  have hfin : {e | e ∈ P.edges ∧ Q e}.Finite := P.finite_edges.subset fun e he => he.1
  have hFc : IsClosed F := hfin.isClosed_biUnion fun e _ => isClosed_segment e.1 e.2
  have hd : Disjoint S F := by
    refine Set.disjoint_left.2 fun x hx hx' => ?_
    simp only [hF, mem_iUnion] at hx'
    obtain ⟨e, ⟨he, hQ⟩, hxe⟩ := hx'
    exact h e he hQ x hxe hx
  obtain ⟨ρ, hρ, hdisj⟩ := hd.exists_cthickenings hS hFc
  refine ⟨ρ, hρ, fun e he hQ x hx hx' => Set.disjoint_left.1 hdisj hx' ?_⟩
  refine self_subset_cthickening _ ?_
  simp only [hF, mem_iUnion]
  exact ⟨e, ⟨he, hQ⟩, hx⟩

/-- The increment `s (z - z_p) + cross2 p ·` of a combination of three points. -/
theorem tilt_combination (s : ℝ) (p X Y Z : R3) {a b c : ℝ} (h : a + b + c = 1) :
    s * ((a • X + b • Y + c • Z : R3) 2 - p 2) + cross2 p (a • X + b • Y + c • Z) =
      a * (s * (X 2 - p 2) + cross2 p X) + b * (s * (Y 2 - p 2) + cross2 p Y) +
        c * (s * (Z 2 - p 2) + cross2 p Z) := by
  simp only [cross2, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  linear_combination s * (p 2) * h

/-- A nonnegative combination of two numbers that are not zero vanishes only trivially. -/
theorem eq_zero_and_eq_zero_of_mul_add_mul {a b X Y : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hX : 0 < X)
    (hY : 0 < Y) (h : a * X + b * Y ≤ 0) : a = 0 ∧ b = 0 := by
  have h1 := mul_nonneg ha hX.le
  have h2 := mul_nonneg hb hY.le
  exact ⟨(mul_eq_zero.1 (show a * X = 0 by linarith)).resolve_right hX.ne',
    (mul_eq_zero.1 (show b * Y = 0 by linarith)).resolve_right hY.ne'⟩

/-- The tilt and the signed area at one end of a segment grow linearly along it. -/
theorem exists_tilt_of_mem_segment (s : ℝ) {p X x : R3} (hx : x ∈ segment ℝ p X) : ∃ t : ℝ,
    0 ≤ t ∧ s * (x 2 - p 2) + cross2 p x = t * (s * (X 2 - p 2) + cross2 p X) ∧
      cross2 p x = t * cross2 p X := by
  rw [segment_eq_image_lineMap] at hx
  obtain ⟨t, ht, rfl⟩ := hx
  refine ⟨t, ht.1, ?_, ?_⟩
  · simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  · simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring

variable {i : Fin n}

/-- A point of the edge into a vertex that has passed the half-plane of the vertex is close to
it, for a short sliver. -/
theorem dist_lt_of_mem_segment_of_cross2 {Y B C : R3} {ε d r ρ : ℝ} (hcd : 0 < cross2 Y B)
    (hC : cross2 B C = ε) (hε : 0 ≤ ε) (hd : dist Y C ≤ d) (hr : dist C B ≤ r)
    (hρ : ε / cross2 Y B * d + r < ρ) {y : R3} (hy : y ∈ segment ℝ Y C)
    (hy0 : 0 ≤ cross2 B y) : dist y B < ρ := by
  rw [segment_eq_image_lineMap] at hy
  obtain ⟨t, ht, rfl⟩ := hy
  have h1 : cross2 B (AffineMap.lineMap Y C t) = -((1 - t) * cross2 Y B) + t * ε := by
    rw [← hC]
    simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [h1] at hy0
  have h2 : (1 - t) ≤ ε / cross2 Y B := by
    rw [le_div_iff₀ hcd]
    have := mul_le_of_le_one_left hε ht.2
    linarith
  have h3 : dist (AffineMap.lineMap Y C t) C = (1 - t) * dist Y C := by
    rw [dist_lineMap_right, Real.norm_of_nonneg (sub_nonneg.2 ht.2)]
  have h5 := dist_triangle (AffineMap.lineMap Y C t : R3) C B
  have h6 : (1 - t) * dist Y C ≤ ε / cross2 Y B * d :=
    mul_le_mul h2 hd dist_nonneg (div_nonneg hε hcd.le)
  linarith

/-- A point of the edge out of a vertex that has not passed the half-plane of a point behind it
is close to the vertex, and its tilt has hardly dropped. -/
theorem dist_lt_and_le_of_mem_segment_of_cross2 {B B' C : R3} {ε g ρ s : ℝ} (hg : 0 < g)
    (hCB' : g < cross2 C B') (hs : -(s * (B' 2 - B 2)) < cross2 C B') (hC : cross2 C B = -ε)
    (hε : 0 ≤ ε) (hρ : ε / g * dist B' B < ρ) {v : R3} (hv : v ∈ segment ℝ B B')
    (hv0 : cross2 C v ≤ 0) : dist v B < ρ ∧ -ε ≤ s * (v 2 - B 2) := by
  rw [segment_eq_image_lineMap] at hv
  obtain ⟨t, ht, rfl⟩ := hv
  have h1 : cross2 C (AffineMap.lineMap B B' t) = (1 - t) * cross2 C B + t * cross2 C B' := by
    simp only [cross2, AffineMap.lineMap_apply_module, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    ring
  rw [h1, hC] at hv0
  have h2 : t * cross2 C B' ≤ ε := by
    have := mul_le_of_le_one_left hε (show 1 - t ≤ 1 by linarith [ht.1])
    linarith
  refine ⟨?_, ?_⟩
  · rw [dist_lineMap_left, Real.norm_of_nonneg ht.1, dist_comm B B']
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_right ?_ dist_nonneg) hρ
    rw [le_div_iff₀ hg]
    exact (mul_le_mul_of_nonneg_left hCB'.le ht.1).trans h2
  · rw [lineMap_height]
    have := mul_le_mul_of_nonneg_left hs.le ht.1
    linarith

/-- The signed areas and the tilts of the vertices of a sliver. -/
theorem sliver_values {B C M D u : R3} {δ η : ℝ} (hC : ∀ k, C k = B k - δ * u k)
    (hM : ∀ k, M k = B k - δ / 2 * u k) (hD0 : D 0 = -η * M 0) (hD1 : D 1 = -η * M 1)
    (hD2 : D 2 = M 2) (s : ℝ) :
    cross2 C D = -(η * (δ * cross2 B u) / 2) ∧ cross2 D B = -(η * (δ * cross2 B u) / 2) ∧
      s * (D 2 - C 2) + cross2 C D = δ / 2 * (s * u 2 - η * cross2 B u) ∧
      s * (D 2 - B 2) + cross2 B D = -(δ / 2 * (s * u 2 - η * cross2 B u)) := by
  simp only [cross2, hD0, hD1, hD2, hM, hC]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The axis pierces the tooth of a sliver at the height of its middle. -/
theorem sliver_axisPt {B C M D u : R3} {δ η : ℝ} (hη : 0 < η) (hC : ∀ k, C k = B k - δ * u k)
    (hM : ∀ k, M k = B k - δ / 2 * u k) (hD0 : D 0 = -η * M 0) (hD1 : D 1 = -η * M 1)
    (hD2 : D 2 = M 2) :
    axisPt (M 2) = C + (η / (2 * (1 + η))) • (B - C) + (1 / (1 + η)) • (D - C) := by
  have hη1 : (0 : ℝ) < 1 + η := by linarith
  refine ext3 ?_ ?_ ?_
  · simp [hC, hD0, hM]; field_simp; ring
  · simp [hC, hD1, hM]; field_simp; ring
  · simp [hC, hD2, hM]; field_simp; ring

/-- The free triangle of a short move at a vertex. -/
theorem sliver_move_free {Y B B' C : R3} {s ρ : ℝ} (hpos : P.Positive) (hcd : 0 < cross2 Y B)
    (hYC : 0 < cross2 Y C) (hBY : s * (Y 2 - B 2) + cross2 B Y < 0)
    (hBC : s * (C 2 - B 2) + cross2 B C < 0) (hBB' : 0 < s * (B' 2 - B 2) + cross2 B B')
    (hS : ∀ e ∈ P.edges, e ≠ (Y, B) ∧ e ≠ (B, B') ∧ e.2 ≠ Y →
      ∀ x ∈ segment ℝ e.1 e.2, x ∉ cthickening ρ (segment ℝ Y B))
    (hC : dist C B ≤ ρ) : ∀ x ∈ triangle Y B C, x ∈ P.carrier → x ∈ segment ℝ Y B := by
  rintro x ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ ⟨e, he, hxe⟩
  by_cases heYB : e = (Y, B)
  · subst heYB
    exact hxe
  by_cases heBB' : e = (B, B')
  · subst heBB'
    obtain ⟨t, ht, h1, -⟩ := exists_tilt_of_mem_segment s hxe
    rw [tilt_combination s B Y B C hsum, cross2_self] at h1
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_mul_add_mul ha hc (neg_pos.2 hBY)
      (neg_pos.2 hBC) (by nlinarith [mul_nonneg ht hBB'.le])
    obtain rfl : b = 1 := by linarith
    simpa using right_mem_segment ℝ Y B
  by_cases he2 : e.2 = Y
  · have he' : 0 < cross2 e.1 Y := he2 ▸ hpos e he
    rw [he2, segment_symm] at hxe
    obtain ⟨t, ht, -, h1⟩ := exists_tilt_of_mem_segment s hxe
    have h2 : cross2 Y (a • Y + b • B + c • C) = b * cross2 Y B + c * cross2 Y C := by
      simp [cross2]; ring
    rw [h2, cross2_antisymm e.1 Y] at h1
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_mul_add_mul hb hc hcd hYC
      (by nlinarith [mul_nonneg ht he'.le])
    obtain rfl : a = 1 := by linarith
    simpa using left_mem_segment ℝ Y B
  refine absurd (Braid.combination_mem_of_convex ((convex_segment Y B).cthickening ρ)
    (self_subset_cthickening _ (left_mem_segment ℝ Y B))
    (self_subset_cthickening _ (right_mem_segment ℝ Y B))
    (mem_cthickening_of_dist_le C B ρ _ (right_mem_segment ℝ Y B) hC) ha hb hc hsum)
    (hS e he ⟨heYB, heBB', he2⟩ _ hxe)

/-- The free triangle of the tooth of a short sliver. -/
theorem sliver_tooth_free {Y B B' C D : R3} {l : List R3} {s : ℝ} {K : Set R3} (hP : P.Embedded)
    (hrot : (P i).IsRotated (Y :: B :: l)) (hK : Convex ℝ K) (hCK : C ∈ K) (hBK : B ∈ K)
    (hDK : D ∈ K)
    (hKfree : ∀ e ∈ P.edges, ∀ x ∈ segment ℝ e.1 e.2, x ∈ K → e = (Y, B) ∨ e = (B, B'))
    (hCY : s * (Y 2 - C 2) + cross2 C Y < 0) (hCB : 0 < s * (B 2 - C 2) + cross2 C B)
    (hCD : 0 < s * (D 2 - C 2) + cross2 C D) (hBC : s * (C 2 - B 2) + cross2 B C < 0)
    (hBD : s * (D 2 - B 2) + cross2 B D < 0) (hBB' : 0 < s * (B' 2 - B 2) + cross2 B B') :
    ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (Y :: C :: B :: l)) →
      x ∈ segment ℝ C B := by
  rintro x ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ ⟨e, he, hxe⟩
  rcases (mem_edges_insert hP hrot C).1 he with rfl | rfl | ⟨he, hne⟩
  · rw [segment_symm] at hxe
    obtain ⟨t, ht, h1, -⟩ := exists_tilt_of_mem_segment s hxe
    rw [tilt_combination s C C B D hsum, cross2_self] at h1
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_mul_add_mul hb hc hCB hCD
      (by nlinarith [mul_nonneg ht (neg_pos.2 hCY).le])
    obtain rfl : a = 1 := by linarith
    simpa using left_mem_segment ℝ C B
  · exact hxe
  · have hxK : a • C + b • B + c • D ∈ K :=
      Braid.combination_mem_of_convex hK hCK hBK hDK ha hb hc hsum
    obtain rfl := (hKfree e he _ hxe hxK).resolve_left hne
    obtain ⟨t, ht, h1, -⟩ := exists_tilt_of_mem_segment s hxe
    rw [tilt_combination s B C B D hsum, cross2_self] at h1
    obtain ⟨rfl, rfl⟩ := eq_zero_and_eq_zero_of_mul_add_mul ha hc (neg_pos.2 hBC)
      (neg_pos.2 hBD) (by nlinarith [mul_nonneg ht hBB'.le])
    obtain rfl : b = 1 := by linarith
    simpa using right_mem_segment ℝ C B

/-- Two free triangles give a stabilisation of the right form. -/
theorem sliver_isRightStab {Y B C D : R3} {l : List R3} (hP : P.Embedded) (hpos : P.Positive)
    (hrot : (P i).IsRotated (Y :: B :: l)) (hne_line : ∀ t : ℝ, C ≠ Y + t • (B - Y))
    (hfree : ∀ x ∈ triangle Y B C, x ∈ P.carrier → x ∈ segment ℝ Y B)
    (hfree' : ∀ x ∈ triangle C B D, x ∈ carrier (Function.update P i (Y :: C :: B :: l)) →
      x ∈ segment ℝ C B)
    (hcd : 0 < cross2 Y B) (hYC : 0 < cross2 Y C) (hCBneg : cross2 C B < 0)
    (hCD : 0 < cross2 C D) (hDB : 0 < cross2 D B) :
    IsRightStab P (Function.update P i (Y :: C :: D :: B :: l)) i Y B C D l := by
  have hP₁ : Embedded (Function.update P i (Y :: C :: B :: l)) :=
    hP.insert_of_triangle hrot hne_line hfree
  have hP₂ : Embedded (Function.update P i (Y :: C :: D :: B :: l)) := by
    have hrot₁ : (Function.update P i (Y :: C :: B :: l) i).IsRotated (C :: B :: (l ++ [Y])) := by
      rw [Function.update_self]
      simpa using (List.isRotated_concat Y (C :: B :: l)).symm
    have h1 := hP₁.insert_of_triangle hrot₁ (ne_line_of_cross2 hCBneg.le hCD hDB) hfree'
    rw [Function.update_idem] at h1
    refine h1.of_isRotated fun j => ?_
    by_cases hj : j = i
    · subst hj
      rw [Function.update_self, Function.update_self]
      simpa using List.isRotated_concat Y (C :: D :: B :: l)
    · rw [Function.update_of_ne hj, Function.update_of_ne hj]
  have hpos₂ : Positive (Function.update P i (Y :: C :: D :: B :: l)) := by
    intro e he
    rcases (mem_edges_stab_right hP hrot hne_line hfree).1 he with rfl | rfl | rfl | ⟨he, -⟩
    exacts [hYC, hCD, hDB, hpos e he]
  exact
    ⟨hP, hpos, hP₂, hpos₂, hrot, hcd, hne_line, hfree, hP₁, hYC, hCBneg, hCD, hDB, hfree',
      fun _ => List.IsRotated.refl _⟩

/-- The order of the slopes in the window of a sliver. -/
theorem sliver_order {s δ c su σ κ a b : ℝ} (hδ : 0 < δ) (hsu : 0 < su)
    (hκ : κ = -2 * c / su - 1) (hσ : 0 < σ) (hσκ : κ < σ) (ha : a ≤ -(δ * su / 2))
    (hb : δ * su / 2 + δ * c ≤ b) (hs : s = 1 ∨ s = -1) {y v : ℝ} (hy : s * y = a)
    (hv : s * v = b) : (s = 1 → y * σ < v) ∧ (s = -1 → v < y * σ) := by
  rw [hκ, sub_lt_iff_lt_add, div_lt_iff₀ hsu] at hσκ
  have h1 : a * σ < b := by
    have h2 := mul_le_mul_of_nonneg_right ha hσ.le
    have h3 := mul_lt_mul_of_pos_left hσκ hδ
    linarith
  rw [← hy, ← hv] at h1
  constructor <;> intro h <;> subst h <;> linarith

variable {Y B B' u : R3} {l : List R3}

/-- **A sliver at a clear vertex is a stabilisation of the sign `s`.**  Let `Y B B'` be consecutive
vertices of a positive embedded link, the two edges rising in the tilt `s`, `Y` below `B` in this
tilt, `B` clear and `u` a clockwise direction at `B` that rises in the tilt.  For small `δ`
and then small `η` the sliver before `B` is a stabilisation of the right form, and the exponent
sum changes by `s` when `s` is `1` or `-1`. -/
theorem eventually_sliver (hP : P.Embedded) (hpos : P.Positive)
    (hrot : (P i).IsRotated (Y :: B :: l)) (hBB' : (B, B') ∈ P.edges) {s : ℝ}
    (hu : cross2 B u < 0) (hu' : 0 < s * u 2 + cross2 B u) (hup : 0 < s * (B 2 - Y 2))
    (hYB : 0 < s * (B 2 - Y 2) + cross2 Y B) (hBB'J : 0 < s * (B' 2 - B 2) + cross2 B B')
    (hclear : P.Clear B) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), ∀ᶠ η in 𝓝[>] (0 : ℝ),
      IsRightStab P
          (Function.update P i
            (Y :: (B - δ • u) :: apexAt η (B - (δ / 2) • u) :: B :: l))
          i Y B (B - δ • u) (apexAt η (B - (δ / 2) • u)) l ∧
        ∀ x y : Σ N, Braid.BraidGroup N, Braid.Braids P x →
          Braid.Braids (Function.update P i
            (Y :: (B - δ • u) :: apexAt η (B - (δ / 2) • u) :: B :: l)) y →
          (s = 1 → Multiplicative.toAdd (Braid.BraidGroup.exponentSum y.1 y.2) =
            Multiplicative.toAdd (Braid.BraidGroup.exponentSum x.1 x.2) + 1) ∧
          (s = -1 → Multiplicative.toAdd (Braid.BraidGroup.exponentSum y.1 y.2) =
            Multiplicative.toAdd (Braid.BraidGroup.exponentSum x.1 x.2) - 1) := by
  have hYBe : (Y, B) ∈ P.edges := mem_edges_of_isRotated hrot
  have hcd : 0 < cross2 Y B := hpos (Y, B) hYBe
  have hcd' : 0 < cross2 B B' := hpos (B, B') hBB'
  have hsu : 0 < s * u 2 := by linarith
  have hBP : B ∈ P i := hrot.mem_iff.2 (by simp)
  -- the edges other than the two at `B` avoid a neighbourhood of the needle
  obtain ⟨ρ₁, hρ₁, hN⟩ := exists_pos_cthickening_avoid (P := P) (S := needle B)
    (Q := fun e => e ≠ (Y, B) ∧ e ≠ (B, B'))
    (by rw [needle, segment_eq_image_lineMap]
        exact isCompact_Icc.image (AffineMap.lineMap_continuous))
    (fun e he hne x hx hxS => by
      obtain rfl := hclear x hxS ⟨e, he, hx⟩
      rcases hP.eq_of_mem_segment hBP he hx with h | h
      · exact hne.2 (hP.edge_eq_of_fst hBB' he h.symm)
      · exact hne.1 (hP.edge_eq_of_snd hYBe he h.symm))
  -- the edges away from `Y B` avoid a neighbourhood of it
  obtain ⟨ρ₂, hρ₂, hS⟩ := exists_pos_cthickening_avoid (P := P) (S := segment ℝ Y B)
    (Q := fun e => e ≠ (Y, B) ∧ e ≠ (B, B') ∧ e.2 ≠ Y)
    (by rw [segment_eq_image_lineMap]
        exact isCompact_Icc.image (AffineMap.lineMap_continuous))
    (fun e he hne x hx hxS => by
      rcases hP.disjoint_or_consecutive he hYBe hne.1 with h | h | h
      · exact hne.2.1 (hP.edge_eq_of_fst hBB' he h.symm)
      · exact hne.2.2 h
      · exact h x hx hxS)
  -- near `B` two points in one half-plane have nearly the same distance from the axis
  have hB0 : 0 < B 0 * B 0 + B 1 * B 1 := by
    by_contra hcon
    have h0 : B 0 = 0 := by nlinarith [mul_self_nonneg (B 0), mul_self_nonneg (B 1)]
    have h1 : B 1 = 0 := by nlinarith [mul_self_nonneg (B 0), mul_self_nonneg (B 1)]
    rw [cross2, h0, h1] at hu
    simp at hu
  obtain ⟨κ, hκ⟩ : ∃ κ, κ = -2 * cross2 B u / (s * u 2) - 1 := ⟨_, rfl⟩
  have hκ1 : κ < 1 := by
    rw [hκ, sub_lt_iff_lt_add, div_lt_iff₀ hsu]
    linarith
  obtain ⟨ρ₃, hρ₃, hnear⟩ : ∃ ρ > 0, ∀ y v : R3, dist y B < ρ → dist v B < ρ →
      0 < y 0 * B 0 + y 1 * B 1 ∧ κ * (y 0 * B 0 + y 1 * B 1) < v 0 * B 0 + v 1 * B 1 := by
    have h1 : Continuous fun p : R3 × R3 => p.1 0 * B 0 + p.1 1 * B 1 := by fun_prop
    have h2 : Continuous fun p : R3 × R3 =>
        p.2 0 * B 0 + p.2 1 * B 1 - κ * (p.1 0 * B 0 + p.1 1 * B 1) := by fun_prop
    obtain ⟨ρ, hρ, h3⟩ := Metric.eventually_nhds_iff.1
      (((h1.tendsto (B, B)).eventually_const_lt hB0).and
        ((h2.tendsto (B, B)).eventually_const_lt (u := 0) (by nlinarith)))
    refine ⟨ρ, hρ, fun y v hy hv => ?_⟩
    obtain ⟨h4, h5⟩ := @h3 (y, v) (by rw [Prod.dist_eq]; exact max_lt hy hv)
    exact ⟨h4, by linarith⟩
  obtain ⟨ρ, hρdef⟩ : ∃ ρ, ρ = min ρ₁ (min ρ₂ ρ₃) := ⟨_, rfl⟩
  have hρ : 0 < ρ := hρdef ▸ lt_min hρ₁ (lt_min hρ₂ hρ₃)
  -- the conditions on `δ`
  have e0 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < δ := self_mem_nhdsWithin
  have e1 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), 0 < cross2 Y (B - δ • u) := by
    have hc : Continuous fun δ : ℝ => cross2 Y (B - δ • u) := by unfold cross2; fun_prop
    exact nhdsWithin_le_nhds ((hc.tendsto 0).eventually_const_lt (by simpa using hcd))
  have e2 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), cross2 B B' / 2 < cross2 (B - δ • u) B' ∧
      -(s * (B' 2 - B 2)) < cross2 (B - δ • u) B' := by
    have hc : Continuous fun δ : ℝ => cross2 (B - δ • u) B' := by unfold cross2; fun_prop
    exact nhdsWithin_le_nhds (((hc.tendsto 0).eventually_const_lt
      (by simpa using half_lt_self hcd')).and
      ((hc.tendsto 0).eventually_const_lt (by simp; linarith)))
  have e3 : ∀ᶠ δ in 𝓝[>] (0 : ℝ), s * (Y 2 - (B - δ • u : R3) 2) + cross2 (B - δ • u) Y < 0 ∧
      0 < s * ((B - δ • u : R3) 2 - Y 2) := by
    have hc : Continuous fun δ : ℝ =>
        s * (Y 2 - (B - δ • u : R3) 2) + cross2 (B - δ • u) Y := by unfold cross2; fun_prop
    have hc' : Continuous fun δ : ℝ => s * ((B - δ • u : R3) 2 - Y 2) := by fun_prop
    exact nhdsWithin_le_nhds (((hc.tendsto 0).eventually_lt_const
      (by simp [cross2_antisymm Y B]; linarith)).and
      ((hc'.tendsto 0).eventually_const_lt (by simpa using hup)))
  have e4 : ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      -(δ * cross2 B u) / cross2 Y B * (dist Y B + δ * ‖u‖) + δ * ‖u‖ < ρ ∧
      -(δ * cross2 B u) / (cross2 B B' / 2) * dist B' B < ρ ∧
      δ * |u 2| < ρ := by
    have hc : Continuous fun δ : ℝ =>
        -(δ * cross2 B u) / cross2 Y B * (dist Y B + δ * ‖u‖) + δ * ‖u‖ := by fun_prop
    have hc' : Continuous fun δ : ℝ =>
        -(δ * cross2 B u) / (cross2 B B' / 2) * dist B' B := by fun_prop
    have hc'' : Continuous fun δ : ℝ => δ * |u 2| := by fun_prop
    exact nhdsWithin_le_nhds (((hc.tendsto 0).eventually_lt_const (by simpa using hρ)).and
      (((hc'.tendsto 0).eventually_lt_const (by simpa using hρ)).and
        ((hc''.tendsto 0).eventually_lt_const (by simpa using hρ))))
  filter_upwards [e0, e1, e2, e3, e4] with δ hδ hYC ⟨hCB'2, hCB'z⟩ ⟨hCY, hCz⟩ ⟨hd1, hd2, hd3⟩
  obtain ⟨C, hC⟩ : ∃ C : R3, C = B - δ • u := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M : R3, M = B - (δ / 2) • u := ⟨_, rfl⟩
  rw [← hC] at hYC hCB'2 hCB'z hCY hCz
  rw [← hC, ← hM]
  have hCc : ∀ k, C k = B k - δ * u k := fun k => by rw [hC]; simp
  have hMc : ∀ k, M k = B k - δ / 2 * u k := fun k => by rw [hM]; simp
  have hδc : δ * cross2 B u < 0 := mul_neg_of_pos_of_neg hδ hu
  have hCB : cross2 C B = δ * cross2 B u := by simp only [cross2, hCc]; ring
  have hCBd : dist C B = δ * ‖u‖ := by
    rw [hC, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_of_nonneg hδ.le]
  have hε : 0 ≤ -(δ * cross2 B u) := (neg_pos.2 hδc).le
  have hCρ : dist C B < ρ := by
    rw [hCBd]
    have h1 := mul_nonneg (div_nonneg hε hcd.le)
      (add_nonneg (dist_nonneg (x := Y) (y := B)) (mul_nonneg hδ.le (norm_nonneg u)))
    linarith
  have hρ₁le : ρ ≤ ρ₁ := hρdef ▸ min_le_left _ _
  have hρ₂le : ρ ≤ ρ₂ := hρdef ▸ (min_le_right _ _).trans (min_le_left _ _)
  have hρ₃le : ρ ≤ ρ₃ := hρdef ▸ (min_le_right _ _).trans (min_le_right _ _)
  -- the points of the two edges in the window are near `B`
  have hyB : ∀ y ∈ segment ℝ Y C, 0 ≤ cross2 B y → dist y B < ρ :=
    fun y hy hy0 => dist_lt_of_mem_segment_of_cross2 hcd
      ((cross2_antisymm C B).trans (congrArg Neg.neg hCB)) hε
      ((dist_triangle Y B C).trans (by rw [dist_comm B C, hCBd])) hCBd.le hd1 hy hy0
  have hvB : ∀ v ∈ segment ℝ B B', cross2 C v ≤ 0 →
      dist v B < ρ ∧ -(-(δ * cross2 B u)) ≤ s * (v 2 - B 2) := fun v hv hv0 =>
    dist_lt_and_le_of_mem_segment_of_cross2 (half_pos hcd') hCB'2 hCB'z (hCB.trans (neg_neg _).symm)
      hε hd2 hv hv0
  -- the conditions on `η`
  have f0 : ∀ᶠ η in 𝓝[>] (0 : ℝ), 0 < η := self_mem_nhdsWithin
  have f1 : ∀ᶠ η in 𝓝[>] (0 : ℝ), dist (apexAt η M) (axisPt (B 2)) < ρ := by
    have hc : Continuous fun η : ℝ => dist (apexAt η M) (axisPt (B 2)) := by
      unfold apexAt
      fun_prop
    refine nhdsWithin_le_nhds ((hc.tendsto 0).eventually_lt_const ?_)
    have h : dist (axisPt (M 2)) (axisPt (B 2)) = |M 2 - B 2| := by
      rw [EuclideanSpace.dist_eq]
      simp [Fin.sum_univ_three, Real.dist_eq, Real.sqrt_sq_eq_abs]
    simp only [apexAt, zero_smul, add_zero]
    rw [h, hMc]
    rw [show B 2 - δ / 2 * u 2 - B 2 = -(δ / 2) * u 2 by ring, abs_mul, abs_neg,
      abs_of_pos (half_pos hδ)]
    linarith only [hd3, mul_nonneg hδ.le (abs_nonneg (u 2))]
  filter_upwards [f0, f1] with η hη hDρ
  obtain ⟨D, hD⟩ : ∃ D : R3, D = apexAt η M := ⟨_, rfl⟩
  rw [← hD] at hDρ ⊢
  have hD0 : D 0 = -η * M 0 := by rw [hD]; simp
  have hD1 : D 1 = -η * M 1 := by rw [hD]; simp
  have hD2 : D 2 = M 2 := by rw [hD]; simp
  obtain ⟨v1, v2, v3, v4⟩ := sliver_values hCc hMc hD0 hD1 hD2 s
  have hηc : η * (δ * cross2 B u) < 0 := mul_neg_of_pos_of_neg hη hδc
  have hCD : 0 < cross2 C D := by linarith only [v1, hηc]
  have hDB : 0 < cross2 D B := by linarith only [v2, hηc]
  have hCBneg : cross2 C B < 0 := hCB ▸ hδc
  -- the tilts
  have jCB : 0 < s * (B 2 - C 2) + cross2 C B := by
    rw [hCB, hCc]
    linarith only [mul_pos hδ hu']
  have jBC : s * (C 2 - B 2) + cross2 B C < 0 := by
    rw [cross2_antisymm C B]
    linarith only [jCB]
  have hin : 0 < δ / 2 * (s * u 2 - η * cross2 B u) :=
    mul_pos (half_pos hδ) (by linarith only [hsu, mul_neg_of_pos_of_neg hη hu])
  have jCD : 0 < s * (D 2 - C 2) + cross2 C D := v3 ▸ hin
  have jBD : s * (D 2 - B 2) + cross2 B D < 0 := by linarith only [v4, hin]
  have jBY : s * (Y 2 - B 2) + cross2 B Y < 0 := by
    rw [cross2_antisymm Y B]
    linarith only [hYB]
  have hne_line : ∀ t : ℝ, C ≠ Y + t • (B - Y) := by
    intro t heq
    have h1 : cross2 B C = (t - 1) * cross2 Y B := by rw [heq]; simp [cross2]; ring
    have h2 : s * (C 2 - B 2) = (t - 1) * (s * (B 2 - Y 2)) := by rw [heq]; simp; ring
    rw [cross2_antisymm C B, hCB] at h1
    rw [hCc] at h2
    have h3 : 0 < t - 1 := by
      by_contra hcon
      linarith only [h1, hδc, mul_nonpos_of_nonpos_of_nonneg (not_lt.1 hcon) hcd.le]
    linarith only [h2, mul_pos h3 hup, mul_pos hδ hsu]
  have hfree : ∀ x ∈ triangle Y B C, x ∈ P.carrier → x ∈ segment ℝ Y B :=
    sliver_move_free hpos hcd hYC jBY jBC hBB'J hS (hCρ.le.trans hρ₂le)
  -- the neighbourhood of the needle
  obtain ⟨K, hKdef⟩ : ∃ K, K = cthickening ρ (needle B) := ⟨_, rfl⟩
  have hKconv : Convex ℝ K := hKdef ▸ (convex_segment B (axisPt (B 2))).cthickening ρ
  have hBK : ∀ y, dist y B < ρ → y ∈ K := fun y hy => hKdef ▸
    mem_cthickening_of_dist_le y B ρ _ (left_mem_segment ℝ _ _) hy.le
  have haxK : ∀ y, dist y (axisPt (B 2)) < ρ → y ∈ K := fun y hy => hKdef ▸
    mem_cthickening_of_dist_le y (axisPt (B 2)) ρ _ (right_mem_segment ℝ _ _) hy.le
  have hKfree : ∀ e ∈ P.edges, ∀ x ∈ segment ℝ e.1 e.2, x ∈ K → e = (Y, B) ∨ e = (B, B') := by
    intro e he x hx hxK
    by_contra hcon
    push Not at hcon
    rw [hKdef] at hxK
    exact hN e he hcon x hx (cthickening_mono hρ₁le _ hxK)
  have hfree' := sliver_tooth_free hP hrot hKconv (hBK C hCρ) (hBK B (by simpa using hρ))
    (haxK D hDρ) hKfree hCY jCB jCD jBC jBD hBB'J
  have hstab := sliver_isRightStab hP hpos hrot hne_line hfree hfree' hcd hYC hCBneg hCD hDB
  refine ⟨hstab, fun x y hx hy => ?_⟩
  -- the order seen from the point of the axis
  have hη1 : (0 : ℝ) < 1 + η := by linarith
  have hQ := sliver_axisPt hη hCc hMc hD0 hD1 hD2
  have hqK : axisPt (M 2) ∈ K := by
    refine haxK _ ?_
    rw [EuclideanSpace.dist_eq]
    simp only [Fin.sum_univ_three]
    simp [Real.sqrt_sq_eq_abs, hMc, abs_mul, abs_of_pos hδ, abs_div]
    linarith only [hd3, mul_nonneg hδ.le (abs_nonneg (u 2))]
  have key := Braid.toAdd_exponentSum_of_isRightStab hstab hBB'
    (lt_trans (half_pos hcd') hCB'2) (q := M 2) (β := η / (2 * (1 + η))) (γ := 1 / (1 + η))
    (by positivity) (by positivity)
    (by rw [div_add_div _ _ (by positivity) hη1.ne', div_lt_one (by positivity)]
        linarith only [mul_pos hη hη1])
    hQ hKconv hqK (fun y hy hy0 => hBK y (hyB y hy hy0))
    (fun v hv hv0 => hBK v (hvB v hv hv0).1)
    (fun z hz hzK => by
      obtain ⟨e, he, hze⟩ := hz
      rcases hKfree e he z hze hzK with rfl | rfl
      · exact Or.inl hze
      · exact Or.inr hze) hx hy
  have horder : ∀ y ∈ segment ℝ Y C, ∀ v ∈ segment ℝ B B', ∀ σ : ℝ, 0 < σ → 0 ≤ cross2 B y →
      cross2 C v ≤ 0 → v 0 = σ * y 0 → v 1 = σ * y 1 → s = 1 ∨ s = -1 →
      (s = 1 → (y 2 - M 2) * σ < v 2 - M 2) ∧ (s = -1 → v 2 - M 2 < (y 2 - M 2) * σ) := by
    intro y hy v hv σ hσ hy0 hv0 h0 h1 hs
    obtain ⟨hvρ, hvz⟩ := hvB v hv hv0
    obtain ⟨hy1, hy2⟩ := hnear y v ((hyB y hy hy0).trans_le hρ₃le) (hvρ.trans_le hρ₃le)
    have h2 : v 0 * B 0 + v 1 * B 1 = σ * (y 0 * B 0 + y 1 * B 1) := by rw [h0, h1]; ring
    rw [h2] at hy2
    refine sliver_order hδ hsu hκ hσ (lt_of_mul_lt_mul_right hy2 hy1.le) ?_ ?_ hs rfl rfl
    · rw [segment_eq_image_lineMap] at hy
      obtain ⟨t, ht, rfl⟩ := hy
      have h3 := mul_nonneg (sub_nonneg.2 ht.2) hCz.le
      rw [lineMap_height, hMc]
      rw [hCc] at h3 ⊢
      linarith only [h3]
    · rw [hMc]
      linarith only [hvz]
  refine ⟨fun hs => key.1 fun y hy v hv σ hσ hy0 hv0 h0 h1 =>
      (horder y hy v hv σ hσ hy0 hv0 h0 h1 (Or.inl hs)).1 hs,
    fun hs => key.2 fun y hy v hv σ hσ hy0 hv0 h0 h1 =>
      (horder y hy v hv σ hσ hy0 hv0 h0 h1 (Or.inr hs)).2 hs⟩

end PolyLink
