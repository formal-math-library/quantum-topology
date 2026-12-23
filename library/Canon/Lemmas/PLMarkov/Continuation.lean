/-
Markov's theorem for polygonal links: continuation of sawteeth.
-/
import Canon.Lemmas.PLMarkov.Family
import Canon.Lemmas.PLMarkov.Sawtooth

/-!
# Continuation of sawteeth

A sawtooth on a negative edge of an embedded polygonal link stays a sawtooth when the link moves
a little: the apexes stay where they are (or move continuously) and the base points keep their
parameters on the moved edge.  Consequently the class of a link with respect to a Markov
relation is locally constant in continuous families of links.

The tool is a translation of the conditions of a sawtooth into embeddedness, which is an open
condition: the triangles of the teeth meet the link only in points of their bases, and each
other only in points of both bases, if and only if all the links in which every apex is
retracted, by an amount of its own, towards the midpoint of the base of its tooth are embedded.

## Main results

* `PolyLink.IsSawtooth.embedded_sawRetr`, `PolyLink.isSawtooth_of_embedded_sawRetr`: a row of
  teeth is a sawtooth if and only if the links with retracted apexes are embedded.
* `PolyLink.IsSawtooth.eventually`, `PolyLink.IsSawtooth.eventually_const`: sawteeth continue in
  continuous families.
* `PolyLink.SawStep.eventually`, `PolyLink.eventually_reflTransGen_sawStep`: sawtooth steps and
  chains of them continue in continuous families.
* `PolyLink.Class.eventually`: the class of a link is locally constant in continuous families.
-/

open Set Filter Topology

namespace PolyLink

variable {n : ℕ}

/-! ### Vertices put into an edge in the middle of a vertex list -/

section InPlace

variable {P : PolyLink n} {i : Fin n} {pre post : List R3} {a b : R3}

/-- A vertex list is a rotation of itself. -/
private theorem isRotated_of_eq {L : List R3} (h : P i = L) : (P i).IsRotated L :=
  h ▸ List.IsRotated.refl _

/-- Two consecutive entries of a vertex list span an edge. -/
private theorem mem_edges_of_eq_append (h : P i = pre ++ a :: b :: post) : (a, b) ∈ P.edges :=
  mem_edges_of_isRotated (isRotated_mid (isRotated_of_eq h))

/-- In a triangle move on an edge in the middle of a vertex list, with apex `C`, slide the new
vertex along the segment from an interior point `M` of the edge to `C`: all links on the way are
embedded. -/
private theorem Embedded.insert_mid_lineMap (hP : P.Embedded) (h : P i = pre ++ a :: b :: post)
    {C M : R3} (hC : ∀ t : ℝ, C ≠ a + t • (b - a))
    (hT : ∀ x ∈ triangle a b C, x ∈ P.carrier → x ∈ segment ℝ a b)
    (hM : M ∈ openSegment ℝ a b) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    Embedded (Function.update P i (pre ++ a :: AffineMap.lineMap M C u :: b :: post)) :=
  (rot_update_mid P i a (AffineMap.lineMap M C u) b pre post).embedded
    (hP.insert_lineMap (isRotated_mid (isRotated_of_eq h)) hC hT hM hu)

end InPlace

/-! ### A path in place of an edge -/

section Path

variable {P : PolyLink n} {i : Fin n} {pre l : List R3} {X B : R3}

/-- The edges of a cyclic vertex list in which a path from `X` to `B` takes the place of the
edge `X B`: the edges of the path, and the edges from `B` onwards back to `X`. -/
private theorem edgeList_path (X B : R3) (path l : List R3) :
    edgeList (X :: (path ++ B :: l)) =
      (X :: path).zip (path ++ [B]) ++ (B :: l).zip (l ++ [X]) := by
  unfold edgeList
  rw [List.rotate_cons_succ, List.rotate_zero]
  have h1 : X :: (path ++ B :: l) = (X :: path) ++ (B :: l) := by simp
  have h2 : path ++ B :: l ++ [X] = (path ++ [B]) ++ (l ++ [X]) := by simp
  rw [h2, h1, List.zip_append (by simp)]

/-- When a path takes the place of an edge `X B`, the other edges stay. -/
private theorem mem_edges_path_of_mem (h : P i = pre ++ X :: B :: l) (path : List R3) {e : R3 × R3}
    (he : e ∈ P.edges) (hne : e ≠ (X, B)) :
    e ∈ edges (Function.update P i (pre ++ X :: (path ++ B :: l))) := by
  rw [← (rot_update P i (List.isRotated_append (l := X :: (path ++ B :: l))
    (l' := pre))).edges_eq]
  obtain ⟨j, hj⟩ := he
  by_cases hji : j = i
  · subst hji
    refine ⟨j, ?_⟩
    rw [Function.update_self]
    have h1 : e ∈ edgeList (X :: B :: (l ++ pre)) :=
      (mem_edgeList_of_isRotated (isRotated_mid (isRotated_of_eq h))).1 hj
    have h2 : (X :: (path ++ B :: l)) ++ pre = X :: (path ++ B :: (l ++ pre)) := by simp
    rw [h2, edgeList_path]
    have h3 := edgeList_path X B [] (l ++ pre)
    simp only [List.nil_append] at h3
    rw [h3] at h1
    rcases List.mem_append.1 h1 with h4 | h4
    · simp only [List.zip_cons_cons, List.zip_nil_right, List.mem_singleton] at h4
      exact absurd h4 hne
    · exact List.mem_append_right _ h4
  · exact ⟨j, by rwa [Function.update_of_ne hji]⟩

/-- When a path takes the place of an edge of a link and the result is embedded, the vertices of
the path are not vertices of the link. -/
private theorem notMem_of_embedded_path (h : P i = pre ++ X :: B :: l) {path : List R3}
    (hR : Embedded (Function.update P i (pre ++ X :: (path ++ B :: l)))) {q : R3}
    (hq : q ∈ path) (j : Fin n) : q ∉ P j := by
  intro hj
  by_cases hji : j = i
  · subst hji
    have hnd := hR.nodup j
    rw [Function.update_self] at hnd
    rw [h] at hj
    classical
    have hc := List.nodup_iff_count_le_one.1 hnd q
    have h1 : 0 < List.count q path := List.count_pos_iff.2 hq
    have h2 : 0 < List.count q (pre ++ X :: B :: l) := List.count_pos_iff.2 hj
    simp only [List.count_append, List.count_cons] at hc h2
    omega
  · have h1 := hR.disjoint i j (Ne.symm hji) q (by rw [Function.update_self]; simp [hq])
    rw [Function.update_of_ne hji] at h1
    exact h1 hj

/-- Let a path take the place of the edge `X B` of a link, with an embedded result.  A point of
the link on an edge of the result that has an end point on the path lies on the old edge `X B`,
or it is an end point of that edge which is not on the path. -/
private theorem mem_segment_of_mem_carrier_path (h : P i = pre ++ X :: B :: l) {path : List R3}
    (hR : Embedded (Function.update P i (pre ++ X :: (path ++ B :: l)))) {e₁ : R3 × R3}
    (he₁ : e₁ ∈ edges (Function.update P i (pre ++ X :: (path ++ B :: l))))
    (hpath : e₁.1 ∈ path ∨ e₁.2 ∈ path) {x : R3} (hx : x ∈ segment ℝ e₁.1 e₁.2)
    (hxP : x ∈ P.carrier) :
    x ∈ segment ℝ X B ∨ (x = e₁.1 ∧ e₁.1 ∉ path) ∨ (x = e₁.2 ∧ e₁.2 ∉ path) := by
  obtain ⟨e₀, he₀, hx₀⟩ := hxP
  by_cases h0 : e₀ = (X, B)
  · subst h0
    exact Or.inl hx₀
  · have he₀' := mem_edges_path_of_mem h path he₀ h0
    obtain ⟨j, hj⟩ := he₀
    have hv1 : ∀ q ∈ path, e₀.1 ≠ q := fun q hq h1 =>
      notMem_of_embedded_path h hR hq j (h1 ▸ fst_mem_of_mem_edgeList hj)
    have hv2 : ∀ q ∈ path, e₀.2 ≠ q := fun q hq h1 =>
      notMem_of_embedded_path h hR hq j (h1 ▸ snd_mem_of_mem_edgeList hj)
    have hne : e₁ ≠ e₀ := by
      rintro rfl
      rcases hpath with hp | hp
      · exact hv1 _ hp rfl
      · exact hv2 _ hp rfl
    have hint := hR.inter e₁ he₁ e₀ he₀' hne x hx hx₀
    have hxv : ∀ q ∈ path, x ≠ q := by
      intro q hq hxq
      rcases hint.2 with h2 | h2
      · exact hv1 q hq (h2.symm.trans hxq)
      · exact hv2 q hq (h2.symm.trans hxq)
    rcases hint.1 with h1 | h1
    · exact Or.inr (Or.inl ⟨h1, fun hp => hxv _ hp h1⟩)
    · exact Or.inr (Or.inr ⟨h1, fun hp => hxv _ hp h1⟩)

end Path

/-- A point of a triangle with base on the line through `A` and `B` and apex off that line,
which lies on the line, lies on the base. -/
private theorem mem_segment_of_mem_triangle_of_line {A B c x : R3} {s t r : ℝ}
    (hc : ∀ r : ℝ, c ≠ A + r • (B - A))
    (hx : x ∈ triangle (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) c)
    (hr : x = A + r • (B - A)) :
    x ∈ segment ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B t) := by
  obtain ⟨α, β, γ, hα, hβ, hγ, hsum, rfl⟩ := hx
  by_cases hγ0 : γ = 0
  · refine ⟨α, β, hα, hβ, by linarith, ?_⟩
    rw [hγ0]
    simp
  · exfalso
    have hs : AffineMap.lineMap A B s = A + s • (B - A) := by
      rw [AffineMap.lineMap_apply]
      simp [add_comm]
    have ht : AffineMap.lineMap A B t = A + t • (B - A) := by
      rw [AffineMap.lineMap_apply]
      simp [add_comm]
    rw [hs, ht] at hr
    have e1 : γ • c = γ • A + (r - α * s - β * t) • (B - A) := by
      have e2 : γ • c = (α • (A + s • (B - A)) + β • (A + t • (B - A)) + γ • c)
          - α • (A + s • (B - A)) - β • (A + t • (B - A)) := by module
      have e3 : γ = 1 - α - β := by linarith
      rw [e2, hr, e3]
      module
    refine hc ((r - α * s - β * t) / γ) (smul_right_injective R3 hγ0 ?_)
    show γ • c = γ • (A + ((r - α * s - β * t) / γ) • (B - A))
    rw [e1, smul_add, smul_smul, mul_div_cancel₀ _ hγ0]

/-! ### Free triangles and retracted links -/

/-- A point of a triangle `A B C` that is not on the side `A B` lies on one of the two segments
that join `A` and `B` to a point, other than `M`, of the segment from an interior point `M` of
the side `A B` to the apex `C`. -/
private theorem exists_lineMap_of_mem_triangle {A B C M x : R3} (hM : M ∈ openSegment ℝ A B)
    (hx : x ∈ triangle A B C) (hxAB : x ∉ segment ℝ A B) :
    ∃ u ∈ Set.Ioc (0 : ℝ) 1, x ∈ segment ℝ A (AffineMap.lineMap M C u) ∨
      x ∈ segment ℝ (AffineMap.lineMap M C u) B := by
  obtain ⟨m, hm0, hm1, rfl⟩ := mem_openSegment_iff.1 hM
  obtain ⟨a, b, c, ha, hb, hc, hsum, rfl⟩ := hx
  have hcpos : 0 < c := by
    rcases hc.eq_or_lt with h | h
    · exfalso
      apply hxAB
      refine ⟨a, b, ha, hb, by rw [← h] at hsum; linarith, ?_⟩
      rw [← h]; simp
    · exact h
  have hline : ∀ u : ℝ, AffineMap.lineMap (A + m • (B - A)) C u
      = ((1 - u) * (1 - m)) • A + ((1 - u) * m) • B + u • C := by
    intro u
    rw [AffineMap.lineMap_apply]
    simp only [vsub_eq_sub, vadd_eq_add]
    module
  have h1m : 0 < 1 - m := sub_pos.2 hm1
  by_cases hcase : b * (1 - m) ≤ a * m
  · -- the point lies on a segment from `A`
    have hl : 0 < c + b / m := by positivity
    have hl1 : c + b / m ≤ 1 := by
      have : b / m ≤ a + b := by
        rw [div_le_iff₀ hm0]
        nlinarith
      linarith
    refine ⟨c / (c + b / m), ⟨by positivity, ?_⟩, Or.inl ?_⟩
    · rw [div_le_one hl]
      have : 0 ≤ b / m := by positivity
      exact le_add_of_nonneg_right this
    · rw [hline]
      refine ⟨1 - (c + b / m), c + b / m, sub_nonneg.2 hl1, hl.le, sub_add_cancel _ _, ?_⟩
      have e1 : (c + b / m) * ((1 - c / (c + b / m)) * m) = b := by
        field_simp
        exact add_sub_cancel_left _ _
      have e2 : (c + b / m) * (c / (c + b / m)) = c := by
        field_simp
      have e3 : (1 - (c + b / m)) + (c + b / m) * ((1 - c / (c + b / m)) * (1 - m)) = a := by
        have : (c + b / m) * ((1 - c / (c + b / m)) * (1 - m)) = b / m * (1 - m) := by
          field_simp
          exact add_sub_cancel_left _ _
        rw [this]
        have : b / m * (1 - m) = b / m - b := by
          field_simp
        rw [this]
        linarith
      have e4 : (1 - (c + b / m)) • A + (c + b / m) • (((1 - c / (c + b / m)) * (1 - m)) • A
          + ((1 - c / (c + b / m)) * m) • B + (c / (c + b / m)) • C)
          = ((1 - (c + b / m)) + (c + b / m) * ((1 - c / (c + b / m)) * (1 - m))) • A
          + ((c + b / m) * ((1 - c / (c + b / m)) * m)) • B
          + ((c + b / m) * (c / (c + b / m))) • C := by
        module
      rw [e4, e3, e1, e2]
  · -- the point lies on a segment to `B`
    have hcase := not_le.1 hcase
    have hl : 0 < c + a / (1 - m) := by positivity
    have hl1 : c + a / (1 - m) ≤ 1 := by
      have : a / (1 - m) ≤ a + b := by
        rw [div_le_iff₀ h1m]
        nlinarith
      linarith
    refine ⟨c / (c + a / (1 - m)), ⟨by positivity, ?_⟩, Or.inr ?_⟩
    · rw [div_le_one hl]
      have : 0 ≤ a / (1 - m) := by positivity
      exact le_add_of_nonneg_right this
    · rw [hline]
      refine ⟨c + a / (1 - m), 1 - (c + a / (1 - m)), hl.le, sub_nonneg.2 hl1, add_sub_cancel _ _,
          ?_⟩
      have e1 : (c + a / (1 - m)) * ((1 - c / (c + a / (1 - m))) * (1 - m)) = a := by
        field_simp
        exact add_sub_cancel_left _ _
      have e2 : (c + a / (1 - m)) * (c / (c + a / (1 - m))) = c := by
        field_simp
      have e3 : (c + a / (1 - m)) * ((1 - c / (c + a / (1 - m))) * m)
          + (1 - (c + a / (1 - m))) = b := by
        have : (c + a / (1 - m)) * ((1 - c / (c + a / (1 - m))) * m) = a / (1 - m) * m := by
          field_simp
          exact add_sub_cancel_left _ _
        rw [this]
        have : a / (1 - m) * m = a / (1 - m) - a := by
          field_simp
          ring
        rw [this]
        linarith
      have e4 : (c + a / (1 - m)) • (((1 - c / (c + a / (1 - m))) * (1 - m)) • A
          + ((1 - c / (c + a / (1 - m))) * m) • B + (c / (c + a / (1 - m))) • C)
          + (1 - (c + a / (1 - m))) • B
          = ((c + a / (1 - m)) * ((1 - c / (c + a / (1 - m))) * (1 - m))) • A
          + ((c + a / (1 - m)) * ((1 - c / (c + a / (1 - m))) * m)
            + (1 - (c + a / (1 - m)))) • B
          + ((c + a / (1 - m)) * (c / (c + a / (1 - m)))) • C := by
        module
      rw [e4, e1, e2, e3]

/-! ### Sawteeth with retracted apexes -/

/-- The points of the segment from the midpoint of the base of a triangle to its apex lie in the
triangle. -/
private theorem lineMap_midpoint_mem_triangle (a b c : R3) {v : ℝ} (hv : v ∈ Icc (0 : ℝ) 1) :
    AffineMap.lineMap (midpoint ℝ a b) c v ∈ triangle a b c := by
  refine ⟨(1 - v) / 2, (1 - v) / 2, v, by linarith [hv.2], div_nonneg (sub_nonneg.2 hv.2)
      zero_le_two, hv.1,
      eq_sub_iff_add_eq.1 (add_halves _), ?_⟩
  have hm : midpoint ℝ a b = (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b := by
    rw [midpoint_eq_smul_add, smul_add]
    simp
  rw [AffineMap.lineMap_apply, hm]
  simp only [vsub_eq_sub, vadd_eq_add]
  module

/-- The vertices between `X` and `B` when every apex of a sawtooth is retracted towards the
midpoint of the base of its tooth: the number `u j` is the position of the apex of the tooth
number `j` on the segment from that midpoint (for `0`) to the apex itself (for `1`). -/
noncomputable def sawRetr (A B : R3) : (ℕ → ℝ) → R3 → List (R3 × ℝ) → R3 → List R3
  | u, X, [], D => [AffineMap.lineMap (midpoint ℝ X B) D (u 0)]
  | u, X, p :: ts, D =>
    AffineMap.lineMap (midpoint ℝ X (AffineMap.lineMap A B p.2)) p.1 (u 0) ::
      AffineMap.lineMap A B p.2 ::
        sawRetr A B (fun j => u (j + 1)) (AffineMap.lineMap A B p.2) ts D

/-- With no apex retracted, the vertices are those of the sawtooth. -/
theorem sawRetr_one (A B D : R3) (ts : List (R3 × ℝ)) (X : R3) :
    sawRetr A B (fun _ => 1) X ts D = sawInner A B ts D := by
  induction ts generalizing X with
  | nil => simp [sawRetr, sawInner]
  | cons p ts ih => simp [sawRetr, sawInner, ih]

/-- **A sawtooth with retracted apexes is embedded.**  Put a sawtooth on the part from `X` to
`B` of an edge of an embedded link: teeth whose triangles meet the link only in points of their
bases and each other only in points of both bases.  Then the link in which every apex is
retracted, by any amount, towards the midpoint of the base of its tooth is embedded. -/
theorem embedded_update_sawRetr {A B D : R3} {i : Fin n} {l : List R3} :
    ∀ (ts : List (R3 × ℝ)) (s : ℝ) (pre : List R3) (u : ℕ → ℝ) (P : PolyLink n),
      P.Embedded → P i = pre ++ AffineMap.lineMap A B s :: B :: l → s < 1 →
      (∀ p ∈ ts, s < p.2 ∧ p.2 < 1) → (ts.map Prod.snd).Pairwise (· < ·) →
      (∀ T ∈ sawTeeth A B (AffineMap.lineMap A B s) ts D,
        (∀ t : ℝ, T.2.1 ≠ T.1 + t • (T.2.2 - T.1)) ∧
          ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ P.carrier → x ∈ segment ℝ T.1 T.2.2) →
      (sawTeeth A B (AffineMap.lineMap A B s) ts D).Pairwise (fun T T' =>
        ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle T'.1 T'.2.2 T'.2.1 →
          x ∈ segment ℝ T.1 T.2.2 ∧ x ∈ segment ℝ T'.1 T'.2.2) →
      (∀ j, u j ∈ Icc (0 : ℝ) 1) →
      Embedded (Function.update P i (pre ++ AffineMap.lineMap A B s ::
        (sawRetr A B u (AffineMap.lineMap A B s) ts D ++ B :: l))) := by
  intro ts
  induction ts with
  | nil =>
    intro s pre u P hP h _ _ _ hfree _ hu
    have hT := hfree (AffineMap.lineMap A B s, D, B) (by simp [sawTeeth])
    simp only [sawRetr, List.cons_append, List.nil_append]
    exact hP.insert_mid_lineMap h hT.1 hT.2 (midpoint_mem_openSegment _ _) (hu 0)
  | cons p ts ih =>
    intro s pre u P hP h _ hpar hsort hfree hdisj hu
    have hp := hpar p List.mem_cons_self
    have hyXB : AffineMap.lineMap A B p.2 ∈ openSegment ℝ (AffineMap.lineMap A B s) B :=
      lineMap_mem_openSegment A B hp.1 hp.2
    have hP₁ := hP.insert_mid_of_mem_openSegment (isRotated_of_eq h) hyXB
    have hc₁ := carrier_insert_mid_of_mem_segment hP (isRotated_of_eq h)
      (openSegment_subset_segment _ _ _ hyXB)
    have hT₁ := hfree (AffineMap.lineMap A B s, p.1, AffineMap.lineMap A B p.2)
      (by simp [sawTeeth])
    have hq := lineMap_midpoint_mem_triangle (AffineMap.lineMap A B s)
      (AffineMap.lineMap A B p.2) p.1 (hu 0)
    have h₁ : Function.update P i (pre ++ AffineMap.lineMap A B s ::
        AffineMap.lineMap A B p.2 :: B :: l) i = pre ++ AffineMap.lineMap A B s ::
        AffineMap.lineMap A B p.2 :: (B :: l) := by simp
    have hP₂ := hP₁.insert_mid_lineMap h₁ hT₁.1 (fun x hx hxc => hT₁.2 x hx (hc₁ ▸ hxc))
      (midpoint_mem_openSegment _ _) (hu 0)
    have hc₂ := carrier_insert_mid_subset hP₁ (isRotated_of_eq h₁)
      (AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B p.2))
        p.1 (u 0))
    rw [Function.update_idem] at hP₂ hc₂
    rw [hc₁] at hc₂
    have h₂ : Function.update P i (pre ++ AffineMap.lineMap A B s ::
        AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B p.2))
          p.1 (u 0) :: AffineMap.lineMap A B p.2 :: B :: l) i =
        (pre ++ [AffineMap.lineMap A B s, AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s)
          (AffineMap.lineMap A B p.2)) p.1 (u 0)]) ++ AffineMap.lineMap A B p.2 :: B :: l := by
      simp
    have hsort' := List.pairwise_cons.1 (by simpa using hsort :
      List.Pairwise (· < ·) (p.2 :: ts.map Prod.snd))
    have hteeth : sawTeeth A B (AffineMap.lineMap A B s) (p :: ts) D =
        (AffineMap.lineMap A B s, p.1, AffineMap.lineMap A B p.2) ::
          sawTeeth A B (AffineMap.lineMap A B p.2) ts D := rfl
    rw [hteeth] at hfree hdisj
    have hdisj' := List.pairwise_cons.1 hdisj
    have key := ih p.2 (pre ++ [AffineMap.lineMap A B s, AffineMap.lineMap (midpoint ℝ
      (AffineMap.lineMap A B s) (AffineMap.lineMap A B p.2)) p.1 (u 0)]) (fun j => u (j + 1)) _
      hP₂ h₂ hp.2 (fun p' hp' => ⟨hsort'.1 p'.2 (List.mem_map_of_mem hp'),
        (hpar p' (List.mem_cons_of_mem _ hp')).2⟩) hsort'.2 ?_ hdisj'.2 (fun j => hu (j + 1))
    · rw [Function.update_idem] at key
      simpa [sawRetr] using key
    · intro T hT
      have hT' := hfree T (List.mem_cons_of_mem _ hT)
      refine ⟨hT'.1, fun x hx hxc => ?_⟩
      rcases hc₂ hxc with hxP | hxs | hxs
      · exact hT'.2 x hx hxP
      · exact (hdisj'.1 T hT x (triangle_subset_of_mem hq
          (segment_left_subset_triangle _ _ _ hxs)) hx).2
      · exact (hdisj'.1 T hT x (triangle_subset_of_mem hq
          (segment_right_subset_triangle _ _ _ hxs)) hx).2

/-- A point of a triangle lies on one of the two segments that join the end points of the base
to a point of the segment from the midpoint of the base to the apex. -/
private theorem exists_lineMap_mem_segment {A B C x : R3} (hx : x ∈ triangle A B C) :
    ∃ u ∈ Icc (0 : ℝ) 1, x ∈ segment ℝ A (AffineMap.lineMap (midpoint ℝ A B) C u) ∨
      x ∈ segment ℝ (AffineMap.lineMap (midpoint ℝ A B) C u) B := by
  by_cases hxAB : x ∈ segment ℝ A B
  · refine ⟨0, left_mem_Icc.2 zero_le_one, ?_⟩
    rw [AffineMap.lineMap_apply_zero]
    rw [← segment_union_of_mem (midpoint_mem_segment A B)] at hxAB
    exact hxAB
  · obtain ⟨u, hu, h⟩ := exists_lineMap_of_mem_triangle (midpoint_mem_openSegment A B) hx hxAB
    exact ⟨u, ⟨hu.1.le, hu.2⟩, h⟩

/-- Every tooth of a sawtooth appears, with its apex retracted by a given amount and for
suitable positions of the other apexes, as three consecutive vertices of the retracted
sawtooth. -/
theorem exists_triple_sawRetr (A B D : R3) :
    ∀ (ts : List (R3 × ℝ)) (X : R3) (T : R3 × R3 × R3), T ∈ sawTeeth A B X ts D →
      ∀ v ∈ Icc (0 : ℝ) 1, ∃ w : ℕ → ℝ, (∀ j, w j ∈ Icc (0 : ℝ) 1) ∧ ∃ l₁ l₂ : List R3,
        X :: (sawRetr A B w X ts D ++ [B]) =
          l₁ ++ T.1 :: AffineMap.lineMap (midpoint ℝ T.1 T.2.2) T.2.1 v :: T.2.2 :: l₂ := by
  intro ts
  induction ts with
  | nil =>
    intro X T hT v hv
    have hT' : T = (X, D, B) := by simpa [sawTeeth] using hT
    subst hT'
    exact ⟨fun _ => v, fun _ => hv, [], [], by simp [sawRetr]⟩
  | cons p ts ih =>
    intro X T hT v hv
    have hteeth : sawTeeth A B X (p :: ts) D = (X, p.1, AffineMap.lineMap A B p.2) ::
        sawTeeth A B (AffineMap.lineMap A B p.2) ts D := rfl
    rw [hteeth] at hT
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨fun _ => v, fun _ => hv, [],
        sawRetr A B (fun _ => v) (AffineMap.lineMap A B p.2) ts D ++ [B], by simp [sawRetr]⟩
    · obtain ⟨w', hw', l₁, l₂, h⟩ := ih (AffineMap.lineMap A B p.2) T hT v hv
      refine ⟨fun j => Nat.casesOn j (0 : ℝ) w', ?_, X :: AffineMap.lineMap (midpoint ℝ X
        (AffineMap.lineMap A B p.2)) p.1 (0 : ℝ) :: l₁, l₂, ?_⟩
      · intro j
        cases j with
        | zero => exact left_mem_Icc.2 zero_le_one
        | succ j => exact hw' j
      · show X :: AffineMap.lineMap (midpoint ℝ X (AffineMap.lineMap A B p.2)) p.1 (0 : ℝ) ::
          (AffineMap.lineMap A B p.2 :: (sawRetr A B w' (AffineMap.lineMap A B p.2) ts D ++ [B]))
          = _
        rw [h]
        simp

/-- Two teeth of an embedded link with retracted apexes, the second one among the vertices after
the first: a common point of the upper edges of the two teeth is the end point of the base of
the first tooth and an end point of the base of the second. -/
private theorem eq_of_mem_segment_of_embedded_teeth {R : PolyLink n} (hR : R.Embedded) {i : Fin n}
    {pre tl l l₁ l₂ : List R3} {X q y a' q' b' : R3}
    (h : R i = pre ++ X :: q :: (y :: tl ++ l))
    (hdec : y :: tl = l₁ ++ a' :: q' :: b' :: l₂) {x : R3}
    (hx : x ∈ segment ℝ X q ∨ x ∈ segment ℝ q y)
    (hx' : x ∈ segment ℝ a' q' ∨ x ∈ segment ℝ q' b') : x = y ∧ (x = a' ∨ x = b') := by
  have hnd := hR.nodup i
  rw [h] at hnd
  have hnd1 := (List.nodup_append.1 hnd).2.1
  have hX : X ∉ y :: tl := fun hm =>
    (List.nodup_cons.1 hnd1).1 (List.mem_cons_of_mem _ (List.mem_append_left _ hm))
  have hq : q ∉ y :: tl := fun hm =>
    (List.nodup_cons.1 (List.nodup_cons.1 hnd1).2).1 (List.mem_append_left _ hm)
  have hndT : (y :: tl).Nodup := ((List.nodup_append.1
    (List.nodup_cons.1 (List.nodup_cons.1 hnd1).2).2).1)
  have ha' : a' ∈ y :: tl := by rw [hdec]; simp
  have hq' : q' ∈ y :: tl := by rw [hdec]; simp
  have hb' : b' ∈ y :: tl := by rw [hdec]; simp
  have hq'tl : q' ∈ tl := by
    cases l₁ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at hdec
      rw [hdec.2]
      simp
    | cons c l₁ =>
      simp only [List.cons_append, List.cons.injEq] at hdec
      rw [hdec.2]
      simp
  have hyq' : y ≠ q' := fun hyq => (List.nodup_cons.1 hndT).1 (hyq ▸ hq'tl)
  -- the four edges
  have e1 : (X, q) ∈ R.edges := mem_edges_of_eq_append h
  have e2 : (q, y) ∈ R.edges :=
    mem_edges_of_eq_append (pre := pre ++ [X]) (post := tl ++ l) (by rw [h]; simp)
  have e3 : (a', q') ∈ R.edges :=
    mem_edges_of_eq_append (pre := pre ++ X :: q :: l₁) (post := b' :: l₂ ++ l)
      (by rw [h, ← List.cons_append, hdec]; simp)
  have e4 : (q', b') ∈ R.edges :=
    mem_edges_of_eq_append (pre := pre ++ X :: q :: l₁ ++ [a']) (post := l₂ ++ l)
      (by rw [h, ← List.cons_append, hdec]; simp)
  have key : ∀ e₁ ∈ R.edges, ∀ e' ∈ R.edges, e₁.1 ∉ y :: tl → e'.1 ∈ y :: tl →
      e'.2 ∈ y :: tl → x ∈ segment ℝ e₁.1 e₁.2 → x ∈ segment ℝ e'.1 e'.2 →
      (x = e₁.1 ∨ x = e₁.2) ∧ (x = e'.1 ∨ x = e'.2) ∧ x ∈ y :: tl := by
    intro e₁ he₁ e' he' h1 h2 h3 hx1 hx2
    have hne : e₁ ≠ e' := fun hee => h1 (hee ▸ h2)
    have hint := hR.inter e₁ he₁ e' he' hne x hx1 hx2
    refine ⟨hint.1, hint.2, ?_⟩
    rcases hint.2 with h4 | h4
    · rw [h4]
      exact h2
    · rw [h4]
      exact h3
  have fin : ∀ e' ∈ R.edges, e'.1 ∈ y :: tl → e'.2 ∈ y :: tl → x ∈ segment ℝ e'.1 e'.2 →
      x = y ∧ (x = e'.1 ∨ x = e'.2) := by
    intro e' he' h2 h3 hx2
    rcases hx with hx1 | hx1
    · obtain ⟨h5, -, h7⟩ := key (X, q) e1 e' he' hX h2 h3 hx1 hx2
      rcases h5 with h5 | h5
      · rw [h5] at h7
        exact absurd h7 hX
      · rw [h5] at h7
        exact absurd h7 hq
    · obtain ⟨h5, h6, h7⟩ := key (q, y) e2 e' he' hq h2 h3 hx1 hx2
      rcases h5 with h5 | h5
      · rw [h5] at h7
        exact absurd h7 hq
      · exact ⟨h5, h6⟩
  rcases hx' with hx2 | hx2
  · obtain ⟨h5, h6⟩ := fin (a', q') e3 ha' hq' hx2
    rcases h6 with h6 | h6
    · exact ⟨h5, Or.inl h6⟩
    · exact absurd (h5.symm.trans h6) hyq'
  · obtain ⟨h5, h6⟩ := fin (q', b') e4 hq' hb' hx2
    rcases h6 with h6 | h6
    · exact absurd (h5.symm.trans h6) hyq'
    · exact ⟨h5, Or.inr h6⟩

/-- A point of the segment from a point of the line through `A` and `B` to `B` lies on that
line. -/
private theorem exists_eq_of_mem_segment_lineMap {A B x : R3} {s : ℝ}
    (hx : x ∈ segment ℝ (AffineMap.lineMap A B s) B) : ∃ r : ℝ, x = A + r • (B - A) := by
  obtain ⟨m, -, -, rfl⟩ := mem_segment_iff.1 hx
  refine ⟨s + m * (1 - s), ?_⟩
  rw [AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  module

/-- **The triangles of a sawtooth are free if the links with retracted apexes are embedded.**
Put teeth on the part from `X` to `B` of an edge of an embedded link, with apexes off the line of
the edge.  If all the links in which every apex is retracted, by any amount, towards the midpoint
of the base of its tooth are embedded, then the triangle of every tooth meets the link only in
points of its base. -/
theorem free_of_embedded_sawRetr {A B D : R3} {i : Fin n} {l : List R3} :
    ∀ (ts : List (R3 × ℝ)) (s : ℝ) (pre : List R3) (P : PolyLink n),
      P.Embedded → P i = pre ++ AffineMap.lineMap A B s :: B :: l → s < 1 →
      (∀ p ∈ ts, s < p.2 ∧ p.2 < 1) → (ts.map Prod.snd).Pairwise (· < ·) →
      (∀ T ∈ sawTeeth A B (AffineMap.lineMap A B s) ts D, ∀ r : ℝ, T.2.1 ≠ A + r • (B - A)) →
      (∀ u : ℕ → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) →
        Embedded (Function.update P i (pre ++ AffineMap.lineMap A B s ::
          (sawRetr A B u (AffineMap.lineMap A B s) ts D ++ B :: l)))) →
      ∀ T ∈ sawTeeth A B (AffineMap.lineMap A B s) ts D,
        ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ P.carrier → x ∈ segment ℝ T.1 T.2.2 := by
  intro ts
  induction ts with
  | nil =>
    intro s pre P _ h _ _ _ _ H T hT x hx hxP
    have hT' : T = (AffineMap.lineMap A B s, D, B) := by simpa [sawTeeth] using hT
    subst hT'
    obtain ⟨v, hv, hxv⟩ := exists_lineMap_mem_segment hx
    have hR := H (fun _ => v) (fun _ => hv)
    simp only [sawRetr] at hR
    rcases hxv with hxv | hxv
    · have he : (AffineMap.lineMap A B s, AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s)
          B) D v) ∈ edges (Function.update P i (pre ++ AffineMap.lineMap A B s ::
          ([AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s) B) D v] ++ B :: l))) :=
        mem_edges_of_eq_append (i := i) (pre := pre) (post := B :: l) (by simp)
      rcases mem_segment_of_mem_carrier_path h hR he (Or.inr (by simp)) hxv hxP with
        h1 | ⟨h1, -⟩ | ⟨-, h1⟩
      · exact h1
      · rw [h1]
        exact left_mem_segment ℝ _ _
      · exact absurd (by simp) h1
    · have he : (AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s) B) D v, B) ∈
          edges (Function.update P i (pre ++ AffineMap.lineMap A B s ::
          ([AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s) B) D v] ++ B :: l))) :=
        mem_edges_of_eq_append (i := i) (pre := pre ++ [AffineMap.lineMap A B s]) (post := l)
          (by simp)
      rcases mem_segment_of_mem_carrier_path h hR he (Or.inl (by simp)) hxv hxP with
        h1 | ⟨-, h1⟩ | ⟨h1, -⟩
      · exact h1
      · exact absurd (by simp) h1
      · rw [h1]
        exact right_mem_segment ℝ _ _
  | cons p ts ih =>
    intro s pre P hP h hs hpar hsort hoff H T hT x hx hxP
    have hp := hpar p List.mem_cons_self
    have hteeth : sawTeeth A B (AffineMap.lineMap A B s) (p :: ts) D =
        (AffineMap.lineMap A B s, p.1, AffineMap.lineMap A B p.2) ::
          sawTeeth A B (AffineMap.lineMap A B p.2) ts D := rfl
    rw [hteeth] at hT hoff
    rcases List.mem_cons.1 hT with rfl | hT
    · -- the first tooth
      obtain ⟨v, hv, hxv⟩ := exists_lineMap_mem_segment hx
      have hR := H (fun _ => v) (fun _ => hv)
      simp only [sawRetr] at hR
      have hline : x ∈ segment ℝ (AffineMap.lineMap A B s) B := by
        rcases hxv with hxv | hxv
        · have he : (AffineMap.lineMap A B s, AffineMap.lineMap (midpoint ℝ
              (AffineMap.lineMap A B s) (AffineMap.lineMap A B p.2)) p.1 v) ∈
              edges (Function.update P i (pre ++ AffineMap.lineMap A B s ::
              (AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s)
                (AffineMap.lineMap A B p.2)) p.1 v :: AffineMap.lineMap A B p.2 ::
                sawRetr A B (fun _ => v) (AffineMap.lineMap A B p.2) ts D ++ B :: l))) :=
            mem_edges_of_eq_append (i := i) (pre := pre) (post := AffineMap.lineMap A B p.2 ::
              (sawRetr A B (fun _ => v) (AffineMap.lineMap A B p.2) ts D ++ B :: l)) (by simp)
          rcases mem_segment_of_mem_carrier_path h hR he (Or.inr (by simp)) hxv hxP with
            h1 | ⟨h1, -⟩ | ⟨-, h1⟩
          · exact h1
          · rw [h1]
            exact left_mem_segment ℝ _ _
          · exact absurd (by simp) h1
        · have he : (AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s)
              (AffineMap.lineMap A B p.2)) p.1 v, AffineMap.lineMap A B p.2) ∈
              edges (Function.update P i (pre ++ AffineMap.lineMap A B s ::
              (AffineMap.lineMap (midpoint ℝ (AffineMap.lineMap A B s)
                (AffineMap.lineMap A B p.2)) p.1 v :: AffineMap.lineMap A B p.2 ::
                sawRetr A B (fun _ => v) (AffineMap.lineMap A B p.2) ts D ++ B :: l))) :=
            mem_edges_of_eq_append (i := i) (pre := pre ++ [AffineMap.lineMap A B s])
              (post := sawRetr A B (fun _ => v) (AffineMap.lineMap A B p.2) ts D ++ B :: l)
              (by simp)
          rcases mem_segment_of_mem_carrier_path h hR he (Or.inl (by simp)) hxv hxP with
            h1 | ⟨-, h1⟩ | ⟨-, h1⟩
          · exact h1
          · exact absurd (by simp) h1
          · exact absurd (by simp) h1
      obtain ⟨r, hr⟩ := exists_eq_of_mem_segment_lineMap hline
      exact mem_segment_of_mem_triangle_of_line (hoff _ List.mem_cons_self) hx hr
    · -- the later teeth
      have hyXB : AffineMap.lineMap A B p.2 ∈ openSegment ℝ (AffineMap.lineMap A B s) B :=
        lineMap_mem_openSegment A B hp.1 hp.2
      have hP₁ := hP.insert_mid_of_mem_openSegment (isRotated_of_eq h) hyXB
      have hc₁ := carrier_insert_mid_of_mem_segment hP (isRotated_of_eq h)
        (openSegment_subset_segment _ _ _ hyXB)
      have h₁ : Function.update P i (pre ++ AffineMap.lineMap A B s ::
          AffineMap.lineMap A B p.2 :: B :: l) i = pre ++ AffineMap.lineMap A B s ::
          AffineMap.lineMap A B p.2 :: (B :: l) := by simp
      have hM := midpoint_mem_openSegment (𝕜 := ℝ) (AffineMap.lineMap A B s)
        (AffineMap.lineMap A B p.2)
      have hP₂ := hP₁.insert_mid_of_mem_openSegment (isRotated_of_eq h₁) hM
      have hc₂ := carrier_insert_mid_of_mem_segment hP₁ (isRotated_of_eq h₁)
        (openSegment_subset_segment _ _ _ hM)
      rw [Function.update_idem] at hP₂ hc₂
      rw [hc₁] at hc₂
      have h₂ : Function.update P i (pre ++ AffineMap.lineMap A B s ::
          midpoint ℝ (AffineMap.lineMap A B s) (AffineMap.lineMap A B p.2) ::
          AffineMap.lineMap A B p.2 :: B :: l) i =
          (pre ++ [AffineMap.lineMap A B s, midpoint ℝ (AffineMap.lineMap A B s)
            (AffineMap.lineMap A B p.2)]) ++ AffineMap.lineMap A B p.2 :: B :: l := by
        simp
      have hsort' := List.pairwise_cons.1 (by simpa using hsort :
        List.Pairwise (· < ·) (p.2 :: ts.map Prod.snd))
      have key := ih p.2 (pre ++ [AffineMap.lineMap A B s, midpoint ℝ (AffineMap.lineMap A B s)
        (AffineMap.lineMap A B p.2)]) _ hP₂ h₂ hp.2 (fun p' hp' =>
          ⟨hsort'.1 p'.2 (List.mem_map_of_mem hp'), (hpar p' (List.mem_cons_of_mem _ hp')).2⟩)
        hsort'.2 (fun T' hT' => hoff T' (List.mem_cons_of_mem _ hT')) ?_ T hT x hx
      · exact key (hc₂ ▸ hxP)
      · intro w hw
        have hR := H (fun j => Nat.casesOn j (0 : ℝ) w) (fun j => by
          cases j with
          | zero => exact left_mem_Icc.2 zero_le_one
          | succ j => exact hw j)
        simp only [sawRetr] at hR
        rw [Function.update_idem]
        simpa using hR

/-- **The triangles of a sawtooth are disjoint if the links with retracted apexes are
embedded.**  If all the links in which every apex of a row of teeth is retracted, by any amount,
towards the midpoint of the base of its tooth are embedded, then the triangles of two of the
teeth have no common points but points of both bases. -/
theorem disjoint_of_embedded_sawRetr {A B D : R3} {i : Fin n} {l : List R3} (P : PolyLink n) :
    ∀ (ts : List (R3 × ℝ)) (X : R3) (pre : List R3),
      (∀ u : ℕ → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) →
        Embedded (Function.update P i (pre ++ X :: (sawRetr A B u X ts D ++ B :: l)))) →
      (sawTeeth A B X ts D).Pairwise fun T T' =>
        ∀ x ∈ triangle T.1 T.2.2 T.2.1, x ∈ triangle T'.1 T'.2.2 T'.2.1 →
          x ∈ segment ℝ T.1 T.2.2 ∧ x ∈ segment ℝ T'.1 T'.2.2 := by
  intro ts
  induction ts with
  | nil =>
    intro X pre _
    exact List.pairwise_singleton _ _
  | cons p ts ih =>
    intro X pre H
    have hteeth : sawTeeth A B X (p :: ts) D = (X, p.1, AffineMap.lineMap A B p.2) ::
        sawTeeth A B (AffineMap.lineMap A B p.2) ts D := rfl
    rw [hteeth]
    refine List.pairwise_cons.2 ⟨fun T' hT' x hx hx' => ?_, ih (AffineMap.lineMap A B p.2)
      (pre ++ [X, midpoint ℝ X (AffineMap.lineMap A B p.2)]) fun w hw => ?_⟩
    · obtain ⟨v, hv, hxv⟩ := exists_lineMap_mem_segment hx
      obtain ⟨v', hv', hxv'⟩ := exists_lineMap_mem_segment hx'
      obtain ⟨w', hw', l₁, l₂, hdec⟩ :=
        exists_triple_sawRetr A B D ts (AffineMap.lineMap A B p.2) T' hT' v' hv'
      have hR := H (fun j => Nat.casesOn j v w') (fun j => by
        cases j with
        | zero => exact hv
        | succ j => exact hw' j)
      simp only [sawRetr] at hR
      have h : Function.update P i (pre ++ X :: (AffineMap.lineMap (midpoint ℝ X
          (AffineMap.lineMap A B p.2)) p.1 v :: AffineMap.lineMap A B p.2 ::
          sawRetr A B w' (AffineMap.lineMap A B p.2) ts D ++ B :: l)) i =
          pre ++ X :: AffineMap.lineMap (midpoint ℝ X (AffineMap.lineMap A B p.2)) p.1 v ::
            (AffineMap.lineMap A B p.2 ::
              (sawRetr A B w' (AffineMap.lineMap A B p.2) ts D ++ [B]) ++ l) := by
        simp
      obtain ⟨h1, h2⟩ := eq_of_mem_segment_of_embedded_teeth hR h hdec hxv hxv'
      refine ⟨?_, ?_⟩
      · rw [h1]
        exact right_mem_segment ℝ _ _
      · rcases h2 with h2 | h2
        · rw [h2]
          exact left_mem_segment ℝ _ _
        · rw [h2]
          exact right_mem_segment ℝ _ _
    · have hR := H (fun j => Nat.casesOn j (0 : ℝ) w) (fun j => by
        cases j with
        | zero => exact left_mem_Icc.2 zero_le_one
        | succ j => exact hw j)
      simp only [sawRetr] at hR
      simpa using hR

/-! ### Continuity of the data of a sawtooth -/

section Continuity

variable {Z : Type*} [TopologicalSpace Z]

/-- The function `cross2` of two continuously moving points is continuous. -/
theorem continuous_cross2 {f g : Z → R3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => cross2 (f z) (g z) := by
  unfold cross2
  fun_prop

/-- The midpoint of two continuously moving points depends continuously on the parameter. -/
theorem continuous_midpoint {f g : Z → R3} (hf : Continuous f) (hg : Continuous g) :
    Continuous fun z => midpoint ℝ (f z) (g z) := by
  simp only [midpoint_eq_smul_add]
  fun_prop

variable {X : Type*} [TopologicalSpace X]

/-- The vertices of a sawtooth with retracted apexes depend continuously on the end points of the
edge, the apexes, the amounts of retraction and the point at which the sawtooth starts. -/
theorem contList_sawRetr {A B : Z → R3} (hA : Continuous A) (hB : Continuous B) {π : Z → X}
    (hπ : Continuous π) :
    ∀ (ts : List ((X → R3) × ℝ)), (∀ f ∈ ts, Continuous f.1) → ∀ {D : Z → R3}, Continuous D →
      ∀ {u : Z → ℕ → ℝ}, (∀ j, Continuous fun z => u z j) → ∀ {Xf : Z → R3}, Continuous Xf →
        ContList fun z =>
          sawRetr (A z) (B z) (u z) (Xf z) (ts.map fun f => (f.1 (π z), f.2)) (D z) := by
  intro ts
  induction ts with
  | nil =>
    intro _ D hD u hu Xf hXf
    simp only [List.map_nil, sawRetr]
    exact ContList.cons ((continuous_midpoint hXf hB).lineMap hD (hu 0))
      (ContList.const [])
  | cons f ts ih =>
    intro hts D hD u hu Xf hXf
    simp only [List.map_cons, sawRetr]
    have hy : Continuous fun z => AffineMap.lineMap (A z) (B z) f.2 :=
      hA.lineMap hB continuous_const
    exact ContList.cons ((continuous_midpoint hXf hy).lineMap
      ((hts f List.mem_cons_self).comp hπ) (hu 0))
      (ContList.cons hy (ih (fun g hg => hts g (List.mem_cons_of_mem _ hg)) hD
        (fun j => hu (j + 1)) hy))

/-- The vertices of a sawtooth depend continuously on the end points of the edge and the
apexes. -/
theorem contList_sawInner {A B : Z → R3} (hA : Continuous A) (hB : Continuous B) {π : Z → X}
    (hπ : Continuous π) {ts : List ((X → R3) × ℝ)} (hts : ∀ f ∈ ts, Continuous f.1)
    {D : Z → R3} (hD : Continuous D) :
    ContList fun z => sawInner (A z) (B z) (ts.map fun f => (f.1 (π z), f.2)) (D z) := by
  have h := contList_sawRetr hA hB hπ ts hts hD (u := fun _ _ => 1)
    (fun _ => continuous_const) hA
  simpa [sawRetr_one] using h

/-- Positivity of the upper edges of the teeth of a sawtooth is an open condition. -/
theorem eventually_pos_sawTeeth {A B : Z → R3} (hA : Continuous A) (hB : Continuous B)
    {π : Z → X} (hπ : Continuous π) :
    ∀ (ts : List ((X → R3) × ℝ)), (∀ f ∈ ts, Continuous f.1) → ∀ {D : Z → R3}, Continuous D →
      ∀ {Xf : Z → R3}, Continuous Xf → ∀ {z₀ : Z},
        (∀ T ∈ sawTeeth (A z₀) (B z₀) (Xf z₀) (ts.map fun f => (f.1 (π z₀), f.2)) (D z₀),
          0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2) →
        ∀ᶠ z in 𝓝 z₀,
          ∀ T ∈ sawTeeth (A z) (B z) (Xf z) (ts.map fun f => (f.1 (π z), f.2)) (D z),
            0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2 := by
  intro ts
  induction ts with
  | nil =>
    intro _ D hD Xf hXf z₀ h
    simp only [List.map_nil, sawTeeth, List.mem_singleton, forall_eq] at h ⊢
    exact ((continuous_cross2 hXf hD).tendsto z₀ |>.eventually (lt_mem_nhds h.1)).and
      ((continuous_cross2 hD hB).tendsto z₀ |>.eventually (lt_mem_nhds h.2))
  | cons f ts ih =>
    intro hts D hD Xf hXf z₀ h
    simp only [List.map_cons, sawTeeth, List.forall_mem_cons] at h ⊢
    have hy : Continuous fun z => AffineMap.lineMap (A z) (B z) f.2 :=
      hA.lineMap hB continuous_const
    have hf : Continuous fun z => f.1 (π z) := (hts f List.mem_cons_self).comp hπ
    exact (((continuous_cross2 hXf hf).tendsto z₀ |>.eventually (lt_mem_nhds h.1.1)).and
      ((continuous_cross2 hf hy).tendsto z₀ |>.eventually (lt_mem_nhds h.1.2))).and
      (ih (fun g hg => hts g (List.mem_cons_of_mem _ hg)) hD hy h.2)

end Continuity

/-- The bases of the teeth of a sawtooth are segments of the edge, in the direction of the
edge. -/
private theorem exists_param_of_mem_sawTeeth {A B D : R3} :
    ∀ (ts : List (R3 × ℝ)) (s : ℝ), s < 1 → (∀ p ∈ ts, s < p.2 ∧ p.2 < 1) →
      (ts.map Prod.snd).Pairwise (· < ·) →
      ∀ T ∈ sawTeeth A B (AffineMap.lineMap A B s) ts D, ∃ s₁ t₁ : ℝ, s₁ < t₁ ∧
        T.1 = AffineMap.lineMap A B s₁ ∧ T.2.2 = AffineMap.lineMap A B t₁ := by
  intro ts
  induction ts with
  | nil =>
    intro s hs _ _ T hT
    have hT' : T = (AffineMap.lineMap A B s, D, B) := by simpa [sawTeeth] using hT
    subst hT'
    exact ⟨s, 1, hs, rfl, (AffineMap.lineMap_apply_one A B).symm⟩
  | cons p ts ih =>
    intro s _ hpar hsort T hT
    have hp := hpar p List.mem_cons_self
    have hteeth : sawTeeth A B (AffineMap.lineMap A B s) (p :: ts) D =
        (AffineMap.lineMap A B s, p.1, AffineMap.lineMap A B p.2) ::
          sawTeeth A B (AffineMap.lineMap A B p.2) ts D := rfl
    rw [hteeth] at hT
    have hsort' := List.pairwise_cons.1 (by simpa using hsort :
      List.Pairwise (· < ·) (p.2 :: ts.map Prod.snd))
    rcases List.mem_cons.1 hT with rfl | hT
    · exact ⟨s, p.2, hp.1, rfl, rfl⟩
    · exact ih p.2 hp.2 (fun p' hp' => ⟨hsort'.1 p'.2 (List.mem_map_of_mem hp'),
        (hpar p' (List.mem_cons_of_mem _ hp')).2⟩) hsort'.2 T hT

/-- On a negative edge `A B`, a point `C` such that the edges from an earlier point of the line
`A B` to `C` and from `C` to a later point are positive is off the line. -/
private theorem ne_line_of_cross2_pos {A B C : R3} {s₁ t₁ : ℝ} (hst : s₁ < t₁)
    (hneg : cross2 A B < 0)
    (h1 : 0 < cross2 (AffineMap.lineMap A B s₁) C) (h2 : 0 < cross2 C (AffineMap.lineMap A B t₁))
    (r : ℝ) : C ≠ A + r • (B - A) := by
  rintro rfl
  have hs : AffineMap.lineMap A B s₁ = A + s₁ • (B - A) := by
    rw [AffineMap.lineMap_apply]
    simp [add_comm]
  have ht : AffineMap.lineMap A B t₁ = A + t₁ • (B - A) := by
    rw [AffineMap.lineMap_apply]
    simp [add_comm]
  rw [hs] at h1
  rw [ht] at h2
  have e1 : cross2 (A + s₁ • (B - A)) (A + r • (B - A)) = (r - s₁) * cross2 A B := by
    simp only [cross2, lineMap_apply']
    ring
  have e2 : cross2 (A + r • (B - A)) (A + t₁ • (B - A)) = (t₁ - r) * cross2 A B := by
    simp only [cross2, lineMap_apply']
    ring
  rw [e1] at h1
  rw [e2] at h2
  nlinarith

/-- A point off the line through `A` and `B` is off the line through two points of that line. -/
private theorem ne_lineMap_of_ne_line {A B C : R3} {s₁ t₁ : ℝ} (h : ∀ r : ℝ, C ≠ A + r • (B - A))
    (t : ℝ) :
    C ≠ AffineMap.lineMap A B s₁ + t • (AffineMap.lineMap A B t₁ - AffineMap.lineMap A B s₁) := by
  intro heq
  refine h (s₁ + t * (t₁ - s₁)) ?_
  rw [heq, AffineMap.lineMap_apply, AffineMap.lineMap_apply]
  simp only [vsub_eq_sub, vadd_eq_add]
  module

/-! ### Sawteeth and embeddedness -/

section Sawtooth

variable {Q : PolyLink n} {i : Fin n} {A B D : R3} {l : List R3} {ts : List (R3 × ℝ)}

/-- Replacing the vertex list of a component by a rotation of it only rotates vertex lists. -/
private theorem rot_update_of_isRotated {L : List R3} (hrot : (Q i).IsRotated L) :
    Rot Q (Function.update Q i L) := by
  intro j
  by_cases hj : j = i
  · subst hj
    rw [Function.update_self]
    exact hrot
  · rw [Function.update_of_ne hj]

/-- Replacing the vertex list of a component by a rotation of it does not change the point
set. -/
private theorem carrier_update_of_isRotated {L : List R3} (hrot : (Q i).IsRotated L) :
    carrier (Function.update Q i L) = Q.carrier := by
  unfold carrier
  rw [← edges_eq_of_isRotated (rot_update_of_isRotated hrot)]

/-- The apexes of the teeth of a sawtooth on a negative edge, with positive upper edges, are off
the line of the edge. -/
private theorem ne_line_of_mem_sawTeeth (hneg : cross2 A B < 0)
    (hsorted : (ts.map Prod.snd).Pairwise (· < ·)) (hIoo : ∀ p ∈ ts, (0 : ℝ) < p.2 ∧ p.2 < 1)
    (hpos : ∀ T ∈ sawTeeth A B A ts D, 0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2)
    {T : R3 × R3 × R3} (hT : T ∈ sawTeeth A B (AffineMap.lineMap A B (0 : ℝ)) ts D) :
    (∀ r : ℝ, T.2.1 ≠ A + r • (B - A)) ∧ ∀ t : ℝ, T.2.1 ≠ T.1 + t • (T.2.2 - T.1) := by
  obtain ⟨s₁, t₁, hst, e1, e2⟩ := exists_param_of_mem_sawTeeth ts 0 zero_lt_one hIoo hsorted T hT
  rw [AffineMap.lineMap_apply_zero] at hT
  have hp := hpos T hT
  rw [e1, e2] at hp ⊢
  have h1 := ne_line_of_cross2_pos hst hneg hp.1 hp.2
  exact ⟨h1, ne_lineMap_of_ne_line h1⟩

/-- **The links with retracted apexes of a sawtooth are embedded.**  Given a sawtooth on a
negative edge of an embedded link, retract every apex by any amount towards the midpoint of the
base of its tooth: the result is an embedded link. -/
theorem IsSawtooth.embedded_sawRetr (h : IsSawtooth Q A B ts D) (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hneg : cross2 A B < 0) {u : ℕ → ℝ}
    (hu : ∀ j, u j ∈ Icc (0 : ℝ) 1) :
    Embedded (Function.update Q i (A :: (sawRetr A B u A ts D ++ B :: l))) := by
  have hP : Embedded (Function.update Q i (A :: B :: l)) :=
    hQ.of_isRotated (rot_update_of_isRotated hrot)
  have hT0 : sawTeeth A B (AffineMap.lineMap A B (0 : ℝ)) ts D = sawTeeth A B A ts D := by
    rw [AffineMap.lineMap_apply_zero]
  have key := embedded_update_sawRetr (A := A) (B := B) (D := D) (i := i) (l := l) ts 0 [] u _
    hP (by simp) zero_lt_one h.mem_Ioo h.sorted ?_ ?_ hu
  · rw [Function.update_idem] at key
    simpa using key
  · intro T hT
    refine ⟨(ne_line_of_mem_sawTeeth hneg h.sorted h.mem_Ioo h.pos hT).2, fun x hx hxc => ?_⟩
    rw [hT0] at hT
    rw [carrier_update_of_isRotated hrot] at hxc
    exact h.free T hT x hx hxc
  · rw [hT0]
    exact h.disjoint

/-- **A row of teeth is a sawtooth if the links with retracted apexes are embedded.**  Given
teeth with positive upper edges on a negative edge of an embedded link, with base points in
their order on the edge: if all the links in which every apex is retracted, by any amount,
towards the midpoint of the base of its tooth are embedded, then the teeth form a sawtooth. -/
theorem isSawtooth_of_embedded_sawRetr (hQ : Q.Embedded)
    (hrot : (Q i).IsRotated (A :: B :: l)) (hneg : cross2 A B < 0)
    (hsorted : (ts.map Prod.snd).Pairwise (· < ·)) (hIoo : ∀ p ∈ ts, p.2 ∈ Ioo (0 : ℝ) 1)
    (hpos : ∀ T ∈ sawTeeth A B A ts D, 0 < cross2 T.1 T.2.1 ∧ 0 < cross2 T.2.1 T.2.2)
    (H : ∀ u : ℕ → ℝ, (∀ j, u j ∈ Icc (0 : ℝ) 1) →
      Embedded (Function.update Q i (A :: (sawRetr A B u A ts D ++ B :: l)))) :
    IsSawtooth Q A B ts D := by
  have hP : Embedded (Function.update Q i (A :: B :: l)) :=
    hQ.of_isRotated (rot_update_of_isRotated hrot)
  have hT0 : sawTeeth A B (AffineMap.lineMap A B (0 : ℝ)) ts D = sawTeeth A B A ts D := by
    rw [AffineMap.lineMap_apply_zero]
  refine ⟨hsorted, hIoo, hpos, ?_, ?_⟩
  · intro T hT x hx hxc
    rw [← hT0] at hT
    rw [← carrier_update_of_isRotated hrot] at hxc
    refine free_of_embedded_sawRetr (A := A) (B := B) (D := D) (i := i) (l := l) ts 0 [] _ hP
      (by simp) zero_lt_one hIoo hsorted
      (fun T' hT' => (ne_line_of_mem_sawTeeth hneg hsorted hIoo hpos hT').1) ?_ T hT x hx hxc
    intro u hu
    rw [Function.update_idem]
    simpa using H u hu
  · exact disjoint_of_embedded_sawRetr (A := A) (B := B) (D := D) (i := i) (l := l) Q ts A []
      (fun u hu => by simpa using H u hu)

end Sawtooth

/-! ### Continuation -/

section Continuation

variable {X : Type*} [TopologicalSpace X]

/-- **Continuation of a sawtooth.**  In a continuous family of links, let `A p`, `B p` be the
end points of an edge, depending continuously on the parameter, and take teeth with fixed
parameters of their base points on this edge and with apexes that depend continuously on the
parameter.  If they form a sawtooth on a negative edge of an embedded link at one parameter, they
form a sawtooth at all nearby parameters. -/
theorem IsSawtooth.eventually {Q : X → PolyLink n} (hQ : ContFamily Q) {i : Fin n}
    {A B : X → R3} {l : X → List R3} (hA : Continuous A) (hB : Continuous B) (hl : ContList l)
    (hrot : ∀ p, (Q p i).IsRotated (A p :: B p :: l p))
    {ts : List ((X → R3) × ℝ)} {D : X → R3} (hts : ∀ f ∈ ts, Continuous f.1) (hD : Continuous D)
    {p₀ : X} (hemb : (Q p₀).Embedded) (hneg : cross2 (A p₀) (B p₀) < 0)
    (h : IsSawtooth (Q p₀) (A p₀) (B p₀) (ts.map fun f => (f.1 p₀, f.2)) (D p₀)) :
    ∀ᶠ p in 𝓝 p₀, IsSawtooth (Q p) (A p) (B p) (ts.map fun f => (f.1 p, f.2)) (D p) := by
  have hsnd : ∀ p, (ts.map fun f => (f.1 p, f.2)).map Prod.snd = ts.map Prod.snd := by
    intro p
    simp [List.map_map, Function.comp_def]
  have hsorted : (ts.map Prod.snd).Pairwise (· < ·) := by
    rw [← hsnd p₀]
    exact h.sorted
  have hpar : ∀ p, ∀ q ∈ ts.map (fun f => (f.1 p, f.2)), q.2 ∈ Ioo (0 : ℝ) 1 := by
    intro p q hq
    obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hq
    exact h.mem_Ioo (f.1 p₀, f.2) (List.mem_map.2 ⟨f, hf, rfl⟩)
  -- the family of the links with retracted apexes
  have hRc : ContFamily fun z : X × (ℕ → ℝ) => Function.update (Q z.1) i
      (A z.1 :: (sawRetr (A z.1) (B z.1) z.2 (A z.1) (ts.map fun f => (f.1 z.1, f.2)) (D z.1) ++
        B z.1 :: l z.1)) :=
    (hQ.comp continuous_fst).update i (ContList.cons (hA.comp continuous_fst)
      ((contList_sawRetr (hA.comp continuous_fst) (hB.comp continuous_fst) continuous_fst ts hts
        (hD.comp continuous_fst) (u := fun z => z.2)
        (fun j => (continuous_apply j).comp continuous_snd) (hA.comp continuous_fst)).append
        (ContList.cons (hB.comp continuous_fst) (hl.comp continuous_fst))))
  have hcube : IsCompact (Set.pi Set.univ fun _ : ℕ => Icc (0 : ℝ) 1) :=
    isCompact_univ_pi fun _ => isCompact_Icc
  have hev : ∀ᶠ p in 𝓝 p₀, ∀ u ∈ Set.pi Set.univ (fun _ : ℕ => Icc (0 : ℝ) 1),
      Embedded (Function.update (Q p) i
        (A p :: (sawRetr (A p) (B p) u (A p) (ts.map fun f => (f.1 p, f.2)) (D p) ++
          B p :: l p))) :=
    hcube.eventually_forall_of_forall_eventually fun u hu =>
      hRc.eventually_embedded (p₀ := (p₀, u))
        (h.embedded_sawRetr hemb (hrot p₀) hneg fun j => hu j (Set.mem_univ j))
  have hneg_ev : ∀ᶠ p in 𝓝 p₀, cross2 (A p) (B p) < 0 :=
    (continuous_cross2 hA hB).tendsto p₀ |>.eventually (gt_mem_nhds hneg)
  have hpos_ev := eventually_pos_sawTeeth hA hB continuous_id ts hts hD hA (z₀ := p₀) h.pos
  filter_upwards [hev, hQ.eventually_embedded hemb, hneg_ev, hpos_ev] with p h1 h2 h3 h4
  exact isSawtooth_of_embedded_sawRetr h2 (hrot p) h3 (by rw [hsnd]; exact hsorted) (hpar p) h4
    fun u hu => h1 u fun j _ => hu j

omit [TopologicalSpace X] in
/-- The teeth of a sawtooth with fixed apexes, as teeth with constant apex functions. -/
private theorem map_const_teeth (ts : List (R3 × ℝ)) (p : X) :
    (ts.map fun a => ((fun _ : X => a.1), a.2)).map (fun f => (f.1 p, f.2)) = ts := by
  simp [List.map_map, Function.comp_def]

/-- **Continuation of a sawtooth with fixed apexes.**  In a continuous family of links, let
`A p`, `B p` be the end points of an edge, depending continuously on the parameter.  A sawtooth
on this edge at one parameter, where the edge is negative and the link embedded, is a sawtooth at
all nearby parameters: the same apexes, and base points with the same parameters on the moved
edge. -/
theorem IsSawtooth.eventually_const {Q : X → PolyLink n} (hQ : ContFamily Q) {i : Fin n}
    {A B : X → R3} {l : X → List R3} (hA : Continuous A) (hB : Continuous B) (hl : ContList l)
    (hrot : ∀ p, (Q p i).IsRotated (A p :: B p :: l p)) {ts : List (R3 × ℝ)} {D : R3} {p₀ : X}
    (hemb : (Q p₀).Embedded) (hneg : cross2 (A p₀) (B p₀) < 0)
    (h : IsSawtooth (Q p₀) (A p₀) (B p₀) ts D) :
    ∀ᶠ p in 𝓝 p₀, IsSawtooth (Q p) (A p) (B p) ts D := by
  have hcont : ∀ f ∈ ts.map fun a => ((fun _ : X => a.1), a.2), Continuous f.1 := by
    intro f hf
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    exact continuous_const
  have hsaw' : IsSawtooth (Q p₀) (A p₀) (B p₀)
      ((ts.map fun a => ((fun _ : X => a.1), a.2)).map fun f => (f.1 p₀, f.2)) D := by
    rw [map_const_teeth]
    exact h
  have hev := IsSawtooth.eventually hQ hA hB hl hrot hcont
    (continuous_const : Continuous fun _ : X => D) hemb hneg hsaw'
  filter_upwards [hev] with p h1
  rw [map_const_teeth] at h1
  exact h1

/-- The link in which a sawtooth with fixed apexes takes the place of a continuously moving edge
of a continuous family of links depends continuously on the parameter. -/
theorem ContFamily.update_sawInner {Q : X → PolyLink n} (hQ : ContFamily Q) (i : Fin n)
    {A B : X → R3} {l : X → List R3} (hA : Continuous A) (hB : Continuous B) (hl : ContList l)
    (ts : List (R3 × ℝ)) (D : R3) :
    ContFamily fun p =>
      Function.update (Q p) i (A p :: (sawInner (A p) (B p) ts D ++ B p :: l p)) := by
  refine hQ.update i (ContList.cons hA (ContList.append ?_ (ContList.cons hB hl)))
  have hcont : ∀ f ∈ ts.map fun a => ((fun _ : X => a.1), a.2), Continuous f.1 := by
    intro f hf
    obtain ⟨a, -, rfl⟩ := List.mem_map.1 hf
    exact continuous_const
  have h1 := contList_sawInner hA hB continuous_id hcont
    (continuous_const : Continuous fun _ : X => D)
  have h2 : (fun z : X => sawInner (A z) (B z)
      ((ts.map fun a => ((fun _ : X => a.1), a.2)).map fun f => (f.1 (id z), f.2)) D) =
      fun p => sawInner (A p) (B p) ts D := by
    funext z
    rw [id, map_const_teeth]
  rwa [h2] at h1

/-- **Continuation of a sawtooth step.**  In a continuous family of links, a sawtooth step on
an embedded link of the family extends to a continuous family of sawtooth steps on the nearby
links: the same apexes, and base points with the same parameters on the moved edge. -/
theorem SawStep.eventually {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X}
    (hemb : (Q p₀).Embedded) {R₀ : PolyLink n} (h : (Q p₀).SawStep R₀) :
    ∃ R : X → PolyLink n, ContFamily R ∧ R p₀ = R₀ ∧ ∀ᶠ p in 𝓝 p₀, (Q p).SawStep (R p) := by
  obtain ⟨i, A₀, B₀, l₀, ts, D, hrot, hneg, hsaw, rfl⟩ := h
  obtain ⟨A, B, l, hA, hB, hl, rfl, rfl, rfl, hrotp⟩ := (hQ i).exists_isRotated hrot
  refine ⟨fun p => Function.update (Q p) i (A p :: (sawInner (A p) (B p) ts D ++ B p :: l p)),
    hQ.update_sawInner i hA hB hl ts D, rfl, ?_⟩
  have hev := IsSawtooth.eventually_const hQ hA hB hl hrotp hemb hneg hsaw
  have hneg_ev : ∀ᶠ p in 𝓝 p₀, cross2 (A p) (B p) < 0 :=
    (continuous_cross2 hA hB).tendsto p₀ |>.eventually (gt_mem_nhds hneg)
  filter_upwards [hev, hneg_ev] with p h1 h2
  exact ⟨i, A p, B p, l p, ts, D, hrotp p, h2, h1, rfl⟩

/-- **Continuation of a chain of sawtooth steps.**  In a continuous family of links, finitely
many sawtooth steps from an embedded link of the family to a link `R₀` extend to a continuous
family of links `R p`, with `R₀` at the given parameter, such that finitely many sawtooth steps
lead from every nearby link of the family to the link `R p`. -/
theorem eventually_reflTransGen_sawStep {p₀ : X} {P₀ R₀ : PolyLink n}
    (h : Relation.ReflTransGen SawStep P₀ R₀) :
    ∀ Q : X → PolyLink n, ContFamily Q → Q p₀ = P₀ → P₀.Embedded →
      ∃ R : X → PolyLink n, ContFamily R ∧ R p₀ = R₀ ∧
        ∀ᶠ p in 𝓝 p₀, Relation.ReflTransGen SawStep (Q p) (R p) := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl =>
    intro Q hQ hQ0 _
    exact ⟨Q, hQ, hQ0, Filter.Eventually.of_forall fun p => Relation.ReflTransGen.refl⟩
  | head hstep _ ih =>
    intro Q hQ hQ0 hemb
    subst hQ0
    obtain ⟨Q₁, hQ₁, hQ₁0, hev₁⟩ := SawStep.eventually hQ hemb hstep
    obtain ⟨R, hR, hR0, hev⟩ := ih Q₁ hQ₁ hQ₁0 (hstep.embedded hemb)
    refine ⟨R, hR, hR0, ?_⟩
    filter_upwards [hev₁, hev] with p h1 h2
    exact Relation.ReflTransGen.head h1 h2

/-- **The class is locally constant in continuous families.**  In a continuous family of links,
if the class of an embedded link of the family, with respect to a Markov relation, contains a
link `R₀`, then so do the classes of all nearby links of the family: the resolution moves
continuously with the link, and nearby positive links of the same shape are related. -/
theorem Class.eventually {E : PolyLink n → PolyLink n → Prop} (hE : MarkovRel E)
    {Q : X → PolyLink n} (hQ : ContFamily Q) {p₀ : X} (hemb : (Q p₀).Embedded)
    {R₀ : PolyLink n} (h : Class E (Q p₀) R₀) : ∀ᶠ p in 𝓝 p₀, Class E (Q p) R₀ := by
  obtain ⟨R₁, ⟨hchain, hpos⟩, hrel⟩ := h
  obtain ⟨R, hR, rfl, hev⟩ := eventually_reflTransGen_sawStep hchain Q hQ rfl hemb
  have hRemb : (R p₀).Embedded := embedded_of_reflTransGen_sawStep hchain hemb
  filter_upwards [hev, hR.eventually_rel hE hRemb hpos] with p h1 h2
  exact ⟨R p, ⟨h1, h2.2.1⟩, hE.trans (hE.symm h2.2.2) hrel⟩

end Continuation

end PolyLink
