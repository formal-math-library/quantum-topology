import Canon.Lemmas.PLAlexander.Plane
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Analysis.Normed.Order.Lattice
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Data.List.Rotate
import Mathlib.Data.Set.Finite.List
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Logic.Relation
import Mathlib.Data.Set.Card
import Mathlib.Data.List.Forall2
import Mathlib.Data.List.OfFn

section

/-
Triangles with a high apex: the key lemma of Alexander's braiding argument.
-/

/-!
# Triangles with a high apex

Let `A B` be a segment of 3-space and let a finite union of segments be given such that no point
of the union lies above a point of `A B`, apart from the points of `A B` itself.  Then a triangle
`A B C` whose apex `C` is high enough above a fixed point of the horizontal plane, not on the line
of the projection of `A B`, meets the union only in points of the segment `A B`.  The same holds
with "below" and a low apex.

* `PolyLink.triangle A B C`: the closed triangle with vertices `A B C`.
* `PolyLink.withHeight p h`: the point above or below `p` at height `h`.
* `PolyLink.exists_height_segment`: the statement for one segment of the union.
* `PolyLink.exists_height_finite`: the statement for a finite union of segments.
-/

namespace PolyLink

/-- The closed triangle with vertices `A`, `B`, `C`. -/
def triangle (A B C : R3) : Set R3 :=
  {p | ∃ a b c : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ a + b + c = 1 ∧ p = a • A + b • B + c • C}

/-- The point on the vertical line through `p` at height `h`. -/
noncomputable def withHeight (p : R3) (h : ℝ) : R3 := !₂[p 0, p 1, h]

@[simp] theorem withHeight_zero (p : R3) (h : ℝ) : withHeight p h 0 = p 0 := by simp [withHeight]

@[simp] theorem withHeight_one (p : R3) (h : ℝ) : withHeight p h 1 = p 1 := by simp [withHeight]

@[simp] theorem withHeight_two (p : R3) (h : ℝ) : withHeight p h 2 = h := by simp [withHeight]

theorem sameProj_withHeight (p : R3) (h : ℝ) : SameProj (withHeight p h) p := ⟨by simp, by simp⟩

theorem coord_of_mem_triangle {A B C p : R3} {a b c : ℝ} (h : p = a • A + b • B + c • C)
    (i : Fin 3) : p i = a * A i + b * B i + c * C i := by
  rw [h]; simp

/-- The segment `A B` is an edge of the triangle `A B C`. -/
theorem segment_subset_triangle (A B C : R3) : segment ℝ A B ⊆ triangle A B C := by
  rintro x ⟨a, b, ha, hb, hab, rfl⟩
  exact ⟨a, b, 0, ha, hb, le_refl 0, by linarith, by simp⟩

/-- The barycentric coordinate of a point of a triangle with respect to the vertex `C`, read off
from projected areas. -/
theorem area2_of_mem_triangle {A B C p : R3} {a b c : ℝ} (habc : a + b + c = 1)
    (h : p = a • A + b • B + c • C) :
    area2 A B p = c * area2 A B C ∧ area2 p B C = a * area2 A B C ∧
      area2 A p C = b * area2 A B C := by
  have h0 := coord_of_mem_triangle h 0
  have h1 := coord_of_mem_triangle h 1
  have ha : a = 1 - b - c := by linarith
  simp only [area2, h0, h1, ha]
  refine ⟨by ring, by ring, by ring⟩

/-- The segment `A C` is an edge of the triangle `A B C`. -/
theorem segment_left_subset_triangle (A B C : R3) : segment ℝ A C ⊆ triangle A B C := by
  rintro x ⟨a, c, ha, hc, hac, rfl⟩
  exact ⟨a, 0, c, ha, le_refl 0, hc, by linarith, by simp⟩

/-- The segment `C B` is an edge of the triangle `A B C`. -/
theorem segment_right_subset_triangle (A B C : R3) : segment ℝ C B ⊆ triangle A B C := by
  rintro x ⟨c, b, hc, hb, hcb, rfl⟩
  exact ⟨0, b, c, le_refl 0, hb, hc, by linarith, by simp [add_comm]⟩

/-- Moving the apex of a triangle to a point of the triangle makes the triangle smaller. -/
theorem triangle_subset_of_mem {A B C C' : R3} (h : C' ∈ triangle A B C) :
    triangle A B C' ⊆ triangle A B C := by
  obtain ⟨a', b', c', ha', hb', hc', hsum', rfl⟩ := h
  rintro x ⟨a, b, c, ha, hb, hc, hsum, rfl⟩
  refine ⟨a + c * a', b + c * b', c * c', by positivity, by positivity, by positivity, ?_, ?_⟩
  · have : a + c * a' + (b + c * b') + c * c' = a + b + c * (a' + b' + c') := by ring
    rw [this, hsum', mul_one, hsum]
  · module

/-- **Key lemma, for one segment.**  Let `Q₁ Q₂` be a segment none of whose points lies above
(for `σ = 1`; below for `σ = -1`) a point of the segment `A B`, except for the points of `A B`
itself.  Then for every apex at height `σ * H`, `H` large, over the projection of `C₀`, the
triangle `A B C` meets the segment `Q₁ Q₂` only in points of `A B`. -/
theorem exists_height_segment {A B C₀ Q₁ Q₂ : R3} (hΔ : area2 A B C₀ ≠ 0) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1)
    (hNA : ∀ q ∈ segment ℝ Q₁ Q₂, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
      0 < σ * (x 2 - q 2)) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → ∀ q ∈ segment ℝ Q₁ Q₂,
      q ∈ triangle A B (withHeight C₀ (σ * H)) → q ∈ segment ℝ A B := by
  have hσ2 : σ * σ = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  have hAB : ¬ SameProj A B := by
    intro h
    apply hΔ
    simp only [area2, h.1, h.2]; ring
  set Δ := area2 A B C₀ with hΔdef
  -- the point of the segment with parameter `s` and its barycentric coordinates
  set q : ℝ → R3 := fun s => Q₁ + s • (Q₂ - Q₁) with hq
  set a : ℝ → ℝ := fun s => area2 (q s) B C₀ / Δ with ha
  set b : ℝ → ℝ := fun s => area2 A (q s) C₀ / Δ with hb
  set c : ℝ → ℝ := fun s => area2 A B (q s) / Δ with hc
  set D : ℝ → ℝ := fun s => σ * (a s * A 2 + b s * B 2 - q s 2) with hD
  have hq_coord : ∀ s i, q s i = Q₁ i + s * (Q₂ i - Q₁ i) := fun s i => lineMap_apply' Q₁ Q₂ s i
  have habc : ∀ s, a s + b s + c s = 1 := by
    intro s
    simp only [ha, hb, hc]
    rw [← add_div, ← add_div, div_eq_one_iff_eq hΔ, hΔdef]
    simp only [area2]; ring
  -- affine interpolation of the coordinates
  have hinterp : ∀ (f : ℝ → ℝ), (∃ u v : ℝ, ∀ s, f s = u + s * v) → ∀ s₀ s₁ s : ℝ,
      (s₁ - s₀) * f s = (s₁ - s) * f s₀ + (s - s₀) * f s₁ := by
    rintro f ⟨u, v, hf⟩ s₀ s₁ s
    rw [hf s, hf s₀, hf s₁]; ring
  have ha_aff : ∃ u v : ℝ, ∀ s, a s = u + s * v := by
    refine ⟨area2 Q₁ B C₀ / Δ, (area2 Q₂ B C₀ - area2 Q₁ B C₀) / Δ, fun s => ?_⟩
    simp only [ha, area2, hq_coord]; field_simp; ring
  have hb_aff : ∃ u v : ℝ, ∀ s, b s = u + s * v := by
    refine ⟨area2 A Q₁ C₀ / Δ, (area2 A Q₂ C₀ - area2 A Q₁ C₀) / Δ, fun s => ?_⟩
    simp only [hb, area2, hq_coord]; field_simp; ring
  have hc_aff : ∃ u v : ℝ, ∀ s, c s = u + s * v := by
    refine ⟨area2 A B Q₁ / Δ, (area2 A B Q₂ - area2 A B Q₁) / Δ, fun s => ?_⟩
    simp only [hc, area2, hq_coord]; field_simp; ring
  have hD_aff : ∃ u v : ℝ, ∀ s, D s = u + s * v := by
    obtain ⟨ua, va, hua⟩ := ha_aff
    obtain ⟨ub, vb, hub⟩ := hb_aff
    refine ⟨σ * (ua * A 2 + ub * B 2 - Q₁ 2), σ * (va * A 2 + vb * B 2 - (Q₂ 2 - Q₁ 2)),
      fun s => ?_⟩
    simp only [hD, hua, hub, hq_coord]; ring
  have hg_aff : ∀ H : ℝ, ∃ u v : ℝ, ∀ s, D s + c s * H = u + s * v := by
    intro H
    obtain ⟨uD, vD, huD⟩ := hD_aff
    obtain ⟨uc, vc, huc⟩ := hc_aff
    exact ⟨uD + uc * H, vD + vc * H, fun s => by rw [huD, huc]; ring⟩
  -- continuity, for compactness of the set of parameters over the projected triangle
  have hcont : ∀ (f : ℝ → ℝ), (∃ u v : ℝ, ∀ s, f s = u + s * v) → Continuous f := by
    rintro f ⟨u, v, hf⟩
    have : f = fun s => u + s * v := funext hf
    rw [this]
    fun_prop
  set I : Set ℝ := {s | s ∈ Set.Icc (0 : ℝ) 1 ∧ 0 ≤ a s ∧ 0 ≤ b s ∧ 0 ≤ c s} with hI
  have hIclosed : IsClosed I := by
    have h1 : IsClosed {s : ℝ | 0 ≤ a s} := isClosed_le continuous_const (hcont a ha_aff)
    have h2 : IsClosed {s : ℝ | 0 ≤ b s} := isClosed_le continuous_const (hcont b hb_aff)
    have h3 : IsClosed {s : ℝ | 0 ≤ c s} := isClosed_le continuous_const (hcont c hc_aff)
    exact isClosed_Icc.inter (h1.inter (h2.inter h3))
  have hIsub : I ⊆ Set.Icc (0 : ℝ) 1 := fun s hs => hs.1
  have hIcompact : IsCompact I := isCompact_Icc.of_isClosed_subset hIclosed hIsub
  -- a point of the segment in the triangle has its parameter in `I` and vanishing `D + c H`
  have hmem : ∀ H s, s ∈ Set.Icc (0 : ℝ) 1 → q s ∈ triangle A B (withHeight C₀ (σ * H)) →
      s ∈ I ∧ D s + c s * H = 0 := by
    rintro H s hs ⟨a', b', c', ha', hb', hc', hsum, hp⟩
    obtain ⟨h1, h2, h3⟩ := area2_of_mem_triangle hsum hp
    have hΔ' : area2 A B (withHeight C₀ (σ * H)) = Δ :=
      area2_congr (SameProj.refl A) (SameProj.refl B) (sameProj_withHeight C₀ _)
    have e2 : area2 (q s) B (withHeight C₀ (σ * H)) = area2 (q s) B C₀ :=
      area2_congr (SameProj.refl _) (SameProj.refl B) (sameProj_withHeight C₀ _)
    have e3 : area2 A (q s) (withHeight C₀ (σ * H)) = area2 A (q s) C₀ :=
      area2_congr (SameProj.refl A) (SameProj.refl _) (sameProj_withHeight C₀ _)
    rw [hΔ'] at h1 h2 h3
    rw [e2] at h2
    rw [e3] at h3
    have hcs : c s = c' := by simp only [hc]; rw [h1]; field_simp
    have has : a s = a' := by simp only [ha]; rw [h2]; field_simp
    have hbs : b s = b' := by simp only [hb]; rw [h3]; field_simp
    refine ⟨⟨hs, by rw [has]; exact ha', by rw [hbs]; exact hb', by rw [hcs]; exact hc'⟩, ?_⟩
    have hz := coord_of_mem_triangle hp 2
    rw [withHeight_two] at hz
    simp only [hD]
    rw [has, hbs, hcs, hz]
    have : σ * (a' * A 2 + b' * B 2 - (a' * A 2 + b' * B 2 + c' * (σ * H))) + c' * H
        = c' * H * (1 - σ * σ) := by ring
    rw [this, hσ2]; ring
  by_cases hne : I.Nonempty
  swap
  · refine ⟨0, fun H _ x hx hxT => ?_⟩
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hx
    exact absurd ⟨s, (hmem H s ⟨hs0, hs1⟩ hxT).1⟩ hne
  -- the two extreme parameters
  have hs₀ : sInf I ∈ I := hIcompact.sInf_mem hne
  have hs₁ : sSup I ∈ I := hIcompact.sSup_mem hne
  have hbdd_below : BddBelow I := hIcompact.bddBelow
  have hbdd_above : BddAbove I := hIcompact.bddAbove
  -- at an extreme parameter the function `D + c H` is nonnegative for large `H`, and vanishes
  -- only at points of the segment `A B`
  have hend : ∀ t ∈ I, ∃ Ht : ℝ, ∀ H, Ht ≤ H →
      0 ≤ D t + c t * H ∧ (D t + c t * H = 0 → q t ∈ segment ℝ A B) := by
    rintro t ⟨ht01, hat, hbt, hct⟩
    rcases hct.lt_or_eq with hpos | hzero
    · refine ⟨(1 - D t) / c t, fun H hH => ?_⟩
      have h1 : 1 - D t ≤ c t * H := by
        have := mul_le_mul_of_nonneg_left hH hpos.le
        rwa [mul_div_cancel₀ _ hpos.ne'] at this
      have h2 : 0 < D t + c t * H := by linarith
      exact ⟨h2.le, fun h0 => absurd h0 h2.ne'⟩
    · refine ⟨0, fun H _ => ?_⟩
      have hab1 : a t + b t = 1 := by have := habc t; linarith
      set x : R3 := a t • A + b t • B with hx
      have hxseg : x ∈ segment ℝ A B := ⟨a t, b t, hat, hbt, hab1, rfl⟩
      have hx_coord : ∀ i, x i = a t * A i + b t * B i := fun i => by rw [hx]; simp
      -- barycentric reconstruction of the horizontal coordinates
      have hproj : SameProj (q t) x := by
        have hc0 : area2 A B (q t) = 0 := by
          have : c t = 0 := hzero.symm
          simp only [hc] at this
          exact (div_eq_zero_iff.1 this).resolve_right hΔ
        constructor
        · rw [hx_coord 0]
          simp only [ha, hb]
          field_simp
          simp only [area2] at hc0 ⊢
          simp only [hΔdef, area2]
          linear_combination (C₀ 0) * hc0
        · rw [hx_coord 1]
          simp only [ha, hb]
          field_simp
          simp only [area2] at hc0 ⊢
          simp only [hΔdef, area2]
          linear_combination (C₀ 1) * hc0
      have hDt : D t + c t * H = σ * (x 2 - q t 2) := by
        rw [← hzero, hx_coord 2]; simp only [hD]; ring
      have hqseg : q t ∈ segment ℝ Q₁ Q₂ := mem_segment_iff.2 ⟨t, ht01.1, ht01.2, rfl⟩
      by_cases hqAB : q t ∈ segment ℝ A B
      · have : q t = x := eq_of_sameProj_of_mem_segment hAB hqAB hxseg hproj
        rw [hDt, this]
        simp [hqAB, ← this]
      · have := hNA (q t) hqseg hqAB x hxseg hproj
        rw [hDt]
        exact ⟨this.le, fun h0 => absurd h0 this.ne'⟩
  obtain ⟨H₀, hH₀⟩ := hend _ hs₀
  obtain ⟨H₁, hH₁⟩ := hend _ hs₁
  refine ⟨max H₀ H₁, fun H hH x hx hxT => ?_⟩
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hx
  obtain ⟨hsI, hg⟩ := hmem H s ⟨hs0, hs1⟩ hxT
  obtain ⟨hg₀, hq₀⟩ := hH₀ H (le_trans (le_max_left _ _) hH)
  obtain ⟨hg₁, hq₁⟩ := hH₁ H (le_trans (le_max_right _ _) hH)
  have hle₀ : sInf I ≤ s := csInf_le hbdd_below hsI
  have hle₁ : s ≤ sSup I := le_csSup hbdd_above hsI
  have hid := hinterp (fun s => D s + c s * H) (hg_aff H) (sInf I) (sSup I) s
  simp only [hg, mul_zero] at hid
  have hz₀ : (sSup I - s) * (D (sInf I) + c (sInf I) * H) = 0 := by
    have h1 : 0 ≤ (sSup I - s) * (D (sInf I) + c (sInf I) * H) :=
      mul_nonneg (by linarith) hg₀
    have h2 : 0 ≤ (s - sInf I) * (D (sSup I) + c (sSup I) * H) :=
      mul_nonneg (by linarith) hg₁
    linarith
  have hz₁ : (s - sInf I) * (D (sSup I) + c (sSup I) * H) = 0 := by linarith
  change q s ∈ segment ℝ A B
  rcases mul_eq_zero.1 hz₀ with h | h
  · have : s = sSup I := by linarith
    rcases mul_eq_zero.1 hz₁ with h' | h'
    · have hs : s = sInf I := by linarith
      rw [hs]
      apply hq₀
      rw [← hs]
      exact hg
    · rw [this]; exact hq₁ h'
  · rcases mul_eq_zero.1 hz₁ with h' | h'
    · have : s = sInf I := by linarith
      rw [this]; exact hq₀ h
    · -- strictly between: the point is on the segment between two points of `A B`
      have hsub : segment ℝ (q (sInf I)) (q (sSup I)) ⊆ segment ℝ A B :=
        (convex_segment A B).segment_subset (hq₀ h) (hq₁ h')
      apply hsub
      by_cases hdeg : sSup I = sInf I
      · have : s = sInf I := le_antisymm (by linarith) hle₀
        rw [this]; exact left_mem_segment ℝ _ _
      · have hpos : 0 < sSup I - sInf I :=
          lt_of_le_of_ne (by linarith) (fun h => hdeg (by linarith))
        refine mem_segment_iff.2 ⟨(s - sInf I) / (sSup I - sInf I), ?_, ?_, ?_⟩
        · exact div_nonneg (by linarith) hpos.le
        · rw [div_le_one hpos]; linarith
        · apply ext3 <;>
          · simp only [hq, lineMap_apply']
            field_simp
            ring

/-- **Key lemma.**  Let a finite family of segments be given none of whose points lies above
(for `σ = 1`; below for `σ = -1`) a point of the segment `A B`, except for the points of `A B`
itself.  Then for every apex at height `σ * H`, `H` large, over the projection of `C₀`, the
triangle `A B C` meets the segments of the family only in points of `A B`. -/
theorem exists_height_finite {A B C₀ : R3} (hΔ : area2 A B C₀ ≠ 0) {σ : ℝ}
    (hσ : σ = 1 ∨ σ = -1) {S : Set (R3 × R3)} (hS : S.Finite)
    (hNA : ∀ e ∈ S, ∀ q ∈ segment ℝ e.1 e.2, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B,
      SameProj q x → 0 < σ * (x 2 - q 2)) :
    ∃ H₀ : ℝ, ∀ H, H₀ ≤ H → ∀ e ∈ S, ∀ q ∈ segment ℝ e.1 e.2,
      q ∈ triangle A B (withHeight C₀ (σ * H)) → q ∈ segment ℝ A B := by
  have h1 : ∀ e : R3 × R3, ∃ H₀ : ℝ, e ∈ S → ∀ H, H₀ ≤ H → ∀ q ∈ segment ℝ e.1 e.2,
      q ∈ triangle A B (withHeight C₀ (σ * H)) → q ∈ segment ℝ A B := by
    intro e
    by_cases he : e ∈ S
    · obtain ⟨H₀, hH₀⟩ := exists_height_segment hΔ hσ (hNA e he)
      exact ⟨H₀, fun _ => hH₀⟩
    · exact ⟨0, fun h => absurd h he⟩
  choose f hf using h1
  obtain ⟨M, hM⟩ := (hS.image f).bddAbove
  refine ⟨M, fun H hH e he => hf e he H (le_trans (hM ⟨e, he, rfl⟩) hH)⟩

end PolyLink


end

section

/-
Polygonal links in 3-space: vertex lists, edges, embeddedness.
-/

/-!
# Polygonal links

A polygonal link with `n` components is given by the cyclic list of vertices of each component.

* `PolyLink n`: the type of such vertex data.
* `PolyLink.edgeList l`: the edges of the closed polygon with vertex list `l`.
* `PolyLink.edges P`, `PolyLink.carrier P`: the set of edges and the point set of `P`.
* `PolyLink.Embedded P`: the polygons are simple closed, pairwise disjoint curves.
-/

/-- Vertex data of a polygonal link with `n` components in 3-space: the cyclic list of vertices
of each component. -/
abbrev PolyLink (n : ℕ) : Type := Fin n → List PolyLink.R3

namespace PolyLink

/-- The edges of the closed polygon with vertex list `l`: the pairs of cyclically consecutive
vertices. -/
def edgeList (l : List R3) : List (R3 × R3) := l.zip (l.rotate 1)

theorem edgeList_cons_cons (A B : R3) (l : List R3) :
    edgeList (A :: B :: l) = (A, B) :: (B :: l).zip (l ++ [A]) := by
  simp [edgeList, List.rotate_cons_succ]

theorem edgeList_cons_cons_cons (A C B : R3) (l : List R3) :
    edgeList (A :: C :: B :: l) = (A, C) :: (C, B) :: (B :: l).zip (l ++ [A]) := by
  simp [edgeList, List.rotate_cons_succ]

theorem length_edgeList (l : List R3) : (edgeList l).length = l.length := by
  simp [edgeList]

/-- Rotating the vertex list rotates the list of edges. -/
theorem edgeList_rotate (l : List R3) (k : ℕ) : edgeList (l.rotate k) = (edgeList l).rotate k := by
  unfold edgeList
  rw [List.zip_eq_zipWith, List.zip_eq_zipWith,
    List.zipWith_rotate_distrib _ _ _ _ (by simp), List.rotate_rotate, List.rotate_rotate,
    add_comm]

/-- The edges of a closed polygon do not depend on the vertex at which its list starts. -/
theorem mem_edgeList_of_isRotated {l l' : List R3} (h : l.IsRotated l') {e : R3 × R3} :
    e ∈ edgeList l ↔ e ∈ edgeList l' := by
  obtain ⟨k, rfl⟩ := h
  rw [edgeList_rotate, List.mem_rotate]

theorem fst_mem_of_mem_edgeList {l : List R3} {e : R3 × R3} (h : e ∈ edgeList l) : e.1 ∈ l :=
  (List.of_mem_zip (a := e.1) (b := e.2) h).1

theorem snd_mem_of_mem_edgeList {l : List R3} {e : R3 × R3} (h : e ∈ edgeList l) : e.2 ∈ l :=
  List.mem_rotate.1 (List.of_mem_zip (a := e.1) (b := e.2) h).2

/-- Every vertex is the starting point of an edge. -/
theorem exists_mem_edgeList_of_mem {l : List R3} {v : R3} (h : v ∈ l) :
    ∃ w, (v, w) ∈ edgeList l := by
  have h1 : (edgeList l).map Prod.fst = l := List.map_fst_zip (by simp)
  rw [← h1] at h
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 h
  exact ⟨e.2, he⟩

/-- An edge of a closed polygon with at least two vertices is the first edge of a rotation of the
vertex list. -/
theorem exists_isRotated_of_mem_edgeList {l : List R3} (hl : 2 ≤ l.length) {A B : R3}
    (h : (A, B) ∈ edgeList l) : ∃ l', l.IsRotated (A :: B :: l') := by
  obtain ⟨k, hk, hkAB⟩ := List.mem_iff_getElem.1 h
  have hk' : k < l.length := by rwa [length_edgeList] at hk
  have h1 : (edgeList (l.rotate k)).head? = some (A, B) := by
    rw [edgeList_rotate, List.head?_rotate hk, List.getElem?_eq_getElem hk, hkAB]
  have h2 : 2 ≤ (l.rotate k).length := by rwa [List.length_rotate]
  match hm : l.rotate k, h2 with
  | X :: Y :: l', _ =>
    rw [hm, edgeList_cons_cons] at h1
    simp only [List.head?_cons, Option.some.injEq, Prod.mk.injEq] at h1
    obtain ⟨rfl, rfl⟩ := h1
    exact ⟨l', k, hm⟩

variable {n : ℕ}

/-- The set of edges of a polygonal link, as ordered pairs of end points. -/
def edges (P : PolyLink n) : Set (R3 × R3) := {e | ∃ i, e ∈ edgeList (P i)}

/-- The point set of a polygonal link: the union of its closed edges. -/
def carrier (P : PolyLink n) : Set R3 := {x | ∃ e ∈ P.edges, x ∈ segment ℝ e.1 e.2}

theorem finite_edges (P : PolyLink n) : P.edges.Finite := by
  have : P.edges = ⋃ i, {e | e ∈ edgeList (P i)} := by
    ext e; simp [edges]
  rw [this]
  exact Set.finite_iUnion fun i => List.finite_toSet _

/-- A polygonal link is embedded: every component has at least three vertices, no vertex is
repeated within a component or shared by two components, and two distinct closed edges meet at
most in a common end point. -/
structure Embedded (P : PolyLink n) : Prop where
  /-- Every component has at least three vertices. -/
  three_le : ∀ i, 3 ≤ (P i).length
  /-- No vertex is repeated within a component. -/
  nodup : ∀ i, (P i).Nodup
  /-- No vertex is shared by two components. -/
  disjoint : ∀ i j, i ≠ j → ∀ v ∈ P i, v ∉ P j
  /-- Two distinct closed edges meet at most in a common end point. -/
  inter : ∀ e ∈ P.edges, ∀ e' ∈ P.edges, e ≠ e' → ∀ x, x ∈ segment ℝ e.1 e.2 →
    x ∈ segment ℝ e'.1 e'.2 → (x = e.1 ∨ x = e.2) ∧ (x = e'.1 ∨ x = e'.2)

theorem mem_edges_of_isRotated {P : PolyLink n} {i : Fin n} {A B : R3} {l : List R3}
    (h : (P i).IsRotated (A :: B :: l)) : (A, B) ∈ P.edges :=
  ⟨i, (mem_edgeList_of_isRotated h).2 (by simp [edgeList_cons_cons])⟩

theorem Embedded.exists_isRotated {P : PolyLink n} (hP : P.Embedded) {A B : R3}
    (h : (A, B) ∈ P.edges) : ∃ i l, (P i).IsRotated (A :: B :: l) := by
  obtain ⟨i, hi⟩ := h
  obtain ⟨l, hl⟩ := exists_isRotated_of_mem_edgeList (le_trans (by norm_num) (hP.three_le i)) hi
  exact ⟨i, l, hl⟩

/-- The end points of an edge of an embedded polygonal link are distinct. -/
theorem Embedded.fst_ne_snd {P : PolyLink n} (hP : P.Embedded) {e : R3 × R3} (h : e ∈ P.edges) :
    e.1 ≠ e.2 := by
  obtain ⟨i, l, hl⟩ := hP.exists_isRotated (A := e.1) (B := e.2) h
  have := hl.nodup_iff.1 (hP.nodup i)
  intro h12
  rw [h12] at this
  simp at this

theorem left_mem_carrier {P : PolyLink n} {e : R3 × R3} (h : e ∈ P.edges) : e.1 ∈ P.carrier :=
  ⟨e, h, left_mem_segment ℝ _ _⟩

theorem right_mem_carrier {P : PolyLink n} {e : R3 × R3} (h : e ∈ P.edges) : e.2 ∈ P.carrier :=
  ⟨e, h, right_mem_segment ℝ _ _⟩

theorem segment_subset_carrier {P : PolyLink n} {e : R3 × R3} (h : e ∈ P.edges) :
    segment ℝ e.1 e.2 ⊆ P.carrier := fun _ hx => ⟨e, h, hx⟩

/-- Every vertex of a polygonal link is the starting point of an edge. -/
theorem exists_mem_edges_of_mem {P : PolyLink n} {i : Fin n} {v : R3} (h : v ∈ P i) :
    ∃ w, (v, w) ∈ P.edges := by
  obtain ⟨w, hw⟩ := exists_mem_edgeList_of_mem h
  exact ⟨w, i, hw⟩

/-- A vertex of an embedded polygonal link that lies on an edge is an end point of it. -/
theorem Embedded.eq_of_mem_segment {P : PolyLink n} (hP : P.Embedded) {i : Fin n} {v : R3}
    (hv : v ∈ P i) {e : R3 × R3} (he : e ∈ P.edges) (hve : v ∈ segment ℝ e.1 e.2) :
    v = e.1 ∨ v = e.2 := by
  obtain ⟨w, hw⟩ := exists_mem_edges_of_mem hv
  by_cases h : e = (v, w)
  · left; rw [h]
  · exact (hP.inter e he (v, w) hw h v hve (left_mem_segment ℝ _ _)).1

end PolyLink


end

section

/-
Moves of polygonal links: subdivision of an edge and the triangle move.
-/

/-!
# Moves of polygonal links

A polygonal link is changed by putting a new vertex `C` in between the end points of an edge
`A B`, either on the edge (subdivision) or as the apex of a triangle `A B C` that meets the link
only in the edge `A B` (triangle move).  Both moves keep the link embedded.

* `PolyLink.NoFold A C B`: the broken line `A C B` does not fold back at `C`.
* `PolyLink.Embedded.insert_vertex`: insertion of a vertex keeps a link embedded under a criterion.
* `PolyLink.Move P P'`: the link `P'` arises from `P` by a subdivision or a triangle move.
* `PolyLink.Move.embedded`: moves keep links embedded.
* `PolyLink.Embedded.insert_lineMap`: the family of polygons sliding the new vertex of a
  triangle move from a point of the old edge to the apex consists of embedded links.
-/

namespace PolyLink

/-- The broken line from `A` over `C` to `B` does not fold back at `C`: the vectors from `A` to
`C` and from `C` to `B` are nonzero and do not point in opposite directions. -/
def NoFold (A C B : R3) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a • (C - A) + b • (B - C) = 0 → a = 0 ∧ b = 0

theorem NoFold.ne_left {A C B : R3} (h : NoFold A C B) : C ≠ A := by
  rintro rfl
  have := (h 1 0 zero_le_one le_rfl (by simp)).1
  exact one_ne_zero this

theorem NoFold.ne_right {A C B : R3} (h : NoFold A C B) : C ≠ B := by
  rintro rfl
  have := (h 0 1 le_rfl zero_le_one (by simp)).2
  exact one_ne_zero this

/-- If the broken line `A C B` does not fold back, `B` is not on the segment `A C`. -/
theorem NoFold.right_notMem {A C B : R3} (h : NoFold A C B) : B ∉ segment ℝ A C := by
  intro hB
  obtain ⟨t, -, ht1, hBt⟩ := mem_segment_iff.1 hB
  have := (h (1 - t) 1 (by linarith) zero_le_one (by rw [hBt]; module)).2
  exact one_ne_zero this

/-- If the broken line `A C B` does not fold back, `A` is not on the segment `C B`. -/
theorem NoFold.left_notMem {A C B : R3} (h : NoFold A C B) : A ∉ segment ℝ C B := by
  intro hA
  obtain ⟨t, ht0, -, hAt⟩ := mem_segment_iff.1 hA
  have := (h 1 t zero_le_one ht0 (by nth_rewrite 1 [hAt]; module)).1
  exact one_ne_zero this

/-- If the broken line `A C B` does not fold back, its two segments only meet in `C`. -/
theorem NoFold.eq_of_mem {A C B x : R3} (h : NoFold A C B) (h1 : x ∈ segment ℝ A C)
    (h2 : x ∈ segment ℝ C B) : x = C := by
  obtain ⟨t, -, ht1, hxt⟩ := mem_segment_iff.1 h1
  obtain ⟨t', ht0', -, hxt'⟩ := mem_segment_iff.1 h2
  have key : (1 - t) • (C - A) + t' • (B - C) = 0 := by
    have : A + t • (C - A) = C + t' • (B - C) := by rw [← hxt, ← hxt']
    have h3 : (1 - t) • (C - A) + t' • (B - C) = (C + t' • (B - C)) - (A + t • (C - A)) := by
      module
    rw [h3, this, sub_self]
  have := (h (1 - t) t' (by linarith) ht0' key).2
  rw [hxt', this, zero_smul, add_zero]

/-- An interior point of a nondegenerate segment does not fold it. -/
theorem noFold_of_mem_openSegment {A B C : R3} (hAB : A ≠ B) (hC : C ∈ openSegment ℝ A B) :
    NoFold A C B := by
  obtain ⟨c, hc0, hc1, rfl⟩ := mem_openSegment_iff.1 hC
  intro a b ha hb hab
  have h1 : (a * c + b * (1 - c)) • (B - A) = 0 := by
    rw [← hab]; module
  rcases smul_eq_zero.1 h1 with h | h
  · have h2 : 0 ≤ a * c := mul_nonneg ha hc0.le
    have h3 : 0 ≤ b * (1 - c) := mul_nonneg hb (by linarith)
    have h4 : a * c = 0 := by linarith
    have h5 : b * (1 - c) = 0 := by linarith
    exact ⟨(mul_eq_zero.1 h4).resolve_right hc0.ne', (mul_eq_zero.1 h5).resolve_right (by linarith)⟩
  · exact absurd (sub_eq_zero.1 h).symm hAB

/-- A point off the line through two distinct points `A`, `B` does not fold the broken line
`A C B`. -/
theorem noFold_of_not_collinear {A B C : R3} (hAB : A ≠ B) (hC : ∀ t : ℝ, C ≠ A + t • (B - A)) :
    NoFold A C B := by
  intro a b ha hb hab
  by_cases hne : a = b
  · subst hne
    have h1 : a • (B - A) = 0 := by rw [← hab]; module
    rcases smul_eq_zero.1 h1 with h | h
    · exact ⟨h, h⟩
    · exact absurd (sub_eq_zero.1 h).symm hAB
  · exfalso
    have hab' : a - b ≠ 0 := sub_ne_zero.2 hne
    apply hC (-b / (a - b))
    have h1 : (a - b) • C = (a - b) • (A + (-b / (a - b)) • (B - A)) := by
      have h2 : (a - b) • (A + (-b / (a - b)) • (B - A)) = (a - b) • A + (-b) • (B - A) := by
        rw [smul_add, smul_smul, mul_div_cancel₀ _ hab']
      rw [h2]
      have h3 : (a - b) • C - ((a - b) • A + (-b) • (B - A)) = a • (C - A) + b • (B - C) := by
        module
      rw [← sub_eq_zero, h3, hab]
    exact smul_right_injective _ hab' h1

/-- A point of a segment cuts it into two segments. -/
theorem segment_union_of_mem {A B C : R3} (hC : C ∈ segment ℝ A B) :
    segment ℝ A C ∪ segment ℝ C B = segment ℝ A B := by
  apply Set.Subset.antisymm
  · apply Set.union_subset
    · exact (convex_segment A B).segment_subset (left_mem_segment ℝ A B) hC
    · exact (convex_segment A B).segment_subset hC (right_mem_segment ℝ A B)
  · intro x hx
    obtain ⟨c, hc0, hc1, rfl⟩ := mem_segment_iff.1 hC
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hx
    rcases le_or_gt s c with hsc | hsc
    · left
      rcases hc0.eq_or_lt with rfl | hcpos
      · have : s = 0 := le_antisymm hsc hs0
        rw [this, zero_smul, add_zero]
        exact left_mem_segment ℝ _ _
      · refine mem_segment_iff.2 ⟨s / c, div_nonneg hs0 hcpos.le, (div_le_one hcpos).2 hsc, ?_⟩
        have : A + c • (B - A) - A = c • (B - A) := by module
        rw [this, smul_smul, div_mul_cancel₀ _ hcpos.ne']
    · right
      have hc1' : 0 < 1 - c := by linarith
      refine mem_segment_iff.2 ⟨(s - c) / (1 - c), div_nonneg (by linarith) hc1'.le,
        (div_le_one hc1').2 (by linarith), ?_⟩
      have : B - (A + c • (B - A)) = (1 - c) • (B - A) := by module
      rw [this, smul_smul, div_mul_cancel₀ _ hc1'.ne']
      module

variable {n : ℕ}

section Insert

variable {P : PolyLink n} {i : Fin n} {A B : R3} {l : List R3}

/-- The edges of a polygonal link after a new vertex `C` is put in between the end points of the
edge `A B`. -/
theorem mem_edges_insert (hP : P.Embedded) (h : (P i).IsRotated (A :: B :: l)) (C : R3)
    {e : R3 × R3} :
    e ∈ edges (Function.update P i (A :: C :: B :: l)) ↔
      e = (A, C) ∨ e = (C, B) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) := by
  have hnd : (A :: B :: l).Nodup := h.nodup_iff.1 (hP.nodup i)
  have hA : A ∈ P i := h.mem_iff.2 (by simp)
  have hT : ∀ e ∈ (B :: l).zip (l ++ [A]), e ≠ (A, B) := by
    rintro e he rfl
    have h1 := (List.of_mem_zip he).1
    exact (List.nodup_cons.1 hnd).1 h1
  constructor
  · rintro ⟨j, hj⟩
    by_cases hji : j = i
    · subst hji
      rw [Function.update_self, edgeList_cons_cons_cons] at hj
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Or.inl rfl
      rcases List.mem_cons.1 hj with rfl | hj
      · exact Or.inr (Or.inl rfl)
      · refine Or.inr (Or.inr ⟨⟨j, (mem_edgeList_of_isRotated h).2 ?_⟩, hT e hj⟩)
        rw [edgeList_cons_cons]
        exact List.mem_cons_of_mem _ hj
    · rw [Function.update_of_ne hji] at hj
      refine Or.inr (Or.inr ⟨⟨j, hj⟩, ?_⟩)
      rintro rfl
      exact hP.disjoint j i hji A (fst_mem_of_mem_edgeList hj) hA
  · rintro (rfl | rfl | ⟨⟨j, hj⟩, hne⟩)
    · exact ⟨i, by rw [Function.update_self, edgeList_cons_cons_cons]; simp⟩
    · exact ⟨i, by rw [Function.update_self, edgeList_cons_cons_cons]; simp⟩
    · by_cases hji : j = i
      · subst hji
        rw [mem_edgeList_of_isRotated h, edgeList_cons_cons] at hj
        rcases List.mem_cons.1 hj with rfl | hj
        · exact absurd rfl hne
        · refine ⟨j, ?_⟩
          rw [Function.update_self, edgeList_cons_cons_cons]
          exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hj)
      · exact ⟨j, by rwa [Function.update_of_ne hji]⟩

/-- The point set after a new vertex is put in: nothing is added except the two new edges. -/
theorem carrier_insert_subset (hP : P.Embedded) (h : (P i).IsRotated (A :: B :: l)) (C : R3) :
    carrier (Function.update P i (A :: C :: B :: l)) ⊆
      P.carrier ∪ (segment ℝ A C ∪ segment ℝ C B) := by
  rintro x ⟨e, he, hx⟩
  rcases (mem_edges_insert hP h C).1 he with rfl | rfl | ⟨he', -⟩
  · exact Or.inr (Or.inl hx)
  · exact Or.inr (Or.inr hx)
  · exact Or.inl ⟨e, he', hx⟩

/-- The point set after a new vertex is put in: nothing is lost except the old edge. -/
theorem carrier_subset_insert (hP : P.Embedded) (h : (P i).IsRotated (A :: B :: l)) (C : R3) :
    P.carrier ⊆ carrier (Function.update P i (A :: C :: B :: l)) ∪ segment ℝ A B := by
  rintro x ⟨e, he, hx⟩
  by_cases heq : e = (A, B)
  · subst heq
    exact Or.inr hx
  · exact Or.inl ⟨e, (mem_edges_insert hP h C).2 (Or.inr (Or.inr ⟨he, heq⟩)), hx⟩

theorem segment_left_subset_carrier_insert (hP : P.Embedded) (h : (P i).IsRotated (A :: B :: l))
    (C : R3) : segment ℝ A C ⊆ carrier (Function.update P i (A :: C :: B :: l)) :=
  fun _ hx => ⟨(A, C), (mem_edges_insert hP h C).2 (Or.inl rfl), hx⟩

theorem segment_right_subset_carrier_insert (hP : P.Embedded) (h : (P i).IsRotated (A :: B :: l))
    (C : R3) : segment ℝ C B ⊆ carrier (Function.update P i (A :: C :: B :: l)) :=
  fun _ hx => ⟨(C, B), (mem_edges_insert hP h C).2 (Or.inr (Or.inl rfl)), hx⟩

/-- Subdividing an edge does not change the point set. -/
theorem carrier_insert_of_mem_segment (hP : P.Embedded) (h : (P i).IsRotated (A :: B :: l))
    {C : R3} (hC : C ∈ segment ℝ A B) :
    carrier (Function.update P i (A :: C :: B :: l)) = P.carrier := by
  have hAB : segment ℝ A B ⊆ P.carrier :=
    segment_subset_carrier (e := (A, B)) (mem_edges_of_isRotated h)
  apply Set.Subset.antisymm
  · refine (carrier_insert_subset hP h C).trans (Set.union_subset le_rfl ?_)
    rw [segment_union_of_mem hC]
    exact hAB
  · refine (carrier_subset_insert hP h C).trans (Set.union_subset le_rfl ?_)
    rw [← segment_union_of_mem hC]
    exact Set.union_subset (segment_left_subset_carrier_insert hP h C)
      (segment_right_subset_carrier_insert hP h C)

/-- **Insertion of a vertex keeps a polygonal link embedded**, if the two new edges do not fold
back and meet the old link only in points of the edge they replace. -/
theorem Embedded.insert_vertex (hP : P.Embedded) (h : (P i).IsRotated (A :: B :: l)) {C : R3}
    (hfold : NoFold A C B)
    (hT : ∀ x, x ∈ segment ℝ A C ∨ x ∈ segment ℝ C B → x ∈ P.carrier → x ∈ segment ℝ A B) :
    Embedded (Function.update P i (A :: C :: B :: l)) := by
  have hnd : (A :: B :: l).Nodup := h.nodup_iff.1 (hP.nodup i)
  have hABe : (A, B) ∈ P.edges := mem_edges_of_isRotated h
  have hlen : (P i).length = (A :: B :: l).length := h.perm.length_eq
  -- the new vertex is not an old one
  have hCnew : ∀ j, C ∉ P j := by
    intro j hj
    obtain ⟨w, hw⟩ := exists_mem_edges_of_mem hj
    have hCc : C ∈ P.carrier := left_mem_carrier hw
    have hCAB : C ∈ segment ℝ A B := hT C (Or.inl (right_mem_segment ℝ A C)) hCc
    rcases hP.eq_of_mem_segment hj hABe hCAB with h1 | h1
    · exact hfold.ne_left h1
    · exact hfold.ne_right h1
  refine ⟨fun j => ?_, fun j => ?_, fun j k hjk v hv hv' => ?_, ?_⟩
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      simp
    · rw [Function.update_of_ne hji]
      exact hP.three_le j
  · by_cases hji : j = i
    · subst hji
      rw [Function.update_self]
      have hC : C ∉ A :: B :: l := fun hC => hCnew j (h.mem_iff.2 hC)
      rw [List.nodup_cons] at hnd ⊢
      refine ⟨?_, List.nodup_cons.2 ⟨fun hC' => hC (List.mem_cons_of_mem _ hC'), hnd.2⟩⟩
      intro hA
      rcases List.mem_cons.1 hA with hA | hA
      · exact hfold.ne_left hA.symm
      · exact hnd.1 hA
    · rw [Function.update_of_ne hji]
      exact hP.nodup j
  · -- a vertex of the new list is `C` or an old vertex of the same component
    have hmem : ∀ v, v ∈ A :: C :: B :: l → v = C ∨ v ∈ P i := by
      intro v hv
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inr (h.mem_iff.2 (by simp))
      rcases List.mem_cons.1 hv with rfl | hv
      · exact Or.inl rfl
      · exact Or.inr (h.mem_iff.2 (List.mem_cons_of_mem _ hv))
    by_cases hji : j = i
    · subst hji
      have hkj : k ≠ j := fun h => hjk h.symm
      rw [Function.update_self] at hv
      rw [Function.update_of_ne hkj] at hv'
      rcases hmem v hv with rfl | hv
      · exact hCnew k hv'
      · exact hP.disjoint j k hjk v hv hv'
    · rw [Function.update_of_ne hji] at hv
      by_cases hki : k = i
      · subst hki
        rw [Function.update_self] at hv'
        rcases hmem v hv' with rfl | hv'
        · exact hCnew j hv
        · exact hP.disjoint j k hjk v hv hv'
      · rw [Function.update_of_ne hki] at hv'
        exact hP.disjoint j k hjk v hv hv'
  · -- intersections of edges
    have hAC : ∀ e ∈ P.edges, e ≠ (A, B) → ∀ x, x ∈ segment ℝ A C → x ∈ segment ℝ e.1 e.2 →
        x = A ∧ (x = e.1 ∨ x = e.2) := by
      intro e he hne x hx hxe
      have hxAB : x ∈ segment ℝ A B := hT x (Or.inl hx) ⟨e, he, hxe⟩
      have := hP.inter (A, B) hABe e he (Ne.symm hne) x hxAB hxe
      refine ⟨this.1.resolve_right ?_, this.2⟩
      rintro rfl
      exact hfold.right_notMem hx
    have hCB : ∀ e ∈ P.edges, e ≠ (A, B) → ∀ x, x ∈ segment ℝ C B → x ∈ segment ℝ e.1 e.2 →
        x = B ∧ (x = e.1 ∨ x = e.2) := by
      intro e he hne x hx hxe
      have hxAB : x ∈ segment ℝ A B := hT x (Or.inr hx) ⟨e, he, hxe⟩
      have := hP.inter (A, B) hABe e he (Ne.symm hne) x hxAB hxe
      refine ⟨this.1.resolve_left ?_, this.2⟩
      rintro rfl
      exact hfold.left_notMem hx
    intro e he e' he' hee' x hx hx'
    rcases (mem_edges_insert hP h C).1 he with rfl | rfl | ⟨he1, he2⟩ <;>
    rcases (mem_edges_insert hP h C).1 he' with rfl | rfl | ⟨he1', he2'⟩
    · exact absurd rfl hee'
    · have := hfold.eq_of_mem hx hx'
      exact ⟨Or.inr this, Or.inl this⟩
    · have := hAC e' he1' he2' x hx hx'
      exact ⟨Or.inl this.1, this.2⟩
    · have := hfold.eq_of_mem hx' hx
      exact ⟨Or.inl this, Or.inr this⟩
    · exact absurd rfl hee'
    · have := hCB e' he1' he2' x hx hx'
      exact ⟨Or.inr this.1, this.2⟩
    · have := hAC e he1 he2 x hx' hx
      exact ⟨this.2, Or.inl this.1⟩
    · have := hCB e he1 he2 x hx' hx
      exact ⟨this.2, Or.inr this.1⟩
    · exact hP.inter e he1 e' he1' hee' x hx hx'

end Insert

/-- The polygonal link `P'` arises from `P` by one move: a new vertex `C` is put in between the
end points `A`, `B` of an edge, where either `C` is an interior point of the edge (subdivision),
or `C` is off the line through `A` and `B` and the triangle `A B C` meets `P` only in points of
the edge `A B` (triangle move). -/
def Move (P P' : PolyLink n) : Prop :=
  ∃ (i : Fin n) (A B C : R3) (l : List R3), (P i).IsRotated (A :: B :: l) ∧
    P' = Function.update P i (A :: C :: B :: l) ∧
    (C ∈ openSegment ℝ A B ∨
      ((∀ t : ℝ, C ≠ A + t • (B - A)) ∧
        ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B))

/-- Subdividing an edge of an embedded polygonal link gives an embedded polygonal link. -/
theorem Embedded.insert_of_mem_openSegment {P : PolyLink n} (hP : P.Embedded) {i : Fin n}
    {A B C : R3} {l : List R3} (h : (P i).IsRotated (A :: B :: l))
    (hC : C ∈ openSegment ℝ A B) : Embedded (Function.update P i (A :: C :: B :: l)) := by
  have hAB : A ≠ B := hP.fst_ne_snd (e := (A, B)) (mem_edges_of_isRotated h)
  have hCs : C ∈ segment ℝ A B := openSegment_subset_segment ℝ A B hC
  refine hP.insert_vertex h (noFold_of_mem_openSegment hAB hC) fun x hx _ => ?_
  rw [← segment_union_of_mem hCs]
  exact hx

/-- A triangle move on an embedded polygonal link gives an embedded polygonal link. -/
theorem Embedded.insert_of_triangle {P : PolyLink n} (hP : P.Embedded) {i : Fin n}
    {A B C : R3} {l : List R3} (h : (P i).IsRotated (A :: B :: l))
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hT : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) :
    Embedded (Function.update P i (A :: C :: B :: l)) := by
  have hAB : A ≠ B := hP.fst_ne_snd (e := (A, B)) (mem_edges_of_isRotated h)
  refine hP.insert_vertex h (noFold_of_not_collinear hAB hC) fun x hx hxP => hT x ?_ hxP
  rcases hx with hx | hx
  · exact segment_left_subset_triangle A B C hx
  · exact segment_right_subset_triangle A B C hx

/-- **Moves keep polygonal links embedded.** -/
theorem Move.embedded {P P' : PolyLink n} (h : Move P P') (hP : P.Embedded) : P'.Embedded := by
  obtain ⟨i, A, B, C, l, hrot, rfl, hC | ⟨hC, hT⟩⟩ := h
  · exact hP.insert_of_mem_openSegment hrot hC
  · exact hP.insert_of_triangle hrot hC hT

/-- In a triangle move with apex `C`, slide the new vertex along the segment from an interior
point `M` of the old edge to `C`: all polygonal links on the way are embedded. -/
theorem Embedded.insert_lineMap {P : PolyLink n} (hP : P.Embedded) {i : Fin n}
    {A B C M : R3} {l : List R3} (h : (P i).IsRotated (A :: B :: l))
    (hC : ∀ t : ℝ, C ≠ A + t • (B - A))
    (hT : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B)
    (hM : M ∈ openSegment ℝ A B) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    Embedded (Function.update P i (A :: AffineMap.lineMap M C u :: B :: l)) := by
  obtain ⟨m, hm0, hm1, rfl⟩ := mem_openSegment_iff.1 hM
  rcases hu.1.eq_or_lt with rfl | hu0
  · rw [AffineMap.lineMap_apply_zero]
    exact hP.insert_of_mem_openSegment h hM
  · have hline : AffineMap.lineMap (A + m • (B - A)) C u
        = (A + m • (B - A)) + u • (C - (A + m • (B - A))) := by
      rw [AffineMap.lineMap_apply]; simp [add_comm]
    rw [hline]
    refine hP.insert_of_triangle h (fun t ht => hC (m + (t - m) / u) ?_) ?_
    · have h1 : u • C = u • (A + (m + (t - m) / u) • (B - A)) := by
        have h2 : u • (A + (m + (t - m) / u) • (B - A))
            = u • A + (u * m + (t - m)) • (B - A) := by
          rw [smul_add, smul_smul, mul_add, mul_div_cancel₀ _ hu0.ne']
        rw [h2]
        have h3 : u • C = (A + m • (B - A) + u • (C - (A + m • (B - A))))
            - (1 - u) • (A + m • (B - A)) := by module
        rw [h3, ht]
        module
      exact smul_right_injective _ hu0.ne' h1
    · intro x hx hxP
      refine hT x (triangle_subset_of_mem ?_ hx) hxP
      refine ⟨(1 - u) * (1 - m), (1 - u) * m, u, ?_, ?_, hu0.le, by ring, by module⟩
      · exact mul_nonneg (by linarith [hu.2]) (by linarith)
      · exact mul_nonneg (by linarith [hu.2]) hm0.le

end PolyLink


end

section

/-
Points of the plane avoiding finitely many lines.
-/

/-!
# Points avoiding finitely many lines

Given finitely many lines in the horizontal plane, every point of 3-space can be moved
horizontally by an arbitrarily small amount so that its projection lies on none of the lines
(`PolyLink.exists_avoid_near`).  The new point is found on a parabola through the given point: a
line meets a parabola in at most two points.
-/

namespace PolyLink

/-- A real polynomial of degree at most two with a nonzero coefficient in degree one or two has
finitely many roots. -/
theorem finite_setOf_quadratic_eq_zero {a b : ℝ} (h : a ≠ 0 ∨ b ≠ 0) (c : ℝ) :
    {τ : ℝ | a * τ ^ 2 + b * τ + c = 0}.Finite := by
  by_cases hne : {τ : ℝ | a * τ ^ 2 + b * τ + c = 0}.Nonempty
  swap
  · rw [Set.not_nonempty_iff_eq_empty.1 hne]
    exact Set.finite_empty
  obtain ⟨τ₁, hτ₁⟩ := hne
  refine ((Set.finite_singleton (-b / a - τ₁)).insert τ₁).subset fun τ hτ => ?_
  simp only [Set.mem_ofPred_eq] at hτ hτ₁
  by_cases heq : τ = τ₁
  · exact Or.inl heq
  · right
    have h1 : (τ - τ₁) * (a * (τ + τ₁) + b) = 0 := by linear_combination hτ - hτ₁
    have h2 : a * (τ + τ₁) + b = 0 := (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 heq)
    have ha : a ≠ 0 := by
      rintro rfl
      rcases h with h | h
      · exact h rfl
      · apply h; linarith
    simp only [Set.mem_singleton_iff]
    field_simp
    linarith

/-- The point of the parabola through `c` with parameter `τ`, at the height of `c`. -/
noncomputable def parabolaPt (c : R3) (τ : ℝ) : R3 := !₂[c 0 + τ, c 1 + τ ^ 2, c 2]

/-- A line of the horizontal plane meets the projected parabola in finitely many points. -/
theorem finite_setOf_area2_parabolaPt {p q : R3} (hpq : ¬ SameProj p q) (c : R3) :
    {τ : ℝ | area2 p q (parabolaPt c τ) = 0}.Finite := by
  have h : q 0 - p 0 ≠ 0 ∨ -(q 1 - p 1) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact hpq ⟨by linarith [hcon.1], by linarith [hcon.2]⟩
  refine (finite_setOf_quadratic_eq_zero h
    ((q 0 - p 0) * (c 1 - p 1) - (q 1 - p 1) * (c 0 - p 0))).subset fun τ hτ => ?_
  simp only [Set.mem_ofPred_eq, area2, parabolaPt] at hτ ⊢
  simp at hτ
  linarith

/-- **Avoiding finitely many lines.**  Every point `c` has, arbitrarily close and at the same
height, a point whose projection lies on none of finitely many given lines. -/
theorem exists_avoid_near {Λ : Set (R3 × R3)} (hΛ : Λ.Finite)
    (hΛv : ∀ ℓ ∈ Λ, ¬ SameProj ℓ.1 ℓ.2) (c : R3) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : R3, dist C c < ε ∧ C 2 = c 2 ∧ ∀ ℓ ∈ Λ, area2 ℓ.1 ℓ.2 C ≠ 0 := by
  have hfin : (⋃ ℓ ∈ Λ, {τ : ℝ | area2 ℓ.1 ℓ.2 (parabolaPt c τ) = 0}).Finite :=
    hΛ.biUnion fun ℓ hℓ => finite_setOf_area2_parabolaPt (hΛv ℓ hℓ) c
  have hδ : 0 < min 1 (ε / 2) := lt_min one_pos (half_pos hε)
  obtain ⟨τ, ⟨hτ0, hτδ⟩, hτ⟩ := (Set.Ioo_infinite hδ).exists_notMem_finite hfin
  have hτ1 : τ < 1 := lt_of_lt_of_le hτδ (min_le_left _ _)
  have hτε : τ < ε / 2 := lt_of_lt_of_le hτδ (min_le_right _ _)
  refine ⟨parabolaPt c τ, ?_, by simp [parabolaPt], fun ℓ hℓ h0 => hτ (Set.mem_biUnion hℓ h0)⟩
  rw [EuclideanSpace.dist_eq, Real.sqrt_lt' hε, Fin.sum_univ_three]
  simp only [parabolaPt]
  simp
  have h1 : τ ^ 2 < (ε / 2) ^ 2 := by nlinarith
  have h2 : τ ^ 2 ≤ 1 := by nlinarith
  have h3 : (τ ^ 2) ^ 2 ≤ τ ^ 2 := by nlinarith [sq_nonneg τ]
  nlinarith

end PolyLink


end

section

/-
Regular vertical projections of finite unions of segments.
-/

/-!
# Regular projections of finite unions of segments

A finite family of segments of 3-space has a regular projection to the horizontal plane if no
segment is vertical, no three distinct points of the union lie on one vertical line, and only
finitely many points of the union share their vertical line with another point of the union.

* `PolyLink.segUnion S`: the union of the segments of the family `S`.
* `PolyLink.dbl K`: the points of `K` sharing their vertical line with another point of `K`.
* `PolyLink.NoTriple K`: no three distinct points of `K` on one vertical line.
* `PolyLink.Regular S`: the family `S` has a regular projection.
* `PolyLink.Regular.insert_segment`: a criterion for adding one segment to a regular family.
* `PolyLink.Regular.insert_apex`: a criterion for adding two segments `A C` and `C B` with end
  points `A`, `B` in the union, in terms of finitely many lines that the projection of `C` has to
  avoid.
-/

namespace PolyLink

/-- The union of the closed segments whose pairs of end points are listed in `S`. -/
def segUnion (S : Set (R3 × R3)) : Set R3 := {x | ∃ e ∈ S, x ∈ segment ℝ e.1 e.2}

theorem segUnion_mono {S S' : Set (R3 × R3)} (h : S ⊆ S') : segUnion S ⊆ segUnion S' :=
  fun _ ⟨e, he, hx⟩ => ⟨e, h he, hx⟩

theorem segUnion_insert (S : Set (R3 × R3)) (X Y : R3) :
    segUnion (insert (X, Y) S) = segUnion S ∪ segment ℝ X Y := by
  ext x
  constructor
  · rintro ⟨e, he, hx⟩
    rcases Set.mem_insert_iff.1 he with rfl | he
    · exact Or.inr hx
    · exact Or.inl ⟨e, he, hx⟩
  · rintro (⟨e, he, hx⟩ | hx)
    · exact ⟨e, Set.mem_insert_of_mem _ he, hx⟩
    · exact ⟨(X, Y), Set.mem_insert _ _, hx⟩

/-- The double points of a set `K` in the vertical projection: the points of `K` that share
their vertical line with another point of `K`. -/
def dbl (K : Set R3) : Set R3 := {p | p ∈ K ∧ ∃ q ∈ K, q ≠ p ∧ SameProj p q}

theorem dbl_mono {K K' : Set R3} (h : K ⊆ K') : dbl K ⊆ dbl K' :=
  fun _ ⟨hp, q, hq, hne, hs⟩ => ⟨h hp, q, h hq, hne, hs⟩

/-- No three distinct points of `K` lie on one vertical line. -/
def NoTriple (K : Set R3) : Prop :=
  ∀ p ∈ K, ∀ q ∈ K, ∀ r ∈ K, SameProj p q → SameProj q r → p = q ∨ q = r ∨ p = r

theorem NoTriple.mono {K K' : Set R3} (h : K ⊆ K') (hK' : NoTriple K') : NoTriple K :=
  fun p hp q hq r hr => hK' p (h hp) q (h hq) r (h hr)

/-- Two segments whose projections do not lie on one line have at most one pair of points on a
common vertical line. -/
theorem eq_of_sameProj_of_mem_segments {E₁ E₂ X Y p p' q q' : R3} (hE : ¬ SameProj E₁ E₂)
    (hne : area2 E₁ E₂ X ≠ 0 ∨ area2 E₁ E₂ Y ≠ 0)
    (hp : p ∈ segment ℝ E₁ E₂) (hp' : p' ∈ segment ℝ E₁ E₂) (hq : q ∈ segment ℝ X Y)
    (hq' : q' ∈ segment ℝ X Y) (h : SameProj p q) (h' : SameProj p' q') : p = p' ∧ q = q' := by
  have h0 : area2 E₁ E₂ q = 0 := by
    rw [← area2_congr (SameProj.refl E₁) (SameProj.refl E₂) h]
    exact area2_eq_zero_of_mem_segment hp
  have h0' : area2 E₁ E₂ q' = 0 := by
    rw [← area2_congr (SameProj.refl E₁) (SameProj.refl E₂) h']
    exact area2_eq_zero_of_mem_segment hp'
  obtain ⟨t, -, -, rfl⟩ := mem_segment_iff.1 hq
  obtain ⟨t', -, -, rfl⟩ := mem_segment_iff.1 hq'
  rw [area2_line] at h0 h0'
  have ht : t = t' := by
    by_contra htt
    have h1 : (t - t') * (area2 E₁ E₂ Y - area2 E₁ E₂ X) = 0 := by linarith
    have h2 : area2 E₁ E₂ Y = area2 E₁ E₂ X := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact absurd (sub_eq_zero.1 h) htt
      · linarith
    rw [h2] at h0
    have h3 : area2 E₁ E₂ X = 0 := by linarith
    rcases hne with hne | hne
    · exact hne h3
    · exact hne (h2.trans h3)
  subst ht
  exact ⟨eq_of_sameProj_of_mem_segment hE hp hp' (h.trans h'.symm), rfl⟩

/-- Two segments `A C` and `C B` whose projections are not on one line: points of the two
segments on a common vertical line are both equal to `C`. -/
theorem eq_of_sameProj_corner {A B C q q' : R3} (hΔ : area2 A C B ≠ 0)
    (hq' : q' ∈ segment ℝ A C) (hq : q ∈ segment ℝ C B) (h : SameProj q' q) : q = C := by
  have h0 : area2 A C q = 0 := by
    rw [← area2_congr (SameProj.refl A) (SameProj.refl C) h]
    exact area2_eq_zero_of_mem_segment hq'
  obtain ⟨t, -, -, rfl⟩ := mem_segment_iff.1 hq
  rw [area2_line, area2_self_right] at h0
  have ht : t = 0 := by
    have : t * area2 A C B = 0 := by linarith
    exact (mul_eq_zero.1 this).resolve_right hΔ
  rw [ht, zero_smul, add_zero]

/-- Adding a segment `X Y` to a set `K`: a double point of the union is a double point of `K` or
shares its vertical line with a point of the segment. -/
theorem dbl_union_segment_subset (K : Set R3) (X Y : R3) :
    dbl (K ∪ segment ℝ X Y) ⊆ dbl K ∪ {p | ∃ q ∈ segment ℝ X Y, SameProj p q} := by
  rintro p ⟨hp, q, hq, hne, hs⟩
  rcases hp with hp | hp
  · rcases hq with hq | hq
    · exact Or.inl ⟨hp, q, hq, hne, hs⟩
    · exact Or.inr ⟨q, hq, hs⟩
  · exact Or.inr ⟨p, hp, SameProj.refl p⟩

/-- Adding a non-vertical segment to a set without triple points creates no triple point, if no
double point of the set shares its vertical line with a new point of the segment. -/
theorem NoTriple.union_segment {K : Set R3} (hK : NoTriple K) {X Y : R3} (hXY : ¬ SameProj X Y)
    (h2 : ∀ p ∈ dbl K, ∀ q ∈ segment ℝ X Y, SameProj p q → q ∈ K) :
    NoTriple (K ∪ segment ℝ X Y) := by
  have claim : ∀ x y z : R3, x ∈ K ∪ segment ℝ X Y → y ∈ K ∪ segment ℝ X Y →
      z ∈ K ∪ segment ℝ X Y → SameProj x y → SameProj x z → x ≠ y → x ≠ z → y ≠ z → x ∈ K := by
    intro x y z hx hy hz hxy hxz nxy nxz nyz
    by_contra hxK
    have hxN : x ∈ segment ℝ X Y := hx.resolve_left hxK
    have hyK : y ∈ K := by
      by_contra hyK
      exact nxy (eq_of_sameProj_of_mem_segment hXY hxN (hy.resolve_left hyK) hxy)
    have hzK : z ∈ K := by
      by_contra hzK
      exact nxz (eq_of_sameProj_of_mem_segment hXY hxN (hz.resolve_left hzK) hxz)
    exact hxK (h2 y ⟨hyK, z, hzK, Ne.symm nyz, hxy.symm.trans hxz⟩ x hxN hxy.symm)
  intro p hp q hq r hr hpq hqr
  by_contra hne
  push Not at hne
  obtain ⟨npq, nqr, npr⟩ := hne
  have hpK := claim p q r hp hq hr hpq (hpq.trans hqr) npq npr nqr
  have hqK := claim q p r hq hp hr hpq.symm hqr (Ne.symm npq) nqr npr
  have hrK := claim r p q hr hp hq (hpq.trans hqr).symm hqr.symm (Ne.symm npr) (Ne.symm nqr) npq
  rcases hK p hpK q hqK r hrK hpq hqr with h | h | h
  · exact npq h
  · exact nqr h
  · exact npr h

/-- A finite family of segments with a regular projection to the horizontal plane: no segment is
vertical, no three distinct points of the union lie on one vertical line, and only finitely many
points of the union share their vertical line with another one. -/
structure Regular (S : Set (R3 × R3)) : Prop where
  /-- The family is finite. -/
  finite : S.Finite
  /-- No segment is vertical. -/
  nonvert : ∀ e ∈ S, ¬ SameProj e.1 e.2
  /-- No three distinct points of the union lie on one vertical line. -/
  noTriple : NoTriple (segUnion S)
  /-- Only finitely many points share their vertical line with another point. -/
  finite_dbl : (dbl (segUnion S)).Finite

/-- The empty family is regular. -/
theorem regular_empty : Regular (∅ : Set (R3 × R3)) := by
  have h : segUnion (∅ : Set (R3 × R3)) = ∅ := by
    ext x; simp [segUnion]
  refine ⟨Set.finite_empty, fun e he => absurd he (Set.notMem_empty e), ?_, ?_⟩
  · rw [h]; intro p hp; exact absurd hp (Set.notMem_empty p)
  · have : dbl (segUnion (∅ : Set (R3 × R3))) = ∅ := by
      rw [h]; ext x; simp [dbl]
    rw [this]; exact Set.finite_empty

/-- A subfamily of a regular family is regular. -/
theorem Regular.mono {S S' : Set (R3 × R3)} (h : S ⊆ S') (hS' : Regular S') : Regular S :=
  ⟨hS'.finite.subset h, fun e he => hS'.nonvert e (h he), hS'.noTriple.mono (segUnion_mono h),
    hS'.finite_dbl.subset (dbl_mono (segUnion_mono h))⟩

/-- **Adding a segment to a regular family.**  The new segment `X Y` is not vertical, its
projection is not on one line with the projection of a segment of the family, and no double
point of the family shares its vertical line with a new point of the segment. -/
theorem Regular.insert_segment {S : Set (R3 × R3)} (hS : Regular S) {X Y : R3} (hXY : ¬ SameProj X Y)
    (h1 : ∀ e ∈ S, area2 e.1 e.2 X ≠ 0 ∨ area2 e.1 e.2 Y ≠ 0)
    (h2 : ∀ p ∈ dbl (segUnion S), ∀ q ∈ segment ℝ X Y, SameProj p q → q ∈ segUnion S) :
    Regular (insert (X, Y) S) := by
  refine ⟨hS.finite.insert _, ?_, ?_, ?_⟩
  · intro e he
    rcases Set.mem_insert_iff.1 he with rfl | he
    · exact hXY
    · exact hS.nonvert e he
  · rw [segUnion_insert]
    exact hS.noTriple.union_segment hXY h2
  · rw [segUnion_insert]
    -- the new double points lie in finitely many sets with at most one element
    have hsub : dbl (segUnion S ∪ segment ℝ X Y) ⊆ dbl (segUnion S) ∪
        ⋃ e ∈ S, ({p | p ∈ segment ℝ e.1 e.2 ∧ ∃ q ∈ segment ℝ X Y, SameProj p q} ∪
          {q | q ∈ segment ℝ X Y ∧ ∃ p ∈ segment ℝ e.1 e.2, SameProj p q}) := by
      rintro p ⟨hp, q, hq, hne, hs⟩
      rcases hp with hp | hp
      · rcases hq with hq | hq
        · exact Or.inl ⟨hp, q, hq, hne, hs⟩
        · obtain ⟨e, he, hpe⟩ := hp
          exact Or.inr (Set.mem_biUnion he (Or.inl ⟨hpe, q, hq, hs⟩))
      · rcases hq with hq | hq
        · obtain ⟨e, he, hqe⟩ := hq
          exact Or.inr (Set.mem_biUnion he (Or.inr ⟨hp, q, hqe, hs.symm⟩))
        · exact absurd (eq_of_sameProj_of_mem_segment hXY hq hp hs.symm) hne
    refine (hS.finite_dbl.union (hS.finite.biUnion fun e he => ?_)).subset hsub
    refine Set.Finite.union (Set.Subsingleton.finite ?_) (Set.Subsingleton.finite ?_)
    · rintro p ⟨hp, q, hq, hs⟩ p' ⟨hp', q', hq', hs'⟩
      exact (eq_of_sameProj_of_mem_segments (hS.nonvert e he) (h1 e he) hp hp' hq hq' hs hs').1
    · rintro q ⟨hq, p, hp, hs⟩ q' ⟨hq', p', hp', hs'⟩
      exact (eq_of_sameProj_of_mem_segments (hS.nonvert e he) (h1 e he) hp hp' hq hq' hs hs').2

/-- The second hypothesis of `Regular.insert_segment` for a segment starting at `A`, when the end point
`w` avoids the lines through the projections of `A` and of the double points: here `A` is a
point of the union, or does not share its vertical line with a double point. -/
theorem mem_of_sameProj_of_avoid {K : Set R3} {A w : R3} (hAw : ¬ SameProj A w)
    (hA : A ∈ K ∨ ∀ p ∈ dbl K, ¬ SameProj p A)
    (hw : ∀ p ∈ dbl K, ¬ SameProj p A → area2 A p w ≠ 0) :
    ∀ p ∈ dbl K, ∀ q ∈ segment ℝ A w, SameProj p q → q ∈ K := by
  intro p hp q hq hpq
  by_cases hpA : SameProj p A
  · have hqA : q = A :=
      eq_of_sameProj_of_mem_segment hAw hq (left_mem_segment ℝ A w) (hpq.symm.trans hpA)
    rcases hA with hA | hA
    · rw [hqA]; exact hA
    · exact absurd hpA (hA p hp)
  · exfalso
    have h0 : area2 A p q = 0 := by
      rw [area2_congr (SameProj.refl A) hpq (SameProj.refl q)]
      exact area2_self_right A q
    obtain ⟨t, -, -, rfl⟩ := mem_segment_iff.1 hq
    rw [area2_line, area2_self_mid] at h0
    have ht : t = 0 := by
      have : t * area2 A p w = 0 := by linarith
      exact (mul_eq_zero.1 this).resolve_right (hw p hp hpA)
    rw [ht, zero_smul, add_zero] at hpq
    exact hpA hpq

/-- **Adding an apex to a regular family.**  Let `A`, `B` be points of the union of a regular
family, and let the projection of `C` avoid the lines through the projections of `A` and of a
double point, of `B` and of a double point, the lines of the projected segments, and the line
through the projections of `A` and `B`.  Then the family with the two segments `A C` and `C B`
is regular. -/
theorem Regular.insert_apex {S : Set (R3 × R3)} (hS : Regular S) {A B C : R3}
    (hA : A ∈ segUnion S) (hB : B ∈ segUnion S)
    (hCA : ∀ p ∈ dbl (segUnion S), ¬ SameProj p A → area2 A p C ≠ 0)
    (hCB : ∀ p ∈ dbl (segUnion S), ¬ SameProj p B → area2 B p C ≠ 0)
    (hCS : ∀ e ∈ S, area2 e.1 e.2 C ≠ 0)
    (hAC : ¬ SameProj A C) (hBC : ¬ SameProj B C) (hΔ : area2 A C B ≠ 0) :
    Regular (insert (C, B) (insert (A, C) S)) := by
  have h1 : Regular (insert (A, C) S) :=
    hS.insert_segment hAC (fun e he => Or.inr (hCS e he)) (mem_of_sameProj_of_avoid hAC (Or.inl hA) hCA)
  have hsub : segUnion S ⊆ segUnion (insert (A, C) S) := segUnion_mono (Set.subset_insert _ _)
  have hCmem : C ∈ segUnion (insert (A, C) S) :=
    ⟨(A, C), Set.mem_insert _ _, right_mem_segment ℝ A C⟩
  refine h1.insert_segment (fun h => hBC h.symm) ?_ ?_
  · intro e he
    rcases Set.mem_insert_iff.1 he with rfl | he
    · exact Or.inr hΔ
    · exact Or.inl (hCS e he)
  · intro p hp q hq hpq
    rw [segUnion_insert] at hp
    rcases dbl_union_segment_subset _ _ _ hp with hp | ⟨q', hq', hpq'⟩
    · rw [segment_symm] at hq
      exact hsub (mem_of_sameProj_of_avoid hBC (Or.inl hB) hCB p hp q hq hpq)
    · rw [eq_of_sameProj_corner hΔ hq' hq (hpq'.symm.trans hpq)]
      exact hCmem

end PolyLink


end

section

/-
Polygonal links in general position with respect to the vertical axis, and the two moves that
keep this position.
-/

/-!
# Polygonal links in general position

* `PolyLink.Generic P`: no edge of `P` lies in a plane through the vertical axis, and the
  vertical projection of `P` is regular.
* `PolyLink.Generic.insert_of_mem_openSegment`: subdivision keeps general position.
* `PolyLink.exists_triangle_move`: an edge `A B` that runs clockwise about the axis and lies
  above (or below) everything that crosses it in the projection can be replaced by two edges
  `A C`, `C B` running counterclockwise, by a triangle move that keeps general position.
-/

namespace PolyLink

variable {n : ℕ}

/-- A polygonal link is in general position with respect to the vertical axis: no edge lies in
a plane through the axis, no three distinct points of the link lie on one vertical line, and
only finitely many points of the link share their vertical line with another point of it. -/
structure Generic (P : PolyLink n) : Prop where
  /-- No edge lies in a plane through the vertical axis. -/
  cross_ne : ∀ e ∈ P.edges, cross2 e.1 e.2 ≠ 0
  /-- No three distinct points of the link lie on one vertical line. -/
  noTriple : NoTriple P.carrier
  /-- Only finitely many points share their vertical line with another point. -/
  finite_dbl : (dbl P.carrier).Finite

/-- The edges of a polygonal link in general position form a regular family of segments. -/
theorem Generic.regular {P : PolyLink n} (h : P.Generic) : Regular P.edges :=
  ⟨finite_edges P, fun e he hs => h.cross_ne e he (cross2_eq_zero_of_sameProj hs), h.noTriple,
    h.finite_dbl⟩

/-- A polygonal link whose edges form a regular family, none of them in a plane through the
axis, is in general position. -/
theorem generic_of_regular {P : PolyLink n} (h : Regular P.edges)
    (hc : ∀ e ∈ P.edges, cross2 e.1 e.2 ≠ 0) : P.Generic :=
  ⟨hc, h.noTriple, h.finite_dbl⟩

/-- Subdividing an edge keeps a polygonal link in general position. -/
theorem Generic.insert_of_mem_openSegment {P : PolyLink n} (hP : P.Embedded) (hG : P.Generic)
    {i : Fin n} {A B C : R3} {l : List R3} (h : (P i).IsRotated (A :: B :: l))
    (hC : C ∈ openSegment ℝ A B) : Generic (Function.update P i (A :: C :: B :: l)) := by
  have hcar := carrier_insert_of_mem_segment hP h (openSegment_subset_segment ℝ A B hC)
  have hAB : cross2 A B ≠ 0 := hG.cross_ne (A, B) (mem_edges_of_isRotated h)
  obtain ⟨c, hc0, hc1, rfl⟩ := mem_openSegment_iff.1 hC
  refine ⟨fun e he => ?_, by rw [hcar]; exact hG.noTriple, by rw [hcar]; exact hG.finite_dbl⟩
  rcases (mem_edges_insert hP h _).1 he with rfl | rfl | ⟨he', -⟩
  · rw [cross2_line_right]
    exact mul_ne_zero hc0.ne' hAB
  · rw [cross2_line_left]
    exact mul_ne_zero (by linarith) hAB
  · exact hG.cross_ne e he'

theorem continuous_cross2_right (A : R3) : Continuous fun C : R3 => cross2 A C := by
  unfold cross2
  fun_prop

theorem continuous_cross2_left (B : R3) : Continuous fun C : R3 => cross2 C B := by
  unfold cross2
  fun_prop

/-- Near the point `-(A + B)`, both segments `A C` and `C B` run counterclockwise about the
axis when the segment `A B` runs clockwise. -/
theorem exists_pos_cross2_near {A B : R3} (h : cross2 A B < 0) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ C : R3, dist C (-(A + B)) < ε → 0 < cross2 A C ∧ 0 < cross2 C B := by
  have hU : IsOpen {C : R3 | 0 < cross2 A C ∧ 0 < cross2 C B} :=
    (isOpen_lt continuous_const (continuous_cross2_right A)).inter
      (isOpen_lt continuous_const (continuous_cross2_left B))
  have hc : -(A + B) ∈ {C : R3 | 0 < cross2 A C ∧ 0 < cross2 C B} := by
    simp only [Set.mem_ofPred_eq, cross2] at h ⊢
    simp
    constructor <;> linarith
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hU _ hc
  exact ⟨ε, hε, fun C hC => hball hC⟩

/-- **A triangle move that makes a clockwise edge counterclockwise.**  Let `A B` be an edge of an
embedded polygonal link in general position that runs clockwise about the axis, and suppose that
every point of the link on a vertical line through the edge, apart from the points of the edge,
lies below the edge (for `σ = 1`; above for `σ = -1`).  Then there is an apex `C` such that the
edges `A C` and `C B` run counterclockwise, the triangle `A B C` meets the link only in the edge
`A B`, and the link with `A B` replaced by `A C`, `C B` is again in general position. -/
theorem exists_triangle_move {P : PolyLink n} (hP : P.Embedded) (hG : P.Generic) {i : Fin n}
    {A B : R3} {l : List R3} (h : (P i).IsRotated (A :: B :: l)) (hneg : cross2 A B < 0)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1)
    (hNA : ∀ q ∈ P.carrier, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
      0 < σ * (x 2 - q 2)) :
    ∃ C : R3, 0 < cross2 A C ∧ 0 < cross2 C B ∧ area2 A B C ≠ 0 ∧
      (∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B) ∧
      Generic (Function.update P i (A :: C :: B :: l)) := by
  have hABe : (A, B) ∈ P.edges := mem_edges_of_isRotated h
  have hR : Regular P.edges := hG.regular
  -- the lines to be avoided by the projection of the apex
  set Λ : Set (R3 × R3) := ((fun p => (A, p)) '' {p | p ∈ dbl P.carrier ∧ ¬ SameProj p A}) ∪
    ((fun p => (B, p)) '' {p | p ∈ dbl P.carrier ∧ ¬ SameProj p B}) ∪ P.edges with hΛ
  have hΛfin : Λ.Finite :=
    (((hG.finite_dbl.subset fun p hp => hp.1).image _).union
      ((hG.finite_dbl.subset fun p hp => hp.1).image _)).union (finite_edges P)
  have hΛv : ∀ ℓ ∈ Λ, ¬ SameProj ℓ.1 ℓ.2 := by
    rintro ℓ ((⟨p, ⟨-, hp⟩, rfl⟩ | ⟨p, ⟨-, hp⟩, rfl⟩) | hℓ)
    · exact fun hs => hp hs.symm
    · exact fun hs => hp hs.symm
    · exact hR.nonvert ℓ hℓ
  obtain ⟨ε, hε, hpos⟩ := exists_pos_cross2_near hneg
  obtain ⟨C₀, hC₀, -, hC₀Λ⟩ := exists_avoid_near hΛfin hΛv (-(A + B)) hε
  obtain ⟨hAC₀, hC₀B⟩ := hpos C₀ hC₀
  have hΔ₀ : area2 A B C₀ ≠ 0 := by
    rw [area2_eq_cross2, cross2_antisymm C₀ B, cross2_antisymm A C₀]
    intro h0
    linarith
  obtain ⟨H₀, hH₀⟩ := exists_height_finite hΔ₀ hσ (finite_edges P)
    (fun e he q hq => hNA q ⟨e, he, hq⟩)
  have hs : SameProj (withHeight C₀ (σ * H₀)) C₀ := sameProj_withHeight C₀ _
  set C : R3 := withHeight C₀ (σ * H₀) with hCdef
  have hAC : 0 < cross2 A C := by rwa [cross2_congr (SameProj.refl A) hs]
  have hCB : 0 < cross2 C B := by rwa [cross2_congr hs (SameProj.refl B)]
  have hΔ : area2 A B C ≠ 0 := by
    rwa [area2_congr (SameProj.refl A) (SameProj.refl B) hs]
  have hT : ∀ x ∈ triangle A B C, x ∈ P.carrier → x ∈ segment ℝ A B := by
    rintro x hx ⟨e, he, hxe⟩
    exact hH₀ H₀ le_rfl e he x hxe hx
  refine ⟨C, hAC, hCB, hΔ, hT, ?_⟩
  have hreg : Regular (insert (C, B) (insert (A, C) P.edges)) := by
    refine hR.insert_apex (left_mem_carrier hABe) (right_mem_carrier hABe) ?_ ?_ ?_ ?_ ?_ ?_
    · intro p hp hpA
      rw [area2_congr (SameProj.refl A) (SameProj.refl p) hs]
      exact hC₀Λ (A, p) (Or.inl (Or.inl ⟨p, ⟨hp, hpA⟩, rfl⟩))
    · intro p hp hpB
      rw [area2_congr (SameProj.refl B) (SameProj.refl p) hs]
      exact hC₀Λ (B, p) (Or.inl (Or.inr ⟨p, ⟨hp, hpB⟩, rfl⟩))
    · intro e he
      rw [area2_congr (SameProj.refl e.1) (SameProj.refl e.2) hs]
      exact hC₀Λ e (Or.inr he)
    · exact fun hs' => hAC.ne' (cross2_eq_zero_of_sameProj hs')
    · exact fun hs' => hCB.ne' (cross2_eq_zero_of_sameProj hs'.symm)
    · rw [area2_swap]
      exact neg_ne_zero.2 hΔ
  refine generic_of_regular (hreg.mono fun e he => ?_) fun e he => ?_
  · rcases (mem_edges_insert hP h C).1 he with rfl | rfl | ⟨he', -⟩
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he')
  · rcases (mem_edges_insert hP h C).1 he with rfl | rfl | ⟨he', -⟩
    · exact hAC.ne'
    · exact hCB.ne'
    · exact hG.cross_ne e he'

end PolyLink


end

section

/-
Alexander's braiding argument for polygonal links.
-/

/-!
# Alexander's braiding argument for polygonal links

An embedded polygonal link in general position with respect to the vertical axis can be changed
by finitely many subdivisions and triangle moves into a polygonal link all of whose edges run
counterclockwise about the axis (`PolyLink.exists_braided`).

An edge running clockwise is removed as follows (`PolyLink.exists_moves_edge`).  If everything
that crosses the edge in the projection lies below it, or everything lies above it, one triangle
move with a far apex on the other side of the axis replaces it by two counterclockwise edges.
Otherwise the edge carries two double points of the projection; it is subdivided between them and
the two pieces, which carry fewer double points, are treated one after the other.
-/

namespace PolyLink

variable {n : ℕ}

/-- An interior point of an edge of an embedded polygonal link is not a vertex. -/
theorem Embedded.notMem_of_mem_openSegment {P : PolyLink n} (hP : P.Embedded) {A B M : R3}
    (hAB : (A, B) ∈ P.edges) (hM : M ∈ openSegment ℝ A B) (j : Fin n) : M ∉ P j := by
  intro hj
  have hfold := noFold_of_mem_openSegment (hP.fst_ne_snd (e := (A, B)) hAB) hM
  rcases hP.eq_of_mem_segment hj hAB (openSegment_subset_segment ℝ A B hM) with h | h
  · exact hfold.ne_left h
  · exact hfold.ne_right h

/-- **Removing a clockwise edge.**  A clockwise edge `A B` of an embedded polygonal link `P` in
general position can be replaced, by finitely many moves, by counterclockwise edges: the other
edges of `P` are kept, every new edge is counterclockwise, and no new point of the link projects
to the line through the projections of `A` and `B`. -/
theorem exists_moves_edge : ∀ (k : ℕ) (P : PolyLink n), P.Embedded → P.Generic →
    ∀ A B : R3, (A, B) ∈ P.edges → cross2 A B < 0 →
    (dbl P.carrier ∩ segment ℝ A B).ncard = k →
    ∃ P' : PolyLink n, Relation.ReflTransGen Move P P' ∧ P'.Embedded ∧ P'.Generic ∧
      (∀ e ∈ P.edges, e ≠ (A, B) → e ∈ P'.edges) ∧
      (∀ e ∈ P'.edges, (e ∈ P.edges ∧ e ≠ (A, B)) ∨ 0 < cross2 e.1 e.2) ∧
      (∀ q ∈ P'.carrier, q ∉ P.carrier → area2 A B q ≠ 0) := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P hP hG A B hAB hneg hk
  obtain ⟨i, l, hrot⟩ := hP.exists_isRotated hAB
  have hABv : ¬ SameProj A B := fun hs => hneg.ne (cross2_eq_zero_of_sameProj hs)
  have hsegK : segment ℝ A B ⊆ P.carrier := segment_subset_carrier (e := (A, B)) hAB
  -- one triangle move suffices if the edge lies above, or below, all that crosses it
  have one : ∀ σ : ℝ, (σ = 1 ∨ σ = -1) →
      (∀ q ∈ P.carrier, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
        0 < σ * (x 2 - q 2)) →
      ∃ P' : PolyLink n, Relation.ReflTransGen Move P P' ∧ P'.Embedded ∧ P'.Generic ∧
        (∀ e ∈ P.edges, e ≠ (A, B) → e ∈ P'.edges) ∧
        (∀ e ∈ P'.edges, (e ∈ P.edges ∧ e ≠ (A, B)) ∨ 0 < cross2 e.1 e.2) ∧
        (∀ q ∈ P'.carrier, q ∉ P.carrier → area2 A B q ≠ 0) := by
    intro σ hσ hNA
    obtain ⟨C, hAC, hCB, hΔ, hT, hG'⟩ := exists_triangle_move hP hG hrot hneg hσ hNA
    have hCline : ∀ t : ℝ, C ≠ A + t • (B - A) := by
      rintro t rfl
      apply hΔ
      rw [area2_line, area2_self_mid, area2_self_right]; ring
    have hmove : Move P (Function.update P i (A :: C :: B :: l)) :=
      ⟨i, A, B, C, l, hrot, rfl, Or.inr ⟨hCline, hT⟩⟩
    refine ⟨_, Relation.ReflTransGen.single hmove, hmove.embedded hP, hG', ?_, ?_, ?_⟩
    · intro e he hne
      exact (mem_edges_insert hP hrot C).2 (Or.inr (Or.inr ⟨he, hne⟩))
    · intro e he
      rcases (mem_edges_insert hP hrot C).1 he with rfl | rfl | he'
      · exact Or.inr hAC
      · exact Or.inr hCB
      · exact Or.inl he'
    · intro q hq hqP
      rcases carrier_insert_subset hP hrot C hq with hq | hq | hq
      · exact absurd hq hqP
      · obtain ⟨t, -, -, rfl⟩ := mem_segment_iff.1 hq
        rw [area2_line, area2_self_mid]
        have ht : t ≠ 0 := by
          rintro rfl
          apply hqP
          rw [zero_smul, add_zero]
          exact left_mem_carrier hAB
        have := mul_ne_zero ht hΔ
        intro h0
        apply this
        linarith
      · obtain ⟨t, -, -, rfl⟩ := mem_segment_iff.1 hq
        rw [area2_line, area2_self_right]
        have ht : 1 - t ≠ 0 := by
          intro h1
          have ht1 : t = 1 := by linarith
          subst ht1
          apply hqP
          have hB : C + (1 : ℝ) • (B - C) = B := by module
          rw [hB]
          exact right_mem_carrier hAB
        have := mul_ne_zero ht hΔ
        intro h0
        apply this
        linarith
  by_cases hup : ∀ q ∈ P.carrier, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
      0 < (1 : ℝ) * (x 2 - q 2)
  · exact one 1 (Or.inl rfl) hup
  by_cases hdown : ∀ q ∈ P.carrier, q ∉ segment ℝ A B → ∀ x ∈ segment ℝ A B, SameProj q x →
      0 < (-1 : ℝ) * (x 2 - q 2)
  · exact one (-1) (Or.inr rfl) hdown
  push Not at hup hdown
  obtain ⟨q, hqK, hqAB, x, hxAB, hqx, hle⟩ := hup
  obtain ⟨q', hqK', hqAB', x', hxAB', hqx', hle'⟩ := hdown
  -- the two crossings lie over different points of the edge
  have hxx' : x ≠ x' := by
    rintro rfl
    have h1 : q ≠ x := fun h => hqAB (h ▸ hxAB)
    have h2 : q' ≠ x := fun h => hqAB' (h ▸ hxAB)
    rcases hG.noTriple q hqK x (hsegK hxAB) q' hqK' hqx hqx'.symm with h | h | h
    · exact h1 h
    · exact h2 h.symm
    · subst h
      exact h1 (hqx.eq_of_height (by linarith))
  have hxD : x ∈ dbl P.carrier :=
    ⟨hsegK hxAB, q, hqK, fun h => hqAB (h ▸ hxAB), hqx.symm⟩
  have hxD' : x' ∈ dbl P.carrier :=
    ⟨hsegK hxAB', q', hqK', fun h => hqAB' (h ▸ hxAB'), hqx'.symm⟩
  obtain ⟨s₁, s₂, hs0, hs12, hs1, hy₁, hy₂⟩ : ∃ s₁ s₂ : ℝ, 0 ≤ s₁ ∧ s₁ < s₂ ∧ s₂ ≤ 1 ∧
      A + s₁ • (B - A) ∈ dbl P.carrier ∧ A + s₂ • (B - A) ∈ dbl P.carrier := by
    obtain ⟨s, hs0, hs1, rfl⟩ := mem_segment_iff.1 hxAB
    obtain ⟨s', hs0', hs1', rfl⟩ := mem_segment_iff.1 hxAB'
    rcases lt_trichotomy s s' with h | h | h
    · exact ⟨s, s', hs0, h, hs1', hxD, hxD'⟩
    · exact absurd (by rw [h]) hxx'
    · exact ⟨s', s, hs0', h, hs1, hxD', hxD⟩
  -- subdivide between the two double points
  obtain ⟨m, hm⟩ : ∃ m : ℝ, m = (s₁ + s₂) / 2 := ⟨_, rfl⟩
  have hm0 : 0 < m := by rw [hm]; linarith
  have hm1 : m < 1 := by rw [hm]; linarith
  obtain ⟨M, hMdef⟩ : ∃ M : R3, M = A + m • (B - A) := ⟨_, rfl⟩
  have hM : M ∈ openSegment ℝ A B := mem_openSegment_iff.2 ⟨m, hm0, hm1, hMdef⟩
  have hMs : M ∈ segment ℝ A B := openSegment_subset_segment ℝ A B hM
  obtain ⟨P₁, hP₁def⟩ : ∃ P₁ : PolyLink n, P₁ = Function.update P i (A :: M :: B :: l) :=
    ⟨_, rfl⟩
  have hmove₁ : Move P P₁ := ⟨i, A, B, M, l, hrot, hP₁def, Or.inl hM⟩
  have hE₁ : P₁.Embedded := hmove₁.embedded hP
  have hG₁ : P₁.Generic := by
    rw [hP₁def]; exact hG.insert_of_mem_openSegment hP hrot hM
  have hcar₁ : P₁.carrier = P.carrier := by
    rw [hP₁def]; exact carrier_insert_of_mem_segment hP hrot hMs
  have hedge₁ : ∀ e, e ∈ P₁.edges ↔ e = (A, M) ∨ e = (M, B) ∨ (e ∈ P.edges ∧ e ≠ (A, B)) := by
    intro e
    rw [hP₁def]; exact mem_edges_insert hP hrot M
  have hMnew : ∀ e ∈ P.edges, e.1 ≠ M ∧ e.2 ≠ M := by
    rintro e ⟨j, hj⟩
    exact ⟨fun h => hP.notMem_of_mem_openSegment hAB hM j (h ▸ fst_mem_of_mem_edgeList hj),
      fun h => hP.notMem_of_mem_openSegment hAB hM j (h ▸ snd_mem_of_mem_edgeList hj)⟩
  have hfinD : (dbl P.carrier ∩ segment ℝ A B).Finite :=
    hG.finite_dbl.subset Set.inter_subset_left
  have hsegAM : segment ℝ A M ⊆ segment ℝ A B :=
    (convex_segment A B).segment_subset (left_mem_segment ℝ A B) hMs
  have hsegMB : segment ℝ M B ⊆ segment ℝ A B :=
    (convex_segment A B).segment_subset hMs (right_mem_segment ℝ A B)
  -- the first piece
  have hAM : (A, M) ∈ P₁.edges := (hedge₁ _).2 (Or.inl rfl)
  have hnegAM : cross2 A M < 0 := by
    rw [hMdef, cross2_line_right]; exact mul_neg_of_pos_of_neg hm0 hneg
  have hcount₁ : (dbl P₁.carrier ∩ segment ℝ A M).ncard < k := by
    rw [← hk, hcar₁]
    apply Set.ncard_lt_ncard _ hfinD
    refine ⟨fun p hp => ⟨hp.1, hsegAM hp.2⟩, fun hsub => ?_⟩
    have h2 : A + s₂ • (B - A) ∈ segment ℝ A M :=
      (hsub ⟨hy₂, mem_segment_iff.2 ⟨s₂, by linarith, hs1, rfl⟩⟩).2
    rw [hMdef] at h2
    have := param_le_of_mem_segment_left hABv hm0.le h2
    rw [hm] at this; linarith
  obtain ⟨P₂, hR₁, hE₂, hG₂, hF1₂, hF3₂, hF2₂⟩ :=
    ih _ hcount₁ P₁ hE₁ hG₁ A M hAM hnegAM rfl
  -- the second piece
  have hMB₁ : (M, B) ∈ P₁.edges := (hedge₁ _).2 (Or.inr (Or.inl rfl))
  have hMA : M ≠ A := (noFold_of_mem_openSegment (hP.fst_ne_snd (e := (A, B)) hAB) hM).ne_left
  have hMB : (M, B) ∈ P₂.edges := hF1₂ _ hMB₁ (fun h => hMA (Prod.mk.inj h).1)
  have hnegMB : cross2 M B < 0 := by
    rw [hMdef, cross2_line_left]; exact mul_neg_of_pos_of_neg (by linarith) hneg
  have hcount₂ : (dbl P₂.carrier ∩ segment ℝ M B).ncard < k := by
    have hsub : dbl P₂.carrier ∩ segment ℝ M B ⊆ dbl P.carrier ∩ segment ℝ M B := by
      rintro p ⟨⟨hp, q, hq, hne, hs⟩, hpMB⟩
      refine ⟨⟨hsegK (hsegMB hpMB), q, ?_, hne, hs⟩, hpMB⟩
      by_contra hqK
      rw [← hcar₁] at hqK
      apply hF2₂ q hq hqK
      rw [← area2_congr (SameProj.refl A) (SameProj.refl M) hs, hMdef, area2_line_mid,
        area2_eq_zero_of_mem_segment (hsegMB hpMB), mul_zero]
    have hfin₂ : (dbl P.carrier ∩ segment ℝ M B).Finite :=
      hG.finite_dbl.subset Set.inter_subset_left
    refine lt_of_le_of_lt (Set.ncard_le_ncard hsub hfin₂) ?_
    rw [← hk]
    apply Set.ncard_lt_ncard _ hfinD
    refine ⟨fun p hp => ⟨hp.1, hsegMB hp.2⟩, fun hsub' => ?_⟩
    have h1 : A + s₁ • (B - A) ∈ segment ℝ M B :=
      (hsub' ⟨hy₁, mem_segment_iff.2 ⟨s₁, hs0, by linarith, rfl⟩⟩).2
    rw [hMdef] at h1
    have := le_param_of_mem_segment_right hABv hm1.le h1
    rw [hm] at this; linarith
  obtain ⟨P₃, hR₂, hE₃, hG₃, hF1₃, hF3₃, hF2₃⟩ :=
    ih _ hcount₂ P₂ hE₂ hG₂ M B hMB hnegMB rfl
  refine ⟨P₃, (Relation.ReflTransGen.single hmove₁).trans (hR₁.trans hR₂), hE₃, hG₃, ?_, ?_, ?_⟩
  · intro e he hne
    have h1 : e ∈ P₁.edges := (hedge₁ e).2 (Or.inr (Or.inr ⟨he, hne⟩))
    have h2 : e ∈ P₂.edges := hF1₂ e h1 (fun h => (hMnew e he).2 (by rw [h]))
    exact hF1₃ e h2 (fun h => (hMnew e he).1 (by rw [h]))
  · intro e he
    rcases hF3₃ e he with ⟨he₂, hne₂⟩ | hpos
    · rcases hF3₂ e he₂ with ⟨he₁, hne₁⟩ | hpos
      · rcases (hedge₁ e).1 he₁ with h | h | h
        · exact absurd h hne₁
        · exact absurd h hne₂
        · exact Or.inl h
      · exact Or.inr hpos
    · exact Or.inr hpos
  · intro q hq hqK
    by_cases hq₂ : q ∈ P₂.carrier
    · have := hF2₂ q hq₂ (by rw [hcar₁]; exact hqK)
      rw [hMdef, area2_line_mid] at this
      exact fun h0 => this (by rw [h0, mul_zero])
    · have := hF2₃ q hq hq₂
      rw [hMdef, area2_line_fst] at this
      exact fun h0 => this (by rw [h0, mul_zero])

/-- **Alexander's braiding argument.**  An embedded polygonal link in general position with
respect to the vertical axis is changed by finitely many subdivisions and triangle moves into
an embedded polygonal link all of whose edges run counterclockwise about the axis. -/
theorem exists_braided (P : PolyLink n) (hE : P.Embedded) (hG : P.Generic) :
    ∃ P' : PolyLink n, Relation.ReflTransGen Move P P' ∧ P'.Embedded ∧
      ∀ e ∈ P'.edges, 0 < cross2 e.1 e.2 := by
  suffices H : ∀ (k : ℕ) (P : PolyLink n), P.Embedded → P.Generic →
      {e | e ∈ P.edges ∧ cross2 e.1 e.2 < 0}.ncard = k →
      ∃ P' : PolyLink n, Relation.ReflTransGen Move P P' ∧ P'.Embedded ∧
        ∀ e ∈ P'.edges, 0 < cross2 e.1 e.2 from H _ P hE hG rfl
  intro k
  induction k using Nat.strong_induction_on with
  | _ k ih =>
  intro P hE hG hk
  by_cases hneg : ∃ e ∈ P.edges, cross2 e.1 e.2 < 0
  · obtain ⟨⟨A, B⟩, he, hlt⟩ := hneg
    obtain ⟨P₁, hR, hE₁, hG₁, -, hF3, -⟩ := exists_moves_edge _ P hE hG A B he hlt rfl
    have hfin : {e | e ∈ P.edges ∧ cross2 e.1 e.2 < 0}.Finite :=
      (finite_edges P).subset fun e he => he.1
    have hcount : {e | e ∈ P₁.edges ∧ cross2 e.1 e.2 < 0}.ncard < k := by
      rw [← hk]
      apply Set.ncard_lt_ncard _ hfin
      refine ⟨fun e ⟨he₁, hlt₁⟩ => ?_, fun hsub => ?_⟩
      · rcases hF3 e he₁ with ⟨h, -⟩ | h
        · exact ⟨h, hlt₁⟩
        · exact absurd hlt₁ (not_lt.2 h.le)
      · have h1 := hsub ⟨he, hlt⟩
        rcases hF3 (A, B) h1.1 with ⟨-, h⟩ | h
        · exact h rfl
        · exact absurd hlt (not_lt.2 h.le)
    obtain ⟨P₂, hR₂, hE₂, hpos⟩ := ih _ hcount P₁ hE₁ hG₁ rfl
    exact ⟨P₂, hR.trans hR₂, hE₂, hpos⟩
  · push Not at hneg
    exact ⟨P, Relation.ReflTransGen.refl, hE,
      fun e he => lt_of_le_of_ne (hneg e he) (hG.cross_ne e he).symm⟩

end PolyLink


end

section

/-
Every polygonal link can be put in general position by a small horizontal move of its vertices.
-/

/-!
# Perturbation of a polygonal link to general position

The vertices of a polygonal link can be moved horizontally, by less than any given `ε > 0`, such
that the link is in general position with respect to the vertical axis
(`PolyLink.exists_generic_near`).

The new vertices are chosen one after the other.  The edges found so far form a regular family of
segments; the next vertex only has to avoid finitely many lines in the projection.  The last
vertex of a component closes the polygon with two edges at once.
-/

namespace PolyLink

/-- The unit point on the first horizontal coordinate axis. -/
noncomputable def xUnit : R3 := !₂[1, 0, 0]

theorem not_sameProj_zero_xUnit : ¬ SameProj 0 xUnit := by
  intro h
  have := h.1
  simp [xUnit] at this

theorem not_sameProj_add_xUnit (p : R3) : ¬ SameProj p (p + xUnit) := by
  intro h
  have := h.1
  simp [xUnit] at this

theorem area2_zero_left (p q : R3) : area2 0 p q = cross2 p q := by
  simp [area2, cross2]

/-- A point off the line through the projections of `p` and `q` is not above or below `p`. -/
theorem not_sameProj_left_of_area2_ne {p q w : R3} (h : area2 p q w ≠ 0) : ¬ SameProj p w := by
  intro hs
  apply h
  rw [← area2_congr (SameProj.refl p) (SameProj.refl q) hs, area2_self_mid]

/-- A point off the line through the projections of `p` and `q` is not above or below `q`. -/
theorem not_sameProj_right_of_area2_ne {p q w : R3} (h : area2 p q w ≠ 0) : ¬ SameProj q w := by
  intro hs
  apply h
  rw [← area2_congr (SameProj.refl p) (SameProj.refl q) hs, area2_self_right]

variable {ε : ℝ}

/-- The first vertex of a new component: off the axis and off the vertical lines through the
double points found so far. -/
theorem exists_first (hε : 0 < ε) {S : Set (R3 × R3)} (hS : Regular S) (v : R3) :
    ∃ w : R3, dist w v < ε ∧ w 2 = v 2 ∧ ¬ SameProj 0 w ∧
      ∀ p ∈ dbl (segUnion S), ¬ SameProj p w := by
  set Λ : Set (R3 × R3) := insert (0, xUnit) ((fun p => (p, p + xUnit)) '' dbl (segUnion S))
    with hΛ
  have hΛfin : Λ.Finite := (hS.finite_dbl.image _).insert _
  have hΛv : ∀ ℓ ∈ Λ, ¬ SameProj ℓ.1 ℓ.2 := by
    rintro ℓ (rfl | ⟨p, -, rfl⟩)
    · exact not_sameProj_zero_xUnit
    · exact not_sameProj_add_xUnit p
  obtain ⟨w, hw, hw2, hwΛ⟩ := exists_avoid_near hΛfin hΛv v hε
  refine ⟨w, hw, hw2, not_sameProj_left_of_area2_ne (hwΛ (0, xUnit) (Set.mem_insert _ _)),
    fun p hp => ?_⟩
  exact not_sameProj_left_of_area2_ne
    (hwΛ (p, p + xUnit) (Set.mem_insert_of_mem _ ⟨p, hp, rfl⟩))

/-- The next vertex of a component: the new edge from `A` keeps the family regular and does not
lie in a plane through the axis; the new vertex is off the axis and off the vertical line through
the first vertex `B` of the component. -/
theorem exists_next (hε : 0 < ε) {S : Set (R3 × R3)} (hS : Regular S) {A B : R3}
    (hA0 : ¬ SameProj 0 A) (hB0 : ¬ SameProj 0 B)
    (hA : A ∈ segUnion S ∨ ∀ p ∈ dbl (segUnion S), ¬ SameProj p A) (v : R3) :
    ∃ w : R3, dist w v < ε ∧ w 2 = v 2 ∧ Regular (insert (A, w) S) ∧ cross2 A w ≠ 0 ∧
      ¬ SameProj 0 w ∧ ¬ SameProj w B := by
  set Λ : Set (R3 × R3) := insert (0, A) (insert (0, B)
    (S ∪ (fun p => (A, p)) '' {p | p ∈ dbl (segUnion S) ∧ ¬ SameProj p A})) with hΛ
  have hΛfin : Λ.Finite :=
    ((hS.finite.union ((hS.finite_dbl.subset fun p hp => hp.1).image _)).insert _).insert _
  have hΛv : ∀ ℓ ∈ Λ, ¬ SameProj ℓ.1 ℓ.2 := by
    rintro ℓ (rfl | rfl | hℓ | ⟨p, ⟨-, hp⟩, rfl⟩)
    · exact hA0
    · exact hB0
    · exact hS.nonvert ℓ hℓ
    · exact fun hs => hp hs.symm
  obtain ⟨w, hw, hw2, hwΛ⟩ := exists_avoid_near hΛfin hΛv v hε
  have h0A : area2 0 A w ≠ 0 := hwΛ (0, A) (Set.mem_insert _ _)
  have h0B : area2 0 B w ≠ 0 := hwΛ (0, B) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hAw : ¬ SameProj A w := not_sameProj_right_of_area2_ne h0A
  refine ⟨w, hw, hw2, ?_, by rwa [← area2_zero_left], not_sameProj_left_of_area2_ne h0A,
    fun hs => not_sameProj_right_of_area2_ne h0B hs.symm⟩
  refine hS.insert_segment hAw (fun e he => Or.inr ?_) (mem_of_sameProj_of_avoid hAw hA ?_)
  · exact hwΛ e (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inl he)))
  · intro p hp hpA
    exact hwΛ (A, p)
      (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Or.inr ⟨p, ⟨hp, hpA⟩, rfl⟩)))

/-- The last vertex of a component: the two closing edges from `A` and to `B` keep the family
regular and do not lie in planes through the axis. -/
theorem exists_last (hε : 0 < ε) {S : Set (R3 × R3)} (hS : Regular S) {A B : R3}
    (hA : A ∈ segUnion S) (hB : B ∈ segUnion S) (hA0 : ¬ SameProj 0 A) (hB0 : ¬ SameProj 0 B)
    (hAB : ¬ SameProj A B) (v : R3) :
    ∃ C : R3, dist C v < ε ∧ C 2 = v 2 ∧ Regular (insert (C, B) (insert (A, C) S)) ∧
      cross2 A C ≠ 0 ∧ cross2 C B ≠ 0 := by
  set Λ : Set (R3 × R3) := insert (0, A) (insert (0, B) (insert (A, B)
    (S ∪ ((fun p => (A, p)) '' {p | p ∈ dbl (segUnion S) ∧ ¬ SameProj p A} ∪
      (fun p => (B, p)) '' {p | p ∈ dbl (segUnion S) ∧ ¬ SameProj p B})))) with hΛ
  have hΛfin : Λ.Finite :=
    (((hS.finite.union (((hS.finite_dbl.subset fun p hp => hp.1).image _).union
      ((hS.finite_dbl.subset fun p hp => hp.1).image _))).insert _).insert _).insert _
  have hΛv : ∀ ℓ ∈ Λ, ¬ SameProj ℓ.1 ℓ.2 := by
    rintro ℓ (rfl | rfl | rfl | hℓ | ⟨p, ⟨-, hp⟩, rfl⟩ | ⟨p, ⟨-, hp⟩, rfl⟩)
    · exact hA0
    · exact hB0
    · exact hAB
    · exact hS.nonvert ℓ hℓ
    · exact fun hs => hp hs.symm
    · exact fun hs => hp hs.symm
  obtain ⟨C, hC, hC2, hCΛ⟩ := exists_avoid_near hΛfin hΛv v hε
  have h0A : area2 0 A C ≠ 0 := hCΛ (0, A) (Set.mem_insert _ _)
  have h0B : area2 0 B C ≠ 0 := hCΛ (0, B) (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
  have hABC : area2 A B C ≠ 0 :=
    hCΛ (A, B) (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _)))
  have hrest : ∀ ℓ ∈ S ∪ ((fun p => (A, p)) '' {p | p ∈ dbl (segUnion S) ∧ ¬ SameProj p A} ∪
      (fun p => (B, p)) '' {p | p ∈ dbl (segUnion S) ∧ ¬ SameProj p B}),
      area2 ℓ.1 ℓ.2 C ≠ 0 := fun ℓ hℓ =>
    hCΛ ℓ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ hℓ)))
  refine ⟨C, hC, hC2, ?_, by rwa [← area2_zero_left], ?_⟩
  · refine hS.insert_apex hA hB (fun p hp hpA => ?_) (fun p hp hpB => ?_)
      (fun e he => hrest e (Or.inl he)) (not_sameProj_right_of_area2_ne h0A)
      (not_sameProj_right_of_area2_ne h0B) ?_
    · exact hrest (A, p) (Or.inr (Or.inl ⟨p, ⟨hp, hpA⟩, rfl⟩))
    · exact hrest (B, p) (Or.inr (Or.inr ⟨p, ⟨hp, hpB⟩, rfl⟩))
    · rw [area2_swap]
      exact neg_ne_zero.2 hABC
  · rw [cross2_antisymm, ← area2_zero_left]
    exact neg_ne_zero.2 h0B

/-- The remaining vertices of a component, after the first two: the chain from `A` through the
new vertices back to the first vertex `B` keeps the family regular. -/
theorem exists_chain (hε : 0 < ε) : ∀ rest : List R3, rest ≠ [] →
    ∀ (S : Set (R3 × R3)) (A B : R3), Regular S → A ∈ segUnion S → B ∈ segUnion S →
    ¬ SameProj 0 A → ¬ SameProj 0 B → ¬ SameProj A B →
    ∃ rest' : List R3, List.Forall₂ (fun v' v => dist v' v < ε ∧ v' 2 = v 2) rest' rest ∧
      Regular (S ∪ {e | e ∈ (A :: rest').zip (rest' ++ [B])}) ∧
      ∀ e ∈ (A :: rest').zip (rest' ++ [B]), cross2 e.1 e.2 ≠ 0 := by
  intro rest
  induction rest with
  | nil => exact fun h => absurd rfl h
  | cons v rest ih =>
    intro _ S A B hS hA hB hA0 hB0 hAB
    rcases rest with _ | ⟨v₂, rest₂⟩
    · obtain ⟨C, hC, hC2, hreg, hAC, hCB⟩ := exists_last hε hS hA hB hA0 hB0 hAB v
      refine ⟨[C], List.Forall₂.cons ⟨hC, hC2⟩ List.Forall₂.nil, hreg.mono ?_, ?_⟩
      · rintro e (he | he)
        · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ he)
        · have he' : e ∈ [(A, C), (C, B)] := he
          rcases List.mem_cons.1 he' with rfl | he'
          · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
          · rw [List.mem_singleton.1 he']
            exact Set.mem_insert _ _
      · intro e he
        have he' : e ∈ [(A, C), (C, B)] := he
        rcases List.mem_cons.1 he' with rfl | he'
        · exact hAC
        · rw [List.mem_singleton.1 he']
          exact hCB
    · obtain ⟨w, hw, hw2, hreg, hAw, hw0, hwB⟩ := exists_next hε hS hA0 hB0 (Or.inl hA) v
      obtain ⟨rest', hrest', hreg', hcross'⟩ := ih (List.cons_ne_nil _ _) (insert (A, w) S) w B
        hreg ⟨(A, w), Set.mem_insert _ _, right_mem_segment ℝ A w⟩
        (segUnion_mono (Set.subset_insert _ _) hB) hw0 hB0 hwB
      refine ⟨w :: rest', List.Forall₂.cons ⟨hw, hw2⟩ hrest', hreg'.mono ?_, ?_⟩
      · rintro e (he | he)
        · exact Or.inl (Set.mem_insert_of_mem _ he)
        · have he' : e ∈ (A, w) :: (w :: rest').zip (rest' ++ [B]) := he
          rcases List.mem_cons.1 he' with rfl | he'
          · exact Or.inl (Set.mem_insert _ _)
          · exact Or.inr he'
      · intro e he
        have he' : e ∈ (A, w) :: (w :: rest').zip (rest' ++ [B]) := he
        rcases List.mem_cons.1 he' with rfl | he'
        · exact hAw
        · exact hcross' e he'

/-- One component: its vertices can be moved so that its edges, together with a given regular
family, form a regular family, and no edge lies in a plane through the axis. -/
theorem exists_component (hε : 0 < ε) {S : Set (R3 × R3)} (hS : Regular S) (l : List R3)
    (hl : 3 ≤ l.length) :
    ∃ l' : List R3, List.Forall₂ (fun v' v => dist v' v < ε ∧ v' 2 = v 2) l' l ∧
      Regular (S ∪ {e | e ∈ edgeList l'}) ∧ ∀ e ∈ edgeList l', cross2 e.1 e.2 ≠ 0 := by
  match l, hl with
  | v₁ :: v₂ :: rest, hl =>
    have hrest : rest ≠ [] := by
      rintro rfl
      simp at hl
    obtain ⟨B, hB, hB2, hB0, hBd⟩ := exists_first hε hS v₁
    obtain ⟨A, hA, hA2, hreg, hBA, hA0, hAB⟩ := exists_next hε hS hB0 hB0 (Or.inr hBd) v₂
    obtain ⟨rest', hrest', hreg', hcross'⟩ := exists_chain hε rest hrest (insert (B, A) S) A B
      hreg ⟨(B, A), Set.mem_insert _ _, right_mem_segment ℝ B A⟩
      ⟨(B, A), Set.mem_insert _ _, left_mem_segment ℝ B A⟩ hA0 hB0 hAB
    refine ⟨B :: A :: rest', List.Forall₂.cons ⟨hB, hB2⟩ (List.Forall₂.cons ⟨hA, hA2⟩ hrest'),
      hreg'.mono ?_, ?_⟩
    · rintro e (he | he)
      · exact Or.inl (Set.mem_insert_of_mem _ he)
      · rw [Set.mem_ofPred_eq, edgeList_cons_cons] at he
        rcases List.mem_cons.1 he with rfl | he
        · exact Or.inl (Set.mem_insert _ _)
        · exact Or.inr he
    · intro e he
      rw [edgeList_cons_cons] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact hBA
      · exact hcross' e he

/-- Several components: their vertices can be moved so that all edges, together with a given
regular family, form a regular family, and no edge lies in a plane through the axis. -/
theorem exists_components (hε : 0 < ε) : ∀ L : List (List R3), (∀ l ∈ L, 3 ≤ l.length) →
    ∀ S : Set (R3 × R3), Regular S →
    ∃ L' : List (List R3),
      List.Forall₂ (List.Forall₂ fun v' v => dist v' v < ε ∧ v' 2 = v 2) L' L ∧
      Regular (S ∪ {e | ∃ l' ∈ L', e ∈ edgeList l'}) ∧
      ∀ l' ∈ L', ∀ e ∈ edgeList l', cross2 e.1 e.2 ≠ 0 := by
  intro L
  induction L with
  | nil =>
    intro _ S hS
    refine ⟨[], List.Forall₂.nil, hS.mono ?_, fun l' hl' => absurd hl' List.not_mem_nil⟩
    rintro e (he | ⟨l', hl', -⟩)
    · exact he
    · exact absurd hl' List.not_mem_nil
  | cons l L ih =>
    intro h3 S hS
    obtain ⟨l', hl', hreg, hcross⟩ := exists_component hε hS l (h3 l List.mem_cons_self)
    obtain ⟨L', hL', hreg', hcross'⟩ :=
      ih (fun m hm => h3 m (List.mem_cons_of_mem _ hm)) _ hreg
    refine ⟨l' :: L', List.Forall₂.cons hl' hL', hreg'.mono ?_, ?_⟩
    · rintro e (he | ⟨m, hm, hem⟩)
      · exact Or.inl (Or.inl he)
      · rcases List.mem_cons.1 hm with rfl | hm
        · exact Or.inl (Or.inr hem)
        · exact Or.inr ⟨m, hm, hem⟩
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · exact hcross
      · exact hcross' m hm

variable {n : ℕ}

/-- **Perturbation to general position.**  The vertices of a polygonal link whose components
have at least three vertices can be moved horizontally, each by less than `ε`, such that the new
polygonal link is in general position with respect to the vertical axis. -/
theorem exists_generic_near (P : PolyLink n) (h3 : ∀ i, 3 ≤ (P i).length) (hε : 0 < ε) :
    ∃ P' : PolyLink n,
      (∀ i, List.Forall₂ (fun v' v => dist v' v < ε ∧ v' 2 = v 2) (P' i) (P i)) ∧ P'.Generic := by
  obtain ⟨L', hL', hreg, hcross⟩ := exists_components hε (List.ofFn P)
    (fun l hl => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hl; exact h3 i) ∅ regular_empty
  have hlen : L'.length = n := by rw [hL'.length_eq, List.length_ofFn]
  refine ⟨fun i => L'[i], fun i => ?_, generic_of_regular (hreg.mono ?_) ?_⟩
  · have := hL'.get (i := i) (by rw [hlen]; exact i.isLt) (by rw [List.length_ofFn]; exact i.isLt)
    simpa using this
  · rintro e ⟨i, hi⟩
    exact Or.inr ⟨_, List.getElem_mem _, hi⟩
  · rintro e ⟨i, hi⟩
    exact hcross _ (List.getElem_mem _) e hi

end PolyLink


end
