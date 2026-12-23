/-
A ribbon diagram that is one diagram up to the middle height and another from there on is
isotopic to their stack.
-/
import Canon.Lemmas.RibbonGraph.EvalLaws.ValFree
import Canon.Lemmas.RibbonGraph.StackLaws

/-!
# Overlaying two diagrams at the middle height

Let `P` be a ribbon diagram whose ribbons are the vertical ribbons over its top `M` from the
height `1 / 2 - ε` on, and `Q` a diagram whose ribbons are the vertical ribbons over its bottom
`M` up to the height `1 / 2 + ε`. A diagram `R` that is `P` up to the height `1 / 2` and `Q`
from there on, at the same heights, is isotopic to the stack of `P` and `Q`
(`RibbonGraphB.Diagram.isotopicB_of_overlay`): the stack has `P` compressed into the lower half
of the cube and `Q` into the upper half, and a change of heights that is affine where `P` and
where `Q` is not vertical carries `R` to it.

For diagrams without coupons between centred boundaries in a ribbon category, the value of `R`
is therefore the composite of the values of `P` and of `Q`
(`RibbonGraphB.Diagram.freeVal_eq_of_overlay`).
-/

open CategoryTheory MonoidalCategory Set Filter
open scoped Topology ContDiff

universe v u

noncomputable section

namespace RibbonGraphB

namespace Diagram

section Isotopy

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [RightRigidCategory C]
  {A B M : Boundary C}

/-- **A diagram that is one diagram up to the middle height and another from there on is
isotopic to their stack.** Let the ribbons of `P` be vertical over its top `M` from the height
`1 / 2 - ε` on, its coupons lying below that height, and let the ribbons of `Q` be vertical over
its bottom `M` up to the height `1 / 2 + ε`, its coupons lying above that height. If the ribbons
of `R` are those of `P` up to the height `1 / 2` and those of `Q` from there on, and its coupons
are those of `P` and of `Q`, then `R` is isotopic to every stack of `P` and `Q`. -/
theorem isotopicB_of_overlay {P : Diagram A M} {Q : Diagram M B} {R S : Diagram A B} {ε : ℝ}
    (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hP : ∀ z, 1 / 2 - ε ≤ z.1.2.2 → (z ∈ P.figure.1 ↔ z ∈ M.cylinder.1))
    (hPc : ∀ w ∈ P.figure.2, ∀ q, (w.1 q).2.2 < 1 / 2 - ε)
    (hQ : ∀ z, z.1.2.2 ≤ 1 / 2 + ε → (z ∈ Q.figure.1 ↔ z ∈ M.cylinder.1))
    (hQc : ∀ w ∈ Q.figure.2, ∀ q, 1 / 2 + ε < (w.1 q).2.2)
    (hR : ∀ z, z ∈ R.figure.1 ↔
      z.1.2.2 ≤ 1 / 2 ∧ z ∈ P.figure.1 ∨ 1 / 2 ≤ z.1.2.2 ∧ z ∈ Q.figure.1)
    (hRc : R.figure.2 = P.figure.2 ∪ Q.figure.2) (hS : P.IsStack Q S) : R.IsotopicB S := by
  obtain ⟨δP, hδP⟩ := P.exists_isCollar
  obtain ⟨δQ, hδQ⟩ := Q.exists_isCollar
  obtain ⟨δ, hδp, hδε, hP', hQ'⟩ :
      ∃ δ, 0 < δ ∧ δ < 1 / 2 - ε ∧ P.IsCollar δ ∧ Q.IsCollar δ := by
    have hp : 0 < min (min δP δQ) ((1 / 2 - ε) / 2) :=
      lt_min (lt_min hδP.pos hδQ.pos) (by linarith)
    exact ⟨_, hp, lt_of_le_of_lt (min_le_right _ _) (by linarith),
      hδP.mono hp ((min_le_left _ _).trans (min_le_left _ _)),
      hδQ.mono hp ((min_le_left _ _).trans (min_le_right _ _))⟩
  -- the vertical parts, height by height
  have hPv : ∀ (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) {u d : ℝ}, 1 / 2 - ε ≤ u →
      0 < d → (relevel u d z ∈ P.figure.1 ↔ u ≤ 1 ∧ z ∈ M.column) := by
    intro z u d hu hd
    rw [hP _ (by rw [relevel_height]; exact hu), M.relevel_mem_cylinder_iff hd]
    exact ⟨fun h => ⟨h.1.2, h.2⟩, fun h => ⟨⟨by linarith, h.1⟩, h.2⟩⟩
  have hQv : ∀ (z : (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × (ℝ × ℝ × ℝ) × C) {u d : ℝ}, u ≤ 1 / 2 + ε →
      0 < d → (relevel u d z ∈ Q.figure.1 ↔ 0 ≤ u ∧ z ∈ M.column) := by
    intro z u d hu hd
    rw [hQ _ (by rw [relevel_height]; exact hu), M.relevel_mem_cylinder_iff hd]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith⟩, h.2⟩⟩
  obtain ⟨g, hg, hg', hn0, hn1, haff₁, -, haff₃, hmono, hsurj, h0, h1⟩ :=
    exists_height_profile₃ (a₁ := 1 / 2) (b₁ := 0) (p₁ := δ) (q₁ := 1 / 2 - ε)
      (a₂ := 1) (b₂ := 0) (p₂ := 1 / 2 - ε / 2) (q₂ := 1 / 2 + ε / 2)
      (a₃ := 1 / 2) (b₃ := 1 / 2) (p₃ := 1 / 2 + ε) (q₃ := 1 - δ)
      (by norm_num) (by norm_num) (by norm_num) hδp hδε (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith)
  have hg₁ : g δ = δ / 2 := by
    rw [(haff₁ _ ⟨le_rfl, hδε.le⟩).1]; ring
  have hg₂ : g (1 / 2 - ε) = (1 / 2 - ε) / 2 := by
    rw [(haff₁ _ ⟨hδε.le, le_rfl⟩).1]; ring
  have hg₃ : g (1 / 2 + ε) = (1 / 2 + ε) / 2 + 1 / 2 := by
    rw [(haff₃ _ ⟨le_rfl, by linarith⟩).1]; ring
  have hg₄ : g (1 - δ) = 1 - δ / 2 := by
    rw [(haff₃ _ ⟨by linarith, le_rfl⟩).1]; ring
  refine isotopic_of_relevel hg hg' hn0 hn1 hsurj (fun z => ?_) ?_
  · rw [hS.relevel_mem_iff, hR]
    obtain ⟨s, hs⟩ : ∃ s, s = z.1.2.2 := ⟨_, rfl⟩
    have hz : relevel s 1 z = z := relevel_eq_self z hs rfl
    rw [← hs]
    have hd : 0 < 2 * deriv g s := mul_pos two_pos (hg' s)
    have h0s : 0 ≤ g s ↔ 0 ≤ s := by
      have := hmono.le_iff_le (a := 0) (b := s); rwa [h0] at this
    have h1s : g s ≤ 1 ↔ s ≤ 1 := by
      have := hmono.le_iff_le (a := s) (b := 1); rwa [h1] at this
    have hPn : ∀ {u d : ℝ}, 1 < u → relevel u d z ∉ P.figure.1 := fun hu hmem =>
      absurd (P.relevel_mem_figure_height hmem).2 (not_le.2 hu)
    have hQn : ∀ {u d : ℝ}, u < 0 → relevel u d z ∉ Q.figure.1 := fun hu hmem =>
      absurd (Q.relevel_mem_figure_height hmem).1 (not_le.2 hu)
    rcases le_total s δ with c₁ | c₁
    · -- the collar of the bottom
      have hgs : g s ≤ δ / 2 := by have := hmono.monotone c₁; linarith
      have hL : z ∈ P.figure.1 ↔ 0 ≤ s ∧ z ∈ A.column := by
        have := hP'.bot z c₁ one_pos
        rwa [hz] at this
      rw [hP'.bot z (u := 2 * g s) (by linarith) hd, hL]
      constructor
      · rintro (⟨-, a, b⟩ | ⟨a, -⟩)
        · exact Or.inl ⟨by have := h0s.2 a; linarith, b⟩
        · linarith
      · rintro (⟨a, b⟩ | a)
        · exact Or.inl ⟨by linarith, h0s.1 (by linarith), b⟩
        · exact absurd a (hQn (by linarith))
    rcases le_total s (1 / 2 - ε) with c₂ | c₂
    · -- the part of the first diagram
      obtain ⟨e1, e2⟩ := haff₁ s ⟨c₁, c₂⟩
      rw [relevel_eq_self z (s := 2 * g s) (by rw [e1, ← hs]; ring) (by rw [e2]; norm_num)]
      constructor
      · rintro (⟨-, a⟩ | ⟨a, -⟩)
        · exact Or.inl a
        · linarith
      · rintro (a | a)
        · exact Or.inl ⟨by linarith, a⟩
        · exact absurd a (hQn (by rw [e1]; linarith))
    rcases le_total s (1 / 2 + ε) with c₃ | c₃
    · -- the vertical part in the middle
      have hgs₁ : (1 / 2 - ε) / 2 ≤ g s := by have := hmono.monotone c₂; linarith
      have hgs₂ : g s ≤ (1 / 2 + ε) / 2 + 1 / 2 := by have := hmono.monotone c₃; linarith
      have hLP : z ∈ P.figure.1 ↔ s ≤ 1 ∧ z ∈ M.column := by
        have := hPv z c₂ one_pos
        rwa [hz] at this
      have hLQ : z ∈ Q.figure.1 ↔ 0 ≤ s ∧ z ∈ M.column := by
        have := hQv z c₃ one_pos
        rwa [hz] at this
      rw [hLP, hLQ, hPv z (u := 2 * g s) (by linarith) hd,
        hQv z (u := 2 * g s - 1) (by linarith) hd]
      constructor
      · rintro (⟨-, -, b⟩ | ⟨-, -, b⟩)
        · rcases le_total (2 * g s) 1 with c | c
          · exact Or.inl ⟨c, b⟩
          · exact Or.inr ⟨by linarith, b⟩
        · rcases le_total (2 * g s) 1 with c | c
          · exact Or.inl ⟨c, b⟩
          · exact Or.inr ⟨by linarith, b⟩
      · rintro (⟨-, b⟩ | ⟨-, b⟩)
        · rcases le_total s (1 / 2) with c | c
          · exact Or.inl ⟨c, by linarith, b⟩
          · exact Or.inr ⟨c, by linarith, b⟩
        · rcases le_total s (1 / 2) with c | c
          · exact Or.inl ⟨c, by linarith, b⟩
          · exact Or.inr ⟨c, by linarith, b⟩
    rcases le_total s (1 - δ) with c₄ | c₄
    · -- the part of the second diagram
      obtain ⟨e1, e2⟩ := haff₃ s ⟨c₃, c₄⟩
      rw [relevel_eq_self z (s := 2 * g s - 1) (by rw [e1, ← hs]; ring)
        (by rw [e2]; norm_num)]
      constructor
      · rintro (⟨a, -⟩ | ⟨-, a⟩)
        · linarith
        · exact Or.inr a
      · rintro (a | a)
        · exact absurd a (hPn (by rw [e1]; linarith))
        · exact Or.inr ⟨by linarith, a⟩
    · -- the collar of the top
      have hgs : 1 - δ / 2 ≤ g s := by have := hmono.monotone c₄; linarith
      have hL : z ∈ Q.figure.1 ↔ s ≤ 1 ∧ z ∈ B.column := by
        have := hQ'.top z c₄ one_pos
        rwa [hz] at this
      have hδl := hP'.lt
      rw [hQ'.top z (u := 2 * g s - 1) (by linarith) hd, hL]
      constructor
      · rintro (⟨a, -⟩ | ⟨-, a, b⟩)
        · linarith
        · exact Or.inr ⟨by have := h1s.2 a; linarith, b⟩
      · rintro (a | ⟨a, b⟩)
        · exact absurd a (hPn (by linarith))
        · exact Or.inr ⟨by linarith, h1s.1 (by linarith), b⟩
  · rw [hS.coupons, hRc, image_union]
    congr 1
    · refine image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl
      have h₁ := hP'.coupon w hw q
      have h₂ := hPc w hw q
      show squeeze false (w.1 q) = heightMap g (w.1 q)
      simp only [squeeze, heightMap, level]
      rw [(haff₁ _ ⟨h₁.1.le, h₂.le⟩).1]
      simp
      ring
    · refine image_congr fun w hw => Prod.ext (funext fun q => ?_) rfl
      have h₁ := hQ'.coupon w hw q
      have h₂ := hQc w hw q
      show squeeze true (w.1 q) = heightMap g (w.1 q)
      simp only [squeeze, heightMap, level]
      rw [(haff₃ _ ⟨h₂.le, h₁.2.le⟩).1]
      simp
      ring

end Isotopy

section Value

open TangleB.RibbonCat

variable {V : Type u} [Category.{v} V] [Preadditive V] [MonoidalCategory V]
  [MonoidalPreadditive V] [BraidedCategory V] [RightRigidCategory V] {θ : 𝟭 V ≅ 𝟭 V}
  (hθ : TensorCat.IsRibbon θ) {A B M : Boundary V}

omit [Preadditive V] [MonoidalPreadditive V] [BraidedCategory V] in
/-- A diagram without coupons between centred boundaries that is isotopic to a diagram without
annular ribbons has no annular ribbon. -/
theorem annular_eq_false_of_isotopicB {D D' : Diagram A B} (h : D.IsotopicB D')
    (h0 : D.graph.coupons = 0) (h0' : D'.graph.coupons = 0) (hA : A.IsCentred)
    (hB : B.IsCentred) (hann : ∀ r, D.graph.annular r = false) (r : Fin D'.graph.ribbons) :
    D'.graph.annular r = false := by
  have e := tangleClass_eq_of_isomorphic h0 hA hB (Relation.EqvGen.rel _ _ h) h0'
  have hc := D.noCircles_tangleClass h0 hA hB hann
  rw [e] at hc
  exact annular_eq_false_of_isClassOf h0' hA hB (TangleB.FramedHom.isClassOf_mk _ _) hc r

/-- **The value of a diagram that is one diagram up to the middle height and another from there
on.** Let `P`, `Q` and `R` be diagrams without coupons between centred boundaries, `R` without
annular ribbons. If the ribbons of `P` are vertical over its top `M` from the height
`1 / 2 - ε` on, those of `Q` are vertical over its bottom `M` up to the height `1 / 2 + ε`, and
the ribbons of `R` are those of `P` up to the height `1 / 2` and those of `Q` from there on,
then the value of `R` is the value of `P` followed by the value of `Q`. -/
theorem freeVal_eq_of_overlay {P : Diagram A M} {Q : Diagram M B} {R : Diagram A B}
    (hP0 : P.graph.coupons = 0) (hQ0 : Q.graph.coupons = 0) (hR0 : R.graph.coupons = 0)
    (hA : A.IsCentred) (hM : M.IsCentred) (hB : B.IsCentred)
    (hann : ∀ r, R.graph.annular r = false) {ε : ℝ} (hε : 0 < ε) (hε' : ε < 1 / 2)
    (hP : ∀ z, 1 / 2 - ε ≤ z.1.2.2 → (z ∈ P.figure.1 ↔ z ∈ M.cylinder.1))
    (hQ : ∀ z, z.1.2.2 ≤ 1 / 2 + ε → (z ∈ Q.figure.1 ↔ z ∈ M.cylinder.1))
    (hR : ∀ z, z ∈ R.figure.1 ↔
      z.1.2.2 ≤ 1 / 2 ∧ z ∈ P.figure.1 ∨ 1 / 2 ≤ z.1.2.2 ∧ z ∈ Q.figure.1) :
    R.freeVal hθ hR0 hA hB = P.freeVal hθ hP0 hA hM ≫ Q.freeVal hθ hQ0 hM hB := by
  obtain ⟨S, hS⟩ := P.exists_isStack Q
  have hPf : P.figure.2 = ∅ := P.coupons_eq_zero_iff_figure.1 hP0
  have hQf : Q.figure.2 = ∅ := Q.coupons_eq_zero_iff_figure.1 hQ0
  have hRf : R.figure.2 = ∅ := R.coupons_eq_zero_iff_figure.1 hR0
  have hS0 : S.graph.coupons = 0 := by
    rw [coupons_eq_zero_iff_figure, hS.coupons, hPf, hQf]
    simp
  have hiso : R.IsotopicB S :=
    isotopicB_of_overlay hε hε' hP (by simp [hPf]) hQ (by simp [hQf]) hR
      (by rw [hRf, hPf, hQf, union_empty]) hS
  rw [freeVal_eq_of_isotopicB hθ hR0 hA hB hiso hS0]
  exact hS.freeVal_eq hθ hP0 hQ0 hS0 hA hM hB
    (annular_eq_false_of_isotopicB hiso hR0 hS0 hA hB hann)

end Value

end Diagram

end RibbonGraphB

end
