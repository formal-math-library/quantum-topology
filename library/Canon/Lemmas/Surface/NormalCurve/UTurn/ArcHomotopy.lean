/-
The U-turn move: the arc around a returning piece is homotopic to any arc of the far triangle.
-/
import Canon.Lemmas.Surface.NormalCurve.UTurn.Defs
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation

/-!
# The U-turn move: the homotopy of the arcs

Let a closed curve of a triangulated surface have a returning piece: it enters a face through a
side and leaves it through the same side.  The pieces before and after it lie in the face on
the other side of the edge.  The arc of the curve from a time of the piece before to a time of
the piece after is then homotopic, with fixed ends, to the image of any path of the triangle of
that face with the same ends.

The homotopy is made of two straight-line homotopies of triangles.  The first, in the triangle
of the returning piece, flattens the piece onto its side, the two ends being kept.  The gluing
of the two sides of an edge being affine, the flattened arc is the image of a path of the far
triangle, which the second straight-line homotopy, in that triangle, moves to the given path.

## Main statements

* `Surface.IdealTriangulation.faceMap_sideAt_eq`: the gluing of the two sides of an edge, in
  terms of the points `Surface.sideAt`.
* `Surface.IdealTriangulation.exists_arc_homotopy_of_side_eq`: the homotopy, for three
  consecutive lifted pieces of a path.
* `Surface.IdealTriangulation.IsCutStructure.exists_arc_homotopy`: the homotopy, for a returning
  piece of a cut structure.
-/

open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} (T : IdealTriangulation S F E)

/-- The characteristic map of a face is the restriction to the ideal triangle of a map of the
plane of the triangle which is continuous on the triangle. -/
theorem exists_continuousOn_eq_faceMap [Nonempty S] (f : F) :
    ∃ Φ : (Fin 3 → ℝ) → S, ContinuousOn Φ idealTriangle ∧
      ∀ (w : Fin 3 → ℝ) (h : w ∈ idealTriangle), Φ w = T.faceMap f ⟨w, h⟩ := by
  classical
  refine ⟨fun w => if h : w ∈ idealTriangle then T.faceMap f ⟨w, h⟩ else Classical.arbitrary S,
    ?_, fun w h => dif_pos h⟩
  rw [continuousOn_iff_continuous_domRestrict]
  refine (T.continuous_faceMap f).congr fun x => ?_
  simp [Set.domRestrict, x.2]

variable {T}

/-- The two sides of an interior edge are glued with opposite directions: the point of one of
them at the parameter `τ` is the point of the other one at the parameter `1 - τ`. -/
theorem faceMap_sideAt_eq {f f' : F} {k l : Fin 3} (hne : (f, k) ≠ (f', l))
    (hs : T.side f k = T.side f' l) {τ : ℝ} (h0 : 0 < τ) (h1 : τ < 1) :
    T.faceMap f ⟨sideAt k τ, sideAt_mem k h0 h1⟩ =
      T.faceMap f' ⟨sideAt l (1 - τ), sideAt_mem l (sub_pos.2 h1) (sub_lt_self 1 h0)⟩ :=
  ((T.isSidePoint_faceMap_sideAt f k h0 h1).opposite hne hs).eq
    (T.isSidePoint_faceMap_sideAt f' l (sub_pos.2 h1) (sub_lt_self 1 h0))

/-- Let `(f, k)` and `(g, l)` be the two sides of an edge.  A point of the side `l` of the
triangle of `g` with the same image in the surface as a point `x` of the side `k` of the triangle
of `f` is the point of the side `l` at the parameter `1 - x (k + 1)`. -/
theorem eq_sideAt_of_faceMap_eq {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hs : T.side f k = T.side g l) {x w : Fin 3 → ℝ} (hx : x ∈ idealTriangle)
    (hw : w ∈ idealTriangle) (hx0 : x (k + 2) = 0) (hw0 : w (l + 2) = 0)
    (h : T.faceMap g ⟨w, hw⟩ = T.faceMap f ⟨x, hx⟩) : w = sideAt l (1 - x (k + 1)) := by
  have h1 : T.IsSidePoint g l (w (l + 1)) (T.faceMap f ⟨x, hx⟩) := ⟨⟨w, hw⟩, hw0, rfl, h⟩
  have h2 : T.IsSidePoint g l (1 - x (k + 1)) (T.faceMap f ⟨x, hx⟩) :=
    IsSidePoint.opposite hne hs ⟨⟨x, hx⟩, hx0, rfl, rfl⟩
  rw [eq_sideAt hw hw0, h1.param_eq h2]

/-- **The homotopy across an edge.**  Let the path `γ` of a triangulated surface be lifted on
three consecutive intervals: to the path `P` of the triangle of the face `g` on `[s₂, t₁]`, to
the path `Y` of the triangle of the face `f` on `[t₁, t₂]` and to the path `Q` of the triangle
of `g` on `[t₂, s₃]`, where `Y` starts and ends on the side `k`, while `P` ends and `Q` starts
on the side `l`, the sides `(f, k)` and `(g, l)` being the two sides of an edge.  Then the arc
of `γ` on `[s₂, s₃]` is homotopic with fixed ends, within the two faces, to the image of any path
`N` of the triangle of `g` with the same ends as `P` and `Q`. -/
theorem exists_arc_homotopy_of_side_eq {f g : F} {k l : Fin 3} (hne : (f, k) ≠ (g, l))
    (hs : T.side f k = T.side g l) {s₂ t₁ t₂ s₃ : ℝ} (h₁ : s₂ < t₁) (h₁₂ : t₁ < t₂)
    (h₂ : t₂ < s₃) {γ : ℝ → S} {P Y Q N : ℝ → Fin 3 → ℝ} (hP : ContinuousOn P (Icc s₂ t₁))
    (hY : ContinuousOn Y (Icc t₁ t₂)) (hQ : ContinuousOn Q (Icc t₂ s₃))
    (hN : ContinuousOn N (Icc s₂ s₃))
    (hPγ : ∀ s ∈ Icc s₂ t₁, ∃ h : P s ∈ idealTriangle, T.faceMap g ⟨P s, h⟩ = γ s)
    (hYγ : ∀ s ∈ Icc t₁ t₂, ∃ h : Y s ∈ idealTriangle, T.faceMap f ⟨Y s, h⟩ = γ s)
    (hQγ : ∀ s ∈ Icc t₂ s₃, ∃ h : Q s ∈ idealTriangle, T.faceMap g ⟨Q s, h⟩ = γ s)
    (hY₁ : Y t₁ (k + 2) = 0) (hY₂ : Y t₂ (k + 2) = 0) (hP₁ : P t₁ (l + 2) = 0)
    (hQ₂ : Q t₂ (l + 2) = 0) (hN₂ : N s₂ = P s₂) (hN₃ : N s₃ = Q s₃) {ν : ℝ → S}
    (hν : ∀ s ∈ Icc s₂ s₃, ∃ h : N s ∈ idealTriangle, ν s = T.faceMap g ⟨N s, h⟩) :
    ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃) ∧
      (∀ s ∈ Icc s₂ s₃, G (0, s) = γ s) ∧ (∀ s ∈ Icc s₂ s₃, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₂) = γ s₂) ∧ (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₃) = γ s₃) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃, G q ∈ range (T.faceMap f) ∪ range (T.faceMap g) := by
  classical
  have : Nonempty S := ⟨γ s₂⟩
  obtain ⟨Φ₁, hΦ₁c, hΦ₁⟩ := T.exists_continuousOn_eq_faceMap f
  obtain ⟨Φ, hΦc, hΦ⟩ := T.exists_continuousOn_eq_faceMap g
  -- the lifts, in terms of the extended characteristic maps
  have hP' : ∀ s ∈ Icc s₂ t₁, P s ∈ idealTriangle ∧ Φ (P s) = γ s := fun s hs => by
    obtain ⟨h, e⟩ := hPγ s hs
    exact ⟨h, (hΦ _ h).trans e⟩
  have hY' : ∀ s ∈ Icc t₁ t₂, Y s ∈ idealTriangle ∧ Φ₁ (Y s) = γ s := fun s hs => by
    obtain ⟨h, e⟩ := hYγ s hs
    exact ⟨h, (hΦ₁ _ h).trans e⟩
  have hQ' : ∀ s ∈ Icc t₂ s₃, Q s ∈ idealTriangle ∧ Φ (Q s) = γ s := fun s hs => by
    obtain ⟨h, e⟩ := hQγ s hs
    exact ⟨h, (hΦ _ h).trans e⟩
  have hN' : ∀ s ∈ Icc s₂ s₃, N s ∈ idealTriangle ∧ Φ (N s) = ν s := fun s hs => by
    obtain ⟨h, e⟩ := hν s hs
    exact ⟨h, (hΦ _ h).trans e.symm⟩
  have ht₁Y : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 h₁₂.le
  have ht₂Y : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h₁₂.le
  have ht₁P : t₁ ∈ Icc s₂ t₁ := right_mem_Icc.2 h₁.le
  have ht₂Q : t₂ ∈ Icc t₂ s₃ := left_mem_Icc.2 h₂.le
  -- the two ends of the middle piece, and the ends of the outer pieces glued to them
  have hp₀ : Y t₁ (k + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(idealTriangle_pos_of_side (hY' t₁ ht₁Y).1 hY₁).2, idealTriangle_lt_one (hY' t₁ ht₁Y).1 _⟩
  have hp₁ : Y t₂ (k + 1) ∈ Ioo (0 : ℝ) 1 :=
    ⟨(idealTriangle_pos_of_side (hY' t₂ ht₂Y).1 hY₂).2, idealTriangle_lt_one (hY' t₂ ht₂Y).1 _⟩
  have eY₁ : Y t₁ = sideAt k (Y t₁ (k + 1)) := eq_sideAt (hY' t₁ ht₁Y).1 hY₁
  have eY₂ : Y t₂ = sideAt k (Y t₂ (k + 1)) := eq_sideAt (hY' t₂ ht₂Y).1 hY₂
  have eP : P t₁ = sideAt l (1 - Y t₁ (k + 1)) := by
    obtain ⟨hm, e⟩ := hPγ t₁ ht₁P
    obtain ⟨hm', e'⟩ := hYγ t₁ ht₁Y
    exact eq_sideAt_of_faceMap_eq hne hs hm' hm hY₁ hP₁ (e.trans e'.symm)
  have eQ : Q t₂ = sideAt l (1 - Y t₂ (k + 1)) := by
    obtain ⟨hm, e⟩ := hQγ t₂ ht₂Q
    obtain ⟨hm', e'⟩ := hYγ t₂ ht₂Y
    exact eq_sideAt_of_faceMap_eq hne hs hm' hm hY₂ hQ₂ (e.trans e'.symm)
  have glue : ∀ τ ∈ Ioo (0 : ℝ) 1, Φ₁ (sideAt k τ) = Φ (sideAt l (1 - τ)) := fun τ hτ => by
    rw [hΦ₁ _ (sideAt_mem k hτ.1 hτ.2), hΦ _ (sideAt_mem l (sub_pos.2 hτ.2) (sub_lt_self 1 hτ.1))]
    exact faceMap_sideAt_eq hne hs hτ.1 hτ.2
  -- the affine parameter along the side between the two ends of the middle piece
  obtain ⟨τ, hτc, hτ₁, hτ₂, hτm⟩ : ∃ τ : ℝ → ℝ, Continuous τ ∧ τ t₁ = Y t₁ (k + 1) ∧
      τ t₂ = Y t₂ (k + 1) ∧ ∀ s ∈ Icc t₁ t₂, τ s ∈ Ioo (0 : ℝ) 1 := by
    have hne' : t₂ - t₁ ≠ 0 := (sub_pos.2 h₁₂).ne'
    refine ⟨fun s => Y t₁ (k + 1) + (s - t₁) / (t₂ - t₁) * (Y t₂ (k + 1) - Y t₁ (k + 1)),
      by fun_prop, by simp, ?_, fun s hs => ?_⟩
    · simp only [div_self hne']
      ring
    · exact (convex_Ioo (0 : ℝ) 1).add_smul_sub_mem hp₀ hp₁
        ⟨div_nonneg (sub_nonneg.2 hs.1) (sub_pos.2 h₁₂).le,
          (div_le_one (sub_pos.2 h₁₂)).2 (sub_le_sub_right hs.2 _)⟩
  have hτm' : ∀ s ∈ Icc t₁ t₂, sideAt l (1 - τ s) ∈ idealTriangle := fun s hs =>
    sideAt_mem l (sub_pos.2 (hτm s hs).2) (sub_lt_self 1 (hτm s hs).1)
  have hside : ∀ i : Fin 3, Continuous (sideAt i) := fun i => by
    refine continuous_pi fun i' => ?_
    unfold sideAt
    split_ifs <;> fun_prop
  -- the path of the far triangle: the two outer pieces joined along the side
  obtain ⟨R, hR₁, hR₂, hR₃⟩ : ∃ R : ℝ → Fin 3 → ℝ, EqOn R P (Icc s₂ t₁) ∧
      EqOn R (fun s => sideAt l (1 - τ s)) (Icc t₁ t₂) ∧ EqOn R Q (Icc t₂ s₃) := by
    refine ⟨fun s => if s ≤ t₁ then P s else if s ≤ t₂ then sideAt l (1 - τ s) else Q s,
      fun s hs => if_pos hs.2, fun s hs => ?_, fun s hs => ?_⟩
    · rcases hs.1.eq_or_lt with rfl | h
      · simp only [le_refl, if_true]
        rw [eP, hτ₁]
      · simp only [not_le.2 h, if_false, hs.2, if_true]
    · rcases hs.1.eq_or_lt with rfl | h
      · simp only [not_le.2 h₁₂, if_false, le_refl, if_true]
        rw [eQ, hτ₂]
      · simp only [not_le.2 (h₁₂.trans h), not_le.2 h, if_false]
  have hRc : ContinuousOn R (Icc s₂ s₃) := by
    have e : Icc s₂ s₃ = Icc s₂ t₁ ∪ (Icc t₁ t₂ ∪ Icc t₂ s₃) := by
      rw [Icc_union_Icc_eq_Icc h₁₂.le h₂.le, Icc_union_Icc_eq_Icc h₁.le (h₁₂.le.trans h₂.le)]
    rw [e]
    exact (hP.congr hR₁).union_of_isClosed
      ((((hside l).comp (continuous_const.sub hτc)).continuousOn.congr
        hR₂).union_of_isClosed (hQ.congr hR₃) isClosed_Icc isClosed_Icc)
      isClosed_Icc (isClosed_Icc.union isClosed_Icc)
  have hRm : ∀ s ∈ Icc s₂ s₃, R s ∈ idealTriangle := fun s hs => by
    rcases le_total s t₁ with h | h
    · rw [hR₁ ⟨hs.1, h⟩]
      exact (hP' s ⟨hs.1, h⟩).1
    · rcases le_total s t₂ with h' | h'
      · rw [hR₂ ⟨h, h'⟩]
        exact hτm' s ⟨h, h'⟩
      · rw [hR₃ ⟨h', hs.2⟩]
        exact (hQ' s ⟨h', hs.2⟩).1
  -- the two straight-line homotopies, in the triangles of `f` and of `g`
  set H₁ : ℝ × ℝ → Fin 3 → ℝ :=
    fun q => (1 - 2 * q.1) • Y q.2 + (2 * q.1) • sideAt k (τ q.2) with hH₁
  set H₂ : ℝ × ℝ → Fin 3 → ℝ :=
    fun q => (2 - 2 * q.1) • R q.2 + (2 * q.1 - 1) • N q.2 with hH₂
  have hH₁c : ContinuousOn H₁ (Icc (0 : ℝ) (1 / 2) ×ˢ Icc t₁ t₂) :=
    ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul
      (hY.comp continuous_snd.continuousOn fun q hq => hq.2)).add
      ((continuous_const.mul continuous_fst).smul
        ((hside k).comp (hτc.comp continuous_snd))).continuousOn
  have hH₁m : MapsTo H₁ (Icc (0 : ℝ) (1 / 2) ×ˢ Icc t₁ t₂) idealTriangle := fun q hq =>
    convex_idealTriangle (hY' q.2 hq.2).1 (sideAt_mem k (hτm q.2 hq.2).1 (hτm q.2 hq.2).2)
      (by linarith [hq.1.2]) (by linarith [hq.1.1]) (by ring)
  have hH₂c : ContinuousOn H₂ (Icc (1 / 2 : ℝ) 1 ×ˢ Icc s₂ s₃) :=
    ((continuous_const.sub (continuous_const.mul continuous_fst)).continuousOn.smul
      (hRc.comp continuous_snd.continuousOn fun q hq => hq.2)).add
      (((continuous_const.mul continuous_fst).sub continuous_const).continuousOn.smul
        (hN.comp continuous_snd.continuousOn fun q hq => hq.2))
  have hH₂m : MapsTo H₂ (Icc (1 / 2 : ℝ) 1 ×ˢ Icc s₂ s₃) idealTriangle := fun q hq =>
    convex_idealTriangle (hRm q.2 hq.2) (hN' q.2 hq.2).1
      (by linarith [hq.1.2]) (by linarith [hq.1.1]) (by ring)
  -- the first homotopy does not move the ends of the middle piece
  have hH₁t₁ : ∀ u, H₁ (u, t₁) = Y t₁ := fun u => by
    simp only [hH₁]
    rw [hτ₁, ← eY₁, ← add_smul, sub_add_cancel, one_smul]
  have hH₁t₂ : ∀ u, H₁ (u, t₂) = Y t₂ := fun u => by
    simp only [hH₁]
    rw [hτ₂, ← eY₂, ← add_smul, sub_add_cancel, one_smul]
  -- the images of the far path outside the middle piece
  have hRP : ∀ s ∈ Icc s₂ t₁, Φ (R s) = γ s := fun s hs => by
    rw [hR₁ hs]
    exact (hP' s hs).2
  have hRQ : ∀ s ∈ Icc t₂ s₃, Φ (R s) = γ s := fun s hs => by
    rw [hR₃ hs]
    exact (hQ' s hs).2
  -- the homotopy
  set G : ℝ × ℝ → S := fun q =>
    if q.1 ≤ 1 / 2 then (if t₁ ≤ q.2 ∧ q.2 ≤ t₂ then Φ₁ (H₁ q) else γ q.2) else Φ (H₂ q) with hG
  have hGmid : ∀ u s, u ≤ 1 / 2 → s ∈ Icc t₁ t₂ → G (u, s) = Φ₁ (H₁ (u, s)) := fun u s hu hs => by
    simp only [hG]
    rw [if_pos hu, if_pos (show t₁ ≤ s ∧ s ≤ t₂ from hs)]
  have hGout : ∀ u s, u ≤ 1 / 2 → s ≤ t₁ ∨ t₂ ≤ s → G (u, s) = γ s := fun u s hu hs => by
    by_cases h : t₁ ≤ s ∧ s ≤ t₂
    · rw [hGmid u s hu h]
      rcases hs with h' | h'
      · obtain rfl : s = t₁ := le_antisymm h' h.1
        rw [hH₁t₁]
        exact (hY' s ht₁Y).2
      · obtain rfl : s = t₂ := le_antisymm h.2 h'
        rw [hH₁t₂]
        exact (hY' s ht₂Y).2
    · simp only [hG]
      rw [if_pos hu, if_neg h]
  have hGtop : ∀ u s, 1 / 2 ≤ u → s ∈ Icc s₂ s₃ → G (u, s) = Φ (H₂ (u, s)) := fun u s hu hs => by
    rcases hu.eq_or_lt with rfl | hu'
    · have e₂ : H₂ (1 / 2, s) = R s := by
        simp only [hH₂]
        norm_num
      rw [e₂]
      by_cases h : t₁ ≤ s ∧ s ≤ t₂
      · have e₁ : H₁ (1 / 2, s) = sideAt k (τ s) := by
          simp only [hH₁]
          norm_num
        rw [hGmid _ s le_rfl h, e₁, glue _ (hτm s h), hR₂ h]
      · rw [not_and_or, not_le, not_le] at h
        rcases h with h | h
        · rw [hGout _ s le_rfl (Or.inl h.le), hRP s ⟨hs.1, h.le⟩]
        · rw [hGout _ s le_rfl (Or.inr h.le), hRQ s ⟨h.le, hs.2⟩]
    · simp only [hG]
      rw [if_neg (not_le.2 hu')]
  have hmem₁ : ∀ {w : Fin 3 → ℝ}, w ∈ idealTriangle → Φ₁ w ∈ range (T.faceMap f) :=
    fun h => ⟨_, (hΦ₁ _ h).symm⟩
  have hmem : ∀ {w : Fin 3 → ℝ}, w ∈ idealTriangle → Φ w ∈ range (T.faceMap g) :=
    fun h => ⟨_, (hΦ _ h).symm⟩
  refine ⟨G, ?_, fun s hs => ?_, fun s hs => ?_, fun u hu => ?_, fun u hu => ?_, ?_⟩
  · -- continuity: four closed pieces
    have h₁c : ContinuousOn G (Icc (0 : ℝ) (1 / 2) ×ˢ Icc s₂ t₁) :=
      (hΦc.comp (hP.comp continuous_snd.continuousOn fun q hq => hq.2)
        fun q hq => (hP' q.2 hq.2).1).congr fun q hq =>
        (hGout q.1 q.2 hq.1.2 (Or.inl hq.2.2)).trans (hP' q.2 hq.2).2.symm
    have h₂c : ContinuousOn G (Icc (0 : ℝ) (1 / 2) ×ˢ Icc t₁ t₂) :=
      (hΦ₁c.comp hH₁c hH₁m).congr fun q hq => hGmid q.1 q.2 hq.1.2 hq.2
    have h₃c : ContinuousOn G (Icc (0 : ℝ) (1 / 2) ×ˢ Icc t₂ s₃) :=
      (hΦc.comp (hQ.comp continuous_snd.continuousOn fun q hq => hq.2)
        fun q hq => (hQ' q.2 hq.2).1).congr fun q hq =>
        (hGout q.1 q.2 hq.1.2 (Or.inr hq.2.1)).trans (hQ' q.2 hq.2).2.symm
    have h₄c : ContinuousOn G (Icc (1 / 2 : ℝ) 1 ×ˢ Icc s₂ s₃) :=
      (hΦc.comp hH₂c hH₂m).congr fun q hq => hGtop q.1 q.2 hq.1.1 hq.2
    refine ((((h₁c.union_of_isClosed h₂c (isClosed_Icc.prod isClosed_Icc)
      (isClosed_Icc.prod isClosed_Icc)).union_of_isClosed h₃c
      ((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc))
      (isClosed_Icc.prod isClosed_Icc)).union_of_isClosed h₄c
      (((isClosed_Icc.prod isClosed_Icc).union (isClosed_Icc.prod isClosed_Icc)).union
        (isClosed_Icc.prod isClosed_Icc)) (isClosed_Icc.prod isClosed_Icc))).mono fun q hq => ?_
    rcases le_total q.1 (1 / 2) with hu | hu
    · rcases le_total q.2 t₁ with h | h
      · exact Or.inl (Or.inl (Or.inl ⟨⟨hq.1.1, hu⟩, hq.2.1, h⟩))
      · rcases le_total q.2 t₂ with h' | h'
        · exact Or.inl (Or.inl (Or.inr ⟨⟨hq.1.1, hu⟩, h, h'⟩))
        · exact Or.inl (Or.inr ⟨⟨hq.1.1, hu⟩, h', hq.2.2⟩)
    · exact Or.inr ⟨⟨hu, hq.1.2⟩, hq.2⟩
  · -- at `u = 0`: the curve
    by_cases h : t₁ ≤ s ∧ s ≤ t₂
    · have e₁ : H₁ (0, s) = Y s := by
        simp only [hH₁]
        norm_num
      rw [hGmid 0 s (by norm_num) h, e₁]
      exact (hY' s h).2
    · rw [not_and_or, not_le, not_le] at h
      exact hGout 0 s (by norm_num) (h.imp le_of_lt le_of_lt)
  · -- at `u = 1`: the image of the new path
    have e₂ : H₂ (1, s) = N s := by
      simp only [hH₂]
      norm_num
    rw [hGtop 1 s (by norm_num) hs, e₂]
    exact (hN' s hs).2
  · -- the left end is fixed
    have hs₂ : s₂ ∈ Icc s₂ s₃ := left_mem_Icc.2 (h₁.le.trans (h₁₂.le.trans h₂.le))
    rcases le_total u (1 / 2) with h | h
    · exact hGout u s₂ h (Or.inl h₁.le)
    · have e₂ : H₂ (u, s₂) = P s₂ := by
        simp only [hH₂]
        rw [hN₂, hR₁ (left_mem_Icc.2 h₁.le), ← add_smul]
        ring_nf
        exact one_smul _ _
      rw [hGtop u s₂ h hs₂, e₂]
      exact (hP' s₂ (left_mem_Icc.2 h₁.le)).2
  · -- the right end is fixed
    have hs₃ : s₃ ∈ Icc s₂ s₃ := right_mem_Icc.2 (h₁.le.trans (h₁₂.le.trans h₂.le))
    rcases le_total u (1 / 2) with h | h
    · exact hGout u s₃ h (Or.inr h₂.le)
    · have e₂ : H₂ (u, s₃) = Q s₃ := by
        simp only [hH₂]
        rw [hN₃, hR₃ (right_mem_Icc.2 h₂.le), ← add_smul]
        ring_nf
        exact one_smul _ _
      rw [hGtop u s₃ h hs₃, e₂]
      exact (hQ' s₃ (right_mem_Icc.2 h₂.le)).2
  · -- the homotopy runs in the two faces
    rintro ⟨u, s⟩ ⟨hu, hs⟩
    rcases le_total u (1 / 2) with h | h
    · rcases le_total s t₁ with h' | h'
      · rw [hGout u s h (Or.inl h'), ← (hP' s ⟨hs.1, h'⟩).2]
        exact Or.inr (hmem (hP' s ⟨hs.1, h'⟩).1)
      · rcases le_total s t₂ with h'' | h''
        · rw [hGmid u s h ⟨h', h''⟩]
          exact Or.inl (hmem₁ (hH₁m (x := (u, s)) ⟨⟨hu.1, h⟩, h', h''⟩))
        · rw [hGout u s h (Or.inr h''), ← (hQ' s ⟨h'', hs.2⟩).2]
          exact Or.inr (hmem (hQ' s ⟨h'', hs.2⟩).1)
    · rw [hGtop u s h hs]
      exact Or.inr (hmem (hH₂m (x := (u, s)) ⟨⟨h, hu.2⟩, hs⟩))

variable {lam : IdealTriangulation S F E}

/-- **The arc around a returning piece.**  The arc of the curve around a returning piece, from
a time `s₂` of the piece before to a time `s₃` of the piece after, is homotopic with fixed ends,
within the face of the piece and the far face, to the image of any path `N` of the far triangle
with the same ends. -/
theorem IsCutStructure.exists_arc_homotopy {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
    {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ} (hc : lam.IsCutStructure γ m t f a b y) {j : ℤ}
    (hj : a j = b j) {s₂ s₃ : ℝ} (h₂ : s₂ ∈ Ioo (t (j - 1)) (t j))
    (h₃ : s₃ ∈ Ioo (t (j + 1)) (t (j + 2))) {N : ℝ → Fin 3 → ℝ}
    (hN : ContinuousOn N (Icc s₂ s₃)) (hN₂ : N s₂ = y (j - 1) s₂) (hN₃ : N s₃ = y (j + 1) s₃)
    {ν : ℝ → S}
    (hν : ∀ s ∈ Icc s₂ s₃, ∃ h : N s ∈ idealTriangle, ν s = lam.faceMap (f (j - 1)) ⟨N s, h⟩) :
    ∃ G : ℝ × ℝ → S, ContinuousOn G (Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃) ∧
      (∀ s ∈ Icc s₂ s₃, G (0, s) = γ s) ∧ (∀ s ∈ Icc s₂ s₃, G (1, s) = ν s) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₂) = γ s₂) ∧ (∀ u ∈ Icc (0 : ℝ) 1, G (u, s₃) = γ s₃) ∧
      ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc s₂ s₃,
        G q ∈ range (lam.faceMap (f j)) ∪ range (lam.faceMap (f (j - 1))) := by
  obtain ⟨hf, ha, hne, hs, -⟩ := hc.far_eq hj
  have e₁ : j - 1 + 1 = j := sub_add_cancel j 1
  have e₂ : j + 1 + 1 = j + 2 := by ring
  -- the piece before
  have hP : ContinuousOn (y (j - 1)) (Icc s₂ (t j)) := by
    have := (hc.contDiffOn (j - 1)).continuousOn
    rw [e₁] at this
    exact this.mono (Icc_subset_Icc_left h₂.1.le)
  have hPγ : ∀ s ∈ Icc s₂ (t j), ∃ h : y (j - 1) s ∈ idealTriangle,
      lam.faceMap (f (j - 1)) ⟨y (j - 1) s, h⟩ = γ s := fun s hs' => by
    have := hc.lift (j - 1)
    rw [e₁] at this
    exact this s ⟨h₂.1.le.trans hs'.1, hs'.2⟩
  have hP₁ : y (j - 1) (t j) (b (j - 1) + 2) = 0 := by
    have := hc.stop (j - 1)
    rwa [e₁] at this
  -- the piece after
  have hQ : ContinuousOn (y (j + 1)) (Icc (t (j + 1)) s₃) := by
    have := (hc.contDiffOn (j + 1)).continuousOn
    rw [e₂] at this
    exact this.mono (Icc_subset_Icc_right h₃.2.le)
  have hQγ : ∀ s ∈ Icc (t (j + 1)) s₃, ∃ h : y (j + 1) s ∈ idealTriangle,
      lam.faceMap (f (j - 1)) ⟨y (j + 1) s, h⟩ = γ s := fun s hs' => by
    have := hc.lift (j + 1)
    rw [e₂, hf] at this
    exact this s ⟨hs'.1, hs'.2.trans h₃.2.le⟩
  have hQ₂ : y (j + 1) (t (j + 1)) (b (j - 1) + 2) = 0 := by
    have := hc.start (j + 1)
    rwa [ha] at this
  -- the returning piece
  have hY₂ : y j (t (j + 1)) (a j + 2) = 0 := by
    have := hc.stop j
    rwa [← hj] at this
  exact exists_arc_homotopy_of_side_eq (Ne.symm hne) hs.symm h₂.2 (hc.strictMono (lt_add_one j))
    h₃.1 hP (hc.contDiffOn j).continuousOn hQ hN hPγ (hc.lift j) hQγ (hc.start j) hY₂ hP₁ hQ₂
    hN₂ hN₃ hν

end IdealTriangulation

end Surface
