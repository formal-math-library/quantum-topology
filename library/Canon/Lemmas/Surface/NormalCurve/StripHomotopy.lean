/-
Normal multicurves of an ideal triangulation: the straight homotopy, triangle by triangle,
between two cut closed curves with the same faces and sides.
-/
import Canon.Lemmas.Surface.IdealRealization.SmoothTriangulation
import Canon.Lemmas.Surface.NormalCurve.CutPoints
import Canon.Lemmas.Surface.NormalCurve.PieceGlue

/-!
# The straight homotopy between two cut curves with the same faces and sides

Let `γ` and `γ'` be closed curves with cut structures that have the same number of pieces, the
same faces and the same sides, and let `φ` be a continuous map of the line which sends the cut
times of `γ` to those of `γ'`, the interval of every piece of `γ` into the interval of the
piece of `γ'` with the same index, and satisfies `φ (s + 1) = φ s + 1`.  In the triangle of the
piece `j` the straight segment from the point `y j s` of `γ` to the point `y' j (φ s)` of
`γ'` stays in the ideal triangle, and at a cut time the segments of the two pieces that meet
there are glued to each other, the gluing of the sides being affine.  The segments therefore
form a free homotopy from `γ` to `γ' ∘ φ`.

* `Surface.IdealTriangulation.IsCutStructure.exists_mem_Ico`: every time lies in the interval
  of a piece.
* `Surface.IdealTriangulation.IsCutStructure.loopHomotopic_comp`: the free homotopy from `γ` to
  `γ' ∘ φ`.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {γ γ' : ℝ → S} {m : ℕ} {t t' : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y y' : ℤ → ℝ → Fin 3 → ℝ}

/-- Every time lies in the interval of a piece of a cut structure. -/
theorem IsCutStructure.exists_mem_Ico (h : lam.IsCutStructure γ m t f a b y) (s : ℝ) :
    ∃ j, s ∈ Ico (t j) (t (j + 1)) := by
  obtain ⟨K₁, hK₁⟩ : ∃ K : ℤ, t (K * m) ≤ s := by
    refine ⟨⌊s - t 0⌋, ?_⟩
    have h1 := h.t_add_mul 0 ⌊s - t 0⌋
    rw [zero_add] at h1
    rw [h1]
    linarith [Int.floor_le (s - t 0)]
  obtain ⟨K₂, hK₂⟩ : ∃ K : ℤ, s < t (K * m) := by
    refine ⟨⌊s - t 0⌋ + 1, ?_⟩
    have h1 := h.t_add_mul 0 (⌊s - t 0⌋ + 1)
    rw [zero_add] at h1
    rw [h1]
    push_cast
    linarith [Int.lt_floor_add_one (s - t 0)]
  obtain ⟨j, hj, hmax⟩ := Int.exists_greatest_of_bdd (P := fun j => t j ≤ s)
    ⟨K₂ * m, fun z hz => by
      by_contra hcon
      have h2 : t (K₂ * m) ≤ t z := h.strictMono.monotone (not_le.1 hcon).le
      linarith⟩ ⟨K₁ * m, hK₁⟩
  refine ⟨j, hj, ?_⟩
  by_contra hcon
  have h3 := hmax (j + 1) (not_lt.1 hcon)
  omega

/-- A time of the closed interval of the piece `j` which lies in the half-open interval of the
piece `j'` has `j' = j`, or it is the final time of the piece `j` and `j' = j + 1`. -/
theorem IsCutStructure.eq_or_eq_of_mem_Icc (h : lam.IsCutStructure γ m t f a b y) {j j' : ℤ}
    {s : ℝ} (hs : s ∈ Icc (t j) (t (j + 1))) (hs' : s ∈ Ico (t j') (t (j' + 1))) :
    j' = j ∨ (j' = j + 1 ∧ s = t (j + 1)) := by
  have h1 : j < j' + 1 := h.strictMono.lt_iff_lt.1 (hs.1.trans_lt hs'.2)
  have h2 : j' ≤ j + 1 := h.strictMono.le_iff_le.1 (hs'.1.trans hs.2)
  rcases (by omega : j' = j ∨ j' = j + 1) with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr ⟨rfl, le_antisymm hs.2 hs'.1⟩

/-- The characteristic map of a face at two equal points of the triangle. -/
theorem faceMap_congr (lam : IdealTriangulation S F E) (k : F) {x x' : Fin 3 → ℝ} (e : x = x')
    (hx : x ∈ idealTriangle) (hx' : x' ∈ idealTriangle) :
    lam.faceMap k ⟨x, hx⟩ = lam.faceMap k ⟨x', hx'⟩ := by
  subst e
  rfl

/-- The point at the time `u`, clamped to `[0, 1]`, of the straight segment from the point
`y j s` of the first lift to the point `y' j (φ s)` of the second. -/
def stripPoint (y y' : ℤ → ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ) (j : ℤ) (p : ℝ × ℝ) : Fin 3 → ℝ :=
  (1 - max 0 (min 1 p.1)) • y j p.2 + max 0 (min 1 p.1) • y' j (φ p.2)

/-- The time `u` clamped to `[0, 1]` is nonnegative. -/
theorem clamp_nonneg (u : ℝ) : 0 ≤ max 0 (min 1 u) := le_max_left _ _

/-- The time `u` clamped to `[0, 1]` is at most `1`. -/
theorem clamp_le_one (u : ℝ) : max 0 (min 1 u) ≤ 1 := max_le zero_le_one (min_le_left _ _)

/-- Over the interval of the piece `j` the segment stays in the ideal triangle. -/
theorem IsCutStructure.stripPoint_mem (h : lam.IsCutStructure γ m t f a b y)
    (h' : lam.IsCutStructure γ' m t' f a b y') {φ : ℝ → ℝ}
    (hφI : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), φ s ∈ Icc (t' j) (t' (j + 1))) (j : ℤ)
    {p : ℝ × ℝ} (hp : p.2 ∈ Icc (t j) (t (j + 1))) : stripPoint y y' φ j p ∈ idealTriangle := by
  obtain ⟨h1, -⟩ := h.lift j p.2 hp
  obtain ⟨h2, -⟩ := h'.lift j (φ p.2) (hφI j p.2 hp)
  exact convex_idealTriangle h1 h2 (sub_nonneg.2 (clamp_le_one p.1)) (clamp_nonneg p.1)
    (by ring)

open Classical in
/-- The image in the surface of the segment over the piece `j`; the value `x₀` where the
segment leaves the ideal triangle (which does not happen over the interval of the piece). -/
def stripMap (lam : IdealTriangulation S F E) (f : ℤ → F) (y y' : ℤ → ℝ → Fin 3 → ℝ)
    (φ : ℝ → ℝ) (x₀ : S) (j : ℤ) (p : ℝ × ℝ) : S :=
  if hp : stripPoint y y' φ j p ∈ idealTriangle then
    lam.faceMap (f j) ⟨stripPoint y y' φ j p, hp⟩
  else x₀

/-- Where the segment over the piece `j` lies in the ideal triangle, `stripMap` is its image under
the face map of the triangle `f j`. -/
theorem stripMap_eq (lam : IdealTriangulation S F E) (f : ℤ → F) {y y' : ℤ → ℝ → Fin 3 → ℝ}
    {φ : ℝ → ℝ} (x₀ : S) {j : ℤ} {p : ℝ × ℝ} (hp : stripPoint y y' φ j p ∈ idealTriangle) :
    stripMap lam f y y' φ x₀ j p = lam.faceMap (f j) ⟨stripPoint y y' φ j p, hp⟩ :=
  dif_pos hp

/-- At the final time of the piece `j` the segments over the pieces `j` and `j + 1` have the
same image. -/
theorem IsCutStructure.stripMap_succ (h : lam.IsCutStructure γ m t f a b y)
    (h' : lam.IsCutStructure γ' m t' f a b y') {φ : ℝ → ℝ} (hφt : ∀ j, φ (t j) = t' j)
    (hφI : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), φ s ∈ Icc (t' j) (t' (j + 1))) (x₀ : S) (j : ℤ)
    {p : ℝ × ℝ} (hp : p.2 = t (j + 1)) :
    stripMap lam f y y' φ x₀ (j + 1) p = stripMap lam f y y' φ x₀ j p := by
  have hlt : t j < t (j + 1) := h.strictMono (lt_add_one j)
  have hlt1 : t (j + 1) < t (j + 1 + 1) := h.strictMono (lt_add_one (j + 1))
  have hm : stripPoint y y' φ j p ∈ idealTriangle :=
    h.stripPoint_mem h' hφI j (by rw [hp]; exact ⟨hlt.le, le_rfl⟩)
  have hm1 : stripPoint y y' φ (j + 1) p ∈ idealTriangle :=
    h.stripPoint_mem h' hφI (j + 1) (by rw [hp]; exact ⟨le_rfl, hlt1.le⟩)
  have e : stripPoint y y' φ j p = (1 - max 0 (min 1 p.1)) • y j (t (j + 1)) +
      max 0 (min 1 p.1) • y' j (t' (j + 1)) := by
    rw [stripPoint, hp, hφt]
  have e1 : stripPoint y y' φ (j + 1) p = (1 - max 0 (min 1 p.1)) • y (j + 1) (t (j + 1)) +
      max 0 (min 1 p.1) • y' (j + 1) (t' (j + 1)) := by
    rw [stripPoint, hp, hφt]
  rw [stripMap_eq lam f x₀ hm, stripMap_eq lam f x₀ hm1,
    faceMap_congr lam (f j) e hm (e ▸ hm), faceMap_congr lam (f (j + 1)) e1 hm1 (e1 ▸ hm1)]
  exact (h.faceMap_combo_succ h' j (e ▸ hm) (e1 ▸ hm1)).symm

/-- The index of a piece whose half-open interval contains the time `s`. -/
def IsCutStructure.index (h : lam.IsCutStructure γ m t f a b y) (s : ℝ) : ℤ :=
  (h.exists_mem_Ico s).choose

/-- The time `s` lies in the half-open interval of the piece with index `h.index s`. -/
theorem IsCutStructure.index_spec (h : lam.IsCutStructure γ m t f a b y) (s : ℝ) :
    s ∈ Ico (t (h.index s)) (t (h.index s + 1)) :=
  (h.exists_mem_Ico s).choose_spec

/-- The homotopy: over the interval of the piece `j` it is the image of the segments over that
piece. -/
def IsCutStructure.stripHomotopy (h : lam.IsCutStructure γ m t f a b y)
    (y' : ℤ → ℝ → Fin 3 → ℝ) (φ : ℝ → ℝ) (x₀ : S) (p : ℝ × ℝ) : S :=
  stripMap lam f y y' φ x₀ (h.index p.2) p

/-- Over the closed interval of the piece `j` the homotopy is the image of the segments over
that piece. -/
theorem IsCutStructure.stripHomotopy_eq (h : lam.IsCutStructure γ m t f a b y)
    (h' : lam.IsCutStructure γ' m t' f a b y') {φ : ℝ → ℝ} (hφt : ∀ j, φ (t j) = t' j)
    (hφI : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), φ s ∈ Icc (t' j) (t' (j + 1))) (x₀ : S) (j : ℤ)
    {p : ℝ × ℝ} (hp : p.2 ∈ Icc (t j) (t (j + 1))) :
    h.stripHomotopy y' φ x₀ p = stripMap lam f y y' φ x₀ j p := by
  rcases h.eq_or_eq_of_mem_Icc hp (h.index_spec p.2) with e | ⟨e, hs⟩
  · rw [IsCutStructure.stripHomotopy, e]
  · rw [IsCutStructure.stripHomotopy, e]
    exact h.stripMap_succ h' hφt hφI x₀ j hs

/-- The segments over a piece form a continuous map on the strip of that piece. -/
theorem IsCutStructure.continuousOn_stripMap (h : lam.IsCutStructure γ m t f a b y)
    (h' : lam.IsCutStructure γ' m t' f a b y') {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφI : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), φ s ∈ Icc (t' j) (t' (j + 1))) (x₀ : S) (j : ℤ) :
    ContinuousOn (stripMap lam f y y' φ x₀ j) {p : ℝ × ℝ | p.2 ∈ Icc (t j) (t (j + 1))} := by
  have hc : Continuous fun p : ℝ × ℝ => max 0 (min 1 p.1) :=
    continuous_const.max (continuous_const.min continuous_fst)
  have hy : ContinuousOn (fun p : ℝ × ℝ => y j p.2) {p : ℝ × ℝ | p.2 ∈ Icc (t j) (t (j + 1))} :=
    (h.contDiffOn j).continuousOn.comp continuous_snd.continuousOn fun p hp => hp
  have hy' : ContinuousOn (fun p : ℝ × ℝ => y' j (φ p.2))
      {p : ℝ × ℝ | p.2 ∈ Icc (t j) (t (j + 1))} :=
    (h'.contDiffOn j).continuousOn.comp (hφ.comp continuous_snd).continuousOn
      fun p hp => hφI j p.2 hp
  have hpt : ContinuousOn (stripPoint y y' φ j) {p : ℝ × ℝ | p.2 ∈ Icc (t j) (t (j + 1))} :=
    ((continuous_const.sub hc).continuousOn.smul hy).add (hc.continuousOn.smul hy')
  rw [continuousOn_iff_continuous_domRestrict]
  have hr : Continuous fun p : {p : ℝ × ℝ | p.2 ∈ Icc (t j) (t (j + 1))} =>
      lam.faceMap (f j) ⟨stripPoint y y' φ j p.1, h.stripPoint_mem h' hφI j p.2⟩ :=
    (lam.continuous_faceMap (f j)).comp
      ((continuousOn_iff_continuous_domRestrict.1 hpt).subtype_mk _)
  refine hr.congr fun p => ?_
  exact (stripMap_eq lam f x₀ (h.stripPoint_mem h' hφI j p.2)).symm

/-- The strips of the pieces are a locally finite family of subsets of the plane. -/
theorem IsCutStructure.locallyFinite_strip (h : lam.IsCutStructure γ m t f a b y) :
    LocallyFinite fun j : ℤ => {p : ℝ × ℝ | p.2 ∈ Icc (t j) (t (j + 1))} := by
  intro p
  obtain ⟨j₀, hj₀⟩ := h.exists_mem_Ico p.2
  have hlt : t (j₀ - 1) < t j₀ := h.strictMono (sub_one_lt j₀)
  refine ⟨{q : ℝ × ℝ | q.2 ∈ Ioo (t (j₀ - 1)) (t (j₀ + 1))},
    (isOpen_Ioo.preimage continuous_snd).mem_nhds ⟨hlt.trans_le hj₀.1, hj₀.2⟩,
    (finite_Icc (j₀ - 1) j₀).subset ?_⟩
  rintro j ⟨q, hq, hq'⟩
  have h1 : j < j₀ + 1 := h.strictMono.lt_iff_lt.1 (hq.1.trans_lt hq'.2)
  have h2 : j₀ - 1 < j + 1 := h.strictMono.lt_iff_lt.1 (hq'.1.trans_le hq.2)
  exact ⟨by omega, by omega⟩

/-- **The straight homotopy.**  Two closed curves with cut structures with the same number of
pieces, the same faces and the same sides: for every continuous map `φ` of the line which
sends the cut times of the first to the cut times of the second, the interval of every piece
into the interval of the piece with the same index, and satisfies `φ (s + 1) = φ s + 1`, the
first curve is freely homotopic to the second one reparametrised by `φ`. -/
theorem IsCutStructure.loopHomotopic_comp (h : lam.IsCutStructure γ m t f a b y)
    (h' : lam.IsCutStructure γ' m t' f a b y') {φ : ℝ → ℝ} (hφ : Continuous φ)
    (hφt : ∀ j, φ (t j) = t' j)
    (hφI : ∀ j, ∀ s ∈ Icc (t j) (t (j + 1)), φ s ∈ Icc (t' j) (t' (j + 1)))
    (hφ1 : ∀ s, φ (s + 1) = φ s + 1) : LoopHomotopic γ (fun s => γ' (φ s)) := by
  have hIcc : ∀ s : ℝ, ∃ j, s ∈ Icc (t j) (t (j + 1)) := fun s => by
    obtain ⟨j, hj⟩ := h.exists_mem_Ico s
    exact ⟨j, hj.1, hj.2.le⟩
  refine ⟨h.stripHomotopy y' φ (γ 0), ?_, fun s => ?_, fun s => ?_, fun u s => ?_⟩
  · refine (h.locallyFinite_strip).continuous ?_ (fun j => isClosed_Icc.preimage continuous_snd)
      fun j => ?_
    · refine eq_univ_of_forall fun p => ?_
      obtain ⟨j, hj⟩ := hIcc p.2
      exact mem_iUnion.2 ⟨j, hj⟩
    · exact (h.continuousOn_stripMap h' hφ hφI (γ 0) j).congr fun p hp =>
        h.stripHomotopy_eq h' hφt hφI (γ 0) j hp
  · obtain ⟨j, hj⟩ := hIcc s
    obtain ⟨h1, h2⟩ := h.lift j s hj
    have e : stripPoint y y' φ j (0, s) = y j s := by
      simp [stripPoint]
    rw [h.stripHomotopy_eq h' hφt hφI (γ 0) j (p := (0, s)) hj,
      stripMap_eq lam f (γ 0) (e ▸ h1), faceMap_congr lam (f j) e (e ▸ h1) h1, h2]
  · obtain ⟨j, hj⟩ := hIcc s
    obtain ⟨h1, h2⟩ := h'.lift j (φ s) (hφI j s hj)
    have e : stripPoint y y' φ j (1, s) = y' j (φ s) := by
      simp [stripPoint]
    rw [h.stripHomotopy_eq h' hφt hφI (γ 0) j (p := (1, s)) hj,
      stripMap_eq lam f (γ 0) (e ▸ h1), faceMap_congr lam (f j) e (e ▸ h1) h1, h2]
  · obtain ⟨j, hj⟩ := hIcc s
    have hj' : s + 1 ∈ Icc (t (j + m)) (t (j + m + 1)) := by
      rw [h.t_add j, show j + (m : ℤ) + 1 = j + 1 + m by ring, h.t_add (j + 1)]
      exact ⟨by linarith [hj.1], by linarith [hj.2]⟩
    have hm : stripPoint y y' φ j (u, s) ∈ idealTriangle := h.stripPoint_mem h' hφI j hj
    have hm' : stripPoint y y' φ (j + m) (u, s + 1) ∈ idealTriangle :=
      h.stripPoint_mem h' hφI (j + m) hj'
    have e : stripPoint y y' φ (j + m) (u, s + 1) = stripPoint y y' φ j (u, s) := by
      simp only [stripPoint]
      rw [h.y_add j s, hφ1 s, h'.y_add j (φ s)]
    rw [h.stripHomotopy_eq h' hφt hφI (γ 0) (j + m) (p := (u, s + 1)) hj',
      h.stripHomotopy_eq h' hφt hφI (γ 0) j (p := (u, s)) hj, stripMap_eq lam f (γ 0) hm',
      stripMap_eq lam f (γ 0) hm, h.f_add j]
    exact faceMap_congr lam (f j) e hm' hm

end IdealTriangulation

end Surface
