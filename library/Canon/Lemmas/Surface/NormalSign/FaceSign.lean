/-
The sign function of the pieces of a normal curve system in a face.
-/
import Canon.Lemmas.Surface.NormalCurve.Matching
import Canon.Lemmas.Surface.NormalCurve.Strips
import Canon.Lemmas.Surface.NormalSign.ArcFamily

/-!
# The sign function of a normal curve system in a face

The pieces in a face of a cut normal curve system are pairwise disjoint arcs of the triangle,
each joining two different sides, and their union is the trace of the curves on the face.  The
sign function of this family of arcs (`Surface.exists_sign_of_crosscuts`) is a two-colouring of
the face off the curves.

## Main definitions

* `Surface.IdealTriangulation.pieceArc t y j`: the lift of the piece `j` of a cut closed curve,
  parametrised by the unit interval.

## Main results

* `Surface.IdealTriangulation.IsNormalSystem.exists_faceSign`: the sign function of a face.
-/

open scoped Manifold ContDiff Topology
open Set

namespace Surface

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}

/-- The lift of the piece `j` of a cut closed curve, parametrised by the unit interval: the
parameter `u` is carried to the time `t j + u * (t (j + 1) - t j)`. -/
def pieceArc (t : ℤ → ℝ) (y : ℤ → ℝ → Fin 3 → ℝ) (j : ℤ) (u : ℝ) : Fin 3 → ℝ :=
  y j (t j + u * (t (j + 1) - t j))

section Cut

variable {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The time of the piece `j` at a parameter of the unit interval lies between the two cut
times of the piece. -/
theorem IsCutStructure.time_mem_Icc (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : t j + u * (t (j + 1) - t j) ∈ Icc (t j) (t (j + 1)) := by
  have hlt := h.strictMono (lt_add_one j)
  constructor
  · nlinarith [hu.1]
  · nlinarith [hu.2]

/-- The time of the piece `j` at a parameter of the open unit interval lies strictly between
the two cut times of the piece. -/
theorem IsCutStructure.time_mem_Ioo (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) : t j + u * (t (j + 1) - t j) ∈ Ioo (t j) (t (j + 1)) := by
  have hlt := h.strictMono (lt_add_one j)
  constructor
  · nlinarith [hu.1]
  · nlinarith [hu.2]

/-- The arc of the piece `j` sweeps out the lift of the piece. -/
theorem IsCutStructure.image_pieceArc (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    pieceArc t y j '' Icc 0 1 = y j '' Icc (t j) (t (j + 1)) := by
  have hlt := h.strictMono (lt_add_one j)
  ext x
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨_, h.time_mem_Icc j hu, rfl⟩
  · rintro ⟨τ, hτ, rfl⟩
    refine ⟨(τ - t j) / (t (j + 1) - t j), ⟨div_nonneg (by linarith [hτ.1]) (by linarith),
      (div_le_one (by linarith)).2 (by linarith [hτ.2])⟩, ?_⟩
    unfold pieceArc
    rw [div_mul_cancel₀ _ (by linarith : t (j + 1) - t j ≠ 0)]
    congr 1
    ring

/-- The arc of a piece is continuous. -/
theorem IsCutStructure.continuousOn_pieceArc (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    ContinuousOn (pieceArc t y j) (Icc 0 1) :=
  (h.contDiffOn j).continuousOn.comp (by fun_prop) fun _ hu => h.time_mem_Icc j hu

/-- The arc of a piece lies in the triangle. -/
theorem IsCutStructure.pieceArc_mem (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) : pieceArc t y j u ∈ idealTriangle :=
  (h.lift j _ (h.time_mem_Icc j hu)).1

/-- The arc of a piece starts on the side `a j`. -/
theorem IsCutStructure.pieceArc_zero (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    pieceArc t y j 0 (a j + 2) = 0 := by
  unfold pieceArc
  rw [zero_mul, add_zero]
  exact h.start j

/-- The arc of a piece ends on the side `b j`. -/
theorem IsCutStructure.pieceArc_one (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    pieceArc t y j 1 (b j + 2) = 0 := by
  unfold pieceArc
  rw [one_mul, add_sub_cancel]
  exact h.stop j

/-- A piece of a cut closed curve without returning pieces joins two different sides. -/
theorem IsCutStructure.a_ne_b (h : lam.IsCutStructure γ m t f a b y) (hr : lam.HasNoReturn γ)
    (j : ℤ) : a j ≠ b j := by
  intro hab
  refine hr (f j) (a j) (y j) (t j) (t (j + 1)) (h.strictMono (lt_add_one j))
    (h.contDiffOn j).continuousOn (fun s hs => h.lift j s hs)
    (fun s hs i => h.pos_of_mem_Ioo j s hs i) (h.start j) ?_
  rw [hab]
  exact h.stop j

/-- Every piece is a translate of a piece of the first period. -/
theorem IsCutStructure.exists_lt_image_eq (h : lam.IsCutStructure γ m t f a b y) (j : ℤ) :
    ∃ j₀ : ℤ, 0 ≤ j₀ ∧ j₀ < m ∧ f j₀ = f j ∧ a j₀ = a j ∧ b j₀ = b j ∧
      y j₀ '' Icc (t j₀) (t (j₀ + 1)) = y j '' Icc (t j) (t (j + 1)) := by
  have hm : (0 : ℤ) < m := by exact_mod_cast h.pos
  have hj : j % (m : ℤ) + j / (m : ℤ) * (m : ℤ) = j := by
    rw [add_comm]
    exact Int.ediv_mul_add_emod j _
  set j₀ := j % (m : ℤ) with hj₀
  set K := j / (m : ℤ) with hK
  have hj1 : j₀ + 1 + K * m = j + 1 := by rw [← hj]; ring
  refine ⟨j₀, Int.emod_nonneg _ hm.ne', Int.emod_lt_of_pos _ hm, ?_, ?_, ?_, ?_⟩
  · rw [← hj, h.f_add_mul]
  · rw [← hj, h.a_add_mul]
  · rw [← hj, h.b_add_mul]
  · have ht0 : t j = t j₀ + K := by rw [← hj, h.t_add_mul]
    have ht1 : t (j + 1) = t (j₀ + 1) + K := by rw [← hj1, h.t_add_mul]
    ext x
    constructor
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨τ + K, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
      rw [← hj, h.y_add_mul]
    · rintro ⟨τ, hτ, rfl⟩
      refine ⟨τ - K, ⟨by linarith [hτ.1], by linarith [hτ.2]⟩, ?_⟩
      have := h.y_add_mul j₀ K (τ - K)
      rw [sub_add_cancel, hj] at this
      exact this.symm

/-- The end of a piece of a cut closed curve without double points is not the start of a piece
in the same face, seen in the triangle. -/
theorem IsCutStructure.stop_ne_start (h : lam.IsCutStructure γ m t f a b y)
    (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) {j j' : ℤ} (hf : f j = f j') :
    y j (t (j + 1)) ≠ y j' (t j') := by
  intro hy
  have hlt := h.strictMono (lt_add_one j)
  have hlt' := h.strictMono (lt_add_one j')
  obtain ⟨h1, e1⟩ := h.lift j (t (j + 1)) ⟨hlt.le, le_rfl⟩
  obtain ⟨h2, e2⟩ := h.lift j' (t j') ⟨le_rfl, hlt'.le⟩
  have hγ : γ (t (j + 1)) = γ (t j') := by
    rw [← e1, ← e2]
    congr 1
    · exact Subtype.ext hy
  obtain ⟨K, hK⟩ := h.exists_eq_add_mul hinj hγ
  have hb : b j = a j' :=
    side_unique h1 (h.stop j) (by rw [hy]; exact h.start j')
  refine h.side_ne j (Prod.ext ?_ ?_)
  · change f j = f (j + 1)
    rw [hf, hK, h.f_add_mul]
  · change b j = a (j + 1)
    rw [hb, hK, h.a_add_mul]

/-- A real number lies in at most one of the half open intervals between consecutive cut
times. -/
theorem IsCutStructure.eq_of_mem_Ico (h : lam.IsCutStructure γ m t f a b y) {j j' : ℤ} {u : ℝ}
    (hu : u ∈ Ico (t j) (t (j + 1))) (hu' : u ∈ Ico (t j') (t (j' + 1))) : j = j' := by
  have h1 := h.strictMono.lt_iff_lt.1 (hu.1.trans_lt hu'.2)
  have h2 := h.strictMono.lt_iff_lt.1 (hu'.1.trans_lt hu.2)
  omega

/-- Two indices of the first period which differ by a multiple of the period are equal. -/
theorem eq_of_eq_add_mul {m : ℕ} {j j' K : ℤ} (hj0 : 0 ≤ j) (hjm : j < m) (hj0' : 0 ≤ j')
    (hjm' : j' < m) (h : j' = j + K * m) : K = 0 := by
  rcases lt_trichotomy K 0 with hK | hK | hK
  · have : K * (m : ℤ) ≤ -1 * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega
  · exact hK
  · have : 1 * (m : ℤ) ≤ K * m := mul_le_mul_of_nonneg_right (by omega) (by omega)
    omega

/-- **The pieces in a face are disjoint arcs.**  Two points of the lifts of two pieces of the
first period, in the same face, of a cut closed curve without double points coincide only if
the pieces and the times are the same. -/
theorem IsCutStructure.eq_of_apply_eq (h : lam.IsCutStructure γ m t f a b y)
    (hinj : ∀ s s', γ s = γ s' → ∃ K : ℤ, s' = s + K) {j j' : ℤ} (hj0 : 0 ≤ j) (hjm : j < m)
    (hj0' : 0 ≤ j') (hjm' : j' < m) (hf : f j = f j') {τ τ' : ℝ}
    (hτ : τ ∈ Icc (t j) (t (j + 1))) (hτ' : τ' ∈ Icc (t j') (t (j' + 1)))
    (hy : y j τ = y j' τ') : j = j' ∧ τ = τ' := by
  obtain ⟨h1, e1⟩ := h.lift j τ hτ
  obtain ⟨h2, e2⟩ := h.lift j' τ' hτ'
  have hγ : γ τ = γ τ' := by
    rw [← e1, ← e2]
    congr 1
    · exact Subtype.ext hy
  obtain ⟨K, hK⟩ := hinj τ τ' hγ
  rcases hτ.2.lt_or_eq with hlt | heq <;> rcases hτ'.2.lt_or_eq with hlt' | heq'
  · -- two times which are not the ends of their pieces
    have hmem : τ' ∈ Ico (t (j + K * m)) (t (j + K * m + 1)) := by
      rw [show j + K * m + 1 = j + 1 + K * m by ring, h.t_add_mul, h.t_add_mul, hK]
      exact ⟨by linarith [hτ.1], by linarith⟩
    have hjj := h.eq_of_mem_Ico ⟨hτ'.1, hlt'⟩ hmem
    have hK0 := eq_of_eq_add_mul hj0 hjm hj0' hjm' hjj
    subst hK0
    exact ⟨by simpa using hjj.symm, by simpa using hK.symm⟩
  · -- the first time is not an end, the second one is: the second piece ends where the first
    -- one starts
    exfalso
    have hmem : τ ∈ Ico (t (j' + 1 + -K * m)) (t (j' + 1 + -K * m + 1)) := by
      rw [show j' + 1 + -K * m + 1 = j' + 1 + 1 + -K * m by ring, h.t_add_mul, h.t_add_mul]
      have hlt2 := h.strictMono (lt_add_one (j' + 1))
      push_cast
      exact ⟨by linarith, by linarith⟩
    have hjj := h.eq_of_mem_Ico ⟨hτ.1, hlt⟩ hmem
    have hτj : τ = t j := by
      rw [hjj, h.t_add_mul]
      push_cast
      linarith
    rw [hτj, heq'] at hy
    exact h.stop_ne_start hinj hf.symm hy.symm
  · -- the first time is an end, the second one is not
    exfalso
    have hmem : τ' ∈ Ico (t (j + 1 + K * m)) (t (j + 1 + K * m + 1)) := by
      rw [show j + 1 + K * m + 1 = j + 1 + 1 + K * m by ring, h.t_add_mul, h.t_add_mul]
      have hlt2 := h.strictMono (lt_add_one (j + 1))
      exact ⟨by linarith, by linarith⟩
    have hjj := h.eq_of_mem_Ico ⟨hτ'.1, hlt'⟩ hmem
    have hτj : τ' = t j' := by
      rw [hjj, h.t_add_mul]
      linarith
    rw [heq, hτj] at hy
    exact h.stop_ne_start hinj hf hy
  · -- two ends
    have hjj : j' + 1 = j + 1 + K * m := by
      apply h.strictMono.injective
      rw [h.t_add_mul, ← heq, ← heq', hK]
    have hK0 := eq_of_eq_add_mul hj0 hjm hj0' hjm' (by linarith)
    subst hK0
    exact ⟨by omega, by simpa using hK.symm⟩

end Cut

section Face

variable {n : ℕ} {γ : Fin n → ℝ → S} {m : Fin n → ℕ} {t : Fin n → ℤ → ℝ} {f : Fin n → ℤ → F}
  {a b : Fin n → ℤ → Fin 3} {y : Fin n → ℤ → ℝ → Fin 3 → ℝ}

/-- **The trace of a cut curve system on a face.**  The points of the triangle of the face
`f'` which are carried into the curves by the characteristic map are the points of the arcs of
the pieces of the first periods which run in that face. -/
theorem setOf_faceMap_mem_eq_iUnion_pieceArc
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) (f' : F) :
    {x | ∃ hx : x ∈ idealTriangle, lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)} =
      ⋃ p : {p : (i : Fin n) × Fin (m i) // f p.1 ((p.2 : ℕ) : ℤ) = f'},
        pieceArc (t p.1.1) (y p.1.1) ((p.1.2 : ℕ) : ℤ) '' Icc 0 1 := by
  ext x
  simp only [mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hx, hmemC⟩
    -- a piece, of any period, through the point
    have key : ∃ (i : Fin n) (j : ℤ), f i j = f' ∧ x ∈ y i j '' Icc (t i j) (t i (j + 1)) := by
      by_cases hpos : ∀ l, 0 < x l
      · obtain ⟨i, τ, hτ⟩ := hmemC
        obtain ⟨j, hj, -⟩ := existsUnique_mem_Ico_of_add (hcs i).pos (hcs i).strictMono
          (hcs i).t_add τ
        obtain ⟨hy, ey⟩ := (hcs i).lift j τ ⟨hj.1, hj.2.le⟩
        have h1 := lam.eq_of_faceMap_eq_of_pos (x := ⟨x, hx⟩) hpos (hτ.symm.trans ey.symm)
        exact ⟨i, j, h1.1.symm, τ, ⟨hj.1, hj.2.le⟩, (congrArg Subtype.val h1.2).symm⟩
      · simp only [not_forall, not_lt] at hpos
        obtain ⟨l, hl⟩ := hpos
        have hl0 : x l = 0 := le_antisymm hl (idealTriangle_nonneg hx l)
        obtain ⟨k, hk⟩ := exists_side_of_eq_zero hl0
        have hτ₀ : x (k + 1) ∈ lam.sideParams (⋃ i, range (γ i)) f' k :=
          ⟨_, mem_iUnion.2 hmemC, ⟨x, hx⟩, hk, rfl, rfl⟩
        obtain ⟨i, j, ⟨hf, ha, hy⟩ | ⟨hf, hb, hy⟩⟩ :=
          IsNormalSystem.exists_piece_of_mem_sideParams hcs hτ₀
        · have hlt := (hcs i).strictMono (lt_add_one j)
          have hz := ((hcs i).lift j (t i j) ⟨le_rfl, hlt.le⟩).1
          have hz0 : y i j (t i j) (k + 2) = 0 := ha ▸ (hcs i).start j
          refine ⟨i, j, hf, t i j, ⟨le_rfl, hlt.le⟩, ?_⟩
          rw [eq_sideAt hz hz0, hy, ← eq_sideAt hx hk]
        · have hlt := (hcs i).strictMono (lt_add_one j)
          have hz := ((hcs i).lift j (t i (j + 1)) ⟨hlt.le, le_rfl⟩).1
          have hz0 : y i j (t i (j + 1)) (k + 2) = 0 := hb ▸ (hcs i).stop j
          refine ⟨i, j, hf, t i (j + 1), ⟨hlt.le, le_rfl⟩, ?_⟩
          rw [eq_sideAt hz hz0, hy, ← eq_sideAt hx hk]
    obtain ⟨i, j, hf, hxj⟩ := key
    obtain ⟨j₀, h0, hm, hf₀, -, -, himg⟩ := (hcs i).exists_lt_image_eq j
    have hcast : ((j₀.toNat : ℕ) : ℤ) = j₀ := Int.toNat_of_nonneg h0
    refine ⟨⟨⟨i, ⟨j₀.toNat, by omega⟩⟩, ?_⟩, ?_⟩
    · change f i ((j₀.toNat : ℕ) : ℤ) = f'
      rw [hcast, hf₀, hf]
    · change x ∈ pieceArc (t i) (y i) ((j₀.toNat : ℕ) : ℤ) '' Icc 0 1
      rw [hcast, (hcs i).image_pieceArc, himg]
      exact hxj
  · rintro ⟨⟨⟨i, j⟩, hp⟩, u, hu, rfl⟩
    obtain ⟨hy, ey⟩ := (hcs i).lift j _ ((hcs i).time_mem_Icc j hu)
    refine ⟨hy, i, _, ey.symm.trans ?_⟩
    congr 1

/-- The points of a cut curve system on a side of a face are the points of that side which
the characteristic map carries into the curves. -/
theorem sideParams_eq_setOf_sideAt_mem (C : Set S) (f' : F) (k : Fin 3) :
    lam.sideParams C f' k =
      {τ | sideAt k τ ∈ {x | ∃ hx : x ∈ idealTriangle, lam.faceMap f' ⟨x, hx⟩ ∈ C}} := by
  ext τ
  constructor
  · rintro ⟨s, hs, x, hx2, hx1, rfl⟩
    have hx : sideAt k τ = (x : Fin 3 → ℝ) := by rw [eq_sideAt x.2 hx2, hx1]
    exact ⟨hx ▸ x.2, by
      have : (⟨sideAt k τ, hx ▸ x.2⟩ : idealTriangle) = x := Subtype.ext hx
      rw [this]
      exact hs⟩
  · rintro ⟨hx, hs⟩
    exact ⟨_, hs, ⟨sideAt k τ, hx⟩, sideAt_add_two k τ, sideAt_add_one k τ, rfl⟩

variable [ChartedSpace (EuclideanHalfSpace 2) S]

/-- **The sign function of a face.**  Let a normal curve system of an ideal triangulation be
cut by the edges, and let `f'` be a face.  There are a function `s` on the triangle and numbers
`N 0`, `N 1`, `N 2` such that: `s` is continuous on the triangle off the trace of the curves
and has the values `1` and `-1` there; it takes both values in every neighbourhood of every
point of the trace; the curves have `N k + N (k + 1)` points on the side `k` of the face; and
on the side `k` the function is `(-1) ^ N k` near the vertex `k` and `(-1) ^ N (k + 1)` near
the vertex `k + 1`, and it takes both values, at points of the side off the curves, in every
neighbourhood of every point of the curves on the side.  The number `N k` is the number of
pieces in the face which go round the vertex `k`. -/
theorem IsNormalSystem.exists_faceSign (hn : lam.IsNormalSystem γ)
    (hcs : ∀ i, lam.IsCutStructure (γ i) (m i) (t i) (f i) (a i) (b i) (y i)) (f' : F) :
    ∃ (s : (Fin 3 → ℝ) → ℝ) (N : Fin 3 → ℕ),
      ContinuousOn s (idealTriangle \
        {x | ∃ hx : x ∈ idealTriangle, lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)}) ∧
      (∀ x ∈ idealTriangle \
        {x | ∃ hx : x ∈ idealTriangle, lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)},
        s x = 1 ∨ s x = -1) ∧
      (∀ z ∈ {x | ∃ hx : x ∈ idealTriangle, lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)},
        ∀ W ∈ 𝓝 z,
        (∃ x ∈ W ∩ (idealTriangle \
          {x | ∃ hx : x ∈ idealTriangle, lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)}),
          s x = 1) ∧
        ∃ x ∈ W ∩ (idealTriangle \
          {x | ∃ hx : x ∈ idealTriangle, lam.faceMap f' ⟨x, hx⟩ ∈ ⋃ i, range (γ i)}),
          s x = -1) ∧
      (∀ k, (lam.sideParams (⋃ i, range (γ i)) f' k).ncard = N k + N (k + 1)) ∧
      (∀ k, ∃ δ > 0, ∀ u ∈ Ioo 0 δ, s (sideAt k u) = (-1) ^ N k) ∧
      (∀ k, ∃ δ > 0, ∀ u ∈ Ioo (1 - δ) 1, s (sideAt k u) = (-1) ^ N (k + 1)) ∧
      ∀ k, ∀ τ ∈ lam.sideParams (⋃ i, range (γ i)) f' k, ∀ W ∈ 𝓝 τ,
        (∃ u ∈ W ∩ (Ioo 0 1 \ lam.sideParams (⋃ i, range (γ i)) f' k), s (sideAt k u) = 1) ∧
          ∃ u ∈ W ∩ (Ioo 0 1 \ lam.sideParams (⋃ i, range (γ i)) f' k),
            s (sideAt k u) = -1 := by
  classical
  have hinjγ : ∀ i s s', γ i s = γ i s' → ∃ K : ℤ, s' = s + K := fun i s s' h =>
    (hn.eq_imp i i s s' h).2
  -- the arcs of the pieces of the first periods in the face
  have hab : ∀ p : {p : (i : Fin n) × Fin (m i) // f p.1 ((p.2 : ℕ) : ℤ) = f'},
      a p.1.1 ((p.1.2 : ℕ) : ℤ) ≠ b p.1.1 ((p.1.2 : ℕ) : ℤ) := fun p =>
    (hcs p.1.1).a_ne_b (hn.hasNoReturn p.1.1) _
  have hinj : ∀ p : {p : (i : Fin n) × Fin (m i) // f p.1 ((p.2 : ℕ) : ℤ) = f'},
      InjOn (pieceArc (t p.1.1) (y p.1.1) ((p.1.2 : ℕ) : ℤ)) (Icc 0 1) := by
    intro p u hu u' hu' huu
    have hlt := (hcs p.1.1).strictMono (lt_add_one ((p.1.2 : ℕ) : ℤ))
    have h1 := ((hcs p.1.1).eq_of_apply_eq (hinjγ p.1.1) (by positivity)
      (by exact_mod_cast p.1.2.2) (by positivity) (by exact_mod_cast p.1.2.2) rfl
      ((hcs p.1.1).time_mem_Icc _ hu) ((hcs p.1.1).time_mem_Icc _ hu') huu).2
    have h2 : (u - u') * (t p.1.1 (((p.1.2 : ℕ) : ℤ) + 1) - t p.1.1 ((p.1.2 : ℕ) : ℤ)) = 0 := by
      linarith
    rcases mul_eq_zero.1 h2 with h3 | h3
    · linarith
    · linarith
  have hdisj : ∀ p q : {p : (i : Fin n) × Fin (m i) // f p.1 ((p.2 : ℕ) : ℤ) = f'}, p ≠ q →
      Disjoint (pieceArc (t p.1.1) (y p.1.1) ((p.1.2 : ℕ) : ℤ) '' Icc 0 1)
        (pieceArc (t q.1.1) (y q.1.1) ((q.1.2 : ℕ) : ℤ) '' Icc 0 1) := by
    rintro ⟨⟨i, j⟩, hp⟩ ⟨⟨i', j'⟩, hq⟩ hne
    refine Set.disjoint_left.2 ?_
    rintro x ⟨u, hu, rfl⟩ ⟨u', hu', huu⟩
    apply hne
    have hτ := (hcs i).time_mem_Icc ((j : ℕ) : ℤ) hu
    have hτ' := (hcs i').time_mem_Icc ((j' : ℕ) : ℤ) hu'
    obtain ⟨h1, e1⟩ := (hcs i).lift _ _ hτ
    obtain ⟨h2, e2⟩ := (hcs i').lift _ _ hτ'
    have hff : f i ((j : ℕ) : ℤ) = f i' ((j' : ℕ) : ℤ) := hp.trans hq.symm
    have hγ : γ i (t i ((j : ℕ) : ℤ) + u * (t i (((j : ℕ) : ℤ) + 1) - t i ((j : ℕ) : ℤ))) =
        γ i' (t i' ((j' : ℕ) : ℤ) +
          u' * (t i' (((j' : ℕ) : ℤ) + 1) - t i' ((j' : ℕ) : ℤ))) := by
      rw [← e1, ← e2]
      congr 1
      · exact Subtype.ext huu.symm
    obtain rfl : i = i' := (hn.eq_imp i i' _ _ hγ).1
    have h3 := ((hcs i).eq_of_apply_eq (hinjγ i) (by positivity) (by exact_mod_cast j.2)
      (by positivity) (by exact_mod_cast j'.2) hff hτ hτ' huu.symm).1
    have h4 : j = j' := Fin.ext (by exact_mod_cast h3)
    subst h4
    rfl
  obtain ⟨s, hs1, hs2, hs3, hs4, hs5, hs6⟩ := exists_sign_of_crosscuts
    (Y := fun p : {p : (i : Fin n) × Fin (m i) // f p.1 ((p.2 : ℕ) : ℤ) = f'} =>
      pieceArc (t p.1.1) (y p.1.1) ((p.1.2 : ℕ) : ℤ))
    (a := fun p => a p.1.1 ((p.1.2 : ℕ) : ℤ)) (b := fun p => b p.1.1 ((p.1.2 : ℕ) : ℤ)) hab
    (fun p => (hcs p.1.1).continuousOn_pieceArc _) hinj
    (fun p u hu => (hcs p.1.1).pieceArc_mem _ hu)
    (fun p u hu i => (hcs p.1.1).pos_of_mem_Ioo _ _ ((hcs p.1.1).time_mem_Ioo _ hu) i)
    (fun p => (hcs p.1.1).pieceArc_zero _) (fun p => (hcs p.1.1).pieceArc_one _) hdisj
  have hcount := ncard_setOf_sideAt_mem_iUnion
    (Y := fun p : {p : (i : Fin n) × Fin (m i) // f p.1 ((p.2 : ℕ) : ℤ) = f'} =>
      pieceArc (t p.1.1) (y p.1.1) ((p.1.2 : ℕ) : ℤ))
    (a := fun p => a p.1.1 ((p.1.2 : ℕ) : ℤ)) (b := fun p => b p.1.1 ((p.1.2 : ℕ) : ℤ)) hab
    (fun p u hu => (hcs p.1.1).pieceArc_mem _ hu)
    (fun p u hu i => (hcs p.1.1).pos_of_mem_Ioo _ _ ((hcs p.1.1).time_mem_Ioo _ hu) i)
    (fun p => (hcs p.1.1).pieceArc_zero _) (fun p => (hcs p.1.1).pieceArc_one _) hdisj
  have hsp : ∀ k, lam.sideParams (⋃ i, range (γ i)) f' k = {τ | sideAt k τ ∈
      ⋃ p : {p : (i : Fin n) × Fin (m i) // f p.1 ((p.2 : ℕ) : ℤ) = f'},
        pieceArc (t p.1.1) (y p.1.1) ((p.1.2 : ℕ) : ℤ) '' Icc 0 1} := fun k => by
    rw [sideParams_eq_setOf_sideAt_mem, setOf_faceMap_mem_eq_iUnion_pieceArc hcs f']
  rw [← setOf_faceMap_mem_eq_iUnion_pieceArc hcs f'] at hs1 hs2 hs3
  refine ⟨s, fun k => (Finset.univ.filter fun p :
      {p : (i : Fin n) × Fin (m i) // f p.1 ((p.2 : ℕ) : ℤ) = f'} =>
      commonVertex (a p.1.1 ((p.1.2 : ℕ) : ℤ)) (b p.1.1 ((p.1.2 : ℕ) : ℤ)) = k).card,
    hs1, hs2, hs3, fun k => ?_, hs4, hs5, fun k τ hτ W hW => ?_⟩
  · rw [hsp k]
    exact hcount k
  · rw [hsp k] at hτ ⊢
    obtain ⟨⟨u, hu, hu1, hu2⟩, u', hu', hu1', hu2'⟩ := hs6 k τ hτ W hW
    exact ⟨⟨u, ⟨hu.1, hu.2, hu1⟩, hu2⟩, u', ⟨hu'.1, hu'.2, hu1'⟩, hu2'⟩

end Face

end IdealTriangulation

end Surface
