/-
The local picture of a locally finite family of horizontal and vertical pieces.
-/
import Canon.Lemmas.Surface.FlatCover.Segments
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.LocallyFinite

/-!
# The local picture of a staircase

A staircase is given by a locally finite family of pieces, the `i`th being a horizontal or
vertical segment `g i` on `[0, a i]`. In a natural chart at a point the pieces lie, near the
point, on the four half axes, and the number of passages through a point of a half axis depends
only on the half axis.

* `Surface.FlatCover.pieceSet`, `multiplicity`, `ends`: the points of a family, the numbers of
  passages and of ends at a point.
* `Surface.FlatCover.IsPieces`: the hypothesis on a family.
* `Surface.FlatCover.IsPieces.exists_model`: the local picture.
-/

open Complex Filter Topology Set

namespace Surface.FlatCover

variable {X ι : Type*}

/-- The points of a family of pieces. -/
def pieceSet (g : ι → ℝ → X) (a : ι → ℝ) : Set X :=
  ⋃ i, g i '' Icc 0 (a i)

/-- The passages of a family of pieces through a point: a piece and a parameter. -/
def passages (g : ι → ℝ → X) (a : ι → ℝ) (x : X) : Set (ι × ℝ) :=
  {p | p.2 ∈ Icc 0 (a p.1) ∧ g p.1 p.2 = x}

/-- The number of passages of a family of pieces through a point. -/
noncomputable def multiplicity (g : ι → ℝ → X) (a : ι → ℝ) (x : X) : ℕ :=
  (passages g a x).ncard

/-- The number of ends of pieces at a point. -/
noncomputable def ends (g : ι → ℝ → X) (a : ι → ℝ) (x : X) : ℕ :=
  {p ∈ passages g a x | p.2 = 0}.ncard + {p ∈ passages g a x | p.2 = a p.1}.ncard

/-- No piece ends at a point without passages. -/
theorem ends_eq_zero_of_multiplicity {g : ι → ℝ → X} {a : ι → ℝ} {x : X}
    (hfin : (passages g a x).Finite) (h : multiplicity g a x = 0) : ends g a x = 0 := by
  rw [multiplicity, Set.ncard_eq_zero hfin] at h
  simp [ends, h]

variable {G : Type*} [Group G] [MulAction G X] [TopologicalSpace X] (D : FlatCover G X)

/-- A locally finite family of horizontal and vertical segments of positive length. -/
structure IsPieces (g : ι → ℝ → X) (a : ι → ℝ) : Prop where
  length_pos : ∀ i, 0 < a i
  isSeg : ∀ i, D.IsHSeg (g i) (Icc 0 (a i)) ∨ D.IsVSeg (g i) (Icc 0 (a i))
  locallyFinite : LocallyFinite fun i => g i '' Icc 0 (a i)

variable {D}

/-- A natural parametrisation of a set of reals in the direction `u` reads, near each parameter
and in each natural chart, as a straight segment in the direction of `u` or `- u`. -/
theorem exists_sign_reading {g : ℝ → X} {s : Set ℝ} {t : ℝ} (ht : t ∈ s) {u : ℂ} {F : ℂ → X}
    (hF : ∀ r : ℝ, F (r * u) = g r)
    (h : IsNatural D.charts F ((fun r : ℝ => (r : ℂ) * u) '' s))
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) (hx : g t ∈ e.source) :
    ∃ σ : ℤˣ, ∀ᶠ r in 𝓝[s] t,
      g r ∈ e.source ∧ e (g r) = e (g t) + ((σ : ℤ) : ℂ) * u * ((r - t : ℝ) : ℂ) := by
  obtain ⟨σ, c, hev⟩ := D.exists_reading h (mem_image_of_mem _ ht) he ((hF t).symm ▸ hx)
  have hlim : Tendsto (fun r : ℝ => (r : ℂ) * u) (𝓝[s] t)
      (𝓝[(fun r : ℝ => (r : ℂ) * u) '' s] ((t : ℂ) * u)) :=
    (show Continuous fun r : ℝ => (r : ℂ) * u by fun_prop).continuousWithinAt.tendsto_nhdsWithin
      (mapsTo_image _ _)
  have h1 := hlim.eventually hev
  simp only [hF] at h1
  refine ⟨σ, h1.mono fun r hr => ⟨hr.1, ?_⟩⟩
  rw [hr.2, (h1.self_of_nhdsWithin ht).2]
  push_cast
  ring

/-- In a natural chart a piece reads as a straight segment in one of the four directions. -/
theorem exists_seg_reading {g : ℝ → X} {s : Set ℝ} {t : ℝ}
    (h : D.IsHSeg g s ∨ D.IsVSeg g s) (ht : t ∈ s)
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) (hx : g t ∈ e.source) :
    ∃ k : Fin 4, ∀ᶠ r in 𝓝[s] t,
      g r ∈ e.source ∧ e (g r) = e (g t) + I ^ (k : ℕ) * ((r - t : ℝ) : ℂ) := by
  have key : ∀ (σ : ℤˣ) (j : Fin 4), ∃ k : Fin 4,
      I ^ (k : ℕ) = ((σ : ℤ) : ℂ) * I ^ (j : ℕ) := by
    intro σ j
    rcases Int.units_eq_one_or σ with rfl | rfl
    · exact ⟨j, by simp⟩
    · refine ⟨j + 2, ?_⟩
      fin_cases j <;> simp [pow_succ]
  rcases h with h | h
  · obtain ⟨σ, hσ⟩ := exists_sign_reading (u := 1) (F := fun z : ℂ => g z.re) ht
      (fun r => by simp) (by simp only [FlatCover.IsHSeg] at h; simpa only [mul_one] using h) he hx
    obtain ⟨k, hk⟩ := key σ 0
    exact ⟨k, by simpa [hk] using hσ⟩
  · obtain ⟨σ, hσ⟩ := exists_sign_reading (u := I) (F := fun z : ℂ => g z.im) ht
      (fun r => by simp) h he hx
    obtain ⟨k, hk⟩ := key σ 1
    exact ⟨k, by simpa [hk] using hσ⟩

/-- A point of a segment lies in a natural chart. -/
theorem exists_chart_of_seg {g : ℝ → X} {s : Set ℝ} {t : ℝ} (h : D.IsHSeg g s ∨ D.IsVSeg g s)
    (ht : t ∈ s) : ∃ e ∈ D.charts, g t ∈ e.source := by
  rcases h with h | h
  · obtain ⟨e, he, -, -, h1, -⟩ := h _ (mem_image_of_mem _ ht)
    exact ⟨e, he, by simpa using h1⟩
  · obtain ⟨e, he, -, -, h1, -⟩ := h _ (mem_image_of_mem _ ht)
    exact ⟨e, he, by simpa using h1⟩

/-- A segment is continuous. -/
theorem continuousOn_of_seg {g : ℝ → X} {s : Set ℝ} (h : D.IsHSeg g s ∨ D.IsVSeg g s) :
    ContinuousOn g s :=
  h.elim IsHSeg.continuousOn IsVSeg.continuousOn

/-- The four directions are distinct, also up to positive factors. -/
theorem eq_and_eq_of_mul_I_pow {j k : Fin 4} {r r' : ℝ} (hr : 0 < r) (hr' : 0 < r')
    (h : (r : ℂ) * I ^ (j : ℕ) = r' * I ^ (k : ℕ)) : j = k ∧ r = r' := by
  fin_cases j <;> fin_cases k <;> simp [pow_succ, Complex.ext_iff] at h ⊢ <;> linarith

/-- The norm of a multiple of a direction. -/
theorem norm_mul_I_pow (r : ℝ) (k : Fin 4) : ‖(r : ℂ) * I ^ (k : ℕ)‖ = |r| := by simp

variable {g : ι → ℝ → X} {a : ι → ℝ}

/-- A point of a piece is regular: it lies in a natural chart. -/
theorem IsPieces.exists_chart_of_mem (hP : D.IsPieces g a) {x : X} (hx : x ∈ pieceSet g a) :
    ∃ e ∈ D.charts, x ∈ e.source := by
  obtain ⟨i, t, ht, rfl⟩ := mem_iUnion.1 hx
  exact exists_chart_of_seg (hP.isSeg i) ht

/-- A piece is continuous. -/
theorem IsPieces.continuousOn (hP : D.IsPieces g a) (i : ι) :
    ContinuousOn (g i) (Icc 0 (a i)) :=
  continuousOn_of_seg (hP.isSeg i)

/-- The points of a family of pieces form a closed set. -/
theorem IsPieces.isClosed_pieceSet [T2Space X] (hP : D.IsPieces g a) : IsClosed (pieceSet g a) :=
  hP.locallyFinite.isClosed_iUnion fun i =>
    (isCompact_Icc.image_of_continuousOn (hP.continuousOn i)).isClosed

/-- Only finitely many passages meet at a point. -/
theorem IsPieces.finite_passages [T2Space X] (hP : D.IsPieces g a) (x : X) :
    (passages g a x).Finite := by
  have h1 : ∀ i, {t : ℝ | t ∈ Icc 0 (a i) ∧ g i t = x}.Finite := by
    intro i
    have hc : IsCompact {t : ℝ | t ∈ Icc 0 (a i) ∧ g i t = x} :=
      isCompact_Icc.of_isClosed_subset
        ((hP.continuousOn i).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton)
        fun _ h => h.1
    obtain ⟨T, -, hT⟩ := hc.elim_nhdsWithin_subcover
      (fun t => {r | g i r = x → r = t}) fun t ht => by
        obtain ⟨e, he, hxe⟩ := hP.exists_chart_of_mem (mem_iUnion.2 ⟨i, t, ht.1, ht.2⟩)
        obtain ⟨k, hk⟩ := exists_seg_reading (hP.isSeg i) ht.1 he (ht.2.symm ▸ hxe)
        refine mem_of_superset (nhdsWithin_mono _ (fun _ h => h.1) hk) fun r hr hrx => ?_
        have h0 := hr.2
        rw [hrx, ← ht.2] at h0
        simpa [sub_eq_zero] using h0
    refine T.finite_toSet.subset fun t ht => ?_
    obtain ⟨t₀, ht₀, h⟩ := mem_iUnion₂.1 (hT ht)
    rwa [h ht.2]
  have h2 : {i | x ∈ g i '' Icc 0 (a i)}.Finite := hP.locallyFinite.point_finite x
  refine ((h2.biUnion fun i _ => (h1 i).image (Prod.mk i)).subset ?_)
  rintro ⟨i, t⟩ ht
  exact mem_biUnion (x := i) ⟨t, ht.1, ht.2⟩ ⟨t, ht, rfl⟩

/-- The points of a family are those with a passage. -/
theorem IsPieces.mem_pieceSet_iff [T2Space X] (hP : D.IsPieces g a) {x : X} :
    x ∈ pieceSet g a ↔ multiplicity g a x ≠ 0 := by
  rw [multiplicity, Ne, Set.ncard_eq_zero (hP.finite_passages x), ← Ne, ← nonempty_iff_ne_empty]
  simp only [pieceSet, mem_iUnion, mem_image, Set.Nonempty, passages, mem_ofPred_eq, Prod.exists]

/-- **The local picture.** In a small ball of a natural chart at a point the family runs along
the half axes, the number of passages through a point of the half axis of direction `I ^ k` is
`m k`, and the sum of the four numbers has the parity of the number of ends at the centre. -/
theorem IsPieces.exists_model [T2Space X] (hP : D.IsPieces g a) {x : X}
    {e : OpenPartialHomeomorph X ℂ} (he : e ∈ D.charts) (hx : x ∈ e.source) :
    ∃ (ρ : ℝ) (m : Fin 4 → ℕ), 0 < ρ ∧ Metric.ball (e x) ρ ⊆ e.target ∧
      (Even (∑ k, m k) ↔ Even (ends g a x)) ∧
      (∀ (k : Fin 4) (r : ℝ), 0 < r → r < ρ →
        multiplicity g a (e.symm (e x + r * I ^ (k : ℕ))) = m k) ∧
      (∀ y ∈ e.source, e y ∈ Metric.ball (e x) ρ → y ∈ pieceSet g a → y ≠ x →
        ∃ (k : Fin 4) (r : ℝ), 0 < r ∧ e y = e x + r * I ^ (k : ℕ)) ∧
      (ends g a x = 0 → ∀ k, m k = m (k + 2) ∧ m k + m (k + 1) = multiplicity g a x) := by
  classical
  set S := passages g a x with hS
  have hSf : S.Finite := hP.finite_passages x
  -- the directions and the ranges of the readings
  have hread : ∀ p : ι × ℝ, ∃ (k : Fin 4) (δ : ℝ), 0 < δ ∧ (p ∈ S → ∀ r ∈ Icc 0 (a p.1),
      |r - p.2| < δ → g p.1 r ∈ e.source ∧
        e (g p.1 r) = e x + I ^ (k : ℕ) * ((r - p.2 : ℝ) : ℂ)) := by
    intro p
    by_cases hp : p ∈ S
    · obtain ⟨k, hk⟩ := exists_seg_reading (hP.isSeg p.1) hp.1 he (hp.2.symm ▸ hx)
      obtain ⟨δ, hδ, h⟩ := Metric.mem_nhdsWithin_iff.1 hk
      refine ⟨k, δ, hδ, fun _ r hr hrd => ?_⟩
      have h' := h ⟨Metric.mem_ball.2 (Real.dist_eq r p.2 ▸ hrd), hr⟩
      exact ⟨h'.1, hp.2 ▸ h'.2⟩
    · exact ⟨0, 1, one_pos, fun h => absurd h hp⟩
  choose K δ hδ hread using hread
  -- a common radius
  obtain ⟨η, hη, hηS⟩ : ∃ η > (0 : ℝ), ∀ p ∈ S, 2 * η ≤ δ p ∧
      (p.2 < a p.1 → p.2 + η ≤ a p.1) ∧ (0 < p.2 → η ≤ p.2) := by
    have : ∀ᶠ η in 𝓝 (0 : ℝ), ∀ p ∈ S, 2 * η ≤ δ p ∧
        (p.2 < a p.1 → p.2 + η ≤ a p.1) ∧ (0 < p.2 → η ≤ p.2) := by
      refine (eventually_all_finite hSf).2 fun p _ => ?_
      have h1 : ∀ᶠ η in 𝓝 (0 : ℝ), 2 * η ≤ δ p :=
        ((tendsto_id.const_mul (2 : ℝ)).eventually (eventually_le_nhds (by simp [hδ p])))
      have h2 : ∀ᶠ η in 𝓝 (0 : ℝ), p.2 < a p.1 → p.2 + η ≤ a p.1 := by
        by_cases h : p.2 < a p.1
        · exact (eventually_le_nhds (sub_pos.2 h)).mono fun η hη _ => by linarith
        · exact Eventually.of_forall fun η h' => absurd h' h
      have h3 : ∀ᶠ η in 𝓝 (0 : ℝ), 0 < p.2 → η ≤ p.2 := by
        by_cases h : 0 < p.2
        · exact (eventually_le_nhds h).mono fun η hη _ => hη
        · exact Eventually.of_forall fun η h' => absurd h' h
      exact h1.and (h2.and h3)
    obtain ⟨η, h1, h2⟩ := ((this.filter_mono nhdsWithin_le_nhds).and
      (self_mem_nhdsWithin (s := Ioi (0 : ℝ)))).exists
    exact ⟨η, h2, h1⟩
  -- the rest of the family misses a ball
  set C := ⋃ i, g i '' (Icc 0 (a i) ∩ {r | ∀ p ∈ S, p.1 = i → η ≤ |r - p.2|})
  have hCc : IsClosed C := by
    refine (hP.locallyFinite.subset fun i => image_mono inter_subset_left).isClosed_iUnion
      fun i => ((isCompact_Icc.inter_right ?_).image_of_continuousOn
        ((hP.continuousOn i).mono inter_subset_left)).isClosed
    simp only [ofPred_forall]
    exact isClosed_biInter fun p _ => isClosed_iInter fun _ =>
      isClosed_le continuous_const (by fun_prop)
  have hxC : x ∉ C := by
    intro h
    obtain ⟨i, r, ⟨hr, hr'⟩, hrx⟩ := mem_iUnion.1 h
    have := hr' (i, r) ⟨hr, hrx⟩ rfl
    simp only [sub_self, abs_zero] at this
    linarith
  obtain ⟨ρ₁, hρ₁, hball⟩ : ∃ ρ₁ > 0, Metric.ball (e x) ρ₁ ⊆
      e.target ∩ e.symm ⁻¹' Cᶜ := by
    refine Metric.mem_nhds_iff.1 ((e.isOpen_inter_preimage_symm hCc.isOpen_compl).mem_nhds
      ⟨e.map_source hx, ?_⟩)
    simpa [e.left_inv hx] using hxC
  set ρ := min ρ₁ η
  -- the passages of a point of the ball
  have hnear : ∀ y ∈ e.source, e y ∈ Metric.ball (e x) ρ → ∀ q ∈ passages g a y,
      ∃ p ∈ S, p.1 = q.1 ∧ |q.2 - p.2| < η ∧
        e y = e x + I ^ (K p : ℕ) * ((q.2 - p.2 : ℝ) : ℂ) := by
    intro y hy hyb q hq
    have hyC : y ∉ C := by
      have h := (hball (Metric.ball_subset_ball (min_le_left _ _) hyb)).2
      simpa [e.left_inv hy] using h
    have h := fun hh => hyC (mem_iUnion.2 ⟨q.1, q.2, ⟨hq.1, hh⟩, hq.2⟩)
    obtain ⟨p, hp, hpi, hlt⟩ : ∃ p ∈ S, p.1 = q.1 ∧ |q.2 - p.2| < η := by
      by_contra! hc
      exact h fun p hp hpi => hc p hp hpi
    refine ⟨p, hp, hpi, hlt, ?_⟩
    have h2 := hread p hp q.2 (hpi ▸ hq.1) (by linarith [(hηS p hp).1])
    rw [hpi, hq.2] at h2
    exact h2.2
  -- the germs with a given direction
  let T : Set ((ι × ℝ) × Bool) :=
    {u | u.1 ∈ S ∧ if u.2 then u.1.2 < a u.1.1 else 0 < u.1.2}
  have hTf : T.Finite := (hSf.prod (finite_univ (α := Bool))).subset fun u hu => ⟨hu.1, trivial⟩
  let dir : (ι × ℝ) × Bool → Fin 4 := fun u => if u.2 then K u.1 else K u.1 + 2
  let m : Fin 4 → ℕ := fun k => {u ∈ T | dir u = k}.ncard
  have hopp : ∀ k : Fin 4, I ^ ((k + 2 : Fin 4) : ℕ) = -I ^ (k : ℕ) := by
    intro k
    fin_cases k <;> simp [pow_succ]
  have hcount : ∀ (k : Fin 4) (r : ℝ), 0 < r → r < ρ →
      multiplicity g a (e.symm (e x + r * I ^ (k : ℕ))) = m k := by
    intro k r hr hrρ
    set y := e.symm (e x + r * I ^ (k : ℕ))
    have hrη : r < η := hrρ.trans_le (min_le_right _ _)
    have hb : e x + r * I ^ (k : ℕ) ∈ Metric.ball (e x) ρ := by
      rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul_I_pow, abs_of_pos hr]
      exact hrρ
    have hbt := (hball (Metric.ball_subset_ball (min_le_left _ _) hb)).1
    have hye : e y = e x + r * I ^ (k : ℕ) := e.right_inv hbt
    have hys : y ∈ e.source := e.map_target hbt
    symm
    refine Set.ncard_congr (fun u _ => (u.1.1, if u.2 then u.1.2 + r else u.1.2 - r)) ?_ ?_ ?_
    · rintro ⟨p, b⟩ ⟨⟨hp, hside⟩, rfl⟩
      have hsη := hηS p hp
      have hmem : (if b then p.2 + r else p.2 - r) ∈ Icc 0 (a p.1) := by
        cases b
        · simp only [Bool.false_eq_true, if_false] at hside ⊢
          exact ⟨by linarith [hsη.2.2 hside], by linarith [hp.1.2]⟩
        · simp only [if_true] at hside ⊢
          exact ⟨by linarith [hp.1.1], by linarith [hsη.2.1 hside]⟩
      refine ⟨hmem, ?_⟩
      have h2 := hread p hp _ hmem (by cases b <;> simp [abs_of_pos hr] <;> linarith [hsη.1])
      refine e.injOn h2.1 hys ?_
      rw [h2.2, hye]
      cases b <;> simp [dir, hopp] <;> ring
    · rintro ⟨p, b⟩ ⟨p', b'⟩ ⟨⟨hp, -⟩, hd⟩ ⟨⟨hp', -⟩, hd'⟩ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      -- two passages of one piece are far apart
      have hpp : p = p' := by
        by_contra hne
        have hlt : |p'.2 - p.2| < δ p := by
          have := (hηS p hp).1
          cases b <;> cases b' <;> simp at h2 <;> rw [abs_lt] <;> constructor <;> linarith
        have h3 := (hread p hp p'.2 (h1.symm ▸ hp'.1) hlt).2
        rw [h1, hp'.2] at h3
        simp [sub_eq_zero] at h3
        exact hne (Prod.ext h1 h3.symm)
      subst hpp
      cases b <;> cases b' <;> simp at h2 <;> first | rfl | linarith
    · intro q hq
      obtain ⟨p, hp, hpi, hlt, hey⟩ := hnear y hys (hye ▸ hb) q hq
      rw [hye, add_right_inj, mul_comm (I ^ (K p : ℕ))] at hey
      rcases lt_trichotomy (q.2 - p.2) 0 with hneg | h0 | hpos
      · have h4 : (r : ℂ) * I ^ (k : ℕ) = ((p.2 - q.2 : ℝ) : ℂ) * I ^ ((K p + 2 : Fin 4) : ℕ) := by
          rw [hey, hopp]; push_cast; ring
        obtain ⟨hk, hr'⟩ := eq_and_eq_of_mul_I_pow hr (by linarith) h4
        refine ⟨(p, false), ⟨⟨hp, ?_⟩, ?_⟩, ?_⟩
        · simpa using lt_of_le_of_lt hq.1.1 (by linarith : q.2 < p.2)
        · simpa [dir] using hk.symm
        · exact Prod.ext hpi (by simp [hr'])
      · rw [h0, ofReal_zero, zero_mul] at hey
        simp [hr.ne'] at hey
      · obtain ⟨hk, hr'⟩ := eq_and_eq_of_mul_I_pow hr hpos hey
        refine ⟨(p, true), ⟨⟨hp, ?_⟩, ?_⟩, ?_⟩
        · simpa using lt_of_lt_of_le (by linarith : p.2 < q.2) (hpi ▸ hq.1.2)
        · simpa [dir] using hk.symm
        · exact Prod.ext hpi (by simp [hr'])
  refine ⟨ρ, m, lt_min hρ₁ hη,
    fun z hz => (hball (Metric.ball_subset_ball (min_le_left _ _) hz)).1, ?_, hcount, ?_, ?_⟩
  · -- the parity of the number of germs
    have hsum : ∑ k, m k = T.ncard := by
      simp only [m, Set.ncard_eq_toFinset_card _ (hTf.subset (sep_subset _ _)),
        Set.ncard_eq_toFinset_card _ hTf]
      rw [Finset.card_eq_sum_card_fiberwise (f := dir) (t := Finset.univ) fun _ _ => by simp]
      refine Finset.sum_congr rfl fun k _ => congrArg Finset.card ?_
      ext u
      simp
    have hT2 : T.ncard + ends g a x = 2 * S.ncard := by
      have e1 : T = (fun p => (p, true)) '' {p ∈ S | p.2 < a p.1} ∪
          (fun p => (p, false)) '' {p ∈ S | 0 < p.2} := by
        ext ⟨p, b⟩
        cases b <;> simp [T]
      have e2 : ∀ (P Q : ι × ℝ → Prop), (∀ p ∈ S, P p ↔ ¬ Q p) →
          {p ∈ S | P p}.ncard + {p ∈ S | Q p}.ncard = S.ncard := by
        intro P Q hPQ
        rw [← Set.ncard_union_eq (Set.disjoint_left.2 fun p hp hq => (hPQ p hp.1).1 hp.2 hq.2)
          (hSf.subset (sep_subset _ _)) (hSf.subset (sep_subset _ _))]
        congr 1
        ext p
        exact ⟨fun h => h.elim (·.1) (·.1), fun h => (em (Q p)).elim (fun hq => Or.inr ⟨h, hq⟩)
          fun hq => Or.inl ⟨h, (hPQ p h).2 hq⟩⟩
      have h3 := e2 (fun p => p.2 < a p.1) (fun p => p.2 = a p.1) fun p hp =>
        ⟨ne_of_lt, lt_of_le_of_ne hp.1.2⟩
      have h4 := e2 (fun p => 0 < p.2) (fun p => p.2 = 0) fun p hp =>
        ⟨ne_of_gt, fun h => lt_of_le_of_ne hp.1.1 (Ne.symm h)⟩
      rw [e1, Set.ncard_union_eq
        (Set.disjoint_left.2 (by rintro _ ⟨p, -, rfl⟩ ⟨q, -, h⟩; simp at h))
        ((hSf.subset (sep_subset _ _)).image _) ((hSf.subset (sep_subset _ _)).image _),
        Set.ncard_image_of_injective _ fun _ _ h => (Prod.ext_iff.1 h).1,
        Set.ncard_image_of_injective _ fun _ _ h => (Prod.ext_iff.1 h).1, ends, ← hS]
      omega
    rw [hsum]
    have h5 : Even (T.ncard + ends g a x) := hT2 ▸ even_two_mul _
    rwa [Nat.even_add] at h5
  · intro y hy hyb hyt hne
    obtain ⟨i, t, ht, hgy⟩ := mem_iUnion.1 hyt
    obtain ⟨p, hp, -, -, hey⟩ := hnear y hy hyb (i, t) ⟨ht, hgy⟩
    rcases lt_trichotomy (t - p.2) 0 with hneg | h0 | hpos
    · exact ⟨K p + 2, p.2 - t, by linarith, by rw [hey, hopp]; push_cast; ring⟩
    · simp only [h0, ofReal_zero, mul_zero, add_zero] at hey
      exact absurd (e.injOn hy hx hey) hne
    · exact ⟨K p, t - p.2, hpos, by rw [hey]; push_cast; ring⟩
  · intro h0 k
    have hint : ∀ p ∈ S, 0 < p.2 ∧ p.2 < a p.1 := by
      intro p hp
      rw [ends, add_eq_zero, Set.ncard_eq_zero (hSf.subset (sep_subset _ _)),
        Set.ncard_eq_zero (hSf.subset (sep_subset _ _))] at h0
      exact ⟨lt_of_le_of_ne hp.1.1 fun h => (h0.1 ▸ ⟨hp, h.symm⟩ : p ∈ (∅ : Set _)),
        lt_of_le_of_ne hp.1.2 fun h => (h0.2 ▸ ⟨hp, h⟩ : p ∈ (∅ : Set _))⟩
    -- the germs of one direction are the passages of that direction or of the opposite one
    have hm : ∀ j, m j = {p ∈ S | K p = j ∨ K p + 2 = j}.ncard := by
      intro j
      refine Set.ncard_congr (fun u _ => u.1) (fun u hu => ⟨hu.1.1, ?_⟩) ?_ ?_
      · rcases u with ⟨p, b⟩
        have := hu.2
        cases b <;> simp_all [dir]
      · rintro ⟨p, b⟩ ⟨p', b'⟩ ⟨-, hd⟩ ⟨-, hd'⟩ rfl
        cases b <;> cases b' <;> simp [dir] at hd hd' ⊢ <;> subst hd <;> simp at hd'
      · rintro p ⟨hp, hk | hk⟩
        · exact ⟨(p, true), ⟨⟨hp, by simpa using (hint p hp).2⟩, by simpa [dir] using hk⟩, rfl⟩
        · exact ⟨(p, false), ⟨⟨hp, by simpa using (hint p hp).1⟩, by simpa [dir] using hk⟩, rfl⟩
    refine ⟨?_, ?_⟩
    · rw [hm, hm]
      congr 1
      ext p
      simp only [mem_ofPred_eq, add_left_inj]
      constructor <;> rintro ⟨h, h' | h'⟩ <;> refine ⟨h, ?_⟩ <;> revert h' <;>
        generalize K p = q <;> revert q k <;> decide
    · rw [hm, hm, multiplicity, ← hS,
        ← Set.ncard_union_eq (Set.disjoint_left.2 fun p h h' => by
            obtain ⟨h1, h2⟩ := (⟨h.2, h'.2⟩ : _ ∧ _)
            revert h1 h2
            generalize K p = q
            clear! p
            revert q k
            decide)
          (hSf.subset (sep_subset _ _)) (hSf.subset (sep_subset _ _))]
      congr 1
      ext p
      simp only [mem_union, mem_ofPred_eq, ← and_or_left, and_iff_left_iff_imp]
      intro _
      generalize K p = q
      revert q k
      decide

end Surface.FlatCover
