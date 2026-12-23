/-
Parallel arcs across the thickened strip: the tangles of the bigon.
-/
import Canon.Lemmas.Skein.JointTransverse
import Canon.Lemmas.Skein.ArcTangle
import Canon.Lemmas.Skein.StripGluing
import Canon.Lemmas.Skein.TangleEndOrder
import Canon.Lemmas.Skein.TangleStates
import Canon.Skein.Splitting
import Canon.Skein.TangleMonoid
import Mathlib.Tactic.FinCases

/-!
# Parallel arcs across the thickened strip

The strip `[0, 1] × ℝ` is a model of the bigon: its boundary consists of the left line `{0} × ℝ`
and the right line `{1} × ℝ`.  This file gives the stated tangles of the thickened strip made of
`n` parallel arcs, the `j`-th of which runs over the segment `[0, 1] × {j}`, with prescribed
heights at the two ends.

## Main definitions and results

* `Skein.Bigon.path y`: the straight path `t ↦ (t, y)` across the strip.
* `Skein.Bigon.band hl hr j`: the vertical band of half-width `1 / 4` over the path at the
  level `j`, with heights going linearly from `hl j` to `hr j`.
* `Skein.Bigon.isTangleParam_band`: the bands parametrise a boundary tangle as soon as the
  heights on each side are at distance at least `1` from each other.
* `Skein.Bigon.mem_bandSystemSet_band`, `Skein.Bigon.mem_bandEnds_band`: the points and the ends
  of the bands.
* `Skein.Bigon.eq_of_bandSystemSet_band_eq`, `Skein.Bigon.heights_eq_of_bandSystemSet_band_eq`,
  `Skein.Bigon.eq_of_bandEnds_band_eq`: the number of bands, the heights and the labels are
  determined by the sets of points.
* `Skein.Bigon.levelBand y hl hr j`: the same bands at arbitrary real levels `y j`, with
  `Skein.Bigon.isTangleParam_levelBand` and `Skein.Bigon.isSmoothBandDeformation_levelBand`.
* `Skein.Bigon.isotopic_stack_flat`: a single arc stacked above `n` flat parallel arcs is
  isotopic to `n + 1` flat parallel arcs.
* `Skein.Bigon.levelTangle`: the stated tangle of parallel arcs at real levels;
  `Skein.Bigon.isFaceLift_levelTangle_iff`: its lifts to the two halves of the strip;
  `Skein.Bigon.triangularDecomposition_mk_levelTangle`: the image of its class under a
  decomposition of the stated skein algebra along the two halves.
* `Skein.Bigon.tprod_pair_mem_span`: tensor products of two combinations with coefficients in a
  subsemiring.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

namespace Bigon

/-- The straight path across the strip `[0, 1] × ℝ` at the level `y`: the curve `t ↦ (t, y)`,
which for `t ∈ [0, 1]` runs from the boundary line `{0} × ℝ` to the boundary line `{1} × ℝ`.
Outside `[0, 1]` the parameter is first projected to `[0, 1]`. -/
def path (y t : ℝ) : Icc (0 : ℝ) 1 × ℝ :=
  (projIcc 0 1 zero_le_one t, y)

/-- The first coordinate of the path at the level `y` at time `t ∈ [0, 1]` is `t`. -/
theorem path_fst_coe (y : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : ((path y t).1 : ℝ) = t := by
  simp [path, projIcc_of_mem zero_le_one ht]

/-- The path at the level `y` is smooth on `[0, 1]`. -/
theorem contMDiffOn_path (y : ℝ) :
    ContMDiffOn 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞ (path y) (Icc 0 1) :=
  contMDiffOn_projIcc.prodMk contMDiffOn_const

/-- The path at the level `y` has nonzero velocity on `[0, 1]`. -/
theorem mfderivWithin_path_ne_zero (y : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    mfderivWithin 𝓘(ℝ, ℝ) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (path y) (Icc 0 1) t ≠ 0 := by
  have hπ : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_fst
  refine Manifold.mfderivWithin_ne_zero_of_comp (c := 1) ((hπ.mdifferentiable (by simp)) _)
    (((contMDiffOn_path y).mdifferentiableOn (by simp)) t ht)
    (uniqueDiffOn_Icc zero_lt_one t ht) ?_ one_ne_zero
  exact (hasDerivWithinAt_id t _).congr (fun s hs => path_fst_coe y hs) (path_fst_coe y ht)

/-- Two points of paths at the levels `y` and `y'`, at times in `[0, 1]`, coincide only if the
levels and the times are equal. -/
theorem path_eq {y y' t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : path y t = path y' t') : y = y' ∧ t = t' := by
  refine ⟨congrArg Prod.snd h, ?_⟩
  rw [← path_fst_coe y ht, ← path_fst_coe y' ht', h]

/-- The path at the level `y` meets the boundary of the strip exactly at its two end points. -/
theorem path_mem_boundary_iff (y : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    path y t ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) ↔ t = 0 ∨ t = 1 := by
  rw [mem_boundary_strip_iff, path_fst_coe y ht]

/-- A point on the left boundary line of the strip and a point on its right boundary line do not
lie in the same connected component of the boundary. -/
theorem connectedComponentIn_boundary_ne {p q : Icc (0 : ℝ) 1 × ℝ} (hp : (p.1 : ℝ) = 0)
    (hq : (q.1 : ℝ) = 1) :
    connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) p ≠
      connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) q := by
  intro h
  set X := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) with hX
  have hpX : p ∈ X := (mem_boundary_strip_iff p).2 (Or.inl hp)
  have hqX : q ∈ X := (mem_boundary_strip_iff q).2 (Or.inr hq)
  have hpc : p ∈ connectedComponentIn X p := mem_connectedComponentIn hpX
  have hqc : q ∈ connectedComponentIn X p := by rw [h]; exact mem_connectedComponentIn hqX
  have hcont : Continuous fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ) :=
    continuous_subtype_val.comp continuous_fst
  have hconn : IsPreconnected ((fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) ''
      connectedComponentIn X p) :=
    isPreconnected_connectedComponentIn.image _ hcont.continuousOn
  have h0 : (0 : ℝ) ∈ (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) '' connectedComponentIn X p :=
    ⟨p, hpc, hp⟩
  have h1 : (1 : ℝ) ∈ (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) '' connectedComponentIn X p :=
    ⟨q, hqc, hq⟩
  have hhalf : (1 / 2 : ℝ) ∈ (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) ''
      connectedComponentIn X p :=
    hconn.Icc_subset h0 h1 ⟨by norm_num, by norm_num⟩
  obtain ⟨z, hz, hz'⟩ := hhalf
  have hzX : z ∈ X := connectedComponentIn_subset X p hz
  have hz'' : (z.1 : ℝ) = 1 / 2 := hz'
  rcases (mem_boundary_strip_iff z).1 hzX with h' | h'
  · rw [h'] at hz''; norm_num at hz''
  · rw [h'] at hz''; norm_num at hz''

variable {n : ℕ}

/-- The `j`-th of `n` parallel bands across the thickened strip: the vertical band of half-width
`1 / 4` over the straight path at the level `j`, with heights going linearly from `hl j` at the
left end to `hr j` at the right end. -/
def band (hl hr : Fin n → ℝ) (j : Fin n) : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  verticalBand (path (j : ℕ)) (fun t => hl j + (hr j - hl j) * t) (1 / 4)

/-- **Parallel arcs across the strip.**  If the heights `hl` of the left ends are at distance at
least `1` from each other, and likewise the heights `hr` of the right ends, the parallel bands
parametrise a boundary tangle of the thickened strip with ends anywhere on the boundary. -/
theorem isTangleParam_band {hl hr : Fin n → ℝ} (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|)
    (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (band hl hr) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hcast : ∀ i j : Fin n, ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) → i = j := fun i j h =>
    Fin.ext (Nat.cast_injective h)
  refine isTangleParam_verticalArcs (γ := fun j : Fin n => path (j : ℕ))
    (η := fun j t => hl j + (hr j - hl j) * t) (r := fun _ => 1 / 4)
    (isBandFamily_fin_zero _ c) ?_ (fun j => contMDiffOn_path _)
    (fun j t ht => mfderivWithin_path_ne_zero _ ht) (fun j => by fun_prop) (fun _ => by norm_num)
    ?_ (fun j t ht => path_mem_boundary_iff _ ht) ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro i j t ht t' ht' h
    obtain ⟨hy, htt⟩ := path_eq ht ht' h
    exact Or.inl ⟨hcast i j hy, htt⟩
  · intro j
    exact ⟨(path_mem_boundary_iff _ h0).2 (Or.inl rfl), (path_mem_boundary_iff _ h1).2 (Or.inr rfl)⟩
  · intro i j t ht t' ht' h
    by_cases hij : i = j
    · subst hij
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd h (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · exact absurd h.symm
          (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · exact Or.inl ⟨rfl, rfl⟩
    · right
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · have := hL i j hij
        simp only [mul_zero, add_zero]
        linarith
      · exact absurd h (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · exact absurd h.symm
          (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · have := hR i j hij
        simp only [mul_one, add_sub_cancel]
        linarith

/-- The levels of two distinct bands, multiplied by a sign, are at distance at least `1`. -/
theorem one_le_abs_units_mul_sub (ε : ℤˣ) {i j : Fin n} (h : i ≠ j) :
    1 ≤ |((ε : ℤ) : ℝ) * ((i : ℕ) : ℝ) - ((ε : ℤ) : ℝ) * ((j : ℕ) : ℝ)| := by
  have hε : |((ε : ℤ) : ℝ)| = 1 := by
    rcases Int.units_eq_one_or ε with rfl | rfl <;> simp
  have hne : ((i : ℕ) : ℤ) - ((j : ℕ) : ℤ) ≠ 0 := fun h0 =>
    h (Fin.ext (Int.natCast_inj.1 (sub_eq_zero.1 h0)))
  have h1 : (1 : ℤ) ≤ |((i : ℕ) : ℤ) - ((j : ℕ) : ℤ)| := Int.one_le_abs hne
  have h2 : (1 : ℝ) ≤ |(((i : ℕ) : ℝ)) - ((j : ℕ) : ℝ)| := by exact_mod_cast h1
  rw [← mul_sub, abs_mul, hε, one_mul]
  exact h2

/-- The levels of two distinct bands are at distance at least `1`. -/
theorem one_le_abs_sub {i j : Fin n} (h : i ≠ j) :
    1 ≤ |((i : ℕ) : ℝ) - ((j : ℕ) : ℝ)| := by
  simpa using one_le_abs_units_mul_sub 1 h

/-- The points of the parallel bands: those over a point `(x, j)` of the strip, for an index
`j`, whose height differs from `hl j + (hr j - hl j) x` by at most `1 / 4`. -/
theorem mem_bandSystemSet_band (hl hr : Fin n → ℝ)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ bandSystemSet c (band hl hr) ↔
      ∃ j : Fin n, q.1.2 = (j : ℕ) ∧ |q.2 - (hl j + (hr j - hl j) * (q.1.1 : ℝ))| ≤ 1 / 4 := by
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion]
  refine exists_congr fun j => ?_
  rw [band, image_verticalBand_bandRect _ _ (by norm_num : (0 : ℝ) < 1 / 4)]
  constructor
  · rintro ⟨t, ht, e, hq⟩
    rw [e]
    exact ⟨rfl, by rw [path_fst_coe _ ht]; exact hq⟩
  · rintro ⟨e, hq⟩
    refine ⟨(q.1.1 : ℝ), q.1.1.2, Prod.ext ?_ e, hq⟩
    simp [path]

/-- The ends with label `l` of the parallel bands, when the left end of the `j`-th band has the
label `σ j false` and its right end the label `σ j true`: the vertical segments of half-length
`1 / 4` around the height `hl j` over the point `(0, j)`, for the indices `j` with
`σ j false = l`, and around the height `hr j` over the point `(1, j)`, for the indices `j` with
`σ j true = l`. -/
theorem mem_bandEnds_band {L : Type*} (hl hr : Fin n → ℝ) (σ : Fin n → Bool → L) (l : L)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ bandEnds (band hl hr) σ l ↔
      ∃ j : Fin n, q.1.2 = (j : ℕ) ∧ ((σ j false = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - hl j| ≤ 1 / 4) ∨
        (σ j true = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - hr j| ≤ 1 / 4)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ (y x h : ℝ) (hx : x ∈ Icc (0 : ℝ) 1),
      (∃ s ∈ Icc (-1 : ℝ) 1, ((path y x, h + 1 / 4 * s) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) = q) ↔
        q.1.2 = y ∧ (q.1.1 : ℝ) = x ∧ |q.2 - h| ≤ 1 / 4 := by
    intro y x h hx
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨rfl, path_fst_coe y hx, ?_⟩
      simp only [add_sub_cancel_left, abs_mul]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_of_le_one_right (by norm_num) (abs_le.2 hs)
    · rintro ⟨e, ex, hq⟩
      rw [abs_le] at hq
      refine ⟨(q.2 - h) * 4, ⟨by linarith [hq.1], by linarith [hq.2]⟩,
        Prod.ext (Prod.ext (Subtype.ext ?_) e.symm) ?_⟩
      · rw [path_fst_coe y hx, ex]
      · simp only
        ring
  simp only [bandEnds, mem_ofPred_eq]
  refine exists_congr fun j => ?_
  have e0 : ∀ s : ℝ, band hl hr j (0, s) = (path (j : ℕ) 0, hl j + 1 / 4 * s) := fun s => by
    simp [band, verticalBand]
  have e1 : ∀ s : ℝ, band hl hr j (1, s) = (path (j : ℕ) 1, hr j + 1 / 4 * s) := fun s => by
    simp [band, verticalBand]
  simp only [e0, e1]
  constructor
  · rintro ⟨s, hs, ⟨hσ, h⟩ | ⟨hσ, h⟩⟩
    · obtain ⟨a, b, c'⟩ := (key _ 0 (hl j) h0).1 ⟨s, hs, h⟩
      exact ⟨a, Or.inl ⟨hσ, b, c'⟩⟩
    · obtain ⟨a, b, c'⟩ := (key _ 1 (hr j) h1).1 ⟨s, hs, h⟩
      exact ⟨a, Or.inr ⟨hσ, b, c'⟩⟩
  · rintro ⟨a, ⟨hσ, b, c'⟩ | ⟨hσ, b, c'⟩⟩
    · obtain ⟨s, hs, h⟩ := (key _ 0 (hl j) h0).2 ⟨a, b, c'⟩
      exact ⟨s, hs, Or.inl ⟨hσ, h⟩⟩
    · obtain ⟨s, hs, h⟩ := (key _ 1 (hr j) h1).2 ⟨a, b, c'⟩
      exact ⟨s, hs, Or.inr ⟨hσ, h⟩⟩

/-- The point of the left boundary line at the level `j` and at the height `h`. -/
def leftPoint (j : ℕ) (h : ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ := (path j 0, h)

/-- The point of the right boundary line at the level `j` and at the height `h`. -/
def rightPoint (j : ℕ) (h : ℝ) : (Icc (0 : ℝ) 1 × ℝ) × ℝ := (path j 1, h)

theorem leftPoint_fst_coe (j : ℕ) (h : ℝ) : (((leftPoint j h).1.1 : Icc (0 : ℝ) 1) : ℝ) = 0 :=
  path_fst_coe _ (left_mem_Icc.2 zero_le_one)

theorem rightPoint_fst_coe (j : ℕ) (h : ℝ) : (((rightPoint j h).1.1 : Icc (0 : ℝ) 1) : ℝ) = 1 :=
  path_fst_coe _ (right_mem_Icc.2 zero_le_one)

/-- A point of the left boundary line lies on the parallel bands exactly when its level is an
index `j` and its height differs from `hl j` by at most `1 / 4`. -/
theorem leftPoint_mem_bandSystemSet_band (hl hr : Fin n → ℝ)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (k : ℕ) (h : ℝ) :
    leftPoint k h ∈ bandSystemSet c (band hl hr) ↔ ∃ j : Fin n, k = j ∧ |h - hl j| ≤ 1 / 4 := by
  rw [mem_bandSystemSet_band]
  refine exists_congr fun j => ?_
  rw [leftPoint_fst_coe, mul_zero, add_zero]
  exact and_congr_left fun _ => Nat.cast_inj (R := ℝ)

/-- A point of the right boundary line lies on the parallel bands exactly when its level is an
index `j` and its height differs from `hr j` by at most `1 / 4`. -/
theorem rightPoint_mem_bandSystemSet_band (hl hr : Fin n → ℝ)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (k : ℕ) (h : ℝ) :
    rightPoint k h ∈ bandSystemSet c (band hl hr) ↔ ∃ j : Fin n, k = j ∧ |h - hr j| ≤ 1 / 4 := by
  rw [mem_bandSystemSet_band]
  refine exists_congr fun j => ?_
  rw [rightPoint_fst_coe, mul_one, add_sub_cancel]
  exact and_congr_left fun _ => Nat.cast_inj (R := ℝ)

/-- Two families of parallel bands with the same set of points have the same number of bands. -/
theorem eq_of_bandSystemSet_band_eq {n' : ℕ} {hl hr : Fin n → ℝ} {hl' hr' : Fin n' → ℝ}
    {c c' : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : bandSystemSet c (band hl hr) = bandSystemSet c' (band hl' hr')) : n = n' := by
  have key : ∀ {m m' : ℕ} {gl gr : Fin m → ℝ} {gl' gr' : Fin m' → ℝ}
      {d d' : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ},
      bandSystemSet d (band gl gr) = bandSystemSet d' (band gl' gr') → m ≤ m' := by
    intro m m' gl gr gl' gr' d d' e
    by_contra hlt
    have hm : m' < m := not_le.1 hlt
    have h1 : leftPoint m' (gl ⟨m', hm⟩) ∈ bandSystemSet d (band gl gr) :=
      (leftPoint_mem_bandSystemSet_band gl gr d _ _).2 ⟨⟨m', hm⟩, rfl, by simp⟩
    rw [e] at h1
    obtain ⟨j, hj, -⟩ := (leftPoint_mem_bandSystemSet_band gl' gr' d' _ _).1 h1
    exact absurd j.2 (by rw [← hj]; exact lt_irrefl _)
  exact le_antisymm (key h) (key h.symm)

/-- Two families of the same number of parallel bands with the same set of points have the same
heights at the left ends and at the right ends. -/
theorem heights_eq_of_bandSystemSet_band_eq {hl hr hl' hr' : Fin n → ℝ}
    {c c' : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (h : bandSystemSet c (band hl hr) = bandSystemSet c' (band hl' hr')) :
    hl = hl' ∧ hr = hr' := by
  have keyL : ∀ {gl gr gl' gr' : Fin n → ℝ}
      {d d' : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ},
      bandSystemSet d (band gl gr) = bandSystemSet d' (band gl' gr') → ∀ j, gl j ≤ gl' j := by
    intro gl gr gl' gr' d d' e j
    have h1 : leftPoint j (gl j + 1 / 4) ∈ bandSystemSet d (band gl gr) :=
      (leftPoint_mem_bandSystemSet_band gl gr d _ _).2 ⟨j, rfl, by simp⟩
    rw [e] at h1
    obtain ⟨j', hj, hle⟩ := (leftPoint_mem_bandSystemSet_band gl' gr' d' _ _).1 h1
    obtain rfl : j = j' := Fin.ext hj
    have := (abs_le.1 hle).2
    linarith
  have keyR : ∀ {gl gr gl' gr' : Fin n → ℝ}
      {d d' : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ},
      bandSystemSet d (band gl gr) = bandSystemSet d' (band gl' gr') → ∀ j, gr j ≤ gr' j := by
    intro gl gr gl' gr' d d' e j
    have h1 : rightPoint j (gr j + 1 / 4) ∈ bandSystemSet d (band gl gr) :=
      (rightPoint_mem_bandSystemSet_band gl gr d _ _).2 ⟨j, rfl, by simp⟩
    rw [e] at h1
    obtain ⟨j', hj, hle⟩ := (rightPoint_mem_bandSystemSet_band gl' gr' d' _ _).1 h1
    obtain rfl : j = j' := Fin.ext hj
    have := (abs_le.1 hle).2
    linarith
  exact ⟨funext fun j => le_antisymm (keyL h j) (keyL h.symm j),
    funext fun j => le_antisymm (keyR h j) (keyR h.symm j)⟩

/-- The labels of the ends of parallel bands are determined by the sets of ends with each
label. -/
theorem eq_of_bandEnds_band_eq {L : Type*} {hl hr : Fin n → ℝ} {σ σ' : Fin n → Bool → L}
    (h : bandEnds (band hl hr) σ = bandEnds (band hl hr) σ') : σ = σ' := by
  funext j b
  cases b
  · have h1 : leftPoint j (hl j) ∈ bandEnds (band hl hr) σ (σ j false) :=
      (mem_bandEnds_band hl hr σ _ _).2
        ⟨j, rfl, Or.inl ⟨rfl, leftPoint_fst_coe _ _, by simp [leftPoint]⟩⟩
    rw [h] at h1
    obtain ⟨j', hj, h2 | h2⟩ := (mem_bandEnds_band hl hr σ' _ _).1 h1
    · obtain rfl : j = j' := Fin.ext (Nat.cast_injective (R := ℝ) hj)
      exact h2.1.symm
    · rw [leftPoint_fst_coe] at h2
      exact absurd h2.2.1 zero_ne_one
  · have h1 : rightPoint j (hr j) ∈ bandEnds (band hl hr) σ (σ j true) :=
      (mem_bandEnds_band hl hr σ _ _).2
        ⟨j, rfl, Or.inr ⟨rfl, rightPoint_fst_coe _ _, by simp [rightPoint]⟩⟩
    rw [h] at h1
    obtain ⟨j', hj, h2 | h2⟩ := (mem_bandEnds_band hl hr σ' _ _).1 h1
    · rw [rightPoint_fst_coe] at h2
      exact absurd h2.2.1 one_ne_zero
    · obtain rfl : j = j' := Fin.ext (Nat.cast_injective (R := ℝ) hj)
      exact h2.1.symm

/-! ### Bands at real levels and stacks of flat arcs -/

/-- The `j`-th of `n` parallel bands across the thickened strip at arbitrary real levels: the
vertical band of half-width `1 / 4` over the straight path at the level `y j`, with heights going
linearly from `hl j` at the left end to `hr j` at the right end. -/
def levelBand (y hl hr : Fin n → ℝ) (j : Fin n) : ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ :=
  verticalBand (path (y j)) (fun t => hl j + (hr j - hl j) * t) (1 / 4)

theorem band_eq_levelBand (hl hr : Fin n → ℝ) :
    band hl hr = levelBand (fun j => ((j : ℕ) : ℝ)) hl hr := rfl

/-- Parallel arcs across the strip at pairwise distinct real levels parametrise a boundary
tangle as soon as the heights on each side are at distance at least `1` from each other. -/
theorem isTangleParam_levelBand {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c (levelBand y hl hr) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  refine isTangleParam_verticalArcs (γ := fun j : Fin n => path (y j))
    (η := fun j t => hl j + (hr j - hl j) * t) (r := fun _ => 1 / 4)
    (isBandFamily_fin_zero _ c) ?_ (fun j => contMDiffOn_path _)
    (fun j t ht => mfderivWithin_path_ne_zero _ ht) (fun j => by fun_prop) (fun _ => by norm_num)
    ?_ (fun j t ht => path_mem_boundary_iff _ ht) ?_ ?_
  · rw [bandSet_fin_zero]
    exact disjoint_bot_left
  · intro i j t ht t' ht' h
    obtain ⟨hy', htt⟩ := path_eq ht ht' h
    exact Or.inl ⟨hy hy', htt⟩
  · intro j
    exact ⟨(path_mem_boundary_iff _ h0).2 (Or.inl rfl), (path_mem_boundary_iff _ h1).2 (Or.inr rfl)⟩
  · intro i j t ht t' ht' h
    by_cases hij : i = j
    · subst hij
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · exact Or.inl ⟨rfl, rfl⟩
      · exact absurd h (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · exact absurd h.symm
          (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · exact Or.inl ⟨rfl, rfl⟩
    · right
      rcases ht with rfl | rfl <;> rcases ht' with rfl | rfl
      · have := hL i j hij
        simp only [mul_zero, add_zero]
        linarith
      · exact absurd h (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · exact absurd h.symm
          (connectedComponentIn_boundary_ne (path_fst_coe _ h0) (path_fst_coe _ h1))
      · have := hR i j hij
        simp only [mul_one, add_sub_cancel]
        linarith

/-- The points of parallel bands at real levels. -/
theorem mem_bandSystemSet_levelBand (y hl hr : Fin n → ℝ)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ bandSystemSet c (levelBand y hl hr) ↔
      ∃ j : Fin n, q.1.2 = y j ∧ |q.2 - (hl j + (hr j - hl j) * (q.1.1 : ℝ))| ≤ 1 / 4 := by
  rw [bandSystemSet, bandSet_fin_zero, empty_union, arcBandSet, mem_iUnion]
  refine exists_congr fun j => ?_
  rw [levelBand, image_verticalBand_bandRect _ _ (by norm_num : (0 : ℝ) < 1 / 4)]
  constructor
  · rintro ⟨t, ht, e, hq⟩
    rw [e]
    exact ⟨rfl, by rw [path_fst_coe _ ht]; exact hq⟩
  · rintro ⟨e, hq⟩
    refine ⟨(q.1.1 : ℝ), q.1.1.2, Prod.ext ?_ e, hq⟩
    simp [path]

/-- The ends with label `l` of parallel bands at real levels. -/
theorem mem_bandEnds_levelBand {L : Type*} (y hl hr : Fin n → ℝ) (σ : Fin n → Bool → L) (l : L)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ bandEnds (levelBand y hl hr) σ l ↔
      ∃ j : Fin n, q.1.2 = y j ∧ ((σ j false = l ∧ (q.1.1 : ℝ) = 0 ∧ |q.2 - hl j| ≤ 1 / 4) ∨
        (σ j true = l ∧ (q.1.1 : ℝ) = 1 ∧ |q.2 - hr j| ≤ 1 / 4)) := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have key : ∀ (y x h : ℝ) (hx : x ∈ Icc (0 : ℝ) 1),
      (∃ s ∈ Icc (-1 : ℝ) 1, ((path y x, h + 1 / 4 * s) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) = q) ↔
        q.1.2 = y ∧ (q.1.1 : ℝ) = x ∧ |q.2 - h| ≤ 1 / 4 := by
    intro y x h hx
    constructor
    · rintro ⟨s, hs, rfl⟩
      refine ⟨rfl, path_fst_coe y hx, ?_⟩
      simp only [add_sub_cancel_left, abs_mul]
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]
      exact mul_le_of_le_one_right (by norm_num) (abs_le.2 hs)
    · rintro ⟨e, ex, hq⟩
      rw [abs_le] at hq
      refine ⟨(q.2 - h) * 4, ⟨by linarith [hq.1], by linarith [hq.2]⟩,
        Prod.ext (Prod.ext (Subtype.ext ?_) e.symm) ?_⟩
      · rw [path_fst_coe y hx, ex]
      · simp only
        ring
  simp only [bandEnds, mem_ofPred_eq]
  refine exists_congr fun j => ?_
  have e0 : ∀ s : ℝ, levelBand y hl hr j (0, s) = (path (y j) 0, hl j + 1 / 4 * s) := fun s => by
    simp [levelBand, verticalBand]
  have e1 : ∀ s : ℝ, levelBand y hl hr j (1, s) = (path (y j) 1, hr j + 1 / 4 * s) := fun s => by
    simp [levelBand, verticalBand]
  simp only [e0, e1]
  constructor
  · rintro ⟨s, hs, ⟨hσ, h⟩ | ⟨hσ, h⟩⟩
    · obtain ⟨a, b, c'⟩ := (key _ 0 (hl j) h0).1 ⟨s, hs, h⟩
      exact ⟨a, Or.inl ⟨hσ, b, c'⟩⟩
    · obtain ⟨a, b, c'⟩ := (key _ 1 (hr j) h1).1 ⟨s, hs, h⟩
      exact ⟨a, Or.inr ⟨hσ, b, c'⟩⟩
  · rintro ⟨a, ⟨hσ, b, c'⟩ | ⟨hσ, b, c'⟩⟩
    · obtain ⟨s, hs, h⟩ := (key _ 0 (hl j) h0).2 ⟨a, b, c'⟩
      exact ⟨s, hs, Or.inl ⟨hσ, h⟩⟩
    · obtain ⟨s, hs, h⟩ := (key _ 1 (hr j) h1).2 ⟨a, b, c'⟩
      exact ⟨s, hs, Or.inr ⟨hσ, h⟩⟩

/-- Parallel bands whose levels depend smoothly on a parameter form a smooth deformation. -/
theorem isSmoothBandDeformation_levelBand {y : ℝ → Fin n → ℝ}
    (hy : ∀ j, ContDiff ℝ ∞ fun u => y u j) (hl hr : Fin n → ℝ)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    IsSmoothBandDeformation (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)) (fun _ => c)
      (fun u => levelBand (y u) hl hr) := by
  refine ⟨fun i => i.elim0, fun j => ?_⟩
  have hproj : ContMDiffOn 𝓘(ℝ, ℝ × ℝ × ℝ) (𝓡∂ 1) ∞
      (fun p : ℝ × ℝ × ℝ => projIcc (0 : ℝ) 1 zero_le_one p.2.1) (univ ×ˢ bandRect) :=
    contMDiffOn_projIcc.comp (contDiff_fst.comp contDiff_snd).contMDiff.contMDiffOn
      fun p hp => hp.2.1
  have hlev : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞ (fun p : ℝ × ℝ × ℝ => y p.1 j) :=
    ((hy j).comp contDiff_fst).contMDiff
  have hht : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) 𝓘(ℝ, ℝ) ∞
      (fun p : ℝ × ℝ × ℝ => hl j + (hr j - hl j) * p.2.1 + 1 / 4 * p.2.2) := by
    refine ContDiff.contMDiff ?_
    fun_prop
  exact (hproj.prodMk hlev.contMDiffOn).prodMk hht.contMDiffOn

/-- The level and heights of flat parallel arcs: the `j`-th arc is at the level `j` and at the
height `j`. -/
def flat (n : ℕ) (j : Fin n) : ℝ := ((j : ℕ) : ℝ)

/-- **A single flat arc stacked above flat parallel arcs.**  The stack of a single arc above the
`n` flat parallel arcs at the levels and heights `0, …, n - 1` is isotopic to the `n + 1` flat
parallel arcs: the upper arc is moved to the level `n`, and the heights are changed back. -/
theorem isotopic_stack_flat {L : Type*} {n : ℕ} (σ : Fin (n + 1) → Bool → L)
    (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ)
    (T₁ T₂ T : StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
    (h₁ : T₁.1 = (bandSystemSet c (band (flat 1) (flat 1)),
      bandEnds (band (flat 1) (flat 1)) fun _ => σ (Fin.last n)))
    (h₂ : T₂.1 = (bandSystemSet c (band (flat n) (flat n)),
      bandEnds (band (flat n) (flat n)) fun j => σ j.castSucc))
    (hT : T.1 = (bandSystemSet c (band (flat (n + 1)) (flat (n + 1))),
      bandEnds (band (flat (n + 1)) (flat (n + 1))) σ)) :
    (T₁.stack T₂).IsotopicB T := by
  -- the two families of height changes
  set H₁ : ℝ → ℝ → ℝ := Height.mix Height.up (fun h => h + n) with hH₁
  set H₂ : ℝ → ℝ → ℝ := Height.mix Height.down id with hH₂
  have hadd : ContDiff ℝ ∞ (fun h : ℝ => h + (n : ℝ)) := by fun_prop
  have hdadd : ∀ t : ℝ, 0 < deriv (fun h : ℝ => h + (n : ℝ)) t := fun t => by
    simp
  have hcH₁ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₁ q.1 q.2 :=
    Height.contDiff_mix Height.contDiff_up hadd
  have hcH₂ : ContDiff ℝ ∞ fun q : ℝ × ℝ => H₂ q.1 q.2 :=
    Height.contDiff_mix Height.contDiff_down contDiff_id
  have hdH₁ : ∀ u t, 0 < deriv (H₁ u) t :=
    Height.deriv_mix_pos Height.differentiable_up (hadd.differentiable (by simp))
      Height.deriv_up_pos hdadd
  have hdH₂ : ∀ u t, 0 < deriv (H₂ u) t :=
    Height.deriv_mix_pos Height.differentiable_down differentiable_id
      Height.deriv_down_pos Height.deriv_id_pos
  -- the upper arc moves from the level `0` to the level `n`
  set y : ℝ → Fin 1 → ℝ := fun u k => flat 1 k + u * n with hy
  have hyinj : ∀ u, Function.Injective (y u) := fun u i j _ => Subsingleton.elim i j
  have hflat : ∀ (m : ℕ) (i j : Fin m), i ≠ j → 1 ≤ |flat m i - flat m j| := fun m i j h =>
    one_le_abs_sub h
  have hsep : ∀ u ∈ Icc (0 : ℝ) 1,
      ∀ p ∈ bandSystemSet c (levelBand (y u) (flat 1) (flat 1)),
      ∀ q ∈ bandSystemSet c (band (flat n) (flat n)), H₁ u p.2 ≠ H₂ u q.2 := by
    intro u _ p hp q hq
    obtain ⟨k, -, hk⟩ := (mem_bandSystemSet_levelBand _ _ _ c p).1 hp
    obtain ⟨j, -, hj⟩ := (mem_bandSystemSet_band _ _ c q).1 hq
    have hk0 : flat 1 k = 0 := by
      have : k = 0 := Subsingleton.elim _ _
      simp [flat, this]
    have hjn : flat n j ≤ (n : ℝ) - 1 := by
      have h1 : (j : ℕ) + 1 ≤ n := j.2
      have h2 : ((j : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h1
      simp only [flat]
      linarith
    simp only [sub_self, zero_mul, add_zero] at hk hj
    rw [hk0] at hk
    have hp2 : -(1 / 4 : ℝ) ≤ p.2 := by have := (abs_le.1 hk).1; linarith
    have hq2 : q.2 ≤ (n : ℝ) - 3 / 4 := by have := (abs_le.1 hj).2; linarith
    have hlow : (1 - Real.smoothTransition u) * 0 + Real.smoothTransition u * ((n : ℝ) - 1 / 2)
        < H₁ u p.2 :=
      Height.lt_mix (h₀ := Height.up) (h₁ := fun h => h + n) (Height.up_pos _)
        (by show (n : ℝ) - 1 / 2 < p.2 + n; linarith) u
    have hupp : H₂ u q.2
        < (1 - Real.smoothTransition u) * 0 + Real.smoothTransition u * ((n : ℝ) - 1 / 2) :=
      Height.mix_lt (h₀ := Height.down) (h₁ := id) (Height.down_neg _)
        (by show q.2 < (n : ℝ) - 1 / 2; linarith) u
    exact (hupp.trans hlow).ne'
  obtain ⟨hs, ht⟩ := TangleStack.layers_deformation
    (X := ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (c₁ := fun _ => c) (a₁ := fun u => levelBand (y u) (flat 1) (flat 1))
    (c₂ := fun _ => c) (a₂ := fun _ => band (flat n) (flat n)) (H₁ := H₁) (H₂ := H₂)
    (isSmoothBandDeformation_levelBand (fun j => by simp only [hy]; fun_prop) _ _ c)
    (fun u _ => isTangleParam_levelBand (hyinj u) (hflat 1) (hflat 1) c)
    (TangleStack.isSmoothBandDeformation_const (isTangleParam_band (hflat n) (hflat n) c).1)
    (fun _ _ => isTangleParam_band (hflat n) (hflat n) c) hcH₁ hdH₁ hcH₂ hdH₂ hsep
  refine ⟨0 + 0, 1 + n, _, _, Fin.append (fun _ => σ (Fin.last n)) (fun j => σ j.castSucc),
    hs, ht, ?_, ?_⟩
  · have e₁ : H₁ 0 = Height.up := funext (Height.mix_zero _ _)
    have e₂ : H₂ 0 = Height.down := funext (Height.mix_zero _ _)
    have ey : levelBand (y 0) (flat 1) (flat 1) = band (flat 1) (flat 1) := by
      rw [band_eq_levelBand]
      congr 1
      funext k
      simp [hy, flat]
    refine Prod.ext ?_ (funext fun l => ?_)
    · show Prod.map id Height.up '' T₁.1.1 ∪ Prod.map id Height.down '' T₂.1.1 = _
      rw [h₁, h₂]
      simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, e₁, e₂, ey]
    · show Prod.map id Height.up '' T₁.1.2 l ∪ Prod.map id Height.down '' T₂.1.2 l = _
      rw [h₁, h₂]
      simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, e₁, e₂, ey]
  · have e₁ : H₁ 1 = fun h : ℝ => h + (n : ℝ) := funext (Height.mix_one _ _)
    have e₂ : H₂ 1 = id := funext (Height.mix_one _ _)
    have hy1 : ∀ k, y 1 k = n := fun k => by
      have : k = 0 := Subsingleton.elim _ _
      simp [hy, flat, this]
    have hf1 : ∀ k : Fin 1, flat 1 k = 0 := fun k => by
      have : k = 0 := Subsingleton.elim _ _
      simp [flat, this]
    rw [hT]
    refine Prod.ext ?_ (funext fun l => ?_)
    · simp only [TangleStack.bandSystemSet_append, TangleStack.bandSystemSet_comp, e₁, e₂]
      ext q
      simp only [mem_union, mem_image, mem_bandSystemSet_band, mem_bandSystemSet_levelBand,
        sub_self, zero_mul, add_zero, hy1, hf1, sub_zero]
      constructor
      · rintro ⟨i, hi, hi'⟩
        induction i using Fin.lastCases with
        | last =>
          simp only [flat, Fin.val_last] at hi hi'
          exact Or.inl ⟨(q.1, q.2 - n), ⟨0, hi, hi'⟩, Prod.ext rfl (by simp)⟩
        | cast j =>
          simp only [flat, Fin.val_castSucc] at hi hi'
          exact Or.inr ⟨q, ⟨j, hi, hi'⟩, rfl⟩
      · rintro (⟨p, ⟨k, hk, hk'⟩, rfl⟩ | ⟨p, ⟨j, hj, hj'⟩, rfl⟩)
        · refine ⟨Fin.last n, ?_, ?_⟩
          · simpa only [Prod.map_fst, id_eq, Fin.val_last] using hk
          · simpa only [Prod.map_fst, Prod.map_snd, id_eq, flat, Fin.val_last,
              add_sub_cancel_right] using hk'
        · refine ⟨j.castSucc, ?_, ?_⟩
          · simpa only [Prod.map_fst, id_eq, Fin.val_castSucc] using hj
          · simpa only [Prod.map_fst, Prod.map_snd, id_eq, flat, Fin.val_castSucc] using hj'
    · simp only [TangleStack.bandEnds_append, TangleStack.bandEnds_comp, e₁, e₂]
      ext q
      simp only [mem_union, mem_image, mem_bandEnds_band, mem_bandEnds_levelBand, hy1, hf1,
        sub_zero]
      constructor
      · rintro ⟨i, hi, hi'⟩
        induction i using Fin.lastCases with
        | last =>
          simp only [flat, Fin.val_last] at hi hi'
          exact Or.inl ⟨(q.1, q.2 - n), ⟨0, hi, hi'⟩, Prod.ext rfl (by simp)⟩
        | cast j =>
          simp only [flat, Fin.val_castSucc] at hi hi'
          exact Or.inr ⟨q, ⟨j, hi, hi'⟩, rfl⟩
      · rintro (⟨p, ⟨k, hk, hk'⟩, rfl⟩ | ⟨p, ⟨j, hj, hj'⟩, rfl⟩)
        · refine ⟨Fin.last n, ?_, ?_⟩
          · simpa only [Prod.map_fst, id_eq, Fin.val_last] using hk
          · simpa only [Prod.map_fst, Prod.map_snd, id_eq, flat, Fin.val_last,
              add_sub_cancel_right] using hk'
        · refine ⟨j.castSucc, ?_, ?_⟩
          · simpa only [Prod.map_fst, id_eq, Fin.val_castSucc] using hj
          · simpa only [Prod.map_fst, Prod.map_snd, id_eq, flat, Fin.val_castSucc] using hj'

end Bigon

namespace Bigon

/-! ### Cutting parallel arcs along the middle line -/

variable {n : ℕ} {L : Type*}

/-- The labels of the ends of parallel arcs: `η j` on the left end and `μ j` on the right end of
the `j`-th arc. -/
def endLabels (η μ : Fin n → L) (j : Fin n) (e : Bool) : L := bif e then μ j else η j

/-- The stated tangle of parallel arcs at the real levels `y`, with heights going linearly from
`hl` on the left edge to `hr` on the right edge, and with the labels `σ`. -/
def levelTangle (y hl hr : Fin n → ℝ) (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (σ : Fin n → Bool → L) :
    StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
  ⟨(bandSystemSet (fun i : Fin 0 => i.elim0) (levelBand y hl hr),
      bandEnds (levelBand y hl hr) σ),
    ⟨0, n, fun i => i.elim0, _, σ, isTangleParam_levelBand hy hL hR _, rfl, rfl⟩⟩

/-- The heights of parallel arcs over the middle line of the strip. -/
def midHeights (hl hr : Fin n → ℝ) (j : Fin n) : ℝ := (hl j + hr j) / 2

variable {χ : Fin 2 → Icc (0 : ℝ) 1 × ℝ → Icc (0 : ℝ) 1 × ℝ}

/-- The part of parallel arcs over the left half of the strip. -/
theorem preimage_left_bandSystemSet_levelBand
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2)
    (y hl hr : Fin n → ℝ) (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    Prod.map (χ 0) id ⁻¹' bandSystemSet c (levelBand y hl hr) =
      bandSystemSet c (levelBand y hl (midHeights hl hr)) := by
  ext q
  rw [mem_preimage, mem_bandSystemSet_levelBand, mem_bandSystemSet_levelBand]
  refine exists_congr fun j => ?_
  have h1 := hχ 0 q.1
  simp only [Prod.map_fst, Prod.map_snd, id_eq, h1.1, h1.2, midHeights]
  have e : hl j + (hr j - hl j) * (((q.1.1 : ℝ) + ((0 : Fin 2) : ℕ)) / 2) =
      hl j + ((hl j + hr j) / 2 - hl j) * (q.1.1 : ℝ) := by
    simp only [Fin.val_zero, Nat.cast_zero]
    ring
  rw [e]

/-- The part of parallel arcs over the right half of the strip. -/
theorem preimage_right_bandSystemSet_levelBand
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2)
    (y hl hr : Fin n → ℝ) (c : Fin 0 → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    Prod.map (χ 1) id ⁻¹' bandSystemSet c (levelBand y hl hr) =
      bandSystemSet c (levelBand y (midHeights hl hr) hr) := by
  ext q
  rw [mem_preimage, mem_bandSystemSet_levelBand, mem_bandSystemSet_levelBand]
  refine exists_congr fun j => ?_
  have h1 := hχ 1 q.1
  simp only [Prod.map_fst, Prod.map_snd, id_eq, h1.1, h1.2, midHeights]
  have e : hl j + (hr j - hl j) * (((q.1.1 : ℝ) + ((1 : Fin 2) : ℕ)) / 2) =
      (hl j + hr j) / 2 + (hr j - (hl j + hr j) / 2) * (q.1.1 : ℝ) := by
    simp only [Fin.val_one, Nat.cast_one]
    ring
  rw [e]

/-- The ends with label `l` of parallel arcs, on the left boundary line. -/
theorem mem_bandEnds_levelBand_left (y hl hr : Fin n → ℝ) (σ : Fin n → Bool → L) (l : L)
    {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : (q.1.1 : ℝ) = 0) :
    q ∈ bandEnds (levelBand y hl hr) σ l ↔
      ∃ j : Fin n, q.1.2 = y j ∧ σ j false = l ∧ |q.2 - hl j| ≤ 1 / 4 := by
  rw [mem_bandEnds_levelBand]
  refine exists_congr fun j => and_congr Iff.rfl ⟨?_, fun h => Or.inl ⟨h.1, hq, h.2⟩⟩
  rintro (⟨h1, -, h2⟩ | ⟨-, h1, -⟩)
  · exact ⟨h1, h2⟩
  · rw [hq] at h1
    exact absurd h1 zero_ne_one

/-- The ends with label `l` of parallel arcs, on the right boundary line. -/
theorem mem_bandEnds_levelBand_right (y hl hr : Fin n → ℝ) (σ : Fin n → Bool → L) (l : L)
    {q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hq : (q.1.1 : ℝ) = 1) :
    q ∈ bandEnds (levelBand y hl hr) σ l ↔
      ∃ j : Fin n, q.1.2 = y j ∧ σ j true = l ∧ |q.2 - hr j| ≤ 1 / 4 := by
  rw [mem_bandEnds_levelBand]
  refine exists_congr fun j => and_congr Iff.rfl ⟨?_, fun h => Or.inr ⟨h.1, hq, h.2⟩⟩
  rintro (⟨-, h1, -⟩ | ⟨h1, -, h2⟩)
  · rw [hq] at h1
    exact absurd h1 one_ne_zero
  · exact ⟨h1, h2⟩

/-- **The lifts of parallel arcs to the two halves of the strip.**  The lifts of a stated tangle
of parallel arcs along the two halves of the strip are the pairs of its left half and its right
half, with the given labels on the two edges and a common choice of labels on the middle line. -/
theorem isFaceLift_levelTangle_iff
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2)
    {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|)
    (η μ : Fin n → L)
    (T₀ : Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) :
    StatedTangle.IsFaceLift χ (levelTangle y hl hr hy hL hR (endLabels η μ)) T₀ ↔
      ∃ ν : Fin n → L, T₀ = ![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
        levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] := by
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hχ0 : ∀ p, ((χ 0 p).1 : ℝ) = (p.1 : ℝ) / 2 := fun p => by
    rw [(hχ 0 p).1]; simp
  have hχ1 : ∀ p, ((χ 1 p).1 : ℝ) = ((p.1 : ℝ) + 1) / 2 := fun p => by
    rw [(hχ 1 p).1]; simp
  have hx0 : ∀ p : Icc (0 : ℝ) 1 × ℝ, 0 ≤ (p.1 : ℝ) := fun p => p.1.2.1
  have hx1 : ∀ p : Icc (0 : ℝ) 1 × ℝ, (p.1 : ℝ) ≤ 1 := fun p => p.1.2.2
  constructor
  · rintro ⟨hb, hX, hg⟩
    have hB0 : (T₀ 0).1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
        (levelBand y hl (midHeights hl hr)) :=
      (hb 0).trans (preimage_left_bandSystemSet_levelBand hχ y hl hr _)
    have hB1 : (T₀ 1).1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
        (levelBand y (midHeights hl hr) hr) :=
      (hb 1).trans (preimage_right_bandSystemSet_levelBand hχ y hl hr _)
    obtain ⟨σ₀, hσ₀⟩ := (T₀ 0).exists_labels_of_bands_eq (isTangleParam_levelBand hy hL hM _) hB0
    obtain ⟨σ₁, hσ₁⟩ := (T₀ 1).exists_labels_of_bands_eq (isTangleParam_levelBand hy hM hR _) hB1
    have hη : ∀ j, σ₀ j false = η j := by
      intro j
      have hp0 : (((path (y j) 0, hl j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 0 :=
        path_fst_coe _ h0
      have hpX : χ 0 (path (y j) 0) ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        (mem_boundary_strip_iff _).2 (Or.inl (by rw [hχ0, path_fst_coe _ h0]; simp))
      have hmem : ((path (y j) 0, hl j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ (T₀ 0).1.2 (σ₀ j false) := by
        rw [hσ₀, mem_bandEnds_levelBand_left _ _ _ _ _ hp0]
        exact ⟨j, rfl, rfl, by simp⟩
      have h2 := (hX 0 (σ₀ j false) (path (y j) 0, hl j) hpX).1 hmem
      have h3 : (((χ 0 (path (y j) 0), hl j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 0 := by
        show ((χ 0 (path (y j) 0)).1 : ℝ) = 0
        rw [hχ0, path_fst_coe _ h0]; simp
      obtain ⟨j', hj', hl', -⟩ := (mem_bandEnds_levelBand_left _ _ _ _ _ h3).1 h2
      have hjj : j = j' := hy (hj' ▸ ((hχ 0 (path (y j) 0)).2).symm)
      subst hjj
      exact hl'.symm
    have hμ : ∀ j, σ₁ j true = μ j := by
      intro j
      have hp1 : (((path (y j) 1, hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 1 :=
        path_fst_coe _ h1
      have hpX : χ 1 (path (y j) 1) ∈
          ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ) :=
        (mem_boundary_strip_iff _).2 (Or.inr (by rw [hχ1, path_fst_coe _ h1]; norm_num))
      have hmem : ((path (y j) 1, hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈ (T₀ 1).1.2 (σ₁ j true) := by
        rw [hσ₁, mem_bandEnds_levelBand_right _ _ _ _ _ hp1]
        exact ⟨j, rfl, rfl, by simp⟩
      have h2 := (hX 1 (σ₁ j true) (path (y j) 1, hr j) hpX).1 hmem
      have h3 : (((χ 1 (path (y j) 1), hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 1 := by
        show ((χ 1 (path (y j) 1)).1 : ℝ) = 1
        rw [hχ1, path_fst_coe _ h1]; norm_num
      obtain ⟨j', hj', hl', -⟩ := (mem_bandEnds_levelBand_right _ _ _ _ _ h3).1 h2
      have hjj : j = j' := hy (hj' ▸ ((hχ 1 (path (y j) 1)).2).symm)
      subst hjj
      exact hl'.symm
    have hν : ∀ j, σ₁ j false = σ₀ j true := by
      intro j
      have hp1 : (((path (y j) 1, midHeights hl hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 1 :=
        path_fst_coe _ h1
      have hq0 : (((path (y j) 0, midHeights hl hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 0 :=
        path_fst_coe _ h0
      have hpq : χ 0 (path (y j) 1) = χ 1 (path (y j) 0) := by
        refine Prod.ext (Subtype.ext ?_) ?_
        · rw [hχ0, hχ1, path_fst_coe _ h1, path_fst_coe _ h0]; norm_num
        · rw [(hχ 0 _).2, (hχ 1 _).2]; rfl
      have hmem : ((path (y j) 1, midHeights hl hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
          (T₀ 0).1.2 (σ₀ j true) := by
        rw [hσ₀, mem_bandEnds_levelBand_right _ _ _ _ _ hp1]
        exact ⟨j, rfl, rfl, by simp⟩
      have h2 := (hg 0 1 (σ₀ j true) (path (y j) 1, midHeights hl hr j)
        (path (y j) 0, midHeights hl hr j) hpq rfl).1 hmem
      rw [hσ₁, mem_bandEnds_levelBand_left _ _ _ _ _ hq0] at h2
      obtain ⟨j', hj', hl', -⟩ := h2
      have hjj : j = j' := hy hj'
      subst hjj
      exact hl'
    refine ⟨fun j => σ₀ j true, funext fun f => ?_⟩
    have key : ∀ f : Fin 2, T₀ f = ![levelTangle y hl (midHeights hl hr) hy hL hM
        (endLabels η fun j => σ₀ j true), levelTangle y (midHeights hl hr) hr hy hM hR
        (endLabels (fun j => σ₀ j true) μ)] f := by
      refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
      · refine Subtype.ext (Prod.ext hB0 ?_)
        rw [hσ₀]
        show bandEnds _ σ₀ = bandEnds _ (endLabels η fun j => σ₀ j true)
        congr 1
        funext j e
        cases e
        · exact hη j
        · rfl
      · refine Subtype.ext (Prod.ext hB1 ?_)
        rw [hσ₁]
        show bandEnds _ σ₁ = bandEnds _ (endLabels (fun j => σ₀ j true) μ)
        congr 1
        funext j e
        cases e
        · exact hν j
        · exact hμ j
    exact key f
  · rintro ⟨ν, rfl⟩
    refine ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩,
      Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩⟩
    · exact (preimage_left_bandSystemSet_levelBand hχ y hl hr _).symm
    · exact (preimage_right_bandSystemSet_levelBand hχ y hl hr _).symm
    · intro l p hp
      rw [mem_boundary_strip_iff, hχ0] at hp
      have hx : (p.1.1 : ℝ) = 0 := by
        rcases hp with h | h
        · linarith
        · linarith [hx1 p.1]
      have hx' : (((χ 0 p.1, p.2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 0 := by
        show ((χ 0 p.1).1 : ℝ) = 0
        rw [hχ0, hx]; simp
      show p ∈ bandEnds _ _ l ↔ (χ 0 p.1, p.2) ∈ bandEnds _ _ l
      rw [mem_bandEnds_levelBand_left _ _ _ _ _ hx, mem_bandEnds_levelBand_left _ _ _ _ _ hx']
      simp only [(hχ 0 p.1).2]
      rfl
    · intro l p hp
      rw [mem_boundary_strip_iff, hχ1] at hp
      have hx : (p.1.1 : ℝ) = 1 := by
        rcases hp with h | h
        · linarith [hx0 p.1]
        · linarith
      have hx' : (((χ 1 p.1, p.2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 1 := by
        show ((χ 1 p.1).1 : ℝ) = 1
        rw [hχ1, hx]; norm_num
      show p ∈ bandEnds _ _ l ↔ (χ 1 p.1, p.2) ∈ bandEnds _ _ l
      rw [mem_bandEnds_levelBand_right _ _ _ _ _ hx, mem_bandEnds_levelBand_right _ _ _ _ _ hx']
      simp only [(hχ 1 p.1).2]
      rfl
    · intro l p q hpq hh
      have e1 : (p.1.1 : ℝ) = (q.1.1 : ℝ) := by
        have := congrArg (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) hpq
        simp only [hχ0] at this
        linarith
      have e2 : p.1.2 = q.1.2 := by rw [← (hχ 0 p.1).2, ← (hχ 0 q.1).2, hpq]
      have : p = q := Prod.ext (Prod.ext (Subtype.ext e1) e2) hh
      rw [this]
    · intro l p q hpq hh
      have e1 : (p.1.1 : ℝ) = (q.1.1 : ℝ) + 1 := by
        have := congrArg (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) hpq
        simp only [hχ0, hχ1] at this
        linarith
      have e2 : p.1.2 = q.1.2 := by rw [← (hχ 0 p.1).2, ← (hχ 1 q.1).2, hpq]
      have hp1 : (p.1.1 : ℝ) = 1 := by linarith [hx1 p.1, hx0 q.1]
      have hq0 : (q.1.1 : ℝ) = 0 := by linarith [hx1 p.1, hx0 q.1]
      show p ∈ bandEnds _ _ l ↔ q ∈ bandEnds _ _ l
      rw [mem_bandEnds_levelBand_right _ _ _ _ _ hp1, mem_bandEnds_levelBand_left _ _ _ _ _ hq0,
        e2, hh]
      rfl
    · intro l p q hpq hh
      have e1 : (q.1.1 : ℝ) = (p.1.1 : ℝ) + 1 := by
        have := congrArg (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) hpq
        simp only [hχ0, hχ1] at this
        linarith
      have e2 : p.1.2 = q.1.2 := by rw [← (hχ 1 p.1).2, ← (hχ 0 q.1).2, hpq]
      have hq1 : (q.1.1 : ℝ) = 1 := by linarith [hx1 q.1, hx0 p.1]
      have hp0 : (p.1.1 : ℝ) = 0 := by linarith [hx1 q.1, hx0 p.1]
      show p ∈ bandEnds _ _ l ↔ q ∈ bandEnds _ _ l
      rw [mem_bandEnds_levelBand_left _ _ _ _ _ hp0, mem_bandEnds_levelBand_right _ _ _ _ _ hq1,
        e2, hh]
      rfl
    · intro l p q hpq hh
      have e1 : (p.1.1 : ℝ) = (q.1.1 : ℝ) := by
        have := congrArg (fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ)) hpq
        simp only [hχ1] at this
        linarith
      have e2 : p.1.2 = q.1.2 := by rw [← (hχ 1 p.1).2, ← (hχ 1 q.1).2, hpq]
      have : p = q := Prod.ext (Prod.ext (Subtype.ext e1) e2) hh
      rw [this]

/-- The labels on the right edge of parallel arcs are determined by the stated tangle. -/
theorem levelTangle_right_injective {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (η : Fin n → L) :
    Function.Injective fun ν : Fin n → L => levelTangle y hl hr hy hL hR (endLabels η ν) := by
  intro ν ν' h
  funext j
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  have hp1 : (((path (y j) 1, hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ).1.1 : ℝ) = 1 :=
    path_fst_coe _ h1
  have hmem : ((path (y j) 1, hr j) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) ∈
      bandEnds (levelBand y hl hr) (endLabels η ν) (ν j) :=
    (mem_bandEnds_levelBand_right _ _ _ _ _ hp1).2 ⟨j, rfl, rfl, by simp⟩
  have h2 : bandEnds (levelBand y hl hr) (endLabels η ν) =
      bandEnds (levelBand y hl hr) (endLabels η ν') := congrArg (fun T => T.1.2) h
  rw [h2] at hmem
  obtain ⟨j', hj', hl', -⟩ := (mem_bandEnds_levelBand_right _ _ _ _ _ hp1).1 hmem
  have hjj : j = j' := hy hj'
  subst hjj
  exact hl'.symm

/-- The middle line `{1 / 2} × ℝ` of the strip. -/
def midLine : Set (Icc (0 : ℝ) 1 × ℝ) := {w | (w.1 : ℝ) = 1 / 2}

/-- A straight path across the strip crosses the middle line transversally. -/
theorem isTransverseAt_midLine_path (y : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1)
    (hmid : path y t ∈ midLine) :
    IsTransverseAtB ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) midLine (path y) t := by
  have ht2 : t = 1 / 2 := by rw [← path_fst_coe y ht]; exact hmid
  refine ⟨univ, Filter.univ_mem, fun z => (z.1 : ℝ) - 1 / 2, ?_, ?_, 1, one_ne_zero, ?_⟩
  · have h1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
        (fun p : Icc (0 : ℝ) 1 × ℝ => (p.1 : ℝ)) :=
      contMDiff_subtypeVal_Icc.comp contMDiff_fst
    have h2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - 1 / 2) :=
      (contDiff_id.sub contDiff_const).contMDiff
    exact (h2.comp h1).contMDiffOn
  · ext z
    simp [midLine, sub_eq_zero]
  · have h3 : HasDerivAt (fun s : ℝ => s - 1 / 2) 1 t := (hasDerivAt_id t).sub_const _
    refine h3.congr_of_eventuallyEq ?_
    have hIoo : Ioo (0 : ℝ) 1 ∈ nhds t :=
      Ioo_mem_nhds (by rw [ht2]; norm_num) (by rw [ht2]; norm_num)
    filter_upwards [hIoo] with s hs
    show ((path y s).1 : ℝ) - 1 / 2 = s - 1 / 2
    rw [path_fst_coe y ⟨hs.1.le, hs.2.le⟩]

/-- Parallel arcs are vertically transverse to the middle line of the strip as soon as their
heights over the middle line are at distance at least `1` from each other. -/
theorem isVerticallyTransverse_midLine_levelTangle
    {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|)
    (σ : Fin n → Bool → ℤˣ) :
    (levelTangle y hl hr hy hL hR σ).IsVerticallyTransverse midLine := by
  refine ⟨0, n, fun i => i.elim0, levelBand y hl hr, σ, isTangleParam_levelBand hy hL hR _, rfl,
    fun i => i.elim0, ?_, ?_⟩
  · intro j p hp hmid
    refine ⟨fun s _ => rfl, ?_, isTransverseAt_midLine_path (y j) hp.1 hmid⟩
    intro s _ s' _ hss
    show hl j + (hr j - hl j) * p.1 + 1 / 4 * s < hl j + (hr j - hl j) * p.1 + 1 / 4 * s'
    linarith
  · intro p hp q hq hpc hqc hh
    obtain ⟨i, hi, hi'⟩ := (mem_bandSystemSet_levelBand _ _ _ _ p).1 hp
    obtain ⟨j, hj, hj'⟩ := (mem_bandSystemSet_levelBand _ _ _ _ q).1 hq
    have hpx : (p.1.1 : ℝ) = 1 / 2 := hpc
    have hqx : (q.1.1 : ℝ) = 1 / 2 := hqc
    have hij : i = j := by
      by_contra hne
      have h1 := hM i j hne
      rw [hpx] at hi'
      rw [hqx, ← hh] at hj'
      have h2 := abs_le.1 hi'
      have h3 := abs_le.1 hj'
      have h4 : |midHeights hl hr i - midHeights hl hr j| ≤ 1 / 2 := by
        simp only [midHeights]
        rw [abs_le]
        constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
      linarith
    subst hij
    exact Prod.ext (Prod.ext (Subtype.ext (hpx.trans hqx.symm)) (hi.trans hj.symm)) hh

/-- The cuts of the strip into its two halves: the image under a half of a boundary line that
does not go to the boundary is the middle line. -/
theorem image_connectedComponentIn_eq_midLine
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2)
    {f : Fin 2} {x : Icc (0 : ℝ) 1 × ℝ}
    (hx : x ∈ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ))
    (hfx : χ f x ∉ ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) :
    χ f '' connectedComponentIn (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) x =
      midLine := by
  rw [connectedComponentIn_boundary_strip hx]
  rw [mem_boundary_strip_iff, (hχ f x).1, not_or] at hfx
  have hx' := (mem_boundary_strip_iff x).1 hx
  have hf : (f : ℕ) = 0 ∨ (f : ℕ) = 1 := by
    have := f.2
    omega
  have hval : ((x.1 : ℝ) + ((f : ℕ) : ℝ)) / 2 = 1 / 2 := by
    rcases hf with hf | hf <;> rcases hx' with h | h <;> rw [hf, h] at hfx ⊢
    · exact absurd (by simp) hfx.1
    · simp
    · simp
    · exact absurd (by norm_num) hfx.2
  ext w
  constructor
  · rintro ⟨z, hz, rfl⟩
    show ((χ f z).1 : ℝ) = 1 / 2
    rw [(hχ f z).1, show (z.1 : ℝ) = (x.1 : ℝ) from hz, hval]
  · intro hw
    refine ⟨(x.1, w.2), rfl, Prod.ext (Subtype.ext ?_) (hχ f _).2⟩
    rw [(hχ f _).1, hval]
    exact hw.symm

/-- **The sum over the lifts of parallel arcs.**  A sum over the lifts of a stated tangle of
parallel arcs to the two halves of the strip is the sum over the choices of labels on the middle
line. -/
theorem finsum_isFaceLift_levelTangle [Fintype L] {A : Type*} [AddCommMonoid A]
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2)
    {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|)
    (η μ : Fin n → L)
    (F : (Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L) → A) :
    ∑ᶠ (T₀ : Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
        (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L)
        (_ : StatedTangle.IsFaceLift χ (levelTangle y hl hr hy hL hR (endLabels η μ)) T₀), F T₀ =
      ∑ ν : Fin n → L, F ![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
        levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] := by
  classical
  set G : (Fin n → L) → Fin 2 → StatedTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) L :=
    fun ν => ![levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν),
      levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ)] with hG
  have hGinj : Function.Injective G := by
    intro ν ν' h
    exact levelTangle_right_injective hy hL hM η (congrFun h 0)
  have hset : {T₀ | StatedTangle.IsFaceLift χ (levelTangle y hl hr hy hL hR (endLabels η μ)) T₀} =
      range G := by
    ext T₀
    rw [mem_ofPred_eq, isFaceLift_levelTangle_iff hχ hy hL hR hM, mem_range]
    exact ⟨fun ⟨ν, h⟩ => ⟨ν, h.symm⟩, fun ⟨ν, h⟩ => ⟨ν, h.symm⟩⟩
  have h1 : ∑ᶠ (T₀) (_ : StatedTangle.IsFaceLift χ
      (levelTangle y hl hr hy hL hR (endLabels η μ)) T₀), F T₀ = ∑ᶠ T₀ ∈ range G, F T₀ := by
    rw [← hset]
    rfl
  rw [h1, finsum_mem_range hGinj, finsum_eq_sum_of_fintype]

/-- Parallel arcs with the same levels, heights and labels are the same stated tangle. -/
theorem levelTangle_congr {y hl hr hl' hr' : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hL' : ∀ i j, i ≠ j → 1 ≤ |hl' i - hl' j|) (hR' : ∀ i j, i ≠ j → 1 ≤ |hr' i - hr' j|)
    (el : hl = hl') (er : hr = hr') (σ : Fin n → Bool → L) :
    levelTangle y hl hr hy hL hR σ = levelTangle y hl' hr' hy hL' hR' σ := by
  subst el er
  rfl

open scoped TensorProduct in
/-- **The decomposition of parallel arcs.**  A decomposition of the stated skein algebra of the
strip along its two halves sends the class of parallel arcs to the sum, over the labels on the
middle line, of the tensor products of the classes of the left and the right halves. -/
theorem triangularDecomposition_mk_levelTangle
    (o : Manifold.Orientation ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (R : Type*) [CommRing R] (r : Rˣ)
    (Δ : StatedSkein o R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein o R r)
    (hΔ : IsTriangularDecomposition.StateSum χ Δ)
    (hχ : ∀ i p, (((χ i p).1 : ℝ) = ((p.1 : ℝ) + ((i : ℕ) : ℝ)) / 2) ∧ (χ i p).2 = p.2)
    {y hl hr : Fin n → ℝ} (hy : Function.Injective y)
    (hL : ∀ i j, i ≠ j → 1 ≤ |hl i - hl j|) (hR : ∀ i j, i ≠ j → 1 ≤ |hr i - hr j|)
    (hM : ∀ i j, i ≠ j → 1 ≤ |midHeights hl hr i - midHeights hl hr j|)
    (η μ : Fin n → ℤˣ) :
    Δ (StatedSkein.mk o R r (levelTangle y hl hr hy hL hR (endLabels η μ))) =
      ∑ ν : Fin n → ℤˣ, PiTensorProduct.tprod R
        ![StatedSkein.mk o R r (levelTangle y hl (midHeights hl hr) hy hL hM (endLabels η ν)),
          StatedSkein.mk o R r (levelTangle y (midHeights hl hr) hr hy hM hR (endLabels ν μ))] := by
  rw [hΔ.2 _ ((isVerticallyTransverse_midLine_levelTangle hy hL hR hM
      _).isJointlyVerticallyTransverse
      fun e => image_connectedComponentIn_eq_midLine hχ e.2.1 e.2.2)]
  simp only [IsTriangularDecomposition.lifts, Set.mem_ofPred_eq]
  rw [finsum_isFaceLift_levelTangle hχ hy hL hR hM η μ
      (fun T₀ => PiTensorProduct.tprod R fun f => StatedSkein.mk o R r (T₀ f))]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  funext f
  revert f
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

/-! ### Tensor products of combinations -/

open scoped TensorProduct in
/-- The tensor product of two combinations of elements of a set `B`, with coefficients in a
subsemiring, is such a combination of the tensor products of two elements of `B`. -/
theorem tprod_pair_mem_span {R : Type*} [CommRing R] {A : Type*} [AddCommGroup A] [Module R A]
    (S : Subsemiring R) (B : Set A) {x y : A} (hx : x ∈ Submodule.span S B)
    (hy : y ∈ Submodule.span S B) :
    PiTensorProduct.tprod R ![x, y] ∈
      Submodule.span S {z | ∃ x ∈ B, ∃ y ∈ B, z = PiTensorProduct.tprod R ![x, y]} := by
  have hu0 : ∀ x y w : A, Function.update (![x, y] : Fin 2 → A) 0 w = ![w, y] := by
    intro x y w
    funext i
    fin_cases i <;> simp
  have hu1 : ∀ x y w : A, Function.update (![x, y] : Fin 2 → A) 1 w = ![x, w] := by
    intro x y w
    funext i
    fin_cases i <;> simp
  have hadd0 : ∀ x x' y : A, PiTensorProduct.tprod R ![x + x', y] =
      PiTensorProduct.tprod R ![x, y] + PiTensorProduct.tprod R ![x', y] := by
    intro x x' y
    have := (PiTensorProduct.tprod R (s := fun _ : Fin 2 => A)).map_update_add ![x, y] 0 x x'
    simpa only [hu0] using this
  have hadd1 : ∀ x y y' : A, PiTensorProduct.tprod R ![x, y + y'] =
      PiTensorProduct.tprod R ![x, y] + PiTensorProduct.tprod R ![x, y'] := by
    intro x y y'
    have := (PiTensorProduct.tprod R (s := fun _ : Fin 2 => A)).map_update_add ![x, y] 1 y y'
    simpa only [hu1] using this
  have hsmul0 : ∀ (c : R) (x y : A), PiTensorProduct.tprod R ![c • x, y] =
      c • PiTensorProduct.tprod R ![x, y] := by
    intro c x y
    have := (PiTensorProduct.tprod R (s := fun _ : Fin 2 => A)).map_update_smul ![x, y] 0 c x
    simpa only [hu0] using this
  have hsmul1 : ∀ (c : R) (x y : A), PiTensorProduct.tprod R ![x, c • y] =
      c • PiTensorProduct.tprod R ![x, y] := by
    intro c x y
    have := (PiTensorProduct.tprod R (s := fun _ : Fin 2 => A)).map_update_smul ![x, y] 1 c y
    simpa only [hu1] using this
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact Submodule.subset_span ⟨x, hx, y, hy, rfl⟩
    | zero =>
      have h0 : PiTensorProduct.tprod R ![x, (0 : A)] = 0 := by
        have := hsmul1 0 x 0
        rwa [zero_smul, zero_smul] at this
      rw [h0]
      exact Submodule.zero_mem _
    | add y z _ _ hy hz => rw [hadd1]; exact Submodule.add_mem _ hy hz
    | smul s y _ hy =>
      rw [show s • y = (s : R) • y from rfl, hsmul1]
      exact Submodule.smul_mem _ s hy
  | zero =>
    have h0 : PiTensorProduct.tprod R ![(0 : A), y] = 0 := by
      have := hsmul0 0 0 y
      rwa [zero_smul, zero_smul] at this
    rw [h0]
    exact Submodule.zero_mem _
  | add x z _ _ hx hz => rw [hadd0]; exact Submodule.add_mem _ hx hz
  | smul s x _ hx =>
    rw [show s • x = (s : R) • x from rfl, hsmul0]
    exact Submodule.smul_mem _ s hx

end Bigon

end Skein
