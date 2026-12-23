/-
Core systems which are standard at a crossing in a chart, and the skein relation there.
-/
import Canon.Lemmas.Skein.Fibred.Resolve
import Canon.Lemmas.Skein.FlatChart
import Canon.Lemmas.Skein.BallStandard

/-!
# Core systems standard at a crossing in a chart

Let `φ : ℝ³ → M` be a smooth injective orientation-preserving map into an oriented
three-manifold.  A system of core curves is standard at a crossing in `φ`
(`Skein.Homotopy.IsCrossing`) when two arcs of it are, in `φ`, the two cores of the standard
crossing of the skein relation, run through at constant speeds, and no other point of the curves
lies in the image of the cube `|x|, |y|, |z| ≤ 4`.  Every family of bands on such cores is
isotopic to one which is the standard crossing in the image of the standard ball, and so every
framed link with these cores satisfies the skein relation with two framed links whose cores are
the old cores outside the ball and the cores of the two smoothings inside.

This is the version without a fibration of `Skein.Fibred.IsStandardCores` and of the results on
it: there the curves are controlled over a whole column of a fibre chart, here in a cube.

## Main definitions and results

* `Skein.Homotopy.IsCrossing`: the core system `c` is standard at a crossing in the chart `φ`.
* `Skein.Homotopy.IsCrossing.exists_pos_forall_mem_window`: thin bands on such cores have no
  point in the image of the cube `|x|, |y|, |z| ≤ 13/4` except along the two strands.
* `Skein.Homotopy.IsCrossing.exists_thin_band`, `Skein.Homotopy.IsCrossing.exists_band_of_thin`,
  `Skein.Homotopy.IsCrossing.exists_band`: every family of bands on such cores is isotopic to
  one which is the standard crossing in the image of the standard ball.
* `Skein.Homotopy.IsCrossing.exists_smoothings`: the skein relation at the crossing.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

open StripSurgery (coord)

open Skein.KauffmanSphere (zeroArcs inftyArcs)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The core system `c` is **standard at a crossing** in the chart `φ : ℝ³ → M`: the curve
`c i₁`, run through from the parameter `t₁` with speed `c₁`, is the upper strand
`x ↦ φ (x, 0, hill x)` of the standard crossing for `-4 ≤ x ≤ 4`; the curve `c i₂`, from `t₂` with
speed `c₂`, is the lower strand `y ↦ φ (0, y, -hill y)` for `-4 ≤ y ≤ 4`; and every point of the
curves in the image of the cube `|x|, |y|, |z| ≤ 4` is a point of one of these two strands. -/
structure IsCrossing {n : ℕ} (c : Fin n → ℝ → M) (φ : EuclideanSpace ℝ (Fin 3) → M)
    (i₁ i₂ : Fin n) (t₁ c₁ t₂ c₂ : ℝ) : Prop where
  /-- The speed on the upper strand is not zero. -/
  speed_over : c₁ ≠ 0
  /-- The speed on the lower strand is not zero. -/
  speed_under : c₂ ≠ 0
  /-- The upper strand of the crossing is a piece of the curve `c i₁`. -/
  strand_over : ∀ x ∈ Icc (-4 : ℝ) 4, c i₁ (t₁ + c₁ * x) = φ !₂[x, 0, hill x]
  /-- The lower strand of the crossing is a piece of the curve `c i₂`. -/
  strand_under : ∀ y ∈ Icc (-4 : ℝ) 4, c i₂ (t₂ + c₂ * y) = φ !₂[0, y, -hill y]
  /-- The points of the curves in the image of the cube are the points of the two strands. -/
  box : ∀ i s (q : EuclideanSpace ℝ (Fin 3)), (∀ k, |q k| ≤ 4) → c i s = φ q →
    (q 1 = 0 ∧ q 2 = hill (q 0)) ∨ (q 0 = 0 ∧ q 2 = -hill (q 1))

/-- The coordinates of a point of `ℝ³` given by three numbers bounded by `r` are bounded by
`r`. -/
theorem abs_vec3_le {a b c r : ℝ} (ha : |a| ≤ r) (hb : |b| ≤ r) (hc : |c| ≤ r) (k : Fin 3) :
    |(!₂[a, b, c] : EuclideanSpace ℝ (Fin 3)) k| ≤ r := by
  fin_cases k <;> simpa

/-- A point of `ℝ³` is given by its three coordinates. -/
theorem eq_vec3 (q : EuclideanSpace ℝ (Fin 3)) : q = !₂[q 0, q 1, q 2] := by
  ext k
  fin_cases k <;> simp

section Chart

variable {o : Manifold.Orientation I M} {φ : EuclideanSpace ℝ (Fin 3) → M}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- The upper and the lower strand of the standard crossing, seen in an injective chart, have no
common point. -/
theorem over_ne_under (hφi : Function.Injective φ) (x y : ℝ) :
    φ !₂[x, 0, hill x] ≠ φ !₂[0, y, -hill y] := by
  intro h
  have h' := hφi h
  have h0 : x = 0 := by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) h'
  have h1 : 0 = y := by simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) h'
  have h2 : hill x = -hill y := by
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 2) h'
  rw [h0, ← h1, hill_zero] at h2
  linarith

/-- A strip `φ (S q)` in a smooth injective orientation-preserving chart, for a smooth map `S` of
the plane to `ℝ³` with a continuous linear left inverse, is smooth with injective
differential. -/
theorem strip_facts (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ)
    (hφi : Function.Injective φ) (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    {S : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hS : ContDiff ℝ ∞ S)
    (P : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × ℝ) (hPS : ∀ q, P (S q) = q) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q => φ (S q)) ∧
      ∀ q, Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => φ (S q)) q) :=
  ⟨hφs.comp hS.contMDiff, fun q =>
    StripSurgery.injective_mfderiv_comp_of_isOrientedBall ⟨hφs, hφo, hφi.injOn⟩
      (hS.differentiable (by simp) q)
      (injective_fderiv_of_leftInverse P hPS (hS.differentiable (by simp) q))⟩

end Chart

section Standard

variable {o : Manifold.Orientation I M} {n : ℕ} {c : Fin n → ℝ → M}
  {φ : EuclideanSpace ℝ (Fin 3) → M} {i₁ i₂ : Fin n} {t₁ c₁ t₂ c₂ : ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] in
/-- A point of cores which are standard at a crossing, lying in the image of the cube
`|x|, |y|, |z| ≤ 13/4` of the chart, has its parameter in one of the open windows `|x| < 7/2` of
the two strands, up to an integer. -/
theorem IsCrossing.mem_window_of_core (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂)
    (hcinj : ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k) {i : Fin n} {s : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hq : ∀ k, |q k| ≤ 13 / 4) (h : c i s = φ q) :
    (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
      (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m) := by
  obtain ⟨h0a, h0b⟩ := abs_le.1 (hq 0)
  obtain ⟨h1a, h1b⟩ := abs_le.1 (hq 1)
  rcases hst.box i s q (fun k => (hq k).trans (by norm_num)) h with ⟨h1, h2⟩ | ⟨h0, h2⟩
  · have hc : c i s = φ !₂[q 0, 0, hill (q 0)] := by
      rw [h, ← h1, ← h2]
      exact congrArg φ (eq_vec3 q)
    rw [← hst.strand_over (q 0) ⟨by linarith, by linarith⟩] at hc
    obtain ⟨hi, k, hk⟩ := hcinj _ _ _ _ hc
    refine Or.inl ⟨hi, q 0, ⟨by linarith, by linarith⟩, -k, ?_⟩
    push_cast
    linarith
  · have hc : c i s = φ !₂[0, q 1, -hill (q 1)] := by
      rw [h, ← h0, ← h2]
      exact congrArg φ (eq_vec3 q)
    rw [← hst.strand_under (q 1) ⟨by linarith, by linarith⟩] at hc
    obtain ⟨hi, k, hk⟩ := hcinj _ _ _ _ hc
    refine Or.inr ⟨hi, q 1, ⟨by linarith, by linarith⟩, -k, ?_⟩
    push_cast
    linarith

omit [IsManifold I ∞ M] in
/-- **Thin bands on standard cores stay off the cube, away from the two strands.**  For a family
of bands `b` on cores which are standard at a crossing there is a width `w > 0` such that every
point `b i (s, r)` with `|r| ≤ w` in the image of the cube `|x|, |y|, |z| ≤ 13/4` of the chart has
its parameter `s` in one of the open windows `|x| < 7/2` of the two strands, up to an integer. -/
theorem IsCrossing.exists_pos_forall_mem_window [T2Space M] (hφc : Continuous φ)
    (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂) {b : Fin n → ℝ × ℝ → M}
    (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s) :
    ∃ w : ℝ, 0 < w ∧ ∀ i s r, |r| ≤ w → ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 13 / 4) →
      b i (s, r) = φ q →
      (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
        (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m) := by
  have hcinj : ∀ i j s s', c i s = c j s' → i = j ∧ ∃ k : ℤ, s' = s + k := by
    intro i j s s' h
    rw [← hbc, ← hbc] at h
    obtain ⟨hij, -, hk⟩ := hb.2.2.2.1 i j s 0 s' 0 (by simp) (by simp) h
    exact ⟨hij, hk⟩
  -- the image of the cube
  set Q : Set M := φ '' {q : EuclideanSpace ℝ (Fin 3) | ∀ k, |q k| ≤ 13 / 4} with hQ
  have hQc : IsCompact Q := (BallStandard.isCompact_cube (13 / 4)).image hφc
  have hQcl : IsClosed Q := hQc.isClosed
  -- the parameters of the two open windows
  set W : Fin n → Set ℝ := fun i => {s |
    (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
      (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m)} with hW
  have hopen : ∀ {t₀ c₀ : ℝ}, c₀ ≠ 0 → ∀ (m : ℤ) (x : ℝ), x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2) →
      ∀ᶠ s' in 𝓝 (t₀ + c₀ * x + m), ∃ x' ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), s' = t₀ + c₀ * x' + m := by
    intro t₀ c₀ hc₀ m x hx
    have hcont : Continuous fun s' : ℝ => (s' - t₀ - m) / c₀ := by fun_prop
    have hmem : (fun s' : ℝ => (s' - t₀ - m) / c₀) ⁻¹' Ioo (-(7 / 2) : ℝ) (7 / 2) ∈
        𝓝 (t₀ + c₀ * x + m) := by
      refine (isOpen_Ioo.preimage hcont).mem_nhds ?_
      have h1 : (t₀ + c₀ * x + m - t₀ - m) / c₀ = x := by
        field_simp
        ring
      rw [mem_preimage, h1]
      exact hx
    filter_upwards [hmem] with s' hs'
    refine ⟨_, hs', ?_⟩
    field_simp
    ring
  have hWopen : ∀ i, IsOpen (W i) := by
    intro i
    rw [isOpen_iff_mem_nhds]
    rintro s (⟨hi, x, hx, m, rfl⟩ | ⟨hi, y, hy, m, rfl⟩)
    · filter_upwards [hopen hst.speed_over m x hx] with s' hs'
      obtain ⟨x', hx', hs'⟩ := hs'
      exact Or.inl ⟨hi, x', hx', m, hs'⟩
    · filter_upwards [hopen hst.speed_under m y hy] with s' hs'
      obtain ⟨y', hy', hs'⟩ := hs'
      exact Or.inr ⟨hi, y', hy', m, hs'⟩
  have hWper : ∀ i s (k : ℤ), s ∈ W i → s + k ∈ W i := by
    rintro i s k (⟨hi, x, hx, m, rfl⟩ | ⟨hi, y, hy, m, rfl⟩)
    · exact Or.inl ⟨hi, x, hx, m + k, by push_cast; ring⟩
    · exact Or.inr ⟨hi, y, hy, m + k, by push_cast; ring⟩
  have hcoreW : ∀ i s, c i s ∈ Q → s ∈ W i := by
    rintro i s ⟨q, hq, h⟩
    exact hst.mem_window_of_core hcinj hq h.symm
  -- a width for each band
  have key : ∀ i, ∃ w : ℝ, 0 < w ∧ ∀ s r, |r| ≤ w → b i (s, r) ∈ Q → s ∈ W i := by
    intro i
    have hP : IsCompact (Icc (0 : ℝ) 1 \ W i) := isCompact_Icc.diff (hWopen i)
    have hN : IsOpen ((fun z : ℝ × ℝ => b i z) ⁻¹' Qᶜ) :=
      hQcl.isOpen_compl.preimage (hb.1 i).continuous
    have hsub : (Icc (0 : ℝ) 1 \ W i) ×ˢ ({0} : Set ℝ) ⊆ (fun z : ℝ × ℝ => b i z) ⁻¹' Qᶜ := by
      rintro ⟨s, r⟩ ⟨hs, hr⟩
      have hr0 : r = 0 := hr
      subst hr0
      refine fun hq => hs.2 (hcoreW i s ?_)
      rw [← hbc]
      exact hq
    obtain ⟨u, v, -, hv, hPu, h0v, huv⟩ :=
      generalized_tube_lemma hP isCompact_singleton hN hsub
    obtain ⟨δ, hδ, hball⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
    refine ⟨δ / 2, by positivity, fun s r hr hq => ?_⟩
    by_contra hsW
    have hfr : Int.fract s ∈ Icc (0 : ℝ) 1 \ W i := by
      refine ⟨⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, fun h => hsW ?_⟩
      have h1 := hWper i (Int.fract s) ⌊s⌋ h
      rwa [Int.fract_add_floor] at h1
    have hr' : r ∈ v := hball (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      linarith)
    have h2 := huv (Set.mk_mem_prod (hPu hfr) hr')
    apply h2
    show b i (Int.fract s, r) ∈ Q
    have h3 := apply_add_int_of_periodic (hb.2.1 i) ⌊s⌋ (Int.fract s) r
    rw [Int.fract_add_floor] at h3
    rw [← h3]
    exact hq
  choose w hw hwW using key
  refine ⟨Finset.univ.inf' ⟨i₁, Finset.mem_univ _⟩ w,
    (Finset.lt_inf'_iff _).2 fun i _ => hw i, fun i s r hr q hq0 hq => ?_⟩
  refine hwW i s r (hr.trans (Finset.inf'_le _ (Finset.mem_univ i))) ?_
  rw [hq]
  exact ⟨q, hq0, rfl⟩

/-- **Every band on standard cores is isotopic to a thin standard band.**  Let the core
system `c` be standard at a crossing in the chart `φ`.  For every family of bands `b` with cores
`c` and all signs `e₁`, `e₂` there is a family of bands `b'` with the same cores, sweeping out an
isotopic framed link, which over the windows `|x| ≤ 7/2`, `|y| ≤ 7/2` of the two strands is given
by the flat strips `φ (x, e₁ κ₁ t, hill x)` and `φ (e₂ κ₂ t, y, -hill y)`, `|t| ≤ 2`, of
half-widths `κ₁, κ₂ ≤ 1/4`, and whose points in the image of the cube `|x|, |y|, |z| ≤ 13/4` of
the chart all lie on these two strips. -/
theorem IsCrossing.exists_thin_band [T2Space M]
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Function.Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {e₁ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M) (κ₁ κ₂ : ℝ), IsBandFamily I b' ∧
      (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧ (∀ i s, b' i (s, 0) = c i s) ∧
      0 < κ₁ ∧ κ₁ ≤ 1 / 4 ∧ 0 < κ₂ ∧ κ₂ ≤ 1 / 4 ∧
      (∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
        b' i₁ (t₁ + c₁ * x, t) = φ !₂[x, e₁ * κ₁ * t, hill x]) ∧
      (∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
        b' i₂ (t₂ + c₂ * y, t) = φ !₂[e₂ * κ₂ * t, y, -hill y]) ∧
      ∀ i s t, |t| ≤ 1 → ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 13 / 4) →
        b' i (s, t) = φ q →
        (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
          (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m) := by
  have hloc := isLocalDiffeomorph_of_preserves hφs hφo
  have hcper : ∀ i s (k : ℤ), c i (s + k) = c i s := by
    intro i s k
    rw [← hbc, ← hbc]
    exact apply_add_int_of_periodic (hb.2.1 i) k s 0
  have he₁0 : e₁ ≠ 0 := by
    rintro rfl
    simp at he₁
  have he₂0 : e₂ ≠ 0 := by
    rintro rfl
    simp at he₂
  -- the two pieces are shorter than a period
  have hlt₁ : 8 * |c₁| < 1 := by
    refine eight_mul_abs_lt_one (γ := c i₁) (t₀ := t₁) (fun s => by simpa using hcper i₁ s 1)
      hst.speed_over fun x hx x' hx' h => ?_
    rw [hst.strand_over x hx, hst.strand_over x' hx'] at h
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 0) (hφi h)
  have hlt₂ : 8 * |c₂| < 1 := by
    refine eight_mul_abs_lt_one (γ := c i₂) (t₀ := t₂) (fun s => by simpa using hcper i₂ s 1)
      hst.speed_under fun y hy y' hy' h => ?_
    rw [hst.strand_under y hy, hst.strand_under y' hy'] at h
    simpa using congrArg (fun q : EuclideanSpace ℝ (Fin 3) => q 1) (hφi h)
  -- the two flat strips
  set G₁ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[z.1, e₁ * z.2, hill z.1] with hG₁
  set G₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun z => !₂[e₂ * z.2, z.1, -hill z.1] with hG₂
  have hhill : ContDiff ℝ ∞ fun z : ℝ × ℝ => hill z.1 := contDiff_hill.comp contDiff_fst
  have hG₁s : ContDiff ℝ ∞ G₁ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [hG₁] using contDiff_fst
    · simpa [hG₁] using contDiff_const.mul contDiff_snd
    · simpa [hG₁] using hhill
  have hG₂s : ContDiff ℝ ∞ G₂ := by
    rw [contDiff_euclidean]
    intro k
    fin_cases k
    · simpa [hG₂] using contDiff_const.mul contDiff_snd
    · simpa [hG₂] using contDiff_fst
    · simpa [hG₂] using hhill.neg
  -- the surgery along the upper strand, then along the lower strand
  obtain ⟨b1, ε₁, L1, hε₁, hε₁1, hb1, hL1, hiso1, hcore1, hwin1, -⟩ :=
    exists_isBandFamily_strand hb i₁ hloc hφi hst.speed_over hlt₁ hG₁s
      (fun x hx => by
        rw [hbc, hst.strand_over x hx]
        simp [hG₁])
      ((EuclideanSpace.proj (0 : Fin 3)).prod (EuclideanSpace.proj (1 : Fin 3))) he₁0
      (fun x s => by simp [hG₁]) hL
  obtain ⟨b2, ε₂, L2, hε₂, hε₂1, hb2, hL2, hiso2, hcore2, hwin2, hoff2⟩ :=
    exists_isBandFamily_strand hb1 i₂ hloc hφi hst.speed_under hlt₂ hG₂s
      (fun y hy => by
        rw [hcore1, hbc, hst.strand_under y hy]
        simp [hG₂])
      ((EuclideanSpace.proj (1 : Fin 3)).prod (EuclideanSpace.proj (0 : Fin 3))) he₂0
      (fun x s => by simp [hG₂]) hL1
  have hbc2 : ∀ i s, b2 i (s, 0) = c i s := fun i s => by rw [hcore2, hcore1, hbc]
  -- the upper strip survives the second surgery
  have hform1 : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t, ε₂ * t ∈ Icc (-1 : ℝ) 1 →
      b2 i₁ (t₁ + c₁ * x, t) = φ (G₁ (x, ε₁ * (ε₂ * t))) := by
    intro x hx t ht
    rw [hoff2 i₁ (t₁ + c₁ * x) ?_ t, hwin1 x hx _ ht]
    by_cases hi : i₁ = i₂
    · refine Or.inr fun k y hy hk => ?_
      have h1 : c i₁ (t₁ + c₁ * x) = c i₂ (t₂ + c₂ * y) := by
        rw [← hk, hcper, hi]
      rw [hst.strand_over x ⟨by linarith [hx.1], by linarith [hx.2]⟩,
        hst.strand_under y ⟨hy.1.le, hy.2.le⟩] at h1
      exact over_ne_under hφi x y h1
    · exact Or.inl hi
  -- thinner bands stay off the square away from the strands
  obtain ⟨w₀, hw₀, htube⟩ := hst.exists_pos_forall_mem_window hφs.continuous hb2 hbc2
  set w : ℝ := min w₀ (1 / 4) with hw
  have hwpos : 0 < w := lt_min hw₀ (by norm_num)
  have hw4 : w ≤ 1 / 4 := min_le_right _ _
  have hww₀ : w ≤ w₀ := min_le_left _ _
  have hb3 : IsBandFamily I (thinBand w b2) := hb2.thinBand hwpos (by linarith)
  have hiso3 : L2.BandIsotopic ⟨bandSet (thinBand w b2), n, _, hb3, rfl⟩ :=
    FramedLink.bandIsotopic_thinBand hb2 hwpos (by linarith) hL2 rfl
  have hwt : ∀ t ∈ Icc (-2 : ℝ) 2, w * t ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    have h1 : |w * t| ≤ 1 / 4 * 2 := by
      rw [abs_mul, abs_of_pos hwpos]
      exact mul_le_mul hw4 (abs_le.2 ⟨ht.1, ht.2⟩) (abs_nonneg _) (by norm_num)
    exact ⟨by linarith [(abs_le.1 h1).1], by linarith [(abs_le.1 h1).2]⟩
  have hε₂wt : ∀ t ∈ Icc (-2 : ℝ) 2, ε₂ * (w * t) ∈ Icc (-1 : ℝ) 1 := by
    intro t ht
    obtain ⟨h1, h2⟩ := hwt t ht
    have h3 : |ε₂ * (w * t)| ≤ 1 * 1 := by
      rw [abs_mul, abs_of_pos hε₂]
      exact mul_le_mul hε₂1 (abs_le.2 ⟨h1, h2⟩) (abs_nonneg _) zero_le_one
    exact ⟨by linarith [(abs_le.1 h3).1], by linarith [(abs_le.1 h3).2]⟩
  refine ⟨thinBand w b2, ⟨bandSet (thinBand w b2), n, _, hb3, rfl⟩, ε₁ * ε₂ * w, ε₂ * w, hb3, rfl,
    Relation.EqvGen.trans _ _ _ hiso1 (Relation.EqvGen.trans _ _ _ hiso2 hiso3.isotopic),
    fun i s => ?_, by positivity, ?_, by positivity, ?_, fun x hx t ht => ?_,
    fun y hy t ht => ?_, fun i s t ht q hq0 hq => ?_⟩
  · rw [thinBand_apply, mul_zero, hbc2]
  · have h1 : ε₁ * ε₂ ≤ 1 := mul_le_one₀ hε₁1 hε₂.le hε₂1
    calc ε₁ * ε₂ * w ≤ 1 * w := mul_le_mul_of_nonneg_right h1 hwpos.le
      _ ≤ 1 / 4 := by linarith
  · calc ε₂ * w ≤ 1 * w := mul_le_mul_of_nonneg_right hε₂1 hwpos.le
      _ ≤ 1 / 4 := by linarith
  · rw [thinBand_apply, hform1 x hx (w * t) (hε₂wt t ht)]
    have h2 : e₁ * (ε₁ * (ε₂ * (w * t))) = e₁ * (ε₁ * ε₂ * w) * t := by ring
    simp only [hG₁, h2]
  · rw [thinBand_apply, hwin2 y hy (w * t) (hwt t ht)]
    have h2 : e₂ * (ε₂ * (w * t)) = e₂ * (ε₂ * w) * t := by ring
    simp only [hG₂, h2]
  · rw [thinBand_apply] at hq
    refine htube i s (w * t) ?_ q hq0 hq
    rw [abs_mul, abs_of_pos hwpos]
    exact (mul_le_of_le_one_right hwpos.le ht).trans hww₀

/-- **Fattening a thin standard band.**  A family of bands on cores which are standard at a
crossing in the chart `φ`, which over the windows `|x| ≤ 7/2`, `|y| ≤ 7/2` consists of flat strips
of half-widths `κ₁, κ₂ ≤ 1/4` and has no other point in the image of the cube
`|x|, |y|, |z| ≤ 13/4`, is isotopic to a family of bands with the same cores which in the image of
the standard ball is the standard crossing: the strips are widened to the half-width `1/4` over
`|x| ≤ 3`, `|y| ≤ 3`. -/
theorem IsCrossing.exists_band_of_thin [T2Space M]
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Function.Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {e₁ e₂ κ₁ κ₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1) (hκ₁ : 0 < κ₁) (hκ₁' : κ₁ ≤ 1 / 4)
    (hκ₂ : 0 < κ₂) (hκ₂' : κ₂ ≤ 1 / 4)
    (hover : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
      b i₁ (t₁ + c₁ * x, t) = φ !₂[x, e₁ * κ₁ * t, hill x])
    (hunder : ∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
      b i₂ (t₂ + c₂ * y, t) = φ !₂[e₂ * κ₂ * t, y, -hill y])
    (htube : ∀ i s t, |t| ≤ 1 → ∀ q : EuclideanSpace ℝ (Fin 3), (∀ k, |q k| ≤ 13 / 4) →
      b i (s, t) = φ q →
      (i = i₁ ∧ ∃ x ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₁ + c₁ * x + m) ∨
        (i = i₂ ∧ ∃ y ∈ Ioo (-(7 / 2) : ℝ) (7 / 2), ∃ m : ℤ, s = t₂ + c₂ * y + m))
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M), IsBandFamily I b' ∧
      (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧ (∀ i s, b' i (s, 0) = c i s) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) ∧
      bandSet b' ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
  have hφ := hφi
  have hball : IsOrientedBall o φ := ⟨hφs, hφo, hφi.injOn⟩
  have hc₁ := hst.speed_over
  have hc₂ := hst.speed_under
  have hee₁ : e₁ * e₁ = 1 := by rw [← abs_mul_abs_self, he₁, one_mul]
  have hee₂ : e₂ * e₂ = 1 := by rw [← abs_mul_abs_self, he₂, one_mul]
  have hne₁ : e₁ ≠ 0 := fun h => by rw [h, mul_zero] at hee₁; exact zero_ne_one hee₁
  have hne₂ : e₂ ≠ 0 := fun h => by rw [h, mul_zero] at hee₂; exact zero_ne_one hee₂
  have hperc : ∀ i s, c i (s + 1) = c i s := fun i s => by rw [← hbc, ← hbc, hb.2.1]
  have hperk : ∀ i (k : ℤ) s, c i (s + k) = c i s := fun i k s => by
    rw [← hbc, ← hbc]
    exact apply_add_int_of_periodic (hb.2.1 i) k s 0
  -- the speeds are small
  have hs₁ : 8 * |c₁| < 1 := by
    refine eight_mul_abs_lt_one (t₀ := t₁) (hperc i₁) hc₁ fun x hx x' hx' hxx' => ?_
    rw [hst.strand_over x hx, hst.strand_over x' hx'] at hxx'
    exact (vec3_inj (hφ hxx')).1
  have hs₂ : 8 * |c₂| < 1 := by
    refine eight_mul_abs_lt_one (t₀ := t₂) (hperc i₂) hc₂ fun y hy y' hy' hyy' => ?_
    rw [hst.strand_under y hy, hst.strand_under y' hy'] at hyy'
    exact (vec3_inj (hφ hyy')).2.1
  -- the window coordinates
  have hco₁ : ∀ x : ℝ, |x| ≤ 4 → ∀ m : ℤ, coord t₁ c₁ (t₁ + c₁ * x + m) = x := by
    intro x hx m
    refine StripSurgery.coord_apply hc₁ t₁ ?_ m
    rw [abs_mul]
    nlinarith [abs_nonneg x, abs_nonneg c₁]
  have hco₂ : ∀ y : ℝ, |y| ≤ 4 → ∀ m : ℤ, coord t₂ c₂ (t₂ + c₂ * y + m) = y := by
    intro y hy m
    refine StripSurgery.coord_apply hc₂ t₂ ?_ m
    rw [abs_mul]
    nlinarith [abs_nonneg y, abs_nonneg c₂]
  -- the cores over the windows
  have hO : ∀ s, |coord t₁ c₁ s| ≤ 4 →
      c i₁ s = φ !₂[coord t₁ c₁ s, 0, hill (coord t₁ c₁ s)] := by
    intro s hs
    have h1 := StripSurgery.mul_coord hc₁ t₁ s
    have h2 := hperk i₁ (round (s - t₁)) (t₁ + c₁ * coord t₁ c₁ s)
    rw [h1] at h2
    rw [h2]
    exact hst.strand_over _ (abs_le.1 hs)
  have hU : ∀ s, |coord t₂ c₂ s| ≤ 4 →
      c i₂ s = φ !₂[0, coord t₂ c₂ s, -hill (coord t₂ c₂ s)] := by
    intro s hs
    have h1 := StripSurgery.mul_coord hc₂ t₂ s
    have h2 := hperk i₂ (round (s - t₂)) (t₂ + c₂ * coord t₂ c₂ s)
    rw [h1] at h2
    rw [h2]
    exact hst.strand_under _ (abs_le.1 hs)
  -- the two windows are disjoint
  have hdisj : i₁ = i₂ → ∀ s, |coord t₁ c₁ s| ≤ 4 → |coord t₂ c₂ s| ≤ 4 → False := by
    intro hi s h1 h2
    have h3 := hO s h1
    rw [hi, hU s h2] at h3
    exact over_ne_under hφi _ _ h3.symm
  -- the two wide strips
  have hvec : ∀ {f g h : ℝ × ℝ → ℝ}, ContDiff ℝ ∞ f → ContDiff ℝ ∞ g → ContDiff ℝ ∞ h →
      ContDiff ℝ ∞ fun q => (!₂[f q, g q, h q] : EuclideanSpace ℝ (Fin 3)) := by
    intro f g h hf hg hh
    rw [contDiff_piLp]
    intro i
    fin_cases i <;> simpa
  obtain ⟨hg₁s, hg₁d⟩ := strip_facts hφs hφi hφo
    (S := fun q : ℝ × ℝ => (!₂[q.1, e₁ * q.2, hill q.1] : EuclideanSpace ℝ (Fin 3)))
    (hvec contDiff_fst (contDiff_const.mul contDiff_snd) (contDiff_hill.comp contDiff_fst))
    ((EuclideanSpace.proj (0 : Fin 3)).prod (e₁ • EuclideanSpace.proj (1 : Fin 3)))
    (fun q => Prod.ext (by simp) (by simp [← mul_assoc, hee₁]))
  obtain ⟨hg₂s, hg₂d⟩ := strip_facts hφs hφi hφo
    (S := fun q : ℝ × ℝ => (!₂[e₂ * q.2, q.1, -hill q.1] : EuclideanSpace ℝ (Fin 3)))
    (hvec (contDiff_const.mul contDiff_snd) contDiff_fst (contDiff_hill.comp contDiff_fst).neg)
    ((EuclideanSpace.proj (1 : Fin 3)).prod (e₂ • EuclideanSpace.proj (0 : Fin 3)))
    (fun q => Prod.ext (by simp) (by simp [← mul_assoc, hee₂]))
  -- the upper band is widened
  have hform₁ : ∀ x ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
      b i₁ (t₁ + c₁ * x, t) = φ !₂[x, e₁ * (κ₁ * t), hill x] := fun x hx t ht => by
    rw [hover x hx t ht, mul_assoc]
  have hginj₁ : InjOn (fun q : ℝ × ℝ => φ !₂[q.1, e₁ * q.2, hill q.1])
      (Icc (-(7 / 2) : ℝ) (7 / 2) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) := by
    intro q _ q' _ h
    obtain ⟨h1, h2, -⟩ := vec3_inj (hφ h)
    exact Prod.ext h1 (mul_left_cancel₀ hne₁ h2)
  have hsep₁ : ∀ q ∈ Icc (-(13 / 4) : ℝ) (13 / 4) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i s t,
      |t| ≤ 1 → b i (s, t) = φ !₂[q.1, e₁ * q.2, hill q.1] →
      i = i₁ ∧ |coord t₁ c₁ s| ≤ 7 / 2 := by
    intro q hq i s t ht h
    have hq1 : |q.1| ≤ 13 / 4 := abs_le.2 hq.1
    have hq2 : |q.2| ≤ 1 / 4 := abs_le.2 hq.2
    have hq2' : |e₁ * q.2| ≤ 13 / 4 := by
      rw [abs_mul, he₁, one_mul]
      linarith
    rcases htube i s t ht _ (abs_vec3_le hq1 hq2' (by
        rw [abs_of_nonneg (hill_nonneg _)]
        exact (hill_le_one _).trans (by norm_num))) h with
      ⟨hi, x, hx, m, hs⟩ | ⟨hi, y, hy, m, hs⟩
    · have hx' : |x| ≤ 7 / 2 := abs_le.2 ⟨hx.1.le, hx.2.le⟩
      refine ⟨hi, ?_⟩
      rw [hs, hco₁ x (hx'.trans (by norm_num)) m]
      exact hx'
    · exfalso
      have h1 : b i (s, t) = φ !₂[e₂ * κ₂ * t, y, -hill y] := by
        rw [hi, hs, apply_add_int_of_periodic (hb.2.1 i₂) m]
        exact hunder y ⟨hy.1.le, hy.2.le⟩ t
          ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
      rw [h1] at h
      obtain ⟨h2, -, h3⟩ := vec3_inj (hφ h)
      have h4 : |q.1| < 1 := by
        rw [← h2, abs_mul, abs_mul, he₂, one_mul, abs_of_pos hκ₂]
        nlinarith [abs_nonneg t]
      linarith [hill_pos_iff.2 h4, hill_nonneg y]
  obtain ⟨b₁, L₁, hb₁, hL₁, hiso₁, hcore₁, hin₁, hoff₁, halt₁⟩ :=
    exists_bandIsotopic_widen hb i₁ hc₁ hg₁s (κ := κ₁) (K := 1 / 4) (r₀ := 3) (r₁ := 13 / 4)
      (r₂ := 7 / 2) hκ₁ hκ₁' (by norm_num) (by norm_num) (by linarith) hform₁ hginj₁
      (fun q _ => hg₁d q) (fun q _ => StripSurgery.isInteriorPoint_of_isOrientedBall hball _) hsep₁ hL
  -- the lower band is widened
  have hform₂ : ∀ y ∈ Icc (-(7 / 2) : ℝ) (7 / 2), ∀ t ∈ Icc (-2 : ℝ) 2,
      b₁ i₂ (t₂ + c₂ * y, t) = φ !₂[e₂ * (κ₂ * t), y, -hill y] := by
    intro y hy t ht
    have hy' : |y| ≤ 7 / 2 := abs_le.2 hy
    have h2 := hco₂ y (hy'.trans (by norm_num)) 0
    rw [Int.cast_zero, add_zero] at h2
    rw [hoff₁ i₂ (t₂ + c₂ * y) t, hunder y hy t ht, mul_assoc]
    rintro ⟨hi, h1, -⟩
    exact hdisj hi.symm (t₂ + c₂ * y) (h1.trans (by norm_num))
      (by rw [h2]; exact hy'.trans (by norm_num))
  have hginj₂ : InjOn (fun q : ℝ × ℝ => φ !₂[e₂ * q.2, q.1, -hill q.1])
      (Icc (-(7 / 2) : ℝ) (7 / 2) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4)) := by
    intro q _ q' _ h
    obtain ⟨h1, h2, -⟩ := vec3_inj (hφ h)
    exact Prod.ext h2 (mul_left_cancel₀ hne₂ h1)
  have hsep₂ : ∀ q ∈ Icc (-(13 / 4) : ℝ) (13 / 4) ×ˢ Icc (-(1 / 4) : ℝ) (1 / 4), ∀ i s t,
      |t| ≤ 1 → b₁ i (s, t) = φ !₂[e₂ * q.2, q.1, -hill q.1] →
      i = i₂ ∧ |coord t₂ c₂ s| ≤ 7 / 2 := by
    intro q hq i s t ht h
    have hq1 : |q.1| ≤ 13 / 4 := abs_le.2 hq.1
    have hq2 : |q.2| ≤ 1 / 4 := abs_le.2 hq.2
    have hq2' : |e₂ * q.2| ≤ 1 / 4 := by
      rw [abs_mul, he₂, one_mul]
      exact hq2
    rcases halt₁ i s t ht with h1 | ⟨hi, q', hq', h1⟩
    · rw [h1] at h
      rcases htube i s t ht _ (abs_vec3_le (hq2'.trans (by norm_num)) hq1 (by
          rw [abs_neg, abs_of_nonneg (hill_nonneg _)]
          exact (hill_le_one _).trans (by norm_num))) h with
        ⟨hi, x, hx, m, hs⟩ | ⟨hi, y, hy, m, hs⟩
      · exfalso
        have h2 : b i (s, t) = φ !₂[x, e₁ * κ₁ * t, hill x] := by
          rw [hi, hs, apply_add_int_of_periodic (hb.2.1 i₁) m]
          exact hover x ⟨hx.1.le, hx.2.le⟩ t
            ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
        rw [h2] at h
        obtain ⟨h3, -, h4⟩ := vec3_inj (hφ h)
        have h5 : |x| < 1 := by
          rw [h3]
          linarith
        linarith [hill_pos_iff.2 h5, hill_nonneg q.1]
      · have hy' : |y| ≤ 7 / 2 := abs_le.2 ⟨hy.1.le, hy.2.le⟩
        refine ⟨hi, ?_⟩
        rw [hs, hco₂ y (hy'.trans (by norm_num)) m]
        exact hy'
    · exfalso
      have h1' : φ !₂[q'.1, e₁ * q'.2, hill q'.1] = b₁ i (s, t) := h1
      rw [← h1'] at h
      obtain ⟨h3, -, h4⟩ := vec3_inj (hφ h)
      have h5 : |q'.1| < 1 := by
        rw [h3]
        linarith
      linarith [hill_pos_iff.2 h5, hill_nonneg q.1]
  obtain ⟨b₂, L₂, hb₂, hL₂, hiso₂, hcore₂, hin₂, hoff₂, halt₂⟩ :=
    exists_bandIsotopic_widen hb₁ i₂ hc₂ hg₂s (κ := κ₂) (K := 1 / 4) (r₀ := 3) (r₁ := 13 / 4)
      (r₂ := 7 / 2) hκ₂ hκ₂' (by norm_num) (by norm_num) (by linarith) hform₂ hginj₂
      (fun q _ => hg₂d q) (fun q _ => StripSurgery.isInteriorPoint_of_isOrientedBall hball _) hsep₂ hL₁
  -- the two strips of the final family
  have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₂ i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)) := by
    intro x hx s hs
    have hx' : |x| ≤ 3 := abs_le.2 hx
    have hes : e₁ * s ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hs
    have h2 := hco₁ x (hx'.trans (by norm_num)) 0
    rw [Int.cast_zero, add_zero] at h2
    have h3 : e₁ * (1 / 4 * (e₁ * s)) = s / 4 := by linear_combination (s / 4) * hee₁
    rw [hoff₂ i₁ (t₁ + c₁ * x) (e₁ * s), hin₁ x hx (e₁ * s) hes, h3, overStrip]
    rintro ⟨hi, h1, -⟩
    exact hdisj hi (t₁ + c₁ * x) (by rw [h2]; exact hx'.trans (by norm_num))
      (h1.trans (by norm_num))
  have hunder' : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b₂ i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)) := by
    intro y hy s hs
    have hes : e₂ * s ∈ Icc (-1 : ℝ) 1 := by
      refine abs_le.1 ?_
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hs
    have h3 : e₂ * (1 / 4 * (e₂ * s)) = s / 4 := by linear_combination (s / 4) * hee₂
    rw [hin₂ y hy (e₂ * s) hes, h3, underStrip]
  -- the bands in the image of the standard ball
  have hset : bandSet b₂ ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
    apply Subset.antisymm
    · rintro z ⟨⟨i, s, t, ht, rfl⟩, q, hq, hqz⟩
      refine ⟨q, ⟨?_, hq⟩, hqz⟩
      rcases halt₂ i s t ht with h1 | ⟨-, q', hq', h1⟩
      · rcases halt₁ i s t ht with h2 | ⟨-, q', hq', h2⟩
        · have h3 : b i (s, t) = φ q := h2.symm.trans (h1.symm.trans hqz.symm)
          rcases htube i s t ht q (fun k => (hq k).trans (by norm_num)) h3 with
            ⟨hi, x, hx, m, hs⟩ | ⟨hi, y, hy, m, hs⟩
          · have h4 : b i (s, t) = φ !₂[x, e₁ * κ₁ * t, hill x] := by
              rw [hi, hs, apply_add_int_of_periodic (hb.2.1 i₁) m]
              exact hover x ⟨hx.1.le, hx.2.le⟩ t
                ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
            have h5 : q = !₂[x, e₁ * κ₁ * t, hill x] := hφ (h3.symm.trans h4)
            rw [h5]
            refine Or.inl ⟨?_, by simp⟩
            have h6 : |e₁ * κ₁ * t| ≤ 1 / 4 := by
              rw [abs_mul, abs_mul, he₁, one_mul, abs_of_pos hκ₁]
              nlinarith [abs_nonneg t]
            simpa using h6
          · have h4 : b i (s, t) = φ !₂[e₂ * κ₂ * t, y, -hill y] := by
              rw [hi, hs, apply_add_int_of_periodic (hb.2.1 i₂) m]
              exact hunder y ⟨hy.1.le, hy.2.le⟩ t
                ⟨by linarith [(abs_le.1 ht).1], by linarith [(abs_le.1 ht).2]⟩
            have h5 : q = !₂[e₂ * κ₂ * t, y, -hill y] := hφ (h3.symm.trans h4)
            rw [h5]
            refine Or.inr ⟨?_, by simp⟩
            have h6 : |e₂ * κ₂ * t| ≤ 1 / 4 := by
              rw [abs_mul, abs_mul, he₂, one_mul, abs_of_pos hκ₂]
              nlinarith [abs_nonneg t]
            simpa using h6
        · have h3 : q = !₂[q'.1, e₁ * q'.2, hill q'.1] :=
            hφ (hqz.trans (h1.trans h2.symm))
          rw [h3]
          refine Or.inl ⟨?_, by simp⟩
          have h6 : |e₁ * q'.2| ≤ 1 / 4 := by
            rw [abs_mul, he₁, one_mul]
            exact abs_le.2 hq'.2
          simpa using h6
      · have h3 : q = !₂[e₂ * q'.2, q'.1, -hill q'.1] := hφ (hqz.trans h1.symm)
        rw [h3]
        refine Or.inr ⟨?_, by simp⟩
        have h6 : |e₂ * q'.2| ≤ 1 / 4 := by
          rw [abs_mul, he₂, one_mul]
          exact abs_le.2 hq'.2
        simpa using h6
    · rintro z ⟨q, ⟨hq | hq, hqb⟩, rfl⟩
      · have h1 : |e₁ * (4 * q 1)| ≤ 1 := by
          rw [abs_mul, he₁, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hq.1]
        have h2 : |4 * q 1| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hq.1]
        refine ⟨⟨i₁, t₁ + c₁ * q 0, e₁ * (4 * q 1), h1, ?_⟩, q, hqb, rfl⟩
        rw [hover' (q 0) (abs_le.1 (hqb 0)) (4 * q 1) (abs_le.1 h2)]
        congr 1
        ext k
        fin_cases k <;> simp [overStrip, hq.2]
      · have h1 : |e₂ * (4 * q 0)| ≤ 1 := by
          rw [abs_mul, he₂, one_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hq.1]
        have h2 : |4 * q 0| ≤ 1 := by
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
          linarith [hq.1]
        refine ⟨⟨i₂, t₂ + c₂ * q 1, e₂ * (4 * q 0), h1, ?_⟩, q, hqb, rfl⟩
        rw [hunder' (q 1) (abs_le.1 (hqb 1)) (4 * q 0) (abs_le.1 h2)]
        congr 1
        ext k
        fin_cases k <;> simp [underStrip, hq.2]
  refine ⟨b₂, L₂, hb₂, hL₂, Relation.EqvGen.trans _ _ _ hiso₁.isotopic hiso₂.isotopic,
    fun i s => ?_, hover', hunder', hset⟩
  rw [hcore₂, hcore₁, hbc]
/-- **Every band on standard cores is isotopic to a standard band.**  Let the core system `c` be
standard at a crossing in the chart `φ`.  For every family of bands `b` with cores `c` and all
signs `e₁`, `e₂` there is a family of bands `b'` with the same cores, sweeping out an isotopic
framed link, which in the image of the standard ball is the standard crossing: the upper and the
lower band of the standard crossing are lengthwise pieces of `b' i₁` and `b' i₂`, with the
transverse signs `e₁` and `e₂`. -/
theorem IsCrossing.exists_band [T2Space M]
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Function.Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ)
    (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {e₁ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1) {L : FramedLink I M}
    (hL : (L : Set M) = bandSet b) :
    ∃ (b' : Fin n → ℝ × ℝ → M) (L' : FramedLink I M), IsBandFamily I b' ∧
      (L' : Set M) = bandSet b' ∧ L.IsotopicB L' ∧ (∀ i s, b' i (s, 0) = c i s) ∧
      (∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s))) ∧
      (∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' i₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s))) ∧
      bandSet b' ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall) := by
  obtain ⟨b₂, L₂, κ₁, κ₂, hb₂, hL₂, hiso, hbc₂, hκ₁, hκ₁', hκ₂, hκ₂', hover, hunder, htube⟩ :=
    hst.exists_thin_band hφs hφi hφo hb hbc he₁ he₂ hL
  obtain ⟨b', L', hb', hL', hiso', h⟩ :=
    hst.exists_band_of_thin hφs hφi hφo hb₂ hbc₂ he₁ he₂ hκ₁ hκ₁' hκ₂ hκ₂' hover hunder htube hL₂
  exact ⟨b', L', hb', hL', Relation.EqvGen.trans _ _ _ hiso hiso', h⟩

/-- **The skein relation at a standard crossing of cores.**  Let the core system `c` be standard
at a crossing in the chart `φ`.  Every framed link `L` with cores `c` is, in the skein module, the
combination `A [L₀] + A⁻¹ [L₁]` of two framed links; the points of the cores of `L₀` and `L₁` are
the points of `c` outside the image of the standard ball together with the arcs of the two
smoothings of the crossing, so they do not depend on the framed link. -/
theorem IsCrossing.exists_smoothings [T2Space M]
    (hφs : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ φ) (hφi : Function.Injective φ)
    (hφo : (Manifold.Orientation.euclidean 3).Preserves o φ) (R : Type*) [CommRing R] (A : Rˣ)
    (hst : IsCrossing c φ i₁ i₂ t₁ c₁ t₂ c₂)
    {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (hbc : ∀ i s, b i (s, 0) = c i s)
    {L : FramedLink I M} (hL : (L : Set M) = bandSet b) :
    ∃ (n₀ : ℕ) (b₀ : Fin n₀ → ℝ × ℝ → M) (n₁ : ℕ) (b₁ : Fin n₁ → ℝ × ℝ → M)
      (L₀ L₁ : FramedLink I M), IsBandFamily I b₀ ∧ IsBandFamily I b₁ ∧
      (L₀ : Set M) = bandSet b₀ ∧ (L₁ : Set M) = bandSet b₁ ∧
      (∀ x, (∃ i s, b₀ i (s, 0) = x) ↔
        ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall)) ∧
      (∀ x, (∃ i s, b₁ i (s, 0) = x) ↔
        ((∃ i s, c i s = x) ∧ x ∉ φ '' standardBall) ∨ x ∈ φ '' (inftyArcs ∩ standardBall)) ∧
      SkeinModule.mk o R A L = (A : R) • SkeinModule.mk o R A L₀ +
        ((A⁻¹ : Rˣ) : R) • SkeinModule.mk o R A L₁ := by
  have hball : IsOrientedBall o φ := ⟨hφs, hφo, hφi.injOn⟩
  have : FiniteDimensional ℝ E := by
    obtain ⟨B, -, -⟩ := hφo 0
    have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
    exact B'.finiteDimensional
  -- the signs: the same side up at a self-crossing
  obtain ⟨e₂, he₂, hside⟩ : ∃ e₂ : ℝ, |e₂| = 1 ∧ c₁ * 1 * (c₂ * e₂) < 0 := by
    rcases lt_or_gt_of_ne (mul_ne_zero hst.speed_over hst.speed_under) with h | h
    · exact ⟨1, abs_one, by simpa using h⟩
    · exact ⟨-1, by simp, by simp only [mul_one, mul_neg]; linarith⟩
  obtain ⟨b', L', hb', hL', hiso, hbc', hover, hunder, hinter⟩ :=
    hst.exists_band hφs hφi hφo hb hbc abs_one he₂ hL
  have hcore' : ∀ x, (∃ i s, b' i (s, 0) = x) ↔ ∃ i s, c i s = x := fun x =>
    ⟨fun ⟨i, s, h⟩ => ⟨i, s, (hbc' i s).symm.trans h⟩, fun ⟨i, s, h⟩ => ⟨i, s, (hbc' i s).trans h⟩⟩
  have hder : ∀ q ∈ standardBall,
      Function.Injective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ q) := fun q _ =>
    (StripSurgery.bijective_mfderiv_of_isOrientedBall hball q).1
  obtain ⟨n₀, b₀, hb₀, hset₀, hcore₀, -⟩ := exists_bands_of_smoothing hb' hφs
    hφi.injOn hder (fun q _ => StripSurgery.isInteriorPoint_of_isOrientedBall hball q) hst.speed_over
    hst.speed_under abs_one he₂ hover hunder hinter (fun _ => hside) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨n₁, b₁, hb₁, hset₁, hcore₁, -⟩ := exists_bands_of_smoothing hb' hφs
    hφi.injOn hder (fun q _ => StripSurgery.isInteriorPoint_of_isOrientedBall hball q) hst.speed_over
    hst.speed_under abs_one he₂ hover hunder hinter (fun _ => hside) (Or.inr ⟨rfl, rfl⟩)
  refine ⟨n₀, b₀, n₁, b₁, ⟨bandSet b₀, n₀, b₀, hb₀, rfl⟩, ⟨bandSet b₁, n₁, b₁, hb₁, rfl⟩, hb₀,
    hb₁, rfl, rfl, fun x => ?_, fun x => ?_, ?_⟩
  · rw [hcore₀ x, hcore' x]
  · rw [hcore₁ x, hcore' x]
  · rw [SkeinModule.mk_eq_of_isotopic o R A hiso]
    exact SkeinModule.mk_skeinTriple o R A (isSkeinTriple_of_smoothings hball hb'
      ⟨i₁, t₁, c₁, 1, hst.speed_over, abs_one, hover⟩
      ⟨i₂, t₂, c₂, e₂, hst.speed_under, he₂, hunder⟩ hinter hL' hset₀ hset₁)

end Standard

end Skein.Homotopy
