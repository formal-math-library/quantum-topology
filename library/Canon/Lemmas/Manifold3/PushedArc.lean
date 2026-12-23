/-
Heegaard diagrams compatible with a knot, with one pair of basepoints, from pushed arcs.
-/
import Canon.Lemmas.Manifold3.PointedHeegaardDiagram
import Canon.Manifold3.HeegaardDiagram
import Canon.Manifold3.KnotDiagram
import Mathlib.Analysis.Real.Sqrt

/-!
# Knot diagrams with one pair of basepoints, from pushed arcs

A Heegaard diagram with one basepoint of each kind is compatible with a knot when the knot
consists of two arcs, one in each handlebody, each obtained from an arc of the Heegaard surface
between the two basepoints by pushing its interior into the handlebody.  Here a pushed arc is
given by an embedded half disc, the track of the push (`Manifold3.IsPushedArc`), and the main
result turns this description into `Manifold3.IsKnotDiagram` with `k = 1`.

The disc that `Manifold3.IsKnotDiagram` asks for is the half disc, reparametrised by the map
`Manifold3.foldDisc` of the closed unit disc onto its closed upper half, which sends the upper
half of the unit circle to the diameter and the lower half to the upper half of the circle.

## Main results

* `Manifold3.IsPushedArc.exists_disc`: the half disc of a pushed arc, as an embedded disc.
* `Manifold3.isKnotDiagram_one_of_isPushedArc`: a Heegaard diagram with two basepoints joined by
  two pushed arcs of a knot is compatible with the knot.
-/

open Set Topology

namespace Manifold3

/-! ### Folding the disc onto its upper half -/

/-- The map of the plane that keeps the real part `x` of a point and sends the chord of the unit
disc over `x`, from its upper end to its lower end, affinely onto the upper half of this chord,
from the real axis upwards.  It maps the closed unit disc bijectively onto its closed upper half,
the upper half of the unit circle onto the diameter and the lower half of the unit circle onto
the upper half. -/
noncomputable def foldDisc (x : ℂ) : ℂ :=
  (x.re : ℂ) + (((√(1 - x.re ^ 2) - x.im) / 2 : ℝ) : ℂ) * Complex.I

@[simp]
theorem foldDisc_re (x : ℂ) : (foldDisc x).re = x.re := by
  simp [foldDisc]

@[simp]
theorem foldDisc_im (x : ℂ) : (foldDisc x).im = (√(1 - x.re ^ 2) - x.im) / 2 := by
  simp [foldDisc]

/-- The folding map is continuous. -/
theorem continuous_foldDisc : Continuous foldDisc := by
  unfold foldDisc
  fun_prop

/-- The folding map is injective. -/
theorem injective_foldDisc : Function.Injective foldDisc := by
  intro x y h
  have hre : x.re = y.re := by simpa using congrArg Complex.re h
  have him := congrArg Complex.im h
  rw [foldDisc_im, foldDisc_im, hre] at him
  exact Complex.ext hre (by linarith)

/-- The norm of a complex number is at most one when the squares of its two parts add up to at
most one. -/
theorem norm_le_one_iff_sq (u : ℂ) : ‖u‖ ≤ 1 ↔ u.re ^ 2 + u.im ^ 2 ≤ 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_le_iff]
  constructor
  · rintro ⟨-, h⟩
    linarith
  · intro h
    exact ⟨zero_le_one, by linarith⟩

/-- The norm of a complex number is one when the squares of its two parts add up to one. -/
theorem norm_eq_one_iff_sq (u : ℂ) : ‖u‖ = 1 ↔ u.re ^ 2 + u.im ^ 2 = 1 := by
  rw [Complex.norm_eq_sqrt_sq_add_sq, Real.sqrt_eq_one]

/-- Over a point of the closed unit disc, half the length of the chord squares to one minus the
square of the real part. -/
theorem sq_sqrt_one_sub {x : ℂ} (hx : ‖x‖ ≤ 1) : √(1 - x.re ^ 2) ^ 2 = 1 - x.re ^ 2 :=
  Real.sq_sqrt (by nlinarith [(norm_le_one_iff_sq x).1 hx, sq_nonneg x.im])

/-- A point of the closed unit disc lies on the chord over its real part. -/
theorem abs_im_le_sqrt {x : ℂ} (hx : ‖x‖ ≤ 1) : |x.im| ≤ √(1 - x.re ^ 2) :=
  Real.abs_le_sqrt (by linarith [(norm_le_one_iff_sq x).1 hx])

/-- The folding map sends the closed unit disc into its closed upper half. -/
theorem foldDisc_mem {x : ℂ} (hx : ‖x‖ ≤ 1) : ‖foldDisc x‖ ≤ 1 ∧ 0 ≤ (foldDisc x).im := by
  have h1 := sq_sqrt_one_sub hx
  have h2 := abs_le.1 (abs_im_le_sqrt hx)
  have h3 := Real.sqrt_nonneg (1 - x.re ^ 2)
  rw [norm_le_one_iff_sq, foldDisc_re, foldDisc_im]
  constructor
  · nlinarith
  · linarith

/-- The folding map sends exactly the upper half of the unit circle to the real axis. -/
theorem foldDisc_im_eq_zero_iff {x : ℂ} (hx : ‖x‖ ≤ 1) :
    (foldDisc x).im = 0 ↔ ‖x‖ = 1 ∧ 0 ≤ x.im := by
  have h1 := sq_sqrt_one_sub hx
  have h3 := Real.sqrt_nonneg (1 - x.re ^ 2)
  rw [foldDisc_im, norm_eq_one_iff_sq]
  constructor
  · intro h
    have h4 : x.im = √(1 - x.re ^ 2) := by linarith
    exact ⟨by rw [h4, h1]; ring, by rw [h4]; exact h3⟩
  · rintro ⟨h, him⟩
    have h4 : 1 - x.re ^ 2 = x.im ^ 2 := by linarith
    rw [h4, Real.sqrt_sq him]
    ring

/-- The folding map sends exactly the lower half of the unit circle to the unit circle. -/
theorem norm_foldDisc_eq_one_iff {x : ℂ} (hx : ‖x‖ ≤ 1) :
    ‖foldDisc x‖ = 1 ↔ ‖x‖ = 1 ∧ x.im ≤ 0 := by
  have h1 := sq_sqrt_one_sub hx
  have h2 := abs_le.1 (abs_im_le_sqrt hx)
  have h3 := Real.sqrt_nonneg (1 - x.re ^ 2)
  rw [norm_eq_one_iff_sq, norm_eq_one_iff_sq, foldDisc_re, foldDisc_im]
  constructor
  · intro h
    have h4 : (√(1 - x.re ^ 2) + x.im) * (3 * √(1 - x.re ^ 2) - x.im) = 0 := by nlinarith
    rcases mul_eq_zero.1 h4 with h5 | h5
    · have h6 : x.im = -√(1 - x.re ^ 2) := by linarith
      exact ⟨by rw [h6]; nlinarith, by rw [h6]; linarith⟩
    · have h6 : √(1 - x.re ^ 2) = 0 := by linarith
      have h7 : x.im = 0 := by linarith
      exact ⟨by rw [h7]; nlinarith, h7.le⟩
  · rintro ⟨h, him⟩
    have h4 : 1 - x.re ^ 2 = (-x.im) ^ 2 := by linarith
    rw [h4, Real.sqrt_sq (by linarith)]
    nlinarith

/-- The folding map sends the mirror image of a point of the upper half of the unit circle to
this point. -/
theorem foldDisc_conj {v : ℂ} (hv : ‖v‖ = 1) (him : 0 ≤ v.im) :
    foldDisc ((starRingEnd ℂ) v) = v := by
  have h := (norm_eq_one_iff_sq v).1 hv
  have h4 : 1 - v.re ^ 2 = v.im ^ 2 := by linarith
  refine Complex.ext (by simp) ?_
  rw [foldDisc_im, Complex.conj_re, Complex.conj_im, h4, Real.sqrt_sq him]
  ring

/-! ### Pushed arcs -/

section PushedArc

variable {M : Type*} [TopologicalSpace M] {H H' C : Set M} {a b : M} {k : Set M}

/-- The arc `k` of the handlebody `H` is an arc of the surface `H ∩ H'` from `a` to `b` that
misses the set `C`, with its interior pushed into `H`: there is an embedded half disc in `H`,
the image of the closed upper half of the unit disc under a continuous injective map `F`,
whose straight side runs from `F (-1) = a` to `F 1 = b` and misses `C`, whose round side is
`k`, and which meets the other handlebody `H'` exactly along its straight side. -/
def IsPushedArc (H H' C : Set M) (a b : M) (k : Set M) : Prop :=
  ∃ F : ℂ → M, ContinuousOn F {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im} ∧
    InjOn F {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im} ∧ F '' {u | ‖u‖ ≤ 1 ∧ 0 ≤ u.im} ⊆ H ∧
    (∀ u ∈ {u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.im}, F u ∈ H' ↔ u.im = 0) ∧ F (-1) = a ∧ F 1 = b ∧
    F '' {u | ‖u‖ = 1 ∧ 0 ≤ u.im} = k ∧
    ∀ u ∈ {u : ℂ | ‖u‖ ≤ 1 ∧ 0 ≤ u.im}, u.im = 0 → F u ∉ C

/-- A point of the unit circle with imaginary part zero is `-1` or `1`. -/
theorem eq_or_eq_of_norm_eq_one_of_im_eq_zero {u : ℂ} (h1 : ‖u‖ = 1) (h2 : u.im = 0) :
    u = -1 ∨ u = 1 := by
  have hre : (u.re - 1) * (u.re + 1) = 0 := by
    have := (norm_eq_one_iff_sq u).1 h1
    rw [h2] at this
    nlinarith
  rcases mul_eq_zero.1 hre with h | h
  · exact Or.inr (Complex.ext (by simpa using sub_eq_zero.1 h) (by simpa using h2))
  · exact Or.inl (Complex.ext (by simpa using eq_neg_of_add_eq_zero_left h) (by simpa using h2))

/-- The two ends of a pushed arc lie on it. -/
theorem IsPushedArc.mem (h : IsPushedArc H H' C a b k) : a ∈ k ∧ b ∈ k := by
  obtain ⟨F, -, -, -, -, rfl, rfl, rfl, -⟩ := h
  exact ⟨mem_image_of_mem F (by simp), mem_image_of_mem F (by simp)⟩

/-- A pushed arc lies in its handlebody. -/
theorem IsPushedArc.subset (h : IsPushedArc H H' C a b k) : k ⊆ H := by
  obtain ⟨F, -, -, hH, -, -, -, rfl, -⟩ := h
  rintro _ ⟨u, ⟨hu1, hu2⟩, rfl⟩
  exact hH (mem_image_of_mem F ⟨hu1.le, hu2⟩)

/-- A pushed arc meets the other handlebody exactly in its two ends: its interior is pushed
off the surface. -/
theorem IsPushedArc.inter_eq (h : IsPushedArc H H' C a b k) : k ∩ H' = {a, b} := by
  have hab := h.mem
  obtain ⟨F, -, -, -, hH', rfl, rfl, rfl, -⟩ := h
  ext y
  constructor
  · rintro ⟨⟨u, ⟨hu1, hu2⟩, rfl⟩, hy⟩
    rcases eq_or_eq_of_norm_eq_one_of_im_eq_zero hu1 ((hH' u ⟨hu1.le, hu2⟩).1 hy) with
      rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · rintro (rfl | rfl)
    · exact ⟨hab.1, (hH' (-1) (by simp)).2 (by simp)⟩
    · exact ⟨hab.2, (hH' 1 (by simp)).2 (by simp)⟩

/-- **The half disc of a pushed arc, as an embedded disc.**  The half disc of an arc `k` pushed
into `H` is the image of an embedding of the closed unit disc, which lies in `H` off the set
`C`, provided `C` lies in the other handlebody; the disc meets the other handlebody exactly
along the upper half of its boundary circle and it meets `k` exactly along the lower half,
which covers `k`. -/
theorem IsPushedArc.exists_disc [T2Space M] (h : IsPushedArc H H' C a b k) (hC : C ⊆ H') :
    ∃ D : Metric.closedBall (0 : ℂ) 1 → M, IsEmbedding D ∧ range D ⊆ H \ C ∧
      (∀ x : Metric.closedBall (0 : ℂ) 1, D x ∈ H' ↔ ‖(x : ℂ)‖ = 1 ∧ 0 ≤ (x : ℂ).im) ∧
      (∀ x : Metric.closedBall (0 : ℂ) 1, D x ∈ k ↔ ‖(x : ℂ)‖ = 1 ∧ (x : ℂ).im ≤ 0) ∧
      k ⊆ range D := by
  obtain ⟨F, hF, hinj, hH, hH', -, -, rfl, hFC⟩ := h
  have hx : ∀ x : Metric.closedBall (0 : ℂ) 1, ‖(x : ℂ)‖ ≤ 1 := fun x =>
    mem_closedBall_zero_iff.1 x.2
  have hc : Continuous fun x : Metric.closedBall (0 : ℂ) 1 => F (foldDisc x) :=
    hF.comp_continuous (continuous_foldDisc.comp continuous_subtype_val)
      fun x => foldDisc_mem (hx x)
  refine ⟨fun x => F (foldDisc x), ?_, ?_, ?_, ?_, ?_⟩
  · refine (hc.isClosedEmbedding fun x y hxy => Subtype.ext ?_).isEmbedding
    exact injective_foldDisc (hinj (foldDisc_mem (hx x)) (foldDisc_mem (hx y)) hxy)
  · rintro _ ⟨x, rfl⟩
    refine ⟨hH (mem_image_of_mem F (foldDisc_mem (hx x))), fun hmem => ?_⟩
    exact hFC _ (foldDisc_mem (hx x)) ((hH' _ (foldDisc_mem (hx x))).1 (hC hmem)) hmem
  · intro x
    rw [hH' _ (foldDisc_mem (hx x)), foldDisc_im_eq_zero_iff (hx x)]
  · intro x
    rw [← norm_foldDisc_eq_one_iff (hx x)]
    constructor
    · rintro ⟨v, hv, hvx⟩
      rw [← hinj ⟨hv.1.le, hv.2⟩ (foldDisc_mem (hx x)) hvx]
      exact hv.1
    · intro h1
      exact ⟨foldDisc x, ⟨h1, (foldDisc_mem (hx x)).2⟩, rfl⟩
  · rintro _ ⟨v, hv, rfl⟩
    refine ⟨⟨(starRingEnd ℂ) v, mem_closedBall_zero_iff.2 ?_⟩, ?_⟩
    · rw [RCLike.norm_conj, hv.1]
    · change F (foldDisc ((starRingEnd ℂ) v)) = F v
      rw [foldDisc_conj hv.1 hv.2]

end PushedArc

/-! ### Knot diagrams with one pair of basepoints -/

section KnotDiagram

variable {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M]
  {g : ℕ} {H₁ H₂ : Set M} {α β : Fin g → Circle → M} {w z : M} {K : Knot.Link I M 1}

omit [T2Space M] in
/-- The image of one period of a knot is the whole knot. -/
theorem image_Icc_union_eq_carrier (K : Knot.Link I M 1) {s t : ℝ} (hst : s ≤ t)
    (hts : t ≤ s + 2 * Real.pi) :
    K 0 '' Icc s t ∪ K 0 '' Icc t (s + 2 * Real.pi) = K.carrier := by
  rw [← image_union, Icc_union_Icc_eq_Icc hst hts]
  apply Subset.antisymm
  · rintro _ ⟨u, -, rfl⟩
    exact mem_iUnion.2 ⟨0, mem_range_self u⟩
  · intro y hy
    obtain ⟨i, u, rfl⟩ := mem_iUnion.1 hy
    obtain rfl : i = 0 := Subsingleton.elim _ _
    obtain ⟨v, hv, huv⟩ := (K.periodic 0).exists_mem_Ico (by positivity) u s
    exact ⟨v, ⟨hv.1, hv.2.le⟩, huv.symm⟩

omit [T2Space M] in
/-- Two parameters of a knot less than a period apart have different images. -/
theorem apply_ne_of_lt (K : Knot.Link I M 1) {r r' : ℝ} (h : r < r')
    (h' : r' < r + 2 * Real.pi) : K 0 r' ≠ K 0 r := by
  intro e
  obtain ⟨-, n, hn⟩ := K.injective e
  have hπ := Real.pi_pos
  have h1 : (0 : ℝ) < n := by nlinarith
  have h2 : (n : ℝ) < 1 := by nlinarith
  have h3 : (0 : ℤ) < n := by exact_mod_cast h1
  have h4 : n < (1 : ℤ) := by exact_mod_cast h2
  omega

/-- **A knot diagram with one pair of basepoints, from pushed arcs.**  Let `(α, β)` be a
Heegaard diagram on the splitting `(H₁, H₂)` whose lower and upper circles cross transversally,
and `w`, `z` two distinct points of the Heegaard surface off the circles.  If the knot `K` runs
from `z` to `w` along an arc of the surface off the lower circles with its interior pushed into
`H₁`, and back from `w` to `z` along an arc of the surface off the upper circles with its
interior pushed into `H₂`, then the diagram with the basepoints `w` and `z` is compatible with
`K`. -/
theorem isKnotDiagram_one_of_isPushedArc (hd : IsHeegaardDiagram g H₁ H₂ α β)
    (htr : ∀ p ∈ circleSet α ∩ circleSet β,
      ∃ c, IsCrossingChart (H₁ ∩ H₂) (circleSet α) (circleSet β) p c)
    (hw : w ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β))
    (hz : z ∈ (H₁ ∩ H₂) \ (circleSet α ∪ circleSet β)) (hwz : w ≠ z) {s t : ℝ} (hst : s < t)
    (hts : t < s + 2 * Real.pi) (hKs : K 0 s = z) (hKt : K 0 t = w)
    (h₁ : IsPushedArc H₁ H₂ (circleSet α) z w (K 0 '' Icc s t))
    (h₂ : IsPushedArc H₂ H₁ (circleSet β) w z (K 0 '' Icc t (s + 2 * Real.pi))) :
    IsKnotDiagram g 1 H₁ H₂ α β ![w] ![z] K := by
  have hπ := Real.pi_pos
  have hper : ∀ r, K 0 (r + 2 * Real.pi) = K 0 r := K.periodic 0
  have hcar := image_Icc_union_eq_carrier K hst.le hts.le
  -- the interiors of the two arcs lie off the surface
  have hF1 : ∀ r ∈ Ioo s t, K 0 r ∉ H₂ := by
    intro r hr hmem
    have h3 : K 0 r ∈ K 0 '' Icc s t ∩ H₂ := ⟨mem_image_of_mem _ ⟨hr.1.le, hr.2.le⟩, hmem⟩
    rw [h₁.inter_eq] at h3
    rcases h3 with h3 | h3
    · exact apply_ne_of_lt K hr.1 (by linarith [hr.2]) (h3.trans hKs.symm)
    · exact apply_ne_of_lt K hr.2 (by linarith [hr.1]) (hKt.trans h3.symm)
  have hF2 : ∀ r ∈ Ioo t (s + 2 * Real.pi), K 0 r ∉ H₁ := by
    intro r hr hmem
    have h3 : K 0 r ∈ K 0 '' Icc t (s + 2 * Real.pi) ∩ H₁ :=
      ⟨mem_image_of_mem _ ⟨hr.1.le, hr.2.le⟩, hmem⟩
    rw [h₂.inter_eq] at h3
    rcases h3 with h3 | h3
    · exact apply_ne_of_lt K hr.1 (by linarith [hr.2]) (h3.trans hKt.symm)
    · exact apply_ne_of_lt K hr.2 (by linarith [hr.1]) (((hper s).trans hKs).trans h3.symm)
  -- the parts of the knot in the two handlebodies are the two arcs
  have hk1 : K.carrier ∩ H₁ ⊆ K 0 '' Icc s t := by
    rintro y ⟨hy, hyH⟩
    rw [← hcar] at hy
    rcases hy with hy | hy
    · exact hy
    · have h3 : y ∈ K 0 '' Icc t (s + 2 * Real.pi) ∩ H₁ := ⟨hy, hyH⟩
      rw [h₂.inter_eq] at h3
      rcases h3 with rfl | rfl
      · exact h₁.mem.2
      · exact h₁.mem.1
  have hk2 : K.carrier ∩ H₂ ⊆ K 0 '' Icc t (s + 2 * Real.pi) := by
    rintro y ⟨hy, hyH⟩
    rw [← hcar] at hy
    rcases hy with hy | hy
    · have h3 : y ∈ K 0 '' Icc s t ∩ H₂ := ⟨hy, hyH⟩
      rw [h₁.inter_eq] at h3
      rcases h3 with rfl | rfl
      · exact h₂.mem.2
      · exact h₂.mem.1
    · exact hy
  have hsub1 : K 0 '' Icc s t ⊆ K.carrier := hcar ▸ subset_union_left
  have hsub2 : K 0 '' Icc t (s + 2 * Real.pi) ⊆ K.carrier := hcar ▸ subset_union_right
  have hrange : ∀ b : M, range ![b] = {b} := fun b => by
    ext y
    simp [eq_comm]
  refine ⟨⟨isPointedHeegaardDiagram_one_iff.2 ⟨hd, htr, hw⟩,
    isPointedHeegaardDiagram_one_iff.2 ⟨hd, htr, hz⟩⟩, fun i => ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨t, s, min (t - s) (s + 2 * Real.pi - t), lt_min (by linarith) (by linarith), ?_, ?_,
      fun u hu => ?_⟩
    · rw [Matrix.cons_val_fin_one, hKt]
    · rw [Matrix.cons_val_fin_one, hKs]
    · have hu1 : u < t - s := hu.2.trans_le (min_le_left _ _)
      have hu2 : u < s + 2 * Real.pi - t := hu.2.trans_le (min_le_right _ _)
      refine ⟨hF1 _ ⟨by linarith, by linarith [hu.1]⟩, hF2 _ ⟨by linarith [hu.1], by linarith⟩,
        ?_, hF1 _ ⟨by linarith [hu.1], by linarith⟩⟩
      rw [← hper (s - u)]
      exact hF2 _ ⟨by linarith, by linarith [hu.1]⟩
  · rw [hrange, hrange]
    exact disjoint_singleton.2 hwz
  · rw [hrange, hrange, ← hcar, union_inter_distrib_right]
    have e1 : K 0 '' Icc s t ∩ (H₁ ∩ H₂) = {z, w} := by
      rw [← h₁.inter_eq, inter_comm H₁, ← inter_assoc, inter_eq_left.2
        (inter_subset_left.trans h₁.subset)]
    have e2 : K 0 '' Icc t (s + 2 * Real.pi) ∩ (H₁ ∩ H₂) = {w, z} := by
      rw [← h₂.inter_eq, ← inter_assoc, inter_eq_left.2 (inter_subset_left.trans h₂.subset)]
    rw [e1, e2, pair_comm z w, union_self]
    rfl
  · obtain ⟨D, hD, hDH, hDH', hDk, hkD⟩ := h₁.exists_disc
      (iUnion_subset fun i => (hd.lower_subset i).trans inter_subset_right)
    refine ⟨fun _ => D, fun _ => ⟨hD, hDH⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => hDH', fun _ x => ?_, ?_⟩
    · rw [← hDk]
      exact ⟨fun h => hk1 ⟨h, (hDH (mem_range_self x)).1⟩, fun h => hsub1 h⟩
    · exact hk1.trans (hkD.trans (subset_iUnion (fun _ : Fin 1 => range D) 0))
  · obtain ⟨D, hD, hDH, hDH', hDk, hkD⟩ := h₂.exists_disc
      (iUnion_subset fun j => (hd.upper_subset j).trans inter_subset_left)
    refine ⟨fun _ => D, fun _ => ⟨hD, hDH⟩, fun i j hij => absurd (Subsingleton.elim i j) hij,
      fun _ => hDH', fun _ x => ?_, ?_⟩
    · rw [← hDk]
      exact ⟨fun h => hk2 ⟨h, (hDH (mem_range_self x)).1⟩, fun h => hsub2 h⟩
    · exact hk2.trans (hkD.trans (subset_iUnion (fun _ : Fin 1 => range D) 0))

end KnotDiagram

end Manifold3
