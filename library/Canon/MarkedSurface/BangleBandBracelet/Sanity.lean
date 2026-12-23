/-
Tests for the bangle, the band and the bracelet of a simple loop or arc as members of `QD(Σ)`.
-/
import Canon.MarkedSurface.BangleBandBracelet
import Canon.MarkedSurface.LoopBand.Sanity
import Canon.MarkedSurface.LoopBracelet.Sanity
import Canon.MarkedSurface.TorusLoopClass.Sanity
import Canon.Lemmas.MarkedSurface.Band.Connected
import Canon.Lemmas.MarkedSurface.Band.TorusTwo
import Canon.Lemmas.MarkedSurface.Bracelet.Homotopy
import Canon.Lemmas.MarkedSurface.Bracelet.TorusClass
import Canon.Lemmas.MarkedSurface.Bracelet.TorusDouble

/-!
# Tests for `MarkedSurface.IsBangleBandBracelet`

* Simple arcs: the diameter of the closed disc and the segment of the plane between two marked
  points are simple arcs; a loop, a monogon are not; no set is a simple loop and a simple arc.
* Parallel copies of an arc: one copy is an isotopic arc; the lens of the disc consists of two
  parallel copies of the diameter; the diameter taken twice does not; for a simple loop the
  parallel copies are those of a bangle; `k` parallel copies of a diagram `A` make up a diagram
  of class `⟨A⟩ ^ k`.
* `k = 0`: the three members of a simple loop are `1`, `1` and `2`, and nothing else.
* Arcs: the three members coincide and are a diagram of `k` parallel copies; the values for the
  segment of the plane and for the diameter of the disc, whose square is the lens; the segment
  is not its own second bangle.
* Loops, `k > 0`: the relation unfolded; the coefficients of each member add up to `1`; the
  bangle is not the bracelet for `k ≥ 2`; the second band is not the second bangle; the bangle
  has no crossing and the bracelet has `k - 1`; the bracelet is the image of a closed curve of
  period `k` that passes once in a period through each of its points that is no crossing and
  is deformed to the loop run `k` times; for `k = 1` the loop is its own bangle and
  band; on the torus, for `k = 2`, the bangle is the two parallel loops, the band is their
  average with the loop that runs twice around, and the bracelet is the curve with the standard
  profile; no diagram is the second bangle and the second bracelet at once; on the torus every
  `k`-th bracelet of the loop of class `(1, 0)` is run once by a loop of class `(k, 0)` or
  `(-k, 0)`, and every second bracelet is taut: no single loop freely homotopic to the loop
  run twice has fewer crossings.
* Classes in `Sk(Σ) ⊗ ℚ`: `1`, `1`, `2` for `k = 0`; `⟨L⟩ ^ k` for the bangle; a `k`-th band in
  the sense of `MarkedSurface.IsBand` for the band; `⟨L⟩` for the first bracelet; on the torus
  the second band has the class `z² - 1` (Example 4.2 of the source), and the loop that runs
  twice around is itself a second bracelet, taut, of class `z² - 2`; `⟨A⟩ ^ k` for the three
  members of an arc `A`, with the lens of the disc as the square of its diameter.
-/

namespace MarkedSurface

open Set LaminationSanity
open scoped Real TensorProduct

variable {S : Type*} [TopologicalSpace S]

/-! ### Simple arcs -/

/-- A simple arc is not a simple loop: a marked point lies on an arc and none on a loop. -/
theorem IsSimpleArc.not_isSimpleLoop {M A : Set S} (h : IsSimpleArc M A) :
    ¬ IsSimpleLoop M A := fun h' => by
  obtain ⟨x, hx⟩ := h.2.2.1
  rw [h'.2.2.1] at hx
  exact hx

/-- The clause "no double point" of a simple arc is the crossing notion of the curve diagrams: a
subset is a simple arc iff it is a curve diagram, connected off the marked points, through a
marked point, without a crossing in the sense of `MarkedSurface.IsCrossing` and without a
monogon. -/
theorem isSimpleArc_iff_not_isCrossing {M A : Set S} :
    IsSimpleArc M A ↔ IsCurveDiagram M A ∧ IsConnected (A \ M) ∧ (A ∩ M).Nonempty ∧
      (∀ p, ¬ IsCrossing M A p) ∧ ¬ HasMonogon M A :=
  Iff.rfl

/-- The loop `Circle × {1}` of the torus without marked points is not a simple arc. -/
theorem not_isSimpleArc_torus_loop :
    ¬ IsSimpleArc (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} := fun h =>
  isSimpleLoop_torus_loop |> h.not_isSimpleLoop

/-- The straight arc between the two marked points `0` and `1` of the plane is a simple arc. -/
theorem isSimpleArc_segment : IsSimpleArc ({0, 1} : Set ℂ) (segment ℝ (0 : ℂ) 1) := by
  have hM : ∀ m ∈ ({0, 1} : Set ℂ), m ∈ segment ℝ (0 : ℂ) 1 → m = 0 ∨ m = 1 := fun m hm _ => hm
  have hirr := isIrreducible_segment zero_ne_one (by simp) (by simp) hM
  exact ⟨hirr.1, isConnected_segment_diff zero_ne_one hM (by simp) (by simp),
    ⟨0, left_mem_segment ℝ _ _, by simp⟩, hirr.not_isCrossing, hirr.2.2.2.2⟩

/-- The unit circle of the plane through the single marked point `1` is not a simple arc: it is
an arc from the marked point back to itself that bounds a disc, a monogon. -/
theorem not_isSimpleArc_monogon :
    ¬ IsSimpleArc ({1} : Set ℂ) (Metric.sphere (0 : ℂ) 1) := fun h =>
  h.2.2.2.2 ⟨_, _, ∅, 1, isDisk_closedBall, isClosed_empty, by simp, by simp, by simp, by simp⟩

/-- An arc of an integer lamination, a curve of it through a marked point, is a simple arc. -/
theorem IsIntegerLamination.isSimpleArc {M : Set S} {μ : Set S →₀ ℕ}
    (h : IsIntegerLamination M μ) {C : Set S} (hC : C ∈ μ.support) (hCM : (C ∩ M).Nonempty) :
    IsSimpleArc M C :=
  ⟨(h.1 C hC).1.1, (h.1 C hC).2, hCM, (h.1 C hC).1.not_isCrossing, (h.1 C hC).1.2.2.2.2⟩

section disc

variable {M : Set (Metric.closedBall (0 : ℂ) 1)}

/-- In the closed unit disc with marked points on the unit circle, among them `1` and `-1`, the
real diameter is a simple arc. -/
theorem isSimpleArc_discDiameter (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsSimpleArc M discDiameter := by
  have hMd : ∀ x : Metric.closedBall (0 : ℂ) 1, (∃ s : ℝ, (x : ℂ) = s * 1) →
      (x ∈ M ↔ (x : ℂ) = 1 ∨ (x : ℂ) = -1) := fun x hx =>
    ⟨fun hxM => eq_one_or_eq_neg_one_of_im_eq_zero_of_norm_eq_one
      ((Set.ext_iff.1 diameter_one x).1 hx) (hM x hxM), h1 x⟩
  have hirr := isIrreducible_diameter (p := 1) (by simp) hMd
  have hconn := isConnected_diameter_diff (p := 1) (by simp) hMd
  rw [diameter_one] at hirr hconn
  have hone : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  exact ⟨hirr.1, hconn, ⟨⟨1, hone⟩, by simp [discDiameter], h1 _ (Or.inl rfl)⟩,
    hirr.not_isCrossing, hirr.2.2.2.2⟩

end disc

/-! ### Parallel copies of an arc -/

/-- One parallel copy of `A` is a set ambient isotopic to `A`. -/
theorem isArcPower_one_iff {M A K : Set S} : IsArcPower M A 1 K ↔ AmbientIsotopic M A K := by
  constructor
  · rintro ⟨P, hP, -, rfl⟩
    have h : ⋃ i, P i = P 0 := by
      ext x
      simp only [mem_iUnion]
      exact ⟨fun ⟨i, hi⟩ => by rwa [Subsingleton.elim i 0] at hi, fun hx => ⟨0, hx⟩⟩
    rw [h]
    exact hP 0
  · intro h
    refine ⟨fun _ => K, fun _ => h, fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
    ext x
    simp

/-- No parallel copies of an arc make up the empty diagram. -/
theorem isArcPower_zero_iff {M A K : Set S} : IsArcPower M A 0 K ↔ K = ∅ := by
  constructor
  · rintro ⟨P, -, -, rfl⟩
    simp
  · rintro rfl
    exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, by simp⟩

/-- Parallel copies of an arc pass through the same marked points as the arc. -/
theorem IsArcPower.inter_marked {M A K : Set S} {k : ℕ} (h : IsArcPower M A k K) (hk : 0 < k) :
    K ∩ M = A ∩ M := by
  obtain ⟨P, hP, -, rfl⟩ := h
  rw [iUnion_inter]
  ext x
  simp only [mem_iUnion]
  constructor
  · rintro ⟨i, hi⟩
    rwa [(hP i).inter_marked_eq]
  · intro hx
    refine ⟨⟨0, hk⟩, ?_⟩
    rwa [← (hP ⟨0, hk⟩).inter_marked_eq]

/-- For a simple loop the parallel copies of `IsArcPower` are those of a bangle: the copies of a
loop contain no marked point, so that they meet only in marked points when they are disjoint. -/
theorem isBangle_iff_isArcPower {M L K : Set S} {k : ℕ} :
    IsBangle M L k K ↔ IsSimpleLoop M L ∧ 0 < k ∧ IsArcPower M L k K := by
  have key : IsSimpleLoop M L → ∀ P : Fin k → Set S, (∀ i, AmbientIsotopic M L (P i)) →
      (Pairwise (fun i j => Disjoint (P i) (P j)) ↔ Pairwise (fun i j => P i ∩ P j ⊆ M)) := by
    intro hL P hP
    have hPM : ∀ i, P i ∩ M = ∅ := fun i => by rw [← (hP i).inter_marked_eq, hL.2.2.1]
    refine ⟨fun h i j hij => ?_, fun h i j hij => ?_⟩
    · change P i ∩ P j ⊆ M
      rw [(h hij).inter_eq]
      exact empty_subset _
    · change Disjoint (P i) (P j)
      rw [disjoint_iff_inter_eq_empty]
      refine eq_empty_of_forall_notMem fun x hx => ?_
      have hxM : x ∈ P i ∩ M := ⟨hx.1, h hij hx⟩
      rw [hPM i] at hxM
      exact hxM
  constructor
  · rintro ⟨hL, hk, P, hP, hd, rfl⟩
    exact ⟨hL, hk, P, hP, (key hL P hP).1 hd, rfl⟩
  · rintro ⟨hL, hk, P, hP, hd, rfl⟩
    exact ⟨hL, hk, P, hP, (key hL P hP).2 hd, rfl⟩

/-- Parallel copies of a curve diagram `A` make up a curve diagram, whose class is the power
`⟨A⟩ ^ k` of the class of `A`: the copies meet only in marked points, so that they are in
transverse position, and the class of a transverse union is the product of the classes. -/
theorem IsArcPower.mk_eq_pow [T2Space S] {M A : Set S} (hA : IsCurveDiagram M A) :
    ∀ {k : ℕ} {K : Set S}, IsArcPower M A k K →
      IsCurveDiagram M K ∧ SkeinAlgebra.mk M K = SkeinAlgebra.mk M A ^ k := by
  intro k
  induction k with
  | zero =>
    intro K h
    rw [isArcPower_zero_iff.1 h, pow_zero]
    exact ⟨isCurveDiagram_empty M, SkeinAlgebra.mk_empty M⟩
  | succ k ih =>
    rintro K ⟨P, hP, hpair, rfl⟩
    have h1 : IsArcPower M A k (⋃ i : Fin k, P i.castSucc) :=
      ⟨fun i => P i.castSucc, fun i => hP _,
        fun i j hij => hpair fun h => hij (Fin.castSucc_injective k h), rfl⟩
    obtain ⟨hK₁, hmk⟩ := ih h1
    have hlast : IsCurveDiagram M (P (Fin.last k)) := (hP _).isCurveDiagram_iff.1 hA
    have hU : ⋃ i, P i = (⋃ i : Fin k, P i.castSucc) ∪ P (Fin.last k) := by
      ext x
      simp only [mem_iUnion, mem_union]
      constructor
      · rintro ⟨i, hi⟩
        exact Fin.lastCases (motive := fun i => x ∈ P i → _) (fun h => Or.inr h)
          (fun j h => Or.inl ⟨j, h⟩) i hi
      · rintro (⟨j, hj⟩ | h)
        exacts [⟨_, hj⟩, ⟨_, h⟩]
    have hsub : (⋃ i : Fin k, P i.castSucc) ∩ P (Fin.last k) ⊆ M := by
      rintro x ⟨hx, hxl⟩
      obtain ⟨j, hj⟩ := mem_iUnion.1 hx
      exact hpair (Fin.castSucc_lt_last j).ne ⟨hj, hxl⟩
    have hK := hK₁.union_of_inter_subset hlast hsub
    have htr : Transverse M (⋃ i : Fin k, P i.castSucc) (P (Fin.last k)) := by
      refine ⟨fun p hp hpM => absurd (hsub hp) hpM, fun p hp hpM => ?_⟩
      have hcl : IsClosed (((⋃ i : Fin k, P i.castSucc) ∩ M) \ {p}) :=
        (hK₁.finite_marked.subset sdiff_subset).isClosed
      refine ⟨_, hcl.isOpen_compl.mem_nhds fun hp' => hp'.2 rfl, ?_⟩
      ext x
      constructor
      · rintro ⟨hx, hxU⟩
        by_contra hxp
        exact hxU ⟨⟨hx.1, hsub hx⟩, hxp⟩
      · rintro rfl
        exact ⟨hp, fun hp' => hp'.2 rfl⟩
    rw [hU]
    refine ⟨hK, ?_⟩
    rw [SkeinAlgebra.mk_union_of_transverse hK₁ hlast hK htr, hmk, pow_succ,
      ← SkeinAlgebra.mk_eq_of_ambientIsotopic hA hlast (hP _)]

/-- The straight arc between the marked points `0` and `1` of the plane, taken twice, does not
consist of two parallel copies of itself: two parallel copies meet only in marked points. -/
theorem not_isArcPower_two_segment :
    ¬ IsArcPower ({0, 1} : Set ℂ) (segment ℝ (0 : ℂ) 1) 2 (segment ℝ (0 : ℂ) 1) := by
  rintro ⟨P, hP, hd, hK⟩
  -- each copy is connected, lies on the segment and contains the two end points
  have hmem : ∀ i, (1 / 2 : ℂ) ∈ P i := by
    intro i
    obtain ⟨h, -, -, hfix, himg⟩ := hP i
    have hsub : P i ⊆ segment ℝ (0 : ℂ) 1 := by
      rw [hK]
      exact subset_iUnion P i
    have hconn : IsConnected (P i) := by
      rw [← himg]
      exact ((convex_segment (0 : ℂ) 1).isConnected ⟨0, left_mem_segment ℝ _ _⟩).image _
        (h 1).continuous.continuousOn
    have h0 : (0 : ℂ) ∈ P i := by
      rw [← himg]
      exact ⟨0, left_mem_segment ℝ _ _, hfix 1 0 (by simp)⟩
    have h1 : (1 : ℂ) ∈ P i := by
      rw [← himg]
      exact ⟨1, right_mem_segment ℝ _ _, hfix 1 1 (by simp)⟩
    obtain ⟨x, hx, hxre⟩ := hconn.isPreconnected.intermediate_value h0 h1
      Complex.continuous_re.continuousOn
      (show (1 / 2 : ℝ) ∈ Icc (0 : ℂ).re (1 : ℂ).re by norm_num)
    have hxim : x.im = 0 := (mem_segment_zero_one.1 (hsub hx)).1
    have : x = 1 / 2 := Complex.ext (by simpa using hxre) (by simpa using hxim)
    rwa [← this]
  have h0M := hd (show (0 : Fin 2) ≠ 1 by decide) ⟨hmem 0, hmem 1⟩
  rcases h0M with h | h
  · norm_num at h
  · have := congrArg Complex.re h
    norm_num at this

section disc

variable {M : Set (Metric.closedBall (0 : ℂ) 1)}

/-- In the closed unit disc with marked points on the unit circle, among them `1` and `-1`, the
circular arc through `1`, `i / 3` and `-1` is ambient isotopic to the real diameter. -/
theorem ambientIsotopic_discDiameter_discArc (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1) :
    AmbientIsotopic M discDiameter discArc := by
  have h := ambientIsotopic_image_of_forall_norm_eq_one hM (discShear (-3 / 4))
    (fun x hx => discShear_apply_of_norm_eq_one _ hx) discArc
  unfold discArc at h
  rw [discShear_image_circleArc] at h
  exact h.symm

/-- In the closed unit disc with marked points on the unit circle, among them `1` and `-1`, the
lens made of the real diameter and of the circular arc through `1`, `i / 3` and `-1` consists
of two parallel copies of the diameter. -/
theorem isArcPower_two_disc_lens (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsArcPower M discDiameter 2 (discDiameter ∪ discArc) := by
  have hint := (mk_disc_lens hM h1).2.2.1
  refine ⟨![discDiameter, discArc], fun i => ?_, fun i j hij => ?_, ?_⟩
  · fin_cases i
    · exact ambientIsotopic_refl _ _
    · exact ambientIsotopic_discDiameter_discArc hM
  · have key : discDiameter ∩ discArc ⊆ M := by
      rw [hint]
      exact fun x hx => h1 x hx
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact key
    · change discArc ∩ discDiameter ⊆ M
      rwa [inter_comm]
    · exact absurd rfl hij
  · ext x
    simp only [mem_union, mem_iUnion]
    constructor
    · rintro (h | h)
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
    · rintro ⟨i, hi⟩
      fin_cases i
      · exact Or.inl hi
      · exact Or.inr hi

/-- The real diameter of the closed unit disc is connected. -/
theorem isConnected_discDiameter :
    IsConnected (discDiameter : Set (Metric.closedBall (0 : ℂ) 1)) := by
  have hone : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  refine ⟨⟨⟨1, hone⟩, by simp [discDiameter]⟩, ?_⟩
  rw [← Topology.IsInducing.subtypeVal.isPreconnected_image]
  have himg : Subtype.val '' (discDiameter : Set (Metric.closedBall (0 : ℂ) 1)) =
      {z : ℂ | z.im = 0} ∩ Metric.closedBall 0 1 := by
    ext z
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨hx, x.2⟩
    · rintro ⟨hz, hz'⟩
      exact ⟨⟨z, hz'⟩, hz, rfl⟩
  rw [himg]
  have hconv : Convex ℝ {z : ℂ | z.im = 0} := by
    intro x hx y hy a b _ _ _
    have hx' : x.im = 0 := hx
    have hy' : y.im = 0 := hy
    change (a • x + b • y).im = 0
    simp [hx', hy']
  exact (hconv.inter (convex_closedBall 0 1)).isPreconnected

/-- The real diameter taken twice does not consist of two parallel copies of itself: two
parallel copies meet only in marked points. -/
theorem not_isArcPower_two_discDiameter (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    ¬ IsArcPower M discDiameter 2 discDiameter := by
  rintro ⟨P, hP, hd, hK⟩
  have hzero : (0 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hone : (1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  have hneg : (-1 : ℂ) ∈ Metric.closedBall (0 : ℂ) 1 := by simp
  -- each copy is connected, lies on the diameter and contains the two end points
  have hmem : ∀ i, (⟨0, hzero⟩ : Metric.closedBall (0 : ℂ) 1) ∈ P i := by
    intro i
    obtain ⟨h, -, -, hfix, himg⟩ := hP i
    have hsub : P i ⊆ discDiameter := by
      rw [hK]
      exact subset_iUnion P i
    have hconn : IsConnected (P i) := by
      rw [← himg]
      exact isConnected_discDiameter.image _ (h 1).continuous.continuousOn
    have hp1 : (⟨1, hone⟩ : Metric.closedBall (0 : ℂ) 1) ∈ P i := by
      rw [← himg]
      exact ⟨⟨1, hone⟩, by simp [discDiameter], hfix 1 _ (h1 _ (Or.inl rfl))⟩
    have hm1 : (⟨-1, hneg⟩ : Metric.closedBall (0 : ℂ) 1) ∈ P i := by
      rw [← himg]
      exact ⟨⟨-1, hneg⟩, by simp [discDiameter], hfix 1 _ (h1 _ (Or.inr rfl))⟩
    have hre : ContinuousOn (fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ).re) (P i) := by
      have : Continuous fun x : Metric.closedBall (0 : ℂ) 1 => (x : ℂ).re := by fun_prop
      exact this.continuousOn
    obtain ⟨x, hx, hx0⟩ := hconn.isPreconnected.intermediate_value hm1 hp1 hre
      (show (0 : ℝ) ∈ Icc (((⟨-1, hneg⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ).re)
        (((⟨1, hone⟩ : Metric.closedBall (0 : ℂ) 1) : ℂ).re) by simp)
    have hxim : (x : ℂ).im = 0 := hsub hx
    have : x = ⟨0, hzero⟩ := Subtype.ext (Complex.ext hx0 hxim)
    rwa [← this]
  have h0M := hd (show (0 : Fin 2) ≠ 1 by decide) ⟨hmem 0, hmem 1⟩
  have := hM _ h0M
  simp at this

end disc

/-! ### The three members for `k = 0` -/

/-- For `k = 0` the relation holds exactly of a simple loop with `x = y = 1`, the empty diagram,
and `z = 2`. -/
theorem isBangleBandBracelet_zero_iff {M C : Set S} {x y z : Diagram M →₀ ℚ} :
    IsBangleBandBracelet M C 0 x y z ↔ IsSimpleLoop M C ∧ ∃ E : Diagram M, (E : Set S) = ∅ ∧
      x = Finsupp.single E 1 ∧ y = Finsupp.single E 1 ∧ z = Finsupp.single E 2 := by
  constructor
  · rintro (⟨hC, -, h⟩ | ⟨-, h, -⟩ | ⟨-, h, -⟩)
    · exact ⟨hC, h⟩
    · exact absurd h (lt_irrefl 0)
    · exact absurd h (lt_irrefl 0)
  · rintro ⟨hC, h⟩
    exact Or.inl ⟨hC, rfl, h⟩

/-- `Brac_0(L) = 2 Bang_0(L)` and `Band_0(L) = Bang_0(L)`. -/
theorem IsBangleBandBracelet.zero_eq {M C : Set S} {x y z : Diagram M →₀ ℚ}
    (h : IsBangleBandBracelet M C 0 x y z) : y = x ∧ z = (2 : ℚ) • x := by
  obtain ⟨-, E, -, rfl, rfl, rfl⟩ := isBangleBandBracelet_zero_iff.1 h
  exact ⟨rfl, by rw [Finsupp.smul_single, smul_eq_mul, mul_one]⟩

/-- On the torus without marked points: `Bang_0 = Band_0 = 1` and `Brac_0 = 2` for the loop
`Circle × {1}`, where `1` is the empty diagram. -/
theorem isBangleBandBracelet_torus_zero :
    IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 0
      (Finsupp.single ⟨∅, isCurveDiagram_empty ∅⟩ 1) (Finsupp.single ⟨∅, isCurveDiagram_empty ∅⟩ 1)
      (Finsupp.single ⟨∅, isCurveDiagram_empty ∅⟩ 2) :=
  isBangleBandBracelet_zero_iff.2 ⟨isSimpleLoop_torus_loop, _, rfl, rfl, rfl, rfl⟩

/-- `Brac_0` is `2`, not `1`: with the empty diagram in all three places the relation fails. -/
theorem not_isBangleBandBracelet_torus_zero_one :
    ¬ IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 0
      (Finsupp.single ⟨∅, isCurveDiagram_empty ∅⟩ 1) (Finsupp.single ⟨∅, isCurveDiagram_empty ∅⟩ 1)
      (Finsupp.single ⟨∅, isCurveDiagram_empty ∅⟩ 1) := fun h => by
  have h2 := h.zero_eq.2
  rw [Finsupp.smul_single, smul_eq_mul, mul_one] at h2
  have h3 := congrArg (fun f : Diagram (∅ : Set (Circle × Circle)) →₀ ℚ =>
    f ⟨∅, isCurveDiagram_empty ∅⟩) h2
  simp at h3

/-- The `1` of `Bang_0 = Band_0 = 1` is the empty diagram, not the loop: with the loop
`Circle × {1}` of the torus in the three places, and the coefficients `1`, `1`, `2`, the relation
fails. -/
theorem not_isBangleBandBracelet_torus_zero_loop :
    ¬ IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 0
      (Finsupp.single ⟨_, isSimpleLoop_torus_loop.1⟩ 1)
      (Finsupp.single ⟨_, isSimpleLoop_torus_loop.1⟩ 1)
      (Finsupp.single ⟨_, isSimpleLoop_torus_loop.1⟩ 2) := fun h => by
  obtain ⟨-, E, hE, hx, -⟩ := isBangleBandBracelet_zero_iff.1 h
  have h1 : (⟨_, isSimpleLoop_torus_loop.1⟩ : Diagram (∅ : Set (Circle × Circle))) = E :=
    Finsupp.single_left_injective one_ne_zero hx
  have h2 : ((1 : Circle), (1 : Circle)) ∈ (E : Set (Circle × Circle)) := by
    rw [← h1]
    rfl
  rw [hE] at h2
  exact h2

/-- The curve of the relation is a simple loop or a simple arc. -/
theorem IsBangleBandBracelet.isSimpleLoop_or_isSimpleArc {M C : Set S} {k : ℕ}
    {x y z : Diagram M →₀ ℚ} (h : IsBangleBandBracelet M C k x y z) :
    IsSimpleLoop M C ∨ IsSimpleArc M C := by
  rcases h with ⟨hC, -⟩ | ⟨hC, -⟩ | ⟨hC, -⟩
  · exact Or.inl hC
  · exact Or.inl hC
  · exact Or.inr hC

/-! ### Arcs -/

/-- For a simple arc the relation holds exactly when `k > 0` and `x = y = z` is a diagram of
`k` parallel copies of the arc. -/
theorem isBangleBandBracelet_iff_of_isSimpleArc {M A : Set S} (hA : IsSimpleArc M A) {k : ℕ}
    {x y z : Diagram M →₀ ℚ} :
    IsBangleBandBracelet M A k x y z ↔ 0 < k ∧ ∃ K : Diagram M, IsArcPower M A k K ∧
      x = Finsupp.single K 1 ∧ y = x ∧ z = x := by
  constructor
  · rintro (⟨hC, -⟩ | ⟨hC, -⟩ | ⟨-, hk, K, hK, rfl, rfl, rfl⟩)
    · exact absurd hC hA.not_isSimpleLoop
    · exact absurd hC hA.not_isSimpleLoop
    · exact ⟨hk, K, hK, rfl, rfl, rfl⟩
  · rintro ⟨hk, K, hK, rfl, rfl, rfl⟩
    exact Or.inr (Or.inr ⟨hA, hk, K, hK, rfl, rfl, rfl⟩)

/-- The first bangle, band and bracelet of the straight arc between the marked points `0` and
`1` of the plane are the arc itself. -/
theorem isBangleBandBracelet_segment_one :
    ∃ K : Diagram ({0, 1} : Set ℂ), (K : Set ℂ) = segment ℝ (0 : ℂ) 1 ∧
      IsBangleBandBracelet ({0, 1} : Set ℂ) (segment ℝ (0 : ℂ) 1) 1
        (Finsupp.single K 1) (Finsupp.single K 1) (Finsupp.single K 1) :=
  ⟨⟨_, isSimpleArc_segment.1⟩, rfl, (isBangleBandBracelet_iff_of_isSimpleArc isSimpleArc_segment).2
    ⟨one_pos, _, isArcPower_one_iff.2 (ambientIsotopic_refl _ _), rfl, rfl, rfl⟩⟩

/-- The straight arc between the marked points `0` and `1` of the plane is not its own second
bangle: two parallel copies of an arc meet only in the marked points, so that the arc taken
twice is not a second power of itself. -/
theorem not_isBangleBandBracelet_segment_two (K : Diagram ({0, 1} : Set ℂ))
    (hK : (K : Set ℂ) = segment ℝ (0 : ℂ) 1) (y z : Diagram ({0, 1} : Set ℂ) →₀ ℚ) :
    ¬ IsBangleBandBracelet ({0, 1} : Set ℂ) (segment ℝ (0 : ℂ) 1) 2 (Finsupp.single K 1) y z :=
  fun h => by
  obtain ⟨-, K', hK', hx, -⟩ := (isBangleBandBracelet_iff_of_isSimpleArc isSimpleArc_segment).1 h
  rw [← Finsupp.single_left_injective one_ne_zero hx, hK] at hK'
  exact not_isArcPower_two_segment hK'

/-- For a simple arc the band and the bracelet coincide with the bangle. -/
theorem IsBangleBandBracelet.eq_of_isSimpleArc {M A : Set S} {k : ℕ} {x y z : Diagram M →₀ ℚ}
    (h : IsBangleBandBracelet M A k x y z) (hA : IsSimpleArc M A) : y = x ∧ z = x := by
  obtain ⟨-, K, -, -, hy, hz⟩ := (isBangleBandBracelet_iff_of_isSimpleArc hA).1 h
  exact ⟨hy, hz⟩

/-! ### Loops -/

/-- For a simple loop and `k > 0` the relation holds exactly when `x` is a `k`-th bangle, `y`
the average of the `k!` band diagrams of one frame and `z` a `k`-th bracelet. -/
theorem isBangleBandBracelet_iff_of_pos {M L : Set S} (hL : IsSimpleLoop M L) {k : ℕ}
    (hk : 0 < k) {x y z : Diagram M →₀ ℚ} :
    IsBangleBandBracelet M L k x y z ↔
      (∃ K : Diagram M, IsBangle M L k K ∧ x = Finsupp.single K 1) ∧
      (∃ (φ : Circle × ℝ → S) (θ : ℝ) (t : Fin k → ℝ) (D : Equiv.Perm (Fin k) → Diagram M),
        (∀ σ, IsBandDiagram M L φ θ t σ (D σ)) ∧
          y = ∑ σ, Finsupp.single (D σ) (k.factorial : ℚ)⁻¹) ∧
      ∃ B : Diagram M, IsBracelet M L k B ∧ z = Finsupp.single B 1 := by
  constructor
  · rintro (⟨-, rfl, -⟩ | ⟨-, -, h⟩ | ⟨hA, -⟩)
    · exact absurd hk (lt_irrefl 0)
    · exact h
    · exact absurd hL hA.not_isSimpleLoop
  · intro h
    exact Or.inr (Or.inl ⟨hL, hk, h⟩)

/-- The coefficients of each of the three members add up to `1`, except for `Brac_0 = 2`: the
bangle and the bracelet are single diagrams and the band is an average. -/
theorem IsBangleBandBracelet.sum_eq {M C : Set S} {k : ℕ} {x y z : Diagram M →₀ ℚ}
    (h : IsBangleBandBracelet M C k x y z) :
    (x.sum fun _ a => a) = 1 ∧ (y.sum fun _ a => a) = 1 ∧
      (z.sum fun _ a => a) = if k = 0 then 2 else 1 := by
  rcases h with ⟨-, rfl, E, -, rfl, rfl, rfl⟩ | ⟨-, hk, ⟨K, -, rfl⟩, ⟨φ, θ, t, D, -, rfl⟩,
    B, -, rfl⟩ | ⟨-, hk, K, -, rfl, rfl, rfl⟩
  · simp
  · refine ⟨by simp, ?_, by simp [hk.ne']⟩
    have key : ∀ f : Diagram M →₀ ℚ, (f.sum fun _ a => a) =
        Finsupp.liftAddHom (fun _ : Diagram M => AddMonoidHom.id ℚ) f := fun f => rfl
    rw [key, map_sum]
    simp only [Finsupp.liftAddHom_apply_single, AddMonoidHom.id_apply, Finset.sum_const,
      Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero k))
  · have hk0 : k ≠ 0 := hk.ne'
    simp [hk0]

/-- For `k ≥ 2` the bangle of a loop is not its bracelet: the bangle has `k` components and the
bracelet is one closed curve. -/
theorem IsBangleBandBracelet.bangle_ne_bracelet [T2Space S] {M L : Set S} {k : ℕ}
    {x y z : Diagram M →₀ ℚ} (h : IsBangleBandBracelet M L k x y z) (hL : IsSimpleLoop M L)
    (hk : 2 ≤ k) : x ≠ z := by
  obtain ⟨⟨K, hK, rfl⟩, -, B, hB, rfl⟩ :=
    (isBangleBandBracelet_iff_of_pos hL (by omega)).1 h
  intro heq
  have hKB : K = B := Finsupp.single_left_injective one_ne_zero heq
  exact hK.not_isBracelet hk L k (hKB ▸ hB)

/-- For `k = 2` the band of a simple loop is not its bangle.  The band is the average of the
diagrams of the two permutations of the strands; in the diagram of the transposition the joining
arcs lead from each strand to the other one, so that it is connected, and the bangle is a single
diagram with two components. -/
theorem IsBangleBandBracelet.band_ne_bangle [T2Space S] {M L : Set S} {x y z : Diagram M →₀ ℚ}
    (h : IsBangleBandBracelet M L 2 x y z) (hL : IsSimpleLoop M L) : y ≠ x := by
  obtain ⟨⟨K, hK, rfl⟩, ⟨φ, θ, t, D, hD, rfl⟩, -⟩ :=
    (isBangleBandBracelet_iff_of_pos hL two_pos).1 h
  intro heq
  have hval := DFunLike.congr_fun heq (D (Equiv.swap 0 1))
  rw [Finsupp.finsetSum_apply] at hval
  have hpos : 0 < ∑ σ : Equiv.Perm (Fin 2),
      Finsupp.single (D σ) ((Nat.factorial 2 : ℚ)⁻¹) (D (Equiv.swap 0 1)) := by
    refine Finset.sum_pos' (fun σ _ => ?_) ⟨Equiv.swap 0 1, Finset.mem_univ _, ?_⟩
    · rw [Finsupp.single_apply]
      split_ifs
      · positivity
      · exact le_rfl
    · rw [Finsupp.single_eq_same]
      positivity
  have hKD : K = D (Equiv.swap 0 1) := by
    by_contra hne
    rw [hval, Finsupp.single_apply, if_neg hne] at hpos
    exact lt_irrefl 0 hpos
  have hcon : IsConnected (K : Set S) := hKD ▸ (hD (Equiv.swap 0 1)).isConnected_of_swap
  exact absurd (hK.isConnected_iff.1 hcon) (by decide)

/-- The first bangle of a simple loop is a diagram ambient isotopic to the loop. -/
theorem IsBangleBandBracelet.bangle_one {M L : Set S} {x y z : Diagram M →₀ ℚ}
    (h : IsBangleBandBracelet M L 1 x y z) (hL : IsSimpleLoop M L) :
    ∃ K : Diagram M, AmbientIsotopic M L K ∧ x = Finsupp.single K 1 := by
  obtain ⟨⟨K, hK, rfl⟩, -⟩ := (isBangleBandBracelet_iff_of_pos hL one_pos).1 h
  exact ⟨K, (isBangle_one_iff.1 hK).2, rfl⟩

/-- The diagram of the bangle has no crossing and the diagram of the bracelet has exactly
`k - 1` crossings. -/
theorem IsBangleBandBracelet.exists_ncard_isCrossing [T2Space S] {M L : Set S} {k : ℕ}
    {x y z : Diagram M →₀ ℚ} (h : IsBangleBandBracelet M L k x y z) (hL : IsSimpleLoop M L)
    (hk : 0 < k) :
    ∃ K B : Diagram M, x = Finsupp.single K 1 ∧ z = Finsupp.single B 1 ∧
      (∀ p, ¬ IsCrossing M (K : Set S) p) ∧ {p | IsCrossing M (B : Set S) p}.ncard = k - 1 := by
  obtain ⟨⟨K, hK, rfl⟩, -, B, hB, rfl⟩ := (isBangleBandBracelet_iff_of_pos hL hk).1 h
  exact ⟨K, B, rfl, rfl, hK.not_isCrossing, hB.ncard_isCrossing⟩

/-- **The bracelet runs `k` times around the loop.**  For a simple loop `L` and `k > 0` the
third member `z` is the diagram `B` of a closed curve `t ↦ F (1, t)` of period `k` which passes
only once in each period through every point of `B` that is not a crossing, and which is
deformed, through closed curves `t ↦ F (s, t)` of period `k` that avoid the marked points, to a
curve `t ↦ F (0, t)` that runs around `L` once in each unit of time, so `k` times in a period:
the holonomy of the bracelet is the `k`-th power of the holonomy of the loop. -/
theorem IsBangleBandBracelet.exists_homotopy_bracelet {M L : Set S} {k : ℕ}
    {x y z : Diagram M →₀ ℚ} (h : IsBangleBandBracelet M L k x y z) (hL : IsSimpleLoop M L)
    (hk : 0 < k) :
    ∃ (B : Diagram M) (F : unitInterval × ℝ → S), z = Finsupp.single B 1 ∧ Continuous F ∧
      (∀ s t, F (s, t + k) = F (s, t)) ∧ (∀ x, F x ∉ M) ∧
      (range fun t => F (1, t)) = (B : Set S) ∧
      (∀ t t' : ℝ, F (1, t) = F (1, t') → ¬ IsCrossing M (B : Set S) (F (1, t)) →
        ∃ n : ℤ, t = t' + n * k) ∧
      (range fun t => F (0, t)) = L ∧ ∀ t t' : ℝ, F (0, t) = F (0, t') ↔ ∃ n : ℤ, t = t' + n := by
  obtain ⟨-, -, B, hB, rfl⟩ := (isBangleBandBracelet_iff_of_pos hL hk).1 h
  obtain ⟨F, hF⟩ := hB.exists_homotopy_once
  exact ⟨B, F, rfl, hF⟩

/-- For `k = 1` the band is a single diagram: the single strand with its two ends joined
across the gap. -/
theorem IsBangleBandBracelet.band_one {M L : Set S} {x y z : Diagram M →₀ ℚ}
    (h : IsBangleBandBracelet M L 1 x y z) (hL : IsSimpleLoop M L) :
    ∃ (φ : Circle × ℝ → S) (θ : ℝ) (t : Fin 1 → ℝ) (D : Diagram M),
      IsBandDiagram M L φ θ t 1 D ∧ y = Finsupp.single D 1 := by
  obtain ⟨-, ⟨φ, θ, t, D, hD, rfl⟩, -⟩ := (isBangleBandBracelet_iff_of_pos hL one_pos).1 h
  refine ⟨φ, θ, t, D 1, hD 1, ?_⟩
  rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1))]
  simp

/-- For `k = 1`, in each annular neighbourhood of a simple loop: the loop is its own first
bangle and its own first band, and it has a first bracelet. -/
theorem IsSimpleLoop.exists_isBangleBandBracelet_one {M L : Set S} (hL : IsSimpleLoop M L)
    {φ : Circle × ℝ → S} (hφ : IsAnnularNeighbourhood M L φ) :
    ∃ K B : Diagram M, (K : Set S) = L ∧
      IsBangleBandBracelet M L 1 (Finsupp.single K 1) (Finsupp.single K 1)
        (Finsupp.single B 1) := by
  obtain ⟨B, hB⟩ := exists_isBracelet hφ one_pos
  refine ⟨⟨L, hL.1⟩, ⟨B, hB.isCurveDiagram⟩, rfl, (isBangleBandBracelet_iff_of_pos hL one_pos).2
    ⟨⟨_, hL.isBangle_one, rfl⟩, ⟨φ, 1, fun _ => 0, fun _ => ⟨L, hL.1⟩,
      hφ.isBandDiagram_self hL.1, ?_⟩, _, hB, rfl⟩⟩
  rw [Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1))]
  simp

/-- On the torus without marked points the loop `Circle × {1}` is its own first bangle and
first band. -/
theorem isBangleBandBracelet_torus_one :
    ∃ K B : Diagram (∅ : Set (Circle × Circle)),
      (K : Set (Circle × Circle)) = {q : Circle × Circle | q.2 = 1} ∧
      IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 1
        (Finsupp.single K 1) (Finsupp.single K 1) (Finsupp.single B 1) :=
  isSimpleLoop_torus_loop.exists_isBangleBandBracelet_one isAnnularNeighbourhood_torusWideAnnulus

/-- **The torus loop for `k = 2`.**  On the torus without marked points, for the loop
`Circle × {1}`: the second bangle is the diagram `K` of the two parallel loops; the second band
is the average `(K + T) / 2` of `K` and of the loop `T` that runs twice around, which are the
diagrams of the identity and of the transposition of two strands; and the second bracelet is
the curve `B` with the standard profile of period `2`. -/
theorem isBangleBandBracelet_torus_two :
    ∃ K T B : Diagram (∅ : Set (Circle × Circle)),
      (K : Set (Circle × Circle)) = torusDoubleParallel ∧
      (T : Set (Circle × Circle)) = torusDouble ∧
      (B : Set (Circle × Circle)) =
        range (fun t : ℝ => (Circle.exp (2 * π * t), Circle.exp (braceletProfile 2 t))) ∧
      IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
        (Finsupp.single K 1) (Finsupp.single K (1 / 2) + Finsupp.single T (1 / 2))
        (Finsupp.single B 1) := by
  obtain ⟨K, T, B, D, hK, hT, hB, hD1, hDs, hbangle, hband, hbrac⟩ := exists_torus_two
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  refine ⟨K, T, B, hK, hT, hB, (isBangleBandBracelet_iff_of_pos isSimpleLoop_torus_loop
    two_pos).2 ⟨⟨K, hbangle, rfl⟩, ⟨torusWideAnnulus, 2, _, D, hband, ?_⟩, B, hbrac, rfl⟩⟩
  rw [huniv, Finset.sum_pair (by decide), hD1, hDs]
  norm_num [Nat.factorial]

/-- On the torus without marked points no diagram is at once a second bangle and a second
bracelet of the loop `Circle × {1}`: with one diagram in the first and in the third place the
relation fails, whatever stands in the second. -/
theorem not_isBangleBandBracelet_torus_two_parallel (K : Diagram (∅ : Set (Circle × Circle)))
    (y : Diagram (∅ : Set (Circle × Circle)) →₀ ℚ) :
    ¬ IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
      (Finsupp.single K 1) y (Finsupp.single K 1) := fun h =>
  h.bangle_ne_bracelet isSimpleLoop_torus_loop le_rfl rfl

/-- **On the torus the `k`-th bracelet has the class `(k, 0)` up to sign.**  On the torus without
marked points take the loop `Circle × {1}`, the image of the loop `ζ ↦ (ζ, 1)` of class `(1, 0)`,
and `k > 0`.  In every instance of the relation the third member is the diagram `B` of a loop
`c` on the torus which passes only once through every point of `B` that is not a crossing, and
the class of `c` is `(k, 0)` or `(-k, 0)`: `k` times the class of the loop, run in one of its
two directions.  So a curve that winds once around the loop and has `k - 1` kinks is excluded
for `k ≥ 2`: run once, it has the class `(1, 0)` or `(-1, 0)`. -/
theorem IsBangleBandBracelet.exists_loop_torus {k : ℕ}
    {x y z : Diagram (∅ : Set (Circle × Circle)) →₀ ℚ}
    (h : IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} k
      x y z) (hk : 0 < k) :
    ∃ (B : Diagram (∅ : Set (Circle × Circle))) (c : C(Circle, Circle × Circle)),
      z = Finsupp.single B 1 ∧ range c = (B : Set (Circle × Circle)) ∧
      (∀ ζ ζ' : Circle, c ζ = c ζ' →
        ¬ IsCrossing ∅ (B : Set (Circle × Circle)) (c ζ) → ζ = ζ') ∧
      (Torus.loopClass c = ![(k : ℤ), 0] ∨ Torus.loopClass c = ![-(k : ℤ), 0]) ∧
      range Torus.loopFst = {q : Circle × Circle | q.2 = 1} ∧
      Torus.loopClass Torus.loopFst = ![1, 0] := by
  obtain ⟨B, F, rfl, hF, hper, -, hB, honce, hL, h0⟩ :=
    h.exists_homotopy_bracelet isSimpleLoop_torus_loop hk
  obtain ⟨c, hc, hcl⟩ := Torus.exists_loop_of_homotopy hF hper hL h0
  have hk0 : (k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hk.ne'
  have h2π : (2 * π : ℝ) ≠ 0 := Real.two_pi_pos.ne'
  refine ⟨B, c, rfl, ?_, fun ζ ζ' heq hcross => ?_, hcl, ?_, Torus.loopClass_loopFst⟩
  · rw [← hB]
    ext p
    constructor
    · rintro ⟨ζ, rfl⟩
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
      exact ⟨_, (hc θ).symm⟩
    · rintro ⟨t, rfl⟩
      refine ⟨Circle.exp (t / k * (2 * π)), ?_⟩
      rw [hc, mul_div_assoc, div_self h2π, mul_one, mul_div_cancel₀ _ hk0]
  · obtain ⟨θ, rfl⟩ := Circle.exp_surjective ζ
    obtain ⟨θ', rfl⟩ := Circle.exp_surjective ζ'
    rw [hc] at hcross
    rw [hc, hc] at heq
    obtain ⟨n, hn⟩ := honce _ _ heq hcross
    refine Circle.exp_eq_exp.2 ⟨n, ?_⟩
    field_simp at hn
    linarith
  · ext q
    constructor
    · rintro ⟨ζ, rfl⟩
      rfl
    · intro hq
      exact ⟨q.1, Prod.ext rfl (Eq.symm hq)⟩

/-- **On the torus the second bracelet is taut.**  On the torus without marked points, for the
loop `Circle × {1}`: in every instance of the relation for `k = 2` the third member is a diagram
`B` with exactly one crossing, and that is the least possible number: a curve diagram `C` that
is the image of a single loop `c`, run once away from the crossings and freely homotopic to the
loop run twice, `ζ ↦ (ζ ^ 2, 1)` or `ζ ↦ (ζ ^ (-2), 1)`, has at least one crossing. -/
theorem IsBangleBandBracelet.ncard_isCrossing_le_torus_two
    {x y z : Diagram (∅ : Set (Circle × Circle)) →₀ ℚ}
    (h : IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
      x y z) :
    ∃ B : Diagram (∅ : Set (Circle × Circle)), z = Finsupp.single B 1 ∧
      {p | IsCrossing ∅ (B : Set (Circle × Circle)) p}.ncard = 1 ∧
      ∀ (C : Set (Circle × Circle)) (c : C(Circle, Circle × Circle)),
        IsCurveDiagram (∅ : Set (Circle × Circle)) C → range c = C →
        (∀ ζ ζ', c ζ = c ζ' → ζ = ζ' ∨ IsCrossing ∅ C (c ζ)) →
        c.Homotopic ⟨fun ζ : Circle => (ζ ^ (2 : ℤ), (1 : Circle)), by fun_prop⟩ ∨
          c.Homotopic ⟨fun ζ : Circle => (ζ ^ (-2 : ℤ), (1 : Circle)), by fun_prop⟩ →
        1 ≤ {p | IsCrossing ∅ C p}.ncard := by
  obtain ⟨K, B, -, rfl, -, hB⟩ := h.exists_ncard_isCrossing isSimpleLoop_torus_loop two_pos
  refine ⟨B, rfl, hB, fun C c hC _ hinj hc => ?_⟩
  have h2 : (⟨fun ζ : Circle => (ζ ^ (2 : ℤ), (1 : Circle)), by fun_prop⟩ :
      C(Circle, Circle × Circle)) = torusLoop 2 0 := by
    ext1 ζ
    simp [torusLoop_apply]
  have h2' : (⟨fun ζ : Circle => (ζ ^ (-2 : ℤ), (1 : Circle)), by fun_prop⟩ :
      C(Circle, Circle × Circle)) = torusLoop (-2) 0 := by
    ext1 ζ
    simp [torusLoop_apply]
  rw [h2, h2'] at hc
  have hx : ∃ x, IsCrossing ∅ C x := by
    rcases hc with hc | hc
    · exact exists_isCrossing_of_gcd_ne_one hinj (homotopic_torusLoop_iff.1 hc)
        (Or.inl two_ne_zero) (by simp)
    · exact exists_isCrossing_of_gcd_ne_one hinj (homotopic_torusLoop_iff.1 hc)
        (Or.inl (by norm_num)) (by simp)
  obtain ⟨x, hx⟩ := hx
  exact ncard_isCrossing_pos hC hx

/-! ### Classes in the skein algebra -/

/-- The class in `Sk(Σ) ⊗ ℚ` of a member of `QD(Σ)`: the additive map that sends the diagram `K`
with the coefficient `a` to `⟨K⟩ ⊗ a`. -/
noncomputable def diagramClass (M : Set S) : (Diagram M →₀ ℚ) →+ SkeinAlgebra M ⊗[ℤ] ℚ :=
  Finsupp.liftAddHom fun K : Diagram M =>
    (TensorProduct.mk ℤ (SkeinAlgebra M) ℚ (SkeinAlgebra.mk M K)).toAddMonoidHom

/-- The class of a diagram with a coefficient. -/
theorem diagramClass_single (M : Set S) (K : Diagram M) (a : ℚ) :
    diagramClass M (Finsupp.single K a) = SkeinAlgebra.mk M K ⊗ₜ[ℤ] a := by
  simp [diagramClass]

/-- The class in `Sk(Σ) ⊗ ℚ` of the band of a simple loop is a `k`-th band of the loop in the
sense of `MarkedSurface.IsBand`. -/
theorem IsBangleBandBracelet.isBand {M L : Set S} {k : ℕ} {x y z : Diagram M →₀ ℚ}
    (h : IsBangleBandBracelet M L k x y z) (hL : IsSimpleLoop M L) (hk : 0 < k) :
    IsBand M L k (diagramClass M y) := by
  obtain ⟨-, ⟨φ, θ, t, D, hD, rfl⟩, -⟩ := (isBangleBandBracelet_iff_of_pos hL hk).1 h
  refine ⟨hL, φ, θ, t, fun σ => (D σ : Set S), hD, ?_⟩
  simp only [map_sum, diagramClass_single, bandAverage]

/-- The classes for `k = 0`: `Bang_0 = 1`, `Band_0 = 1` and `Brac_0 = 2` in `Sk(Σ) ⊗ ℚ`. -/
theorem IsBangleBandBracelet.diagramClass_zero {M C : Set S} {x y z : Diagram M →₀ ℚ}
    (h : IsBangleBandBracelet M C 0 x y z) :
    diagramClass M x = 1 ∧ diagramClass M y = 1 ∧ diagramClass M z = 2 := by
  obtain ⟨-, E, hE, rfl, rfl, rfl⟩ := isBangleBandBracelet_zero_iff.1 h
  have h1 : SkeinAlgebra.mk M (E : Set S) = 1 := by rw [hE, SkeinAlgebra.mk_empty]
  simp only [diagramClass_single, h1]
  refine ⟨Algebra.TensorProduct.one_def.symm, Algebra.TensorProduct.one_def.symm, ?_⟩
  rw [← one_add_one_eq_two, TensorProduct.tmul_add,
    show (1 : SkeinAlgebra M) ⊗ₜ[ℤ] (1 : ℚ) = 1 from Algebra.TensorProduct.one_def.symm,
    one_add_one_eq_two]

/-- The class of the bangle of a simple loop `L` is `⟨L⟩ ^ k`. -/
theorem IsBangleBandBracelet.diagramClass_bangle [T2Space S] {M L : Set S} {k : ℕ}
    {x y z : Diagram M →₀ ℚ} (h : IsBangleBandBracelet M L k x y z) (hL : IsSimpleLoop M L) :
    diagramClass M x = (SkeinAlgebra.mk M L ^ k) ⊗ₜ[ℤ] 1 := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · rw [h.diagramClass_zero.1, pow_zero]
    exact Algebra.TensorProduct.one_def
  · obtain ⟨⟨K, hK, rfl⟩, -⟩ := (isBangleBandBracelet_iff_of_pos hL hk).1 h
    rw [diagramClass_single, hK.mk_eq_pow]

/-- The class of the first bracelet of a simple loop `L` is `⟨L⟩`, and the first bangle is a
diagram ambient isotopic to `L`. -/
theorem IsBangleBandBracelet.diagramClass_one [T2Space S] {M L : Set S}
    {x y z : Diagram M →₀ ℚ} (h : IsBangleBandBracelet M L 1 x y z) (hL : IsSimpleLoop M L) :
    diagramClass M z = SkeinAlgebra.mk M L ⊗ₜ[ℤ] 1 ∧
      ∃ K : Diagram M, AmbientIsotopic M L K ∧ x = Finsupp.single K 1 := by
  obtain ⟨⟨K, hK, rfl⟩, -, B, hB, rfl⟩ := (isBangleBandBracelet_iff_of_pos hL one_pos).1 h
  exact ⟨by rw [diagramClass_single, hB.mk_eq_bracelet_single_one.1],
    K, (isBangle_one_iff.1 hK).2, rfl⟩

/-- **`Bang_k(A) = Band_k(A) = Brac_k(A) = ⟨A⟩ ^ k`.**  For a simple arc `A` the three members
coincide, and their class in `Sk(Σ) ⊗ ℚ` is the power `⟨A⟩ ^ k` of the class of `A`. -/
theorem IsBangleBandBracelet.diagramClass_arc [T2Space S] {M A : Set S} {k : ℕ}
    {x y z : Diagram M →₀ ℚ} (h : IsBangleBandBracelet M A k x y z) (hA : IsSimpleArc M A) :
    y = x ∧ z = x ∧ diagramClass M x = (SkeinAlgebra.mk M A ^ k) ⊗ₜ[ℤ] 1 := by
  obtain ⟨-, K, hK, rfl, rfl, rfl⟩ := (isBangleBandBracelet_iff_of_isSimpleArc hA).1 h
  exact ⟨rfl, rfl, by rw [diagramClass_single, (hK.mk_eq_pow hA.1).2]⟩

/-- **Example 4.2 of the source on the torus.**  With `z` the class of the loop `Circle × {1}`
of the torus without marked points: the class of its second bangle is `z²`, and the class of
its second band is `z² - 1`, the average of `z²` and of the class `z² - 2` of the loop that
runs twice around. -/
theorem diagramClass_torus_two :
    ∃ x y z : Diagram (∅ : Set (Circle × Circle)) →₀ ℚ,
      IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2 x y z ∧
      diagramClass ∅ x =
        (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2)
          ⊗ₜ[ℤ] 1 ∧
      diagramClass ∅ y =
        (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 1)
          ⊗ₜ[ℤ] 1 := by
  obtain ⟨K, T, B, hK, hT, -, h⟩ := isBangleBandBracelet_torus_two
  refine ⟨_, _, _, h, ?_, ?_⟩
  · rw [diagramClass_single, hK, mk_torusDoubleParallel]
  · rw [map_add, diagramClass_single, diagramClass_single, hK, hT, mk_torusDoubleParallel,
      mk_torusDouble, ← TensorProduct.add_tmul]
    set w := SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
    have h2 : w ^ 2 + (w ^ 2 - 2) = (2 : ℤ) • (w ^ 2 - 1) := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h2, TensorProduct.smul_tmul]
    norm_num

/-- **Example 4.2 of the source on the torus: `Brac_2(L) = z² - 2`.**  With `z` the class of
the loop `Circle × {1}` of the torus without marked points, and `x`, `y` the angles of the two
factors: the loop `T` that runs twice around, the set `|y| = min |x| 2`, is itself a second
bracelet of the loop, so the diagram `K` of the two parallel loops `|y| = max (min |x| 2) 1`,
the average `(K + T) / 2` and `T` are a second bangle, a second band and a second bracelet; the
class of this bracelet in `Sk(Σ) ⊗ ℚ` is `z² - 2`; and it is taut, a `C_{2,0}` in the sense of
`MarkedSurface.IsTorusLoopClass`: a single loop freely homotopic to the loop run twice, with the
fewest crossings among these. -/
theorem isBangleBandBracelet_torus_two_double :
    ∃ K T : Diagram (∅ : Set (Circle × Circle)),
      (K : Set (Circle × Circle)) =
        {q : Circle × Circle | |(q.2 : ℂ).arg| = max (min |(q.1 : ℂ).arg| 2) 1} ∧
      (T : Set (Circle × Circle)) =
        {q : Circle × Circle | |(q.2 : ℂ).arg| = min |(q.1 : ℂ).arg| 2} ∧
      IsBangleBandBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
        (Finsupp.single K 1) (Finsupp.single K (1 / 2) + Finsupp.single T (1 / 2))
        (Finsupp.single T 1) ∧
      diagramClass ∅ (Finsupp.single T 1) =
        (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 2)
          ⊗ₜ[ℤ] 1 ∧
      IsTorusLoopClass 2 0 (T : Set (Circle × Circle)) := by
  obtain ⟨K, T, B, D, hK, hT, -, hD1, hDs, hbangle, hband, -⟩ := exists_torus_two
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  have hbrac : IsBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
      (T : Set (Circle × Circle)) := hT ▸ isBracelet_torusDouble
  refine ⟨K, T, hK, hT, (isBangleBandBracelet_iff_of_pos isSimpleLoop_torus_loop
    two_pos).2 ⟨⟨K, hbangle, rfl⟩, ⟨torusWideAnnulus, 2, _, D, hband, ?_⟩, T, hbrac, rfl⟩, ?_,
    ?_⟩
  · rw [huniv, Finset.sum_pair (by decide), hD1, hDs]
    norm_num [Nat.factorial]
  · rw [diagramClass_single, hT, mk_torusDouble]
  · rw [hT]
    exact isTorusLoopClass_double

section disc

variable {M : Set (Metric.closedBall (0 : ℂ) 1)}

/-- In the closed unit disc with marked points on the unit circle, among them `1` and `-1`: the
second bangle, band and bracelet of the real diameter are all three the lens made of the
diameter and of the circular arc through `1`, `i / 3` and `-1`, and its class is the square
`⟨A⟩ ^ 2` of the class of the diameter. -/
theorem isBangleBandBracelet_discDiameter_two (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsBangleBandBracelet M discDiameter 2
        (Finsupp.single ⟨discDiameter ∪ discArc, (mk_disc_lens hM h1).2.1⟩ 1)
        (Finsupp.single ⟨discDiameter ∪ discArc, (mk_disc_lens hM h1).2.1⟩ 1)
        (Finsupp.single ⟨discDiameter ∪ discArc, (mk_disc_lens hM h1).2.1⟩ 1) ∧
      diagramClass M (Finsupp.single ⟨discDiameter ∪ discArc, (mk_disc_lens hM h1).2.1⟩ 1) =
        (SkeinAlgebra.mk M discDiameter ^ 2) ⊗ₜ[ℤ] 1 :=
  ⟨(isBangleBandBracelet_iff_of_isSimpleArc (isSimpleArc_discDiameter hM h1)).2
      ⟨two_pos, _, isArcPower_two_disc_lens hM h1, rfl, rfl, rfl⟩,
    by rw [diagramClass_single, (mk_disc_lens_eq_sq hM h1).2.2.1]⟩

/-- The first bangle, band and bracelet of the real diameter are the diameter. -/
theorem isBangleBandBracelet_discDiameter_one (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M) :
    IsBangleBandBracelet M discDiameter 1
      (Finsupp.single ⟨discDiameter, (isSimpleArc_discDiameter hM h1).1⟩ 1)
      (Finsupp.single ⟨discDiameter, (isSimpleArc_discDiameter hM h1).1⟩ 1)
      (Finsupp.single ⟨discDiameter, (isSimpleArc_discDiameter hM h1).1⟩ 1) :=
  (isBangleBandBracelet_iff_of_isSimpleArc (isSimpleArc_discDiameter hM h1)).2
    ⟨one_pos, _, isArcPower_one_iff.2 (ambientIsotopic_refl _ _), rfl, rfl, rfl⟩

/-- The diameter itself is not its second bangle, band or bracelet. -/
theorem not_isBangleBandBracelet_discDiameter_two (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M)
    (y z : Diagram M →₀ ℚ) :
    ¬ IsBangleBandBracelet M discDiameter 2
      (Finsupp.single ⟨discDiameter, (isSimpleArc_discDiameter hM h1).1⟩ 1) y z := fun h => by
  obtain ⟨-, K, hK, hx, -⟩ :=
    (isBangleBandBracelet_iff_of_isSimpleArc (isSimpleArc_discDiameter hM h1)).1 h
  have hKd : K = ⟨discDiameter, (isSimpleArc_discDiameter hM h1).1⟩ :=
    (Finsupp.single_left_injective one_ne_zero hx).symm
  rw [hKd] at hK
  exact not_isArcPower_two_discDiameter hM h1 hK

/-- For an arc and `k = 0` the relation does not hold: the source defines the three members of
an arc for `k > 0` only. -/
theorem not_isBangleBandBracelet_discDiameter_zero (hM : ∀ x ∈ M, ‖(x : ℂ)‖ = 1)
    (h1 : ∀ x : Metric.closedBall (0 : ℂ) 1, (x : ℂ) = 1 ∨ (x : ℂ) = -1 → x ∈ M)
    (x y z : Diagram M →₀ ℚ) : ¬ IsBangleBandBracelet M discDiameter 0 x y z := fun h =>
  lt_irrefl 0 ((isBangleBandBracelet_iff_of_isSimpleArc (isSimpleArc_discDiameter hM h1)).1 h).1

end disc

end MarkedSurface
