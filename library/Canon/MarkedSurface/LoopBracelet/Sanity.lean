/-
Tests for the bracelets of a loop on a marked surface.
-/
import Canon.MarkedSurface.LoopBracelet
import Canon.MarkedSurface.LoopBangle.Sanity
import Canon.Lemmas.MarkedSurface.Bracelet.Diagram
import Canon.Lemmas.MarkedSurface.Bracelet.Torus
import Canon.Lemmas.MarkedSurface.Bracelet.Isotopy
import Canon.Lemmas.MarkedSurface.Bracelet.TorusDouble

/-!
# Tests for the bracelets of a loop

* a `k`-th bracelet is a curve diagram with exactly `k - 1` crossings, which is connected and
  contains no marked point; so the number `k` is determined by the bracelet;
* it travels `k` times around the loop: it is the image of a closed curve of period `k` that can
  be deformed, through closed curves of period `k` off the marked points, to a curve that runs
  once around the loop in each unit of time;
* a loop that has a bracelet is a simple closed curve, a curve diagram without crossings, and
  it has a `k`-th bracelet for every `k > 0` in each of its annular neighbourhoods; two `k`-th
  bracelets in one annular neighbourhood are joined by a family of `k`-th bracelets;
* a first bracelet of a loop is ambient isotopic to the loop; its class in the skein algebra is
  the class of the loop, the bracelet of the lamination with the single curve `L` of weight `1`,
  and it is a first bangle of the loop;
* example: on the torus the curve `t ↦ (exp (2 π i t), exp (i h t))`, for the standard profile
  `h` of period `k`, is a `k`-th bracelet of the loop `Circle × {1}`; for `k = 2` it has one
  crossing;
* value: on the torus the loop `|y| = min |x| 2`, which runs twice around the first factor, is
  a second bracelet of the loop `Circle × {1}`, and its class in the skein algebra is `z² - 2`,
  where `z` is the class of the loop (Example 4.2 of the source);
* the image of a bracelet under a homeomorphism is a bracelet of the image of the loop;
* what is no bracelet: nothing is a bracelet with `k = 0`; a loop is its own `k`-th bracelet only
  for `k = 1`; a `k`-th bangle with `k ≥ 2`, `k` parallel copies of a loop, is not a bracelet of
  any loop, and neither are the two parallel loops of the torus.
-/

namespace MarkedSurface

open Set Topology
open scoped Real ContDiff

variable {S : Type*} [TopologicalSpace S]

/-! ### The curve of a bracelet -/

/-- A bracelet is a curve diagram. -/
theorem IsBracelet.isCurveDiagram {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B) :
    IsCurveDiagram M B := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, -⟩, ⟨hs, hper, hI, hpos, hneg⟩, rfl⟩ := h
  exact isCurveDiagram_range_annulus hc ho hM hk (hs.of_le (mod_cast le_top)) hper hI hpos hneg

/-- A `k`-th bracelet has exactly `k - 1` crossings: they form a finite set with `k - 1`
elements. -/
theorem IsBracelet.exists_finset_isCrossing {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B) :
    ∃ T : Finset S, T.card = k - 1 ∧ ∀ p, IsCrossing M B p ↔ p ∈ T := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, -⟩, ⟨hs, hper, hI, hpos, hneg⟩, rfl⟩ := h
  exact exists_finset_isCrossing_range_annulus hc ho hM hk (hs.of_le (mod_cast le_top)) hper hI
    hpos hneg

/-- The number of the crossings of a `k`-th bracelet is `k - 1`. -/
theorem IsBracelet.ncard_isCrossing {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B) :
    {p : S | IsCrossing M B p}.ncard = k - 1 := by
  obtain ⟨T, hT, hiff⟩ := h.exists_finset_isCrossing
  have hset : {p : S | IsCrossing M B p} = ↑T := by
    ext p
    exact hiff p
  rw [hset, ncard_coe_finset, hT]

/-- A first bracelet has no crossing. -/
theorem IsBracelet.not_isCrossing_of_one {M L B : Set S} (h : IsBracelet M L 1 B) (p : S) :
    ¬ IsCrossing M B p := by
  obtain ⟨T, hT, hiff⟩ := h.exists_finset_isCrossing
  rw [hiff, Finset.card_eq_zero.1 hT]
  exact Finset.notMem_empty p

/-- The number `k` is determined by the bracelet: a diagram that is a `k`-th bracelet of one
loop and a `j`-th bracelet of another one has `k = j`. -/
theorem IsBracelet.eq_of_isBracelet {M L L' B : Set S} {k j : ℕ} (h : IsBracelet M L k B)
    (h' : IsBracelet M L' j B) : k = j := by
  have h1 := h.ncard_isCrossing
  have h2 := h'.ncard_isCrossing
  have h3 := h.1
  have h4 := h'.1
  omega

/-- A bracelet is connected. -/
theorem IsBracelet.isConnected {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B) :
    IsConnected B := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, -⟩, ⟨hs, hper, hI, hpos, hneg⟩, rfl⟩ := h
  exact isConnected_range (continuous_curve_annulus hc hs.continuous hI)

/-- A bracelet contains no marked point. -/
theorem IsBracelet.inter_marked {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B) :
    B ∩ M = ∅ := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, -⟩, ⟨hs, hper, hI, hpos, hneg⟩, rfl⟩ := h
  rw [eq_empty_iff_forall_notMem]
  rintro p ⟨hp, hpM⟩
  exact notMem_of_mem_range_annulus hM hI hp hpM

/-- A bracelet travels `k` times around the loop: it is the image of a closed curve of period
`k` which is deformed, through closed curves of period `k` that avoid the marked points, to a
curve that runs around the loop once in each unit of time. -/
theorem IsBracelet.exists_homotopy {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B) :
    ∃ F : unitInterval × ℝ → S, Continuous F ∧ (∀ s t, F (s, t + k) = F (s, t)) ∧
      (∀ x, F x ∉ M) ∧ (range fun t => F (1, t)) = B ∧ (range fun t => F (0, t)) = L ∧
      ∀ t t' : ℝ, F (0, t) = F (0, t') ↔ ∃ n : ℤ, t = t' + n := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, rfl⟩, ⟨hs, hper, hI, hpos, hneg⟩, rfl⟩ := h
  have h0 : ((0 : unitInterval) : ℝ) = 0 := rfl
  have hmem : ∀ x : unitInterval × ℝ,
      (Circle.exp (2 * π * x.2), (x.1 : ℝ) * f x.2) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := by
    intro x
    refine ⟨mem_univ _, ?_⟩
    have h1 := x.1.2.1
    have h2 := x.1.2.2
    have h3 := (hI x.2).1
    have h4 := (hI x.2).2
    constructor <;> nlinarith
  refine ⟨fun x => c (Circle.exp (2 * π * x.2), (x.1 : ℝ) * f x.2), ?_, fun s t => ?_, fun x => ?_,
    ?_, ?_, fun t t' => ?_⟩
  · have hf := hs.continuous
    exact (continuousOn_annulus hc).comp_continuous (by fun_prop) hmem
  · have h1 := exp_two_pi_add_int t (k : ℤ)
    rw [Int.cast_natCast] at h1
    change c (Circle.exp (2 * π * (t + k)), (s : ℝ) * f (t + k)) = _
    rw [hper t, h1]
  · exact fun hx => disjoint_left.1 hM ⟨_, hmem x, rfl⟩ hx
  · simp
  · ext p
    simp only [mem_range, h0, zero_mul]
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨(Circle.exp (2 * π * t), 0), ⟨mem_univ _, rfl⟩, rfl⟩
    · rintro ⟨⟨u, y⟩, ⟨-, hy⟩, rfl⟩
      obtain rfl : y = 0 := hy
      obtain ⟨θ, rfl⟩ := Circle.exp_surjective u
      exact ⟨θ / (2 * π), by rw [mul_div_cancel₀ _ Real.two_pi_pos.ne']⟩
  · simp only [h0, zero_mul]
    constructor
    · intro heq
      have h1 := injOn_annulus hc (show (Circle.exp (2 * π * t), (0 : ℝ)) ∈
        (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 from ⟨mem_univ _, by simp⟩)
        (show (Circle.exp (2 * π * t'), (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 from
          ⟨mem_univ _, by simp⟩) heq
      exact exp_two_pi_eq_iff.1 (congrArg Prod.fst h1)
    · rintro ⟨n, rfl⟩
      rw [exp_two_pi_add_int]

/-! ### The loop of a bracelet -/

/-- A loop that has a bracelet is a curve diagram. -/
theorem IsBracelet.isCurveDiagram_loop {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B) :
    IsCurveDiagram M L := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, rfl⟩, -, -⟩ := h
  exact isCurveDiagram_core_annulus hc ho hM

/-- A loop that has a bracelet has no crossing. -/
theorem IsBracelet.not_isCrossing_loop {M L B : Set S} {k : ℕ} (h : IsBracelet M L k B)
    (p : S) : ¬ IsCrossing M L p := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, rfl⟩, -, -⟩ := h
  exact not_isCrossing_core_annulus hc ho p

/-- A loop that has a bracelet is a simple closed curve that contains no marked point: the image
of an embedding of the circle. -/
theorem IsBracelet.exists_isEmbedding_circle {M L B : Set S} {k : ℕ}
    (h : IsBracelet M L k B) :
    ∃ γ : Circle → S, IsEmbedding γ ∧ range γ = L ∧ L ∩ M = ∅ := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, rfl⟩, -, -⟩ := h
  have hsub : (univ : Set Circle) ×ˢ ({0} : Set ℝ) ⊆ univ ×ˢ Icc (-1 : ℝ) 1 :=
    prod_mono le_rfl (by simp)
  refine ⟨fun u => c (u, 0), ?_, ?_, ?_⟩
  · have h1 : IsEmbedding fun u : Circle =>
        (⟨(u, 0), mem_univ _, by simp⟩ : ↥((univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1)) :=
      IsEmbedding.of_comp (by fun_prop) continuous_subtype_val
        (isEmbedding_prodMkLeft (0 : ℝ))
    exact hc.comp h1
  · ext p
    simp
  · rw [eq_empty_iff_forall_notMem]
    rintro p ⟨hp, hpM⟩
    exact disjoint_left.1 hM (image_mono hsub hp) hpM

/-- A loop is its own `k`-th bracelet only for `k = 1`: for `k ≥ 2` a bracelet has crossings. -/
theorem IsBracelet.eq_one_of_self {M L : Set S} {k : ℕ} (h : IsBracelet M L k L) : k = 1 := by
  have h1 := h.ncard_isCrossing
  have h2 : {p : S | IsCrossing M L p} = ∅ :=
    eq_empty_iff_forall_notMem.2 fun p hp => h.not_isCrossing_loop p hp
  rw [h2, ncard_empty] at h1
  have h3 := h.1
  omega

/-! ### The first bracelet -/

/-- A first bracelet of a loop on a Hausdorff surface is ambient isotopic to the loop. -/
theorem IsBracelet.ambientIsotopic_of_one [T2Space S] {M L B : Set S}
    (h : IsBracelet M L 1 B) : AmbientIsotopic M L B := by
  obtain ⟨-, c, f, ⟨hc, ho, hM, rfl⟩, ⟨hs, hper, hI, -, -⟩, rfl⟩ := h
  exact ambientIsotopic_core_range_annulus hc ho hM hs.continuous (by simpa using hper) hI

/-- The class of a first bracelet of a loop `L` in the skein algebra is the class of `L`, which
is the bracelet of the lamination that consists of the curve `L` with weight `1`. -/
theorem IsBracelet.mk_eq_bracelet_single_one [T2Space S] {M L B : Set S}
    (h : IsBracelet M L 1 B) :
    SkeinAlgebra.mk M B = SkeinAlgebra.mk M L ∧
      SkeinAlgebra.mk M B = bracelet M (Finsupp.single L 1) := by
  have h1 : SkeinAlgebra.mk M B = SkeinAlgebra.mk M L :=
    (SkeinAlgebra.mk_eq_of_ambientIsotopic h.isCurveDiagram_loop h.isCurveDiagram
      h.ambientIsotopic_of_one).symm
  exact ⟨h1, by rw [(LaminationSanity.bangle_band_bracelet_single_one M L).2.2, h1]⟩

/-- A first bracelet of a simple loop is a first bangle of it: both are the loop, up to
isotopy. -/
theorem IsBracelet.isBangle_one [T2Space S] {M L B : Set S} (h : IsBracelet M L 1 B)
    (hL : IsSimpleLoop M L) : IsBangle M L 1 B :=
  isBangle_one_iff.2 ⟨hL, h.ambientIsotopic_of_one⟩

/-! ### Existence and examples -/

/-- Nothing is a `0`-th bracelet. -/
theorem not_isBracelet_zero (M L B : Set S) : ¬ IsBracelet M L 0 B := fun h => lt_irrefl 0 h.1

/-- A loop has a `k`-th bracelet, for every `k > 0`, in each of its annular neighbourhoods. -/
theorem exists_isBracelet {M L : Set S} {c : Circle × ℝ → S}
    (hc : IsAnnularNeighbourhood M L c) {k : ℕ} (hk : 0 < k) : ∃ B : Set S, IsBracelet M L k B :=
  ⟨_, hk, c, braceletProfile k, hc, ⟨contDiff_braceletProfile hk, periodic_braceletProfile hk,
    braceletProfile_mem_Ioo hk, fun _ ht => deriv_braceletProfile_pos hk ht,
    fun _ ht => deriv_braceletProfile_neg hk ht⟩, rfl⟩

/-- The profiles of the `k`-th bracelets form a convex set. -/
theorem IsBraceletProfile.combo {k : ℕ} {h h' : ℝ → ℝ} (hh : IsBraceletProfile k h)
    (hh' : IsBraceletProfile k h') (s : unitInterval) :
    IsBraceletProfile k fun t => (1 - (s : ℝ)) * h t + s * h' t := by
  obtain ⟨hs, hper, hI, hpos, hneg⟩ := hh
  obtain ⟨hs', hper', hI', hpos', hneg'⟩ := hh'
  have h0 := s.2.1
  have h1 := s.2.2
  have key : ∀ a b : ℝ, 0 < a → 0 < b → 0 < (1 - (s : ℝ)) * a + s * b := by
    intro a b ha hb
    have h2 : 0 ≤ (s : ℝ) * b := mul_nonneg h0 hb.le
    rcases eq_or_lt_of_le h1 with h3 | h3
    · rw [h3]
      linarith
    · have h4 := mul_pos (sub_pos.2 h3) ha
      linarith
  have hd : ∀ t, deriv (fun t => (1 - (s : ℝ)) * h t + s * h' t) t =
      (1 - (s : ℝ)) * deriv h t + s * deriv h' t := fun t =>
    ((((hs.differentiable (by simp)) t).hasDerivAt.const_mul (1 - (s : ℝ))).add
      (((hs'.differentiable (by simp)) t).hasDerivAt.const_mul (s : ℝ))).deriv
  refine ⟨(contDiff_const.mul hs).add (contDiff_const.mul hs'), fun t => ?_, fun t => ?_,
    fun t ht => ?_, fun t ht => ?_⟩
  · change (1 - (s : ℝ)) * h (t + k) + s * h' (t + k) = _
    rw [hper t, hper' t]
  · have h2 := key (h t + 1) (h' t + 1) (by linarith [(hI t).1]) (by linarith [(hI' t).1])
    have h3 := key (1 - h t) (1 - h' t) (by linarith [(hI t).2]) (by linarith [(hI' t).2])
    constructor <;> linarith
  · rw [hd]
    exact key _ _ (hpos t ht) (hpos' t ht)
  · rw [hd]
    have h2 := key _ _ (neg_pos.2 (hneg t ht)) (neg_pos.2 (hneg' t ht))
    linarith

/-- A bracelet is well defined up to regular isotopy in a given annular neighbourhood: the
`k`-th bracelets with the profiles `h` and `h'` are joined by a family of `k`-th bracelets,
those with the profiles `(1 - s) h + s h'` for `0 ≤ s ≤ 1`, each of which has exactly `k - 1`
crossings. -/
theorem isBracelet_combo {M L : Set S} {c : Circle × ℝ → S} (hc : IsAnnularNeighbourhood M L c)
    {k : ℕ} (hk : 0 < k) {h h' : ℝ → ℝ} (hh : IsBraceletProfile k h)
    (hh' : IsBraceletProfile k h') (s : unitInterval) :
    IsBracelet M L k
        (range fun t : ℝ => c (Circle.exp (2 * π * t), (1 - (s : ℝ)) * h t + s * h' t)) ∧
      {p : S | IsCrossing M
        (range fun t : ℝ => c (Circle.exp (2 * π * t), (1 - (s : ℝ)) * h t + s * h' t))
          p}.ncard = k - 1 := by
  have h1 : IsBracelet M L k
      (range fun t : ℝ => c (Circle.exp (2 * π * t), (1 - (s : ℝ)) * h t + s * h' t)) :=
    ⟨hk, c, _, hc, hh.combo hh' s, rfl⟩
  exact ⟨h1, h1.ncard_isCrossing⟩

/-- On the torus without marked points the curve `t ↦ (exp (2 π i t), exp (i h t))`, for the
standard profile `h` of period `k`, is a `k`-th bracelet of the loop `Circle × {1}`. -/
theorem isBracelet_torus {k : ℕ} (hk : 0 < k) :
    IsBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} k
      (range fun t : ℝ => (Circle.exp (2 * π * t), Circle.exp (braceletProfile k t))) :=
  ⟨hk, torusAnnulus, braceletProfile k, ⟨isEmbedding_torusAnnulus, isOpen_image_torusAnnulus,
    disjoint_empty _, image_torusAnnulus_core⟩, ⟨contDiff_braceletProfile hk,
    periodic_braceletProfile hk, braceletProfile_mem_Ioo hk,
    fun _ ht => deriv_braceletProfile_pos hk ht, fun _ ht => deriv_braceletProfile_neg hk ht⟩,
    rfl⟩

/-- The second bracelet of the loop `Circle × {1}` of the torus with the standard profile has
exactly one crossing, and the first one has none. -/
theorem ncard_isCrossing_isBracelet_torus :
    (∃ B, IsBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2 B ∧
        ∃ p₀, ∀ p, IsCrossing (∅ : Set (Circle × Circle)) B p ↔ p = p₀) ∧
      ∃ B, IsBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 1 B ∧
        ∀ p, ¬ IsCrossing (∅ : Set (Circle × Circle)) B p := by
  refine ⟨⟨_, isBracelet_torus two_pos, ?_⟩, _, isBracelet_torus one_pos,
    (isBracelet_torus one_pos).not_isCrossing_of_one⟩
  obtain ⟨T, hT, hiff⟩ := (isBracelet_torus two_pos).exists_finset_isCrossing
  obtain ⟨p₀, rfl⟩ := Finset.card_eq_one.1 hT
  exact ⟨p₀, fun p => by rw [hiff, Finset.mem_singleton]⟩

/-- **Example 4.2 of the source on the torus: `Brac_2(L) = z² - 2`.**  On the torus without
marked points, in the angles `x` and `y` of the two factors, the set `|y| = min |x| 2` is the
loop that runs twice around the first factor and crosses itself once.  It is a second bracelet
of the loop `Circle × {1}`, and its class in the skein algebra is `z² - 2`, where `z` is the
class of the loop: the case `n = 2` of `Brac_n(L) = T_n(⟨L⟩)`, Proposition 4.4 of the source. -/
theorem isBracelet_torus_two_class :
    IsBracelet (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
        {q : Circle × Circle | |(q.2 : ℂ).arg| = min |(q.1 : ℂ).arg| 2} ∧
      SkeinAlgebra.mk (∅ : Set (Circle × Circle))
          {q : Circle × Circle | |(q.2 : ℂ).arg| = min |(q.1 : ℂ).arg| 2} =
        SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 2 :=
  ⟨isBracelet_torusDouble, mk_torusDouble⟩

/-- The image of a bracelet under a homeomorphism of surfaces is a bracelet of the image of the
loop. -/
theorem IsBracelet.image {T : Type*} [TopologicalSpace T] (g : S ≃ₜ T) {M L B : Set S} {k : ℕ}
    (h : IsBracelet M L k B) : IsBracelet (g '' M) (g '' L) k (g '' B) := by
  obtain ⟨hk, c, f, ⟨hc, ho, hM, rfl⟩, hf, rfl⟩ := h
  refine ⟨hk, fun q => g (c q), f, ⟨g.isEmbedding.comp hc, ?_, ?_, ?_⟩, hf, ?_⟩
  · rw [← image_image g c]
    exact g.isOpenMap _ ho
  · rw [← image_image g c]
    exact (disjoint_image_iff g.injective).2 hM
  · rw [← image_image g c]
  · rw [← range_comp]
    rfl

/-! ### What is not a bracelet -/

/-- A `k`-th bangle with `k ≥ 2`, which consists of `k` parallel copies of a loop, is not a
bracelet of any loop: a bracelet is connected. -/
theorem IsBangle.not_isBracelet [T2Space S] {M L K : Set S} {k : ℕ} (h : IsBangle M L k K)
    (hk : 2 ≤ k) (L' : Set S) (j : ℕ) : ¬ IsBracelet M L' j K := fun h' => by
  have h1 := h.isConnected_iff.1 h'.isConnected
  omega

/-- The two parallel loops of the torus are not a bracelet of any loop. -/
theorem not_isBracelet_torusDoubleParallel (L : Set (Circle × Circle)) (k : ℕ) :
    ¬ IsBracelet (∅ : Set (Circle × Circle)) L k torusDoubleParallel :=
  isBangle_torusDoubleParallel.1.not_isBracelet le_rfl L k

end MarkedSurface
