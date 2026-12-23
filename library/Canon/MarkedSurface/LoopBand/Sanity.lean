/-
Tests for the bands of a simple loop on a marked surface.
-/
import Canon.MarkedSurface.LoopBand
import Canon.MarkedSurface.LoopBangle.Sanity
import Canon.Lemmas.MarkedSurface.Band.Identity
import Canon.Lemmas.MarkedSurface.Band.Torus
import Canon.Lemmas.MarkedSurface.Band.Plane
import Canon.Lemmas.MarkedSurface.Band.MarkedComplement
import Canon.Lemmas.MarkedSurface.Bracelet.Diagram
import Canon.Lemmas.FurtherNotions.Band.Class
import Mathlib.RingTheory.TensorProduct.Basic

/-!
# Tests for the bands of a simple loop

* the average: `k!` times the average of a family is the sum of its classes; the average of a
  constant family is the class of its member; for `k = 0` and `k = 1` the average is the class
  of the single diagram, and for `k = 2` it is half the sum of the two classes;
* band diagrams: a band diagram is a curve diagram without marked points that contains the
  strands, lies in the annulus and differs from the strands only in the disc around the gap;
  the two ends of a strand are different points; with no strand the only band diagram is the
  empty one; with one strand at the height `0` the loop itself is a band diagram;
* the diagram of the identity has no crossing: it consists of parallel copies of the loop;
* the band is a single element, whatever the annulus, the gap, the heights and the arcs: it is the
  value of the Chebyshev polynomial `U_k` at `⟨L⟩`, so that its coefficients are integers; on an
  oriented surface every simple loop has exactly one `k`-th band;
* the values `Band_0(L) = 1` and `Band_1(L) = ⟨L⟩`, in every annular neighbourhood of a simple
  loop;
* Example 4.2 of the source on the torus: in the annulus `|y| ≤ 3` around the loop
  `Circle × {1}`, the two parallel loops are the diagram of the identity and the loop that runs
  twice around is the diagram of the transposition, so that `z² - 1` is a second band of the
  loop with class `z`; this is the band of the lamination with the loop of weight `2`, which is
  taken by its value `U_2(z)`; the diagram of the identity is a second bangle of the loop;
* the first and the second band of that loop with their diagrams: with one strand the loop
  itself is the diagram, and a curve whose joining arc leaves the annulus is none; with two
  strands the two diagrams are told apart by their permutations, and half the sum of their
  classes is a band;
* the unit circle of the plane with the origin marked has its class as a first band;
* what is no band diagram, and what has no band: the two parallel loops of the torus are not a
  diagram of the transposition; the unit circle of the plane without marked points, which
  bounds a disc, and the loop that runs twice around the torus, which crosses itself, have no
  bands; a simple loop all of whose neighbours are marked has no band, as no annulus around it
  is free of marked points.
-/

namespace MarkedSurface

open Set Topology
open scoped Real TensorProduct

variable {S : Type*} [TopologicalSpace S]

/-! ### The average -/

/-- `k!` times the average of a family of diagrams indexed by the permutations of `k` letters is
the sum of their classes. -/
theorem factorial_smul_bandAverage (M : Set S) {k : ℕ} (D : Equiv.Perm (Fin k) → Set S) :
    (k.factorial : ℤ) • bandAverage M D = (∑ σ, SkeinAlgebra.mk M (D σ)) ⊗ₜ[ℤ] (1 : ℚ) := by
  have hk : ((k.factorial : ℤ) • ((k.factorial : ℚ)⁻¹) : ℚ) = 1 := by
    rw [zsmul_eq_mul, Int.cast_natCast]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)
  rw [bandAverage, ← Finset.sum_zsmul, TensorProduct.sum_tmul]
  refine Finset.sum_congr rfl fun σ _ => ?_
  exact (TensorProduct.tmul_smul _ _ _).symm.trans (by rw [hk])

/-- The average of a constant family is the class of its member. -/
theorem bandAverage_const (M K : Set S) (k : ℕ) :
    bandAverage M (fun _ : Equiv.Perm (Fin k) => K) = SkeinAlgebra.mk M K ⊗ₜ[ℤ] (1 : ℚ) := by
  rw [bandAverage, ← TensorProduct.tmul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul,
    mul_inv_cancel₀ (Nat.cast_ne_zero.2 k.factorial_ne_zero)]

/-- For `k = 0` there is one permutation, and the average is the class of its diagram. -/
theorem bandAverage_zero (M : Set S) (D : Equiv.Perm (Fin 0) → Set S) :
    bandAverage M D = SkeinAlgebra.mk M (D 1) ⊗ₜ[ℤ] (1 : ℚ) := by
  rw [bandAverage, Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 0))]
  simp

/-- For `k = 1` there is one permutation, and the average is the class of its diagram. -/
theorem bandAverage_one (M : Set S) (D : Equiv.Perm (Fin 1) → Set S) :
    bandAverage M D = SkeinAlgebra.mk M (D 1) ⊗ₜ[ℤ] (1 : ℚ) := by
  rw [bandAverage, Fintype.sum_subsingleton _ (1 : Equiv.Perm (Fin 1))]
  simp

/-- For `k = 2` the average is half the sum of the classes of the diagrams of the identity and
of the transposition. -/
theorem bandAverage_two (M : Set S) (D : Equiv.Perm (Fin 2) → Set S) :
    bandAverage M D =
      (SkeinAlgebra.mk M (D 1) + SkeinAlgebra.mk M (D (Equiv.swap 0 1))) ⊗ₜ[ℤ] (1 / 2 : ℚ) := by
  have huniv : (Finset.univ : Finset (Equiv.Perm (Fin 2))) = {1, Equiv.swap 0 1} := by decide
  rw [bandAverage, huniv, Finset.sum_pair (by decide), TensorProduct.add_tmul]
  norm_num

/-! ### Band diagrams -/

section diagrams

variable {M L : Set S} {φ : Circle × ℝ → S} {θ : ℝ} {k : ℕ} {t : Fin k → ℝ}
  {σ : Equiv.Perm (Fin k)} {D : Set S}

/-- A band diagram is a curve diagram. -/
theorem IsBandDiagram.isCurveDiagram (h : IsBandDiagram M L φ θ t σ D) : IsCurveDiagram M D :=
  h.2.2.2.2.2.1

/-- A band diagram contains the strands. -/
theorem IsBandDiagram.strands_subset (h : IsBandDiagram M L φ θ t σ D) :
    φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} ⊆ D := by
  obtain ⟨-, -, -, -, -, -, γ, -, -, rfl⟩ := h
  exact subset_union_left

/-- A band diagram differs from the strands only in the disc around the gap: a point of the
diagram that does not lie in the part of the annulus over the angles of absolute value at most
`θ` lies on a strand. -/
theorem IsBandDiagram.mem_strands (h : IsBandDiagram M L φ θ t σ D) {p : S} (hp : p ∈ D)
    (hp' : p ∉ φ '' {q | |(q.1 : ℂ).arg| ≤ θ ∧ q.2 ∈ Icc (-1 : ℝ) 1}) :
    p ∈ φ '' {q | θ ≤ |(q.1 : ℂ).arg| ∧ q.2 ∈ range t} := by
  obtain ⟨-, -, -, -, -, -, γ, hγ, -, rfl⟩ := h
  rcases hp with hp | hp
  · exact hp
  · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 hp
    exact absurd ((hγ j).2.2.2.2.1 s) hp'

/-- A band diagram lies in the annulus. -/
theorem IsBandDiagram.subset_annulus (h : IsBandDiagram M L φ θ t σ D) :
    D ⊆ φ '' univ ×ˢ Icc (-1 : ℝ) 1 := by
  obtain ⟨-, -, -, -, ht, -, γ, hγ, -, rfl⟩ := h
  refine union_subset (image_mono ?_) (iUnion_subset fun j => ?_)
  · rintro q ⟨-, i, hi⟩
    exact ⟨mem_univ _, hi ▸ Ioo_subset_Icc_self (ht i)⟩
  · rintro _ ⟨s, rfl⟩
    have hsub : {q : Circle × ℝ | |(q.1 : ℂ).arg| ≤ θ ∧ q.2 ∈ Icc (-1 : ℝ) 1} ⊆
        univ ×ˢ Icc (-1 : ℝ) 1 := fun q hq => ⟨mem_univ _, hq.2⟩
    exact image_mono hsub ((hγ j).2.2.2.2.1 s)

/-- A band diagram contains no marked point. -/
theorem IsBandDiagram.inter_marked (h : IsBandDiagram M L φ θ t σ D) : D ∩ M = ∅ :=
  (h.1.2.2.1.mono_left h.subset_annulus).inter_eq

/-- The two ends of a strand of a band diagram are different points. -/
theorem IsBandDiagram.end_ne_end (h : IsBandDiagram M L φ θ t σ D) (j : Fin k) :
    φ (Circle.exp (-θ), t j) ≠ φ (Circle.exp θ, t j) := by
  obtain ⟨hφ, h0, hπ, -, ht, -⟩ := h
  have hj := Ioo_subset_Icc_self (ht j)
  intro heq
  have h1 := congrArg Prod.fst
    (injOn_annulus hφ.1 (x₁ := (Circle.exp (-θ), t j)) (x₂ := (Circle.exp θ, t j))
      ⟨mem_univ _, hj⟩ ⟨mem_univ _, hj⟩ heq)
  exact h0.ne' (eq_zero_of_exp_eq_exp_neg h0.le hπ h1.symm)

/-- With no strand the only band diagram is the empty diagram. -/
theorem isBandDiagram_zero_iff {t : Fin 0 → ℝ} {σ : Equiv.Perm (Fin 0)} :
    IsBandDiagram M L φ θ t σ D ↔ IsAnnularNeighbourhood M L φ ∧ 0 < θ ∧ θ < π ∧ D = ∅ := by
  constructor
  · rintro ⟨hφ, h0, hπ, -, -, -, γ, -, -, rfl⟩
    exact ⟨hφ, h0, hπ, by simp⟩
  · rintro ⟨hφ, h0, hπ, rfl⟩
    exact ⟨hφ, h0, hπ, fun i => i.elim0, fun j => j.elim0, isCurveDiagram_empty M,
      fun j => j.elim0, fun j => j.elim0, fun i => i.elim0, by simp⟩

/-- With one strand at the height `0` and the gap of half-width `1`, the loop itself is a band
diagram: the strand is closed up by the arc of the loop over the gap. -/
theorem IsAnnularNeighbourhood.isBandDiagram_self (hφ : IsAnnularNeighbourhood M L φ)
    (hL : IsCurveDiagram M L) (σ : Equiv.Perm (Fin 1)) :
    IsBandDiagram M L φ 1 (fun _ : Fin 1 => 0) σ L := by
  obtain ⟨hemb, -, -, hcore⟩ := id hφ
  have hinj := injOn_annulus hemb
  have hpi := Real.pi_gt_three
  have harg : ∀ s : unitInterval,
      ((Circle.exp (2 * (s : ℝ) - 1) : Circle) : ℂ).arg = 2 * (s : ℝ) - 1 := fun s =>
    Circle.arg_exp (by linarith [s.2.1]) (by linarith [s.2.2])
  have hmem : ∀ a : Circle, (a, (0 : ℝ)) ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 := fun a =>
    ⟨mem_univ _, by norm_num, by norm_num⟩
  have hγc : Continuous fun s : unitInterval => φ (Circle.exp (2 * (s : ℝ) - 1), 0) :=
    (continuousOn_annulus hemb).comp_continuous (by fun_prop) fun s => hmem _
  have hγi : Function.Injective fun s : unitInterval => φ (Circle.exp (2 * (s : ℝ) - 1), 0) :=
    fun s s' h => by
      have h1 := congrArg (fun q : Circle × ℝ => (q.1 : ℂ).arg) (hinj (hmem _) (hmem _) h)
      simp only [harg] at h1
      exact Subtype.ext (by linarith)
  refine ⟨hφ, one_pos, by linarith, Subsingleton.strictMono _,
    fun _ => ⟨by norm_num, by norm_num⟩, hL,
    fun _ s => φ (Circle.exp (2 * (s : ℝ) - 1), 0), fun j => ⟨hγc, hγi, ?_, ?_, ?_, ?_⟩,
    fun i j hij => absurd (Subsingleton.elim i j) hij, ?_⟩
  · change φ (Circle.exp (2 * ((0 : unitInterval) : ℝ) - 1), 0) = φ (Circle.exp (-1), 0)
    norm_num
  · change φ (Circle.exp (2 * ((1 : unitInterval) : ℝ) - 1), 0) = φ (Circle.exp 1, 0)
    norm_num
  · intro s
    refine ⟨(Circle.exp (2 * (s : ℝ) - 1), 0), ⟨?_, by norm_num, by norm_num⟩, rfl⟩
    change |((Circle.exp (2 * (s : ℝ) - 1) : Circle) : ℂ).arg| ≤ 1
    rw [harg]
    exact abs_le.2 ⟨by linarith [s.2.1], by linarith [s.2.2]⟩
  · rintro s ⟨q, ⟨hq, i, hi⟩, hqs⟩
    have hq0 : q.2 = 0 := hi.symm
    have hq' : q ∈ (univ : Set Circle) ×ˢ Icc (-1 : ℝ) 1 :=
      ⟨mem_univ _, by rw [hq0]; norm_num, by rw [hq0]; norm_num⟩
    have h1 : (q.1 : ℂ).arg = 2 * (s : ℝ) - 1 := by
      rw [← harg s, hinj hq' (hmem _) hqs]
    rw [h1] at hq
    rcases le_abs'.1 hq with h | h
    · exact Or.inl (Subtype.ext (show (s : ℝ) = 0 by linarith [s.2.1]))
    · exact Or.inr (Subtype.ext (show (s : ℝ) = 1 by linarith [s.2.2]))
  · rw [← hcore]
    ext p
    constructor
    · rintro ⟨q, ⟨-, hq⟩, rfl⟩
      have hq0 : q.2 = 0 := hq
      by_cases h : 1 ≤ |(q.1 : ℂ).arg|
      · exact Or.inl ⟨q, ⟨h, 0, hq0.symm⟩, rfl⟩
      · have h' := abs_le.1 (not_le.1 h).le
        refine Or.inr (mem_iUnion.2 ⟨0, ⟨((q.1 : ℂ).arg + 1) / 2, by linarith [h'.1],
          by linarith [h'.2]⟩, ?_⟩)
        change φ (Circle.exp (2 * (((q.1 : ℂ).arg + 1) / 2) - 1), 0) = φ q
        rw [show 2 * (((q.1 : ℂ).arg + 1) / 2) - 1 = (q.1 : ℂ).arg by ring, Circle.exp_arg,
          ← hq0]
    · rintro (⟨q, ⟨-, i, hi⟩, rfl⟩ | h)
      · exact ⟨q, ⟨mem_univ _, hi.symm⟩, rfl⟩
      · obtain ⟨j, s, rfl⟩ := mem_iUnion.1 h
        exact ⟨(Circle.exp (2 * (s : ℝ) - 1), 0), ⟨mem_univ _, rfl⟩, rfl⟩

end diagrams

/-- **The diagram of the identity** has no crossing: two joining arcs whose ends are in the same
order on both sides of the gap would have to cross an even number of times, and no arc crosses
itself. -/
theorem not_isCrossing_of_isBandDiagram_one {S : Type*} [TopologicalSpace S] [T2Space S]
    {M L D : Set S} {φ : Circle × ℝ → S} {θ : ℝ} {k : ℕ} {t : Fin k → ℝ} (hM : IsClosed M)
    (h : IsBandDiagram M L φ θ t 1 D) (p : S) : ¬ IsCrossing M D p :=
  h.not_isCrossing_of_one hM p

/-- On the torus, in the annulus `|y| ≤ 3` around the loop `Circle × {1}`, with the gap `|x| < 2`
and the two strands at the heights `-2/3` and `2/3`, the two parallel loops are a band diagram
of the identity: each strand is closed up by an arc, and the two arcs are disjoint. -/
theorem isBandDiagram_torusDoubleParallel :
    IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} torusWideAnnulus 2
      ![(-2 / 3 : ℝ), 2 / 3] 1 torusDoubleParallel :=
  ⟨isAnnularNeighbourhood_torusWideAnnulus, two_pos, by linarith [Real.pi_gt_three],
    strictMono_torusHeights.1, strictMono_torusHeights.2, isCurveDiagram_torusDoubleParallel,
    exists_arcs_torusDoubleParallel⟩

/-- The diagram of the identity in the example is a second bangle of the loop `Circle × {1}`:
joining every strand to itself gives parallel copies of the loop. -/
theorem isBandDiagram_one_and_isBangle_torusDoubleParallel :
    IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} torusWideAnnulus 2
        ![(-2 / 3 : ℝ), 2 / 3] 1 torusDoubleParallel ∧
      IsBangle (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
        torusDoubleParallel :=
  ⟨isBandDiagram_torusDoubleParallel, isBangle_torusDoubleParallel.1⟩

/-- On the torus, in the same annulus with the same gap and strands, the loop that runs twice
around is a band diagram of the transposition: the two diagonals join each strand to the other
one, and they cross once. -/
theorem isBandDiagram_torusDouble :
    IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} torusWideAnnulus 2
      ![(-2 / 3 : ℝ), 2 / 3] (Equiv.swap 0 1) torusDouble :=
  ⟨isAnnularNeighbourhood_torusWideAnnulus, two_pos, by linarith [Real.pi_gt_three],
    strictMono_torusHeights.1, strictMono_torusHeights.2, isCurveDiagram_torusDouble.1,
    exists_arcs_torusDouble⟩

/-- The permutation matters: the two parallel loops are not a band diagram of the
transposition.  An arc that joins the lower strand to the upper one would connect the two
loops, which are disjoint closed sets. -/
theorem not_isBandDiagram_swap_torusDoubleParallel :
    ¬ IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
      torusWideAnnulus 2 ![(-2 / 3 : ℝ), 2 / 3] (Equiv.swap 0 1) torusDoubleParallel := by
  rintro ⟨-, -, -, -, -, -, γ, hγ, -, hD⟩
  obtain ⟨hc, -, h0, h1, -, -⟩ := hγ 0
  have hpi := Real.pi_gt_three
  have hsub : range (γ 0) ⊆ torusGraph clampAngle ∪ torusGraph fun a => -clampAngle a := by
    rw [← torusDoubleParallel_eq, hD]
    exact subset_union_of_subset_right (subset_iUnion (fun j => range (γ j)) 0) _
  have hclamp : ∀ x : ℝ, |x| = 2 → clampAngle (Circle.exp x) = 2 := fun x hx => by
    have hx' := abs_le.1 hx.le
    rw [clampAngle, cutAngle, Circle.arg_exp (by linarith) (by linarith), hx]
    norm_num
  have hlow : γ 0 0 ∈ torusGraph fun a => -clampAngle a := by
    rw [h0]
    change Circle.exp (3 * (-2 / 3)) = Circle.exp (-clampAngle (Circle.exp (-2)))
    rw [hclamp (-2) (by norm_num)]
    norm_num
  have hup : γ 0 1 ∈ torusGraph clampAngle := by
    rw [h1]
    change Circle.exp (3 * (2 / 3)) = Circle.exp (clampAngle (Circle.exp 2))
    rw [hclamp 2 (by norm_num)]
    norm_num
  obtain ⟨p, -, hp1, hp2⟩ := isPreconnected_closed_iff.1 (isPreconnected_range hc) _ _
    (isClosed_torusGraph continuous_clampAngle) (isClosed_torusGraph continuous_clampAngle.neg)
    hsub ⟨_, mem_range_self 1, hup⟩ ⟨_, mem_range_self 0, hlow⟩
  exact disjoint_left.1 disjoint_torusGraph_clampAngle hp1 hp2

/-! ### Bands -/

section bands

variable {M L : Set S} {k : ℕ} {x : SkeinAlgebra M ⊗[ℤ] ℚ}

/-- A loop that has a band is a simple loop. -/
theorem IsBand.isSimpleLoop (h : IsBand M L k x) : IsSimpleLoop M L :=
  h.1

/-- A loop that has a band has an annular neighbourhood without marked points. -/
theorem IsBand.exists_isAnnularNeighbourhood (h : IsBand M L k x) :
    ∃ φ, IsAnnularNeighbourhood M L φ := by
  obtain ⟨-, φ, θ, t, D, hD, -⟩ := h
  exact ⟨φ, (hD 1).1⟩

/-- **`Band_0(L) = 1`.**  The zeroth band of a simple loop with an annular neighbourhood is
`1`, and nothing else is. -/
theorem isBand_zero_iff {x : SkeinAlgebra M ⊗[ℤ] ℚ} :
    IsBand M L 0 x ↔ IsSimpleLoop M L ∧ (∃ φ, IsAnnularNeighbourhood M L φ) ∧ x = 1 := by
  constructor
  · rintro ⟨hL, φ, θ, t, D, hD, rfl⟩
    refine ⟨hL, ⟨φ, (hD 1).1⟩, ?_⟩
    rw [bandAverage_zero, (isBandDiagram_zero_iff.1 (hD 1)).2.2.2, SkeinAlgebra.mk_empty]
    rfl
  · rintro ⟨hL, ⟨φ, hφ⟩, rfl⟩
    refine ⟨hL, φ, 1, Fin.elim0, fun _ => ∅, fun σ => isBandDiagram_zero_iff.2
      ⟨hφ, one_pos, by linarith [Real.pi_gt_three], rfl⟩, ?_⟩
    rw [bandAverage_zero, SkeinAlgebra.mk_empty]
    rfl

/-- **`Band_1(L) = ⟨L⟩`.**  The class of a simple loop is a first band of it, in each of its
annular neighbourhoods: the single strand is closed up by the arc of the loop over the gap. -/
theorem isBand_one {φ : Circle × ℝ → S} (hL : IsSimpleLoop M L)
    (hφ : IsAnnularNeighbourhood M L φ) : IsBand M L 1 (SkeinAlgebra.mk M L ⊗ₜ[ℤ] 1) :=
  ⟨hL, φ, 1, fun _ => 0, fun _ => L, hφ.isBandDiagram_self hL.1,
    (bandAverage_const M L 1).symm⟩

/-- **The value of the band** is that of the Chebyshev polynomial `U_k` at the class of the loop,
where `U_0 = 1`, `U_1 = z` and `U_(k+1) = z U_k - U_(k-1)`.  So its coefficients are integers. -/
theorem IsBand.eq_chebyshev [T2Space S] (hM : IsClosed M) (h : IsBand M L k x) :
    x = Polynomial.aeval (SkeinAlgebra.mk M L) (Polynomial.Chebyshev.S ℤ k) ⊗ₜ[ℤ] (1 : ℚ) :=
  FurtherNotions.eq_of_isBand hM h

/-- **The band is a single element:** it does not depend on the annulus, the gap, the heights of the
strands and the joining arcs. -/
theorem IsBand.unique [T2Space S] {y : SkeinAlgebra M ⊗[ℤ] ℚ} (hM : IsClosed M)
    (hx : IsBand M L k x) (hy : IsBand M L k y) : x = y :=
  (hx.eq_chebyshev hM).trans (hy.eq_chebyshev hM).symm

/-- On an oriented surface every simple loop has exactly one `k`-th band. -/
theorem existsUnique_isBand [T2Space S] {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [ChartedSpace H S]
    [IsManifold I 1 S] (o : Manifold.Orientation I S) (hE : Module.finrank ℝ E = 2)
    (hM : IsClosed M) (hL : IsSimpleLoop M L) (k : ℕ) : ∃! x, IsBand M L k x :=
  ⟨_, (FurtherNotions.isBand_iff o hE hM hL).2 rfl, fun _ h => (FurtherNotions.isBand_iff o hE hM hL).1 h⟩

end bands

/-! ### Examples -/

/-- On the torus without marked points the zeroth band of the loop `Circle × {1}` is `1`. -/
theorem isBand_torus_zero :
    IsBand (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 0 1 :=
  isBand_zero_iff.2 ⟨isSimpleLoop_torus_loop, ⟨_, isAnnularNeighbourhood_torusWideAnnulus⟩, rfl⟩

/-- On the torus without marked points the class of the loop `Circle × {1}` is a first band of
the loop. -/
theorem isBand_torus_one :
    IsBand (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 1
      (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ⊗ₜ[ℤ] 1) :=
  isBand_one isSimpleLoop_torus_loop isAnnularNeighbourhood_torusWideAnnulus

/-- **The first band on the torus, with its diagram.**  Take the annulus `|y| ≤ 3` around the
loop `Circle × {1}` of the torus without marked points, parametrised by `(a, t) ↦ (a, exp (3 t))`,
and one strand at the height `0`.  For the gap `|x| < 1` the loop itself is the band diagram.
For the gap `|x| < 2` the curve that follows the loop outside the gap and the graph of
`π / 2 * (2 - |x|)` over the gap is not a band diagram: it joins the two ends of the strand, but
it leaves the annulus through the point with `y = π`.  The class of the loop is a first band. -/
theorem isBand_torus_one_diagram :
    IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
        (fun q : Circle × ℝ => (q.1, Circle.exp (3 * q.2))) 1 (fun _ : Fin 1 => 0) 1
        {q : Circle × Circle | q.2 = 1} ∧
      ¬ IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
        (fun q : Circle × ℝ => (q.1, Circle.exp (3 * q.2))) 2 (fun _ : Fin 1 => 0) 1
        {q : Circle × Circle | q.2 = Circle.exp (π / 2 * (2 - min |(q.1 : ℂ).arg| 2))} ∧
      IsBand (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 1
        (SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ⊗ₜ[ℤ] 1) :=
  ⟨isAnnularNeighbourhood_torusWideAnnulus.isBandDiagram_self isSimpleLoop_torus_loop.1 1,
    fun h => torusGraph_tall_not_subset h.subset_annulus, isBand_torus_one⟩

/-- **Example 4.2 of the source on the torus: `Band_2(L) = z² - 1`.**  On the torus without
marked points, with `z` the class of the loop `Circle × {1}`, the element `z² - 1` is a second
band of the loop: the two ways of joining two strands give the two parallel loops, of class
`z²`, and the loop that runs twice around, of class `z² - 2`, and the average is `z² - 1`. -/
theorem isBand_torus_two :
    IsBand (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
      ((SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} ^ 2 - 1)
        ⊗ₜ[ℤ] 1) := by
  have hσ : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  refine ⟨isSimpleLoop_torus_loop, torusWideAnnulus, 2, ![(-2 / 3 : ℝ), 2 / 3],
    fun σ => if σ = 1 then torusDoubleParallel else torusDouble, fun σ => ?_, ?_⟩
  · rcases hσ σ with rfl | rfl
    · exact (if_pos rfl : ite ((1 : Equiv.Perm (Fin 2)) = 1) torusDoubleParallel torusDouble =
        torusDoubleParallel) ▸ isBandDiagram_torusDoubleParallel
    · exact (if_neg (by decide) : ite (Equiv.swap (0 : Fin 2) 1 = 1) torusDoubleParallel
        torusDouble = torusDouble) ▸ isBandDiagram_torusDouble
  · rw [bandAverage_two, if_pos rfl, if_neg (by decide), mk_torusDoubleParallel, mk_torusDouble]
    set z := SkeinAlgebra.mk (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
    have h : z ^ 2 + (z ^ 2 - 2) = (2 : ℤ) • (z ^ 2 - 1) := by
      rw [zsmul_eq_mul]
      push_cast
      ring
    rw [h, TensorProduct.smul_tmul]
    norm_num

/-- **The second band on the torus, with its diagrams** (Example 4.2 and Figure 1 of the
source).  Take the annulus `|y| ≤ 3` around the loop `Circle × {1}` of the torus without marked
points, parametrised by `(a, t) ↦ (a, exp (3 t))`, the gap `|x| < 2` and the two strands at the
heights `-2/3` and `2/3`.  The two parallel loops `|y| = max (min |x| 2) 1` are the band diagram
of the identity, and they are not a band diagram of the transposition, whose band diagram is
the loop `|y| = min |x| 2` that runs twice around and crosses itself once; half the sum of the
classes of these two diagrams is a second band of the loop. -/
theorem isBand_torus_two_diagrams :
    IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
        (fun q : Circle × ℝ => (q.1, Circle.exp (3 * q.2))) 2 ![(-2 / 3 : ℝ), 2 / 3] 1
        {q : Circle × Circle | |(q.2 : ℂ).arg| = max (min |(q.1 : ℂ).arg| 2) 1} ∧
      ¬ IsBandDiagram (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1}
        (fun q : Circle × ℝ => (q.1, Circle.exp (3 * q.2))) 2 ![(-2 / 3 : ℝ), 2 / 3]
        (Equiv.swap 0 1) {q : Circle × Circle | |(q.2 : ℂ).arg| = max (min |(q.1 : ℂ).arg| 2) 1} ∧
      IsBand (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
        ((SkeinAlgebra.mk (∅ : Set (Circle × Circle))
            {q : Circle × Circle | |(q.2 : ℂ).arg| = max (min |(q.1 : ℂ).arg| 2) 1} +
          SkeinAlgebra.mk (∅ : Set (Circle × Circle))
            {q : Circle × Circle | |(q.2 : ℂ).arg| = min |(q.1 : ℂ).arg| 2}) ⊗ₜ[ℤ]
          (1 / 2 : ℚ)) := by
  have hσ : ∀ σ : Equiv.Perm (Fin 2), σ = 1 ∨ σ = Equiv.swap 0 1 := by decide
  refine ⟨isBandDiagram_torusDoubleParallel, not_isBandDiagram_swap_torusDoubleParallel,
    isSimpleLoop_torus_loop, torusWideAnnulus, 2, ![(-2 / 3 : ℝ), 2 / 3],
    fun σ => if σ = 1 then torusDoubleParallel else torusDouble, fun σ => ?_, ?_⟩
  · rcases hσ σ with rfl | rfl
    · exact (if_pos rfl : ite ((1 : Equiv.Perm (Fin 2)) = 1) torusDoubleParallel torusDouble =
        torusDoubleParallel) ▸ isBandDiagram_torusDoubleParallel
    · exact (if_neg (by decide) : ite (Equiv.swap (0 : Fin 2) 1 = 1) torusDoubleParallel
        torusDouble = torusDouble) ▸ isBandDiagram_torusDouble
  · rw [bandAverage_two, if_pos rfl, if_neg (by decide)]
    rfl

/-- The second band of the loop `Circle × {1}` of the torus as an average of diagrams is the
band of the lamination with the single curve `Circle × {1}` of weight `2`, which is taken by its
value `U_2(z) = z² - 1`. -/
theorem isBand_torus_two_band :
    IsBand (∅ : Set (Circle × Circle)) {q : Circle × Circle | q.2 = 1} 2
      (band (∅ : Set (Circle × Circle)) (Finsupp.single {q : Circle × Circle | q.2 = 1} 2)
        ⊗ₜ[ℤ] 1) := by
  rw [LaminationSanity.band_loop_two (inter_empty _)]
  exact isBand_torus_two

/-- In the plane with the origin marked, the class of the unit circle is a first band of the
unit circle: the annulus `1/2 ≤ |z| ≤ 3/2` is an annular neighbourhood without marked points. -/
theorem isBand_plane_circle_punctured :
    IsBand ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) 1
      (SkeinAlgebra.mk ({0} : Set ℂ) (Metric.sphere (0 : ℂ) 1) ⊗ₜ[ℤ] 1) :=
  isBand_one isSimpleLoop_plane_circle_punctured (isAnnularNeighbourhood_planeAnnulus subset_rfl)

/-! ### What has no band -/

/-- The unit circle of the plane without marked points has no band: it has an annular
neighbourhood, but it bounds a disc and is not a simple loop. -/
theorem not_isBand_plane_circle (k : ℕ) (x : SkeinAlgebra (∅ : Set ℂ) ⊗[ℤ] ℚ) :
    ¬ IsBand (∅ : Set ℂ) (Metric.sphere (0 : ℂ) 1) k x := fun h =>
  not_isSimpleLoop_plane_circle h.isSimpleLoop

/-- The loop that runs twice around the torus has no band: it crosses itself. -/
theorem not_isBand_torusDouble (k : ℕ) (x : SkeinAlgebra (∅ : Set (Circle × Circle)) ⊗[ℤ] ℚ) :
    ¬ IsBand (∅ : Set (Circle × Circle)) torusDouble k x := fun h =>
  h.isSimpleLoop.2.2.2.1 (1, 1) ((isCurveDiagram_torusDouble.2 (1, 1)).2 rfl)

/-- If every point of the torus off the loop `Circle × {1}` is marked, the loop is still a
simple loop, but it has no band, not even a zeroth one: no annulus around it is free of marked
points. -/
theorem not_isBand_torus_loop_compl (k : ℕ)
    (x : SkeinAlgebra ({q : Circle × Circle | q.2 = 1}ᶜ) ⊗[ℤ] ℚ) :
    ¬ IsBand ({q : Circle × Circle | q.2 = 1}ᶜ) {q : Circle × Circle | q.2 = 1} k x := fun h => by
  obtain ⟨φ, hφ⟩ := h.exists_isAnnularNeighbourhood
  exact not_isAnnularNeighbourhood_torus_loop_compl φ hφ

end MarkedSurface
