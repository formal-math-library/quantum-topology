/-
The contents of the ball of the four resolutions of the three strands.
-/
import Canon.Lemmas.Analysis.SmoothTransition
import Canon.Lemmas.Skein.RogerYang.Span.Merge.Strand
import Canon.Lemmas.Skein.RogerYang.Quantum.Motion
import Canon.Lemmas.Skein.RogerYang.Quantum.Models
import Canon.Lemmas.Skein.RogerYang.Quantum.Middle.Strips

/-!
# Contents of the resolutions

The resolutions of the upper pair of three strands are `loose` and the half-turned `joinedLow`,
those of the lower pair `joinedLow` and the half-turned `loose`.  The half turn keeps
`joinedAround`.

## Main statements

* `Skein.RogerYang.Quantum.IsLineBall.comp_flipOver`: the ball upside down.
* `Skein.RogerYang.Quantum.Middle.upperPair_content`, `lowerPair_content`: the four contents.
* `Skein.RogerYang.Quantum.Middle.image_flipOver_joinedAround`.
-/

open scoped Manifold ContDiff
open Set Function Skein.RogerYang.Merge

noncomputable section

namespace Skein.RogerYang.Quantum

namespace Middle

theorem contDiff_flipOver : ContDiff ℝ ∞ flipOver := by
  have hk : ∀ k : Fin 3, ContDiff ℝ ∞ fun p : EuclideanSpace ℝ (Fin 3) => p k := fun k =>
    (EuclideanSpace.proj k : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).contDiff
  refine (contDiff_piLp 2).2 fun i => ?_
  fin_cases i
  · simpa [flipOver] using hk 0
  · simpa [flipOver] using (hk 1).neg
  · simpa [flipOver] using (hk 2).neg

theorem preserves_flipOver :
    (Manifold.Orientation.euclidean 3).Preserves (Manifold.Orientation.euclidean 3) flipOver := by
  intro x
  set c : Fin 3 → ℝ := ![1, -1, -1] with hc
  have hd := (contDiff_flipOver.differentiable (by simp) x).hasFDerivAt
  have hp : ∀ i : Fin 3, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) => y i)
      (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ) x := fun i =>
    (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ).hasFDerivAt
  have hs : ∀ i, HasFDerivAt (fun y => flipOver y i)
      (c i • (EuclideanSpace.proj i : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)) x := by
    intro i
    fin_cases i
    · simpa [flipOver, hc] using hp 0
    · simpa [flipOver, hc] using (hp 1).fun_neg
    · simpa [flipOver, hc] using (hp 2).fun_neg
  have hf : ∀ i v, fderiv ℝ flipOver x v i = c i * v i := fun i v => by
    have := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hd).unique (hs i)
    simpa using DFunLike.congr_fun this v
  rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos, Module.Basis.det_apply,
    Matrix.det_fin_three]
  simp only [Module.Basis.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
    EuclideanSpace.basisFun_repr, hf]
  simp [hc]

theorem image_flipOver_standardBall : flipOver '' standardBall = standardBall := by
  have h : ∀ p ∈ standardBall, flipOver p ∈ standardBall := fun p hp k => by
    fin_cases k
    · simpa [flipOver] using hp 0
    · simpa [flipOver] using hp 1
    · simpa [flipOver] using hp 2
  exact Subset.antisymm (image_subset_iff.2 h)
    fun p hp => ⟨flipOver p, h p hp, flipOver_flipOver p⟩

/-- The half turn of a standing band over a curve. -/
theorem image_flipOver_band (T : Set ℝ) (x y z : ℝ → ℝ) :
    flipOver '' band T x y z = band T x (fun t => -y t) fun t => -z t := by
  ext p
  simp only [mem_image, mem_band]
  constructor
  · rintro ⟨q, ⟨t, ht, e0, e1, e2⟩, rfl⟩
    refine ⟨t, ht, by simp [flipOver, e0], by simp [flipOver, e1], ?_⟩
    rw [abs_le] at e2 ⊢
    simp [flipOver]
    constructor <;> linarith
  · rintro ⟨t, ht, e0, e1, e2⟩
    refine ⟨flipOver p, ⟨t, ht, by simp [flipOver, e0], by simp [flipOver, e1], ?_⟩,
      flipOver_flipOver p⟩
    rw [abs_le] at e2 ⊢
    simp [flipOver]
    constructor <;> linarith

/-- **The half turn keeps the join around the middle strand.** -/
theorem image_flipOver_joinedAround : flipOver '' joinedAround = joinedAround := by
  rw [joinedAround, image_union, image_flipOver_band, image_flipOver_band]
  simp only [neg_zero]
  congr 1
  have hX : ∀ t, aroundX (-t) = aroundX t := fun t => by simp [aroundX, smoothAbs_neg]
  have hp : ∀ t, bump (aroundX (-t)) * (-t / 256) = -(bump (aroundX t) * (t / 256)) ∧
      (hill (turnIn (-t)) - hill (turnOut (-t))) * (1 + step (aroundX (-t))) =
        -((hill (turnIn t) - hill (turnOut t)) * (1 + step (aroundX t))) := fun t => by
    rw [hX, turnIn_neg, turnOut_neg, hill_neg, hill_neg]
    constructor <;> ring
  ext p
  simp only [mem_band]
  constructor <;> rintro ⟨t, ht, e0, e1, e2⟩ <;>
    refine ⟨-t, ⟨by linarith [ht.2], by linarith [ht.1]⟩, by rw [hX]; exact e0, ?_, ?_⟩
  · rw [(hp t).1]; exact e1
  · rw [(hp t).2]; exact e2
  · rw [(hp t).1, neg_neg]; exact e1
  · rw [(hp t).2, neg_neg]; exact e2

theorem upperHeight_eq (x : ℝ) : upperHeight x = 1 + resHeight x := by
  rw [upperHeight, resHeight]
  ring

theorem lowerHeight_eq (x : ℝ) : lowerHeight x = resHeight (-x) - 1 := by
  rw [lowerHeight, resHeight, neg_add_eq_sub]
  ring

theorem lowerHeight_eq_neg (x : ℝ) : lowerHeight x = -upperHeight x := by
  rw [lowerHeight, upperHeight, show (1 - x) / 2 = 1 - (x + 1) / 2 by ring,
    Real.smoothTransition_one_sub]
  ring

theorem image_flipOver_joinedLow : flipOver '' joinedLow =
    band (Icc (-3) 3) id (fun x => hill x) upperHeight ∪
      band (Icc (-3) 0) id (fun _ => 0) fun _ => -2 := by
  rw [joinedLow, image_union, image_flipOver_band, image_flipOver_band, union_comm]
  simp [lowerHeight_eq_neg]

theorem image_flipOver_loose : flipOver '' loose =
    band (Icc (-3) 0) id (fun _ => 0) (fun _ => 2) ∪
      band (Icc (-3) 3) id (fun x => hill x) lowerHeight := by
  rw [loose, image_union, image_flipOver_band, image_flipOver_band, union_comm]
  simp [← lowerHeight_eq_neg]

variable {g : ℝ → ℝ} {e : ℝ}

/-- A point of the three strands in the ball is on a straight band. -/
theorem mem_threeStrands_inter {p : EuclideanSpace ℝ (Fin 3)}
    (hp : p ∈ threeStrands ∩ standardBall) :
    (p 1 = 0 ∧ p 0 ∈ Icc (-3) 0 ∧ |p 2 - 2| ≤ 1 / 4) ∨
      (p 1 = 0 ∧ p 0 ∈ Icc 0 3 ∧ |p 2| ≤ 1 / 4) ∨
      (p 1 = 0 ∧ p 0 ∈ Icc (-3) 0 ∧ |p 2 + 2| ≤ 1 / 4) := by
  obtain ⟨((⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩) | ⟨h1, h0, h2⟩), hb⟩ := hp <;>
    obtain ⟨a, b⟩ := abs_le.1 (hb 0)
  · exact Or.inl ⟨h1, ⟨a, h0⟩, h2⟩
  · exact Or.inr (Or.inl ⟨h1, ⟨h0, b⟩, h2⟩)
  · exact Or.inr (Or.inr ⟨h1, ⟨a, h0⟩, h2⟩)

theorem straight_subset {x : ℝ} {p : EuclideanSpace ℝ (Fin 3)} (h1 : p 1 = 0)
    (h0 : p 0 = x) (hx : x ∈ Icc (-3 : ℝ) 3) (hz : |p 2| ≤ 3) : p ∈ standardBall := fun k => by
  fin_cases k
  · simpa [h0] using abs_le.2 hx
  · simp [h1]
  · simpa using hz

/-- **The resolutions of the upper pair of the three strands.** -/
theorem upperPair_content (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1)
    (hgv : ∀ z, g z ∈ Ioo (-(3 / 2) : ℝ) (11 / 4)) (he : |e| = 1) :
    (threeStrands ∩ standardBall) \ upperPair g '' standardBall ∪
        upperPair g '' (punctureResolution e ∩ standardBall) =
      band (Icc (-3) 3) id (fun x => e * hill x) upperHeight ∪
        band (Icc (-3) 0) id (fun _ => 0) fun _ => -2 := by
  rw [punctureResolution_inter_standardBall he, union_comm]
  have hval : ∀ x : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, upperPair g (resBand e (x, s)) =
      !₂[x, e * hill x, upperHeight x + s / 4] := fun x s hs => by
    obtain ⟨a, b⟩ := abs_le.1 (abs_resHeight_le x)
    ext k
    fin_cases k <;> simp [upperPair, resBand]
    rw [hg _ (abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩), upperHeight_eq]
    ring
  congr 1
  · ext p
    simp only [mem_image, mem_band, id]
    constructor
    · rintro ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩
      rw [hval x s hs]
      refine ⟨x, hx, by simp, by simp, ?_⟩
      simp [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · rintro ⟨x, hx, e0, e1, e2⟩
      obtain ⟨a, b⟩ := abs_le.1 e2
      refine ⟨_, ⟨(x, 4 * (p 2 - upperHeight x)), ⟨hx, by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [hval _ _ ⟨by linarith, by linarith⟩]
      ext k
      fin_cases k <;> simp [e0, e1]
  · ext p
    constructor
    · rintro ⟨hp, hn⟩
      rcases mem_threeStrands_inter hp with ⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩ <;>
        obtain ⟨a, b⟩ := abs_le.1 h2
      rotate_left 2
      · exact mem_band.2 ⟨p 0, h0, rfl, h1, by simpa using h2⟩
      all_goals
        refine absurd ⟨!₂[p 0, p 1, p 2 - 1], straight_subset (by simpa using h1) (by simp; rfl)
          ⟨by linarith [h0.1], by linarith [h0.2]⟩ (by simp [abs_le]; constructor <;> linarith),
          ?_⟩ hn
        ext k
        fin_cases k <;> simp [upperPair]
        rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩)]
        ring
    · intro hp
      obtain ⟨x, hx, e0, e1, e2⟩ := mem_band.1 hp
      obtain ⟨a, b⟩ := abs_le.1 e2
      simp only [id] at e0
      refine ⟨⟨Or.inr ⟨e1, e0 ▸ hx.2, by simpa using e2⟩, straight_subset e1 e0
        ⟨hx.1, by linarith [hx.2]⟩ (abs_le.2 ⟨by linarith, by linarith⟩)⟩, ?_⟩
      rintro ⟨q, -, rfl⟩
      simp [upperPair] at b
      linarith [(hgv (q 2)).1]

/-- **The resolutions of the lower pair of the three strands.** -/
theorem lowerPair_content (hg : ∀ z, |z| ≤ 3 / 2 → g z = z + 1)
    (hgv : ∀ z, g z ∈ Ioo (-(3 / 2) : ℝ) (11 / 4)) (he : |e| = 1) :
    (threeStrands ∩ standardBall) \ lowerPair g '' standardBall ∪
        lowerPair g '' (punctureResolution e ∩ standardBall) =
      band (Icc (-3) 0) id (fun _ => 0) (fun _ => 2) ∪
        band (Icc (-3) 3) id (fun x => -(e * hill x)) lowerHeight := by
  rw [punctureResolution_inter_standardBall he]
  have hval : ∀ x : ℝ, ∀ s ∈ Icc (-1 : ℝ) 1, lowerPair g (resBand e (x, s)) =
      !₂[-x, -(e * hill (-x)), lowerHeight (-x) + s / 4] := fun x s hs => by
    obtain ⟨a, b⟩ := abs_le.1 (abs_resHeight_le x)
    rw [hill_neg, lowerHeight_eq, neg_neg]
    ext k
    fin_cases k <;> simp [lowerPair, resBand]
    rw [hg _ (abs_le.2 ⟨by linarith [hs.2], by linarith [hs.1]⟩)]
    ring
  congr 1
  · ext p
    constructor
    · rintro ⟨hp, hn⟩
      rcases mem_threeStrands_inter hp with ⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩ | ⟨h1, h0, h2⟩ <;>
        obtain ⟨a, b⟩ := abs_le.1 h2
      · exact mem_band.2 ⟨p 0, h0, rfl, h1, h2⟩
      all_goals
        refine absurd ⟨!₂[-p 0, -p 1, p 2 + 1], straight_subset (by simp [h1]) (by simp; rfl)
          ⟨by linarith [h0.2], by linarith [h0.1]⟩ (by simp [abs_le]; constructor <;> linarith),
          ?_⟩ hn
        ext k
        fin_cases k <;> simp [lowerPair]
        rw [hg _ (abs_le.2 ⟨by linarith, by linarith⟩)]
        ring
    · intro hp
      obtain ⟨x, hx, e0, e1, e2⟩ := mem_band.1 hp
      obtain ⟨a, b⟩ := abs_le.1 e2
      simp only [id] at e0
      refine ⟨⟨Or.inl (Or.inl ⟨e1, e0 ▸ hx.2, e2⟩), straight_subset e1 e0
        ⟨hx.1, by linarith [hx.2]⟩ (abs_le.2 ⟨by linarith, by linarith⟩)⟩, ?_⟩
      rintro ⟨q, -, rfl⟩
      simp [lowerPair] at a
      linarith [(hgv (-q 2)).1]
  · ext p
    simp only [mem_image, mem_band, id]
    constructor
    · rintro ⟨_, ⟨⟨x, s⟩, ⟨hx, hs⟩, rfl⟩, rfl⟩
      rw [hval x s hs]
      refine ⟨-x, ⟨by linarith [hx.2], by linarith [hx.1]⟩, by simp, by simp, ?_⟩
      simp [abs_le]
      constructor <;> linarith [hs.1, hs.2]
    · rintro ⟨x, hx, e0, e1, e2⟩
      obtain ⟨a, b⟩ := abs_le.1 e2
      refine ⟨_, ⟨(-x, 4 * (p 2 - lowerHeight x)),
        ⟨⟨by linarith [hx.2], by linarith [hx.1]⟩, by linarith, by linarith⟩, rfl⟩, ?_⟩
      rw [hval _ _ ⟨by linarith, by linarith⟩, neg_neg]
      ext k
      fin_cases k <;> simp [e0, e1]

end Middle

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  [IsManifold (𝓡 2) ∞ Sbar] {V : Set Sbar} {o : Manifold.Orientation (𝓡 2) Sbar} {v : Sbar}
  {φ : EuclideanSpace ℝ (Fin 3) → Sbar × ℝ}

/-- A ball around a line over a puncture, upside down. -/
theorem IsLineBall.comp_flipOver (hφ : IsLineBall o V v φ) :
    IsLineBall o V v (φ ∘ Middle.flipOver) :=
  ⟨⟨hφ.isOrientedBall.1.comp Middle.contDiff_flipOver.contMDiff,
      fun x => Manifold.Orientation.PreservesAt.comp (f := Middle.flipOver) (g := φ)
        (hφ.isOrientedBall.2.1 (Middle.flipOver x)) (Middle.preserves_flipOver x)
        (hφ.isOrientedBall.1.mdifferentiableAt (by simp))
        (Middle.contDiff_flipOver.contMDiff.mdifferentiableAt (by simp)),
      (hφ.injective.comp Middle.flipOver_injective).injOn⟩,
    hφ.injective.comp Middle.flipOver_injective,
    fun p => by simp [hφ.mem_iff, Middle.flipOver],
    fun z => by
      rw [comp_apply, show Middle.flipOver !₂[0, 0, z] = !₂[0, 0, -z] by
        ext k; fin_cases k <;> simp [Middle.flipOver]]
      exact hφ.fst_axis _⟩

end Skein.RogerYang.Quantum
