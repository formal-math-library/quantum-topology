/-
Two framed links that differ by a change of crossing, and the sets between them.
-/
import Canon.Skein.Kauffman
import Canon.Lemmas.Skein.DoublePointResolution
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.Pictures

/-!
# Changes of crossing

Two sets `Lp` and `Lm` in a manifold differ by a change of crossing in the coordinate cube of a
map `φ : ℝ³ → M` if they coincide outside the cube, and inside it `Lp` is the standard crossing
and `Lm` the crossing with the other strand on top.  A set `S` that agrees with them outside the
cube, whatever it is inside, gives back `Lp` and `Lm` when the cube is emptied and one of the two
crossings is put into it.  This file proves this, with the bands of the two links, in the form
in which it is used for singular links with one double point, and collects the points of the
standard pictures that tell the crossings apart.

## Main results

* `Skein.zero_notMem_crossingTangle`, `Skein.zero_notMem_oppositeCrossingTangle`: the origin
  lies on neither crossing.
* `Skein.overStrip_half_mem`: a point of the standard crossing off the other crossing.
* `Skein.IsOrientedBall.bijective_mfderiv`: the differential of an oriented ball is bijective.
* `Skein.not_isCrossStrip_overStrip`: a family of bands that misses a point of the upper band
  of the crossing of a cube does not run along that band.
* `Skein.sdiff_iUnion_union_iUnion_crossingChange`: the cube emptied and a crossing put in.
* `Skein.exists_bands_crossingChange`: the bands of the two links.
-/

open scoped Manifold ContDiff
open Set

namespace Skein

/-! ### The pictures -/

/-- The origin lies in the standard ball. -/
theorem zero_mem_standardBall : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by
  simp

/-- The origin does not lie on the standard crossing. -/
theorem zero_notMem_crossingTangle : (0 : EuclideanSpace ℝ (Fin 3)) ∉ crossingTangle := by
  rintro (⟨-, h⟩ | ⟨-, h⟩) <;> simp [hill_zero] at h

/-- The origin does not lie on the crossing with the other strand on top. -/
theorem zero_notMem_oppositeCrossingTangle :
    (0 : EuclideanSpace ℝ (Fin 3)) ∉ oppositeCrossingTangle := by
  rintro (⟨-, h⟩ | ⟨-, h⟩) <;> simp [hill_zero] at h

/-- The point `(1/2, 0, hill (1/2))` of the upper band of the standard crossing lies in the
standard ball and does not lie on the crossing with the other strand on top. -/
theorem overStrip_half_mem :
    overStrip (1 / 2, 0) ∈ crossingTangle ∩ standardBall ∧
      overStrip (1 / 2, 0) ∉ oppositeCrossingTangle := by
  have hpos : 0 < hill (1 / 2) := hill_pos_iff.2 (by rw [abs_of_pos] <;> norm_num)
  refine ⟨⟨Or.inl ⟨by simp [overStrip], by simp [overStrip]⟩, ?_⟩, ?_⟩
  · exact overStrip_mem_standardBall ⟨by constructor <;> norm_num, by constructor <;> norm_num⟩
  · rintro (⟨-, h⟩ | ⟨h, -⟩)
    · simp only [overStrip, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_two,
        Matrix.tail_cons, Matrix.head_cons] at h
      linarith
    · simp only [overStrip, PiLp.toLp_apply, Matrix.cons_val_zero] at h
      rw [abs_of_pos (by norm_num)] at h
      norm_num at h

/-! ### Oriented balls -/

section OrientedBall

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The differential of an oriented coordinate ball is bijective at every point. -/
theorem IsOrientedBall.bijective_mfderiv {o : Manifold.Orientation I M}
    {φ : EuclideanSpace ℝ (Fin 3) → M} (h : IsOrientedBall o φ) (p : EuclideanSpace ℝ (Fin 3)) :
    Function.Bijective (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p) := by
  obtain ⟨A, hA, -⟩ := h.2.1 p
  have e : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ p) = ⇑A := funext fun v => (hA v).symm
  rw [e]
  exact A.bijective

end OrientedBall

/-! ### Bands through a cube -/

section Bands

variable {M : Type*} {n m : ℕ} {φ : Fin n → EuclideanSpace ℝ (Fin 3) → M} {S : Set M}
  {T : Fin n → Set (EuclideanSpace ℝ (Fin 3))} {b : Fin m → ℝ × ℝ → M}

/-- If a family of bands sweeps out a set which in the `j`-th of several pairwise disjoint cubes
is a picture `T j` that misses the point `(1/2, 0, hill (1/2))`, then the upper band of the
standard crossing of that cube is not a piece of a band of the family. -/
theorem not_isCrossStrip_overStrip (hinj : ∀ j, InjOn (φ j) standardBall)
    (hdisj : Pairwise fun i j => Disjoint (φ i '' standardBall) (φ j '' standardBall))
    (j : Fin n)
    (hb : (S \ ⋃ i, φ i '' standardBall) ∪ ⋃ i, φ i '' (T i ∩ standardBall) = bandSet b)
    (hT : overStrip (1 / 2, 0) ∉ T j) : ¬ IsCrossStrip b (φ j) overStrip := by
  rintro ⟨i, t₀, c, e, -, -, h⟩
  have hB : overStrip (1 / 2, 0) ∈ standardBall := overStrip_half_mem.1.2
  have hx : φ j (overStrip (1 / 2, 0)) ∈ bandSet b :=
    ⟨i, t₀ + c * (1 / 2), e * 0, by simp,
      h (1 / 2) ⟨by norm_num, by norm_num⟩ 0 ⟨by norm_num, by norm_num⟩⟩
  rw [← hb] at hx
  rcases hx with ⟨-, hx⟩ | hx
  · exact hx (mem_iUnion.2 ⟨j, mem_image_of_mem _ hB⟩)
  · obtain ⟨k, q, ⟨hq, hqB⟩, hqe⟩ := mem_iUnion.1 hx
    by_cases hkj : k = j
    · subst hkj
      exact hT (hinj k hqB hB hqe ▸ hq)
    · exact disjoint_left.1 (hdisj hkj) (mem_image_of_mem _ hqB)
        (hqe ▸ mem_image_of_mem _ hB)

end Bands

/-! ### A change of crossing -/

section CrossingChange

variable {M : Type*} {φ : EuclideanSpace ℝ (Fin 3) → M} {S Lp Lm : Set M}

/-- A set with a cube emptied and a subset of the cube put in agrees with the set outside the
cube. -/
theorem sdiff_union_sdiff_self {B T : Set M} (hT : T ⊆ B) (S : Set M) :
    (S \ B ∪ T) \ B = S \ B := by
  ext x
  constructor
  · rintro ⟨h | h, hB⟩
    · exact h
    · exact absurd (hT h) hB
  · exact fun h => ⟨Or.inl h, h.2⟩

/-- If the sets `Lp` and `Lm` differ by a change of crossing in the cube of `φ`, and `S` agrees
with them outside the cube, then emptying the cube in `S` and putting the standard crossing into
it gives `Lp`, and putting the crossing with the other strand on top into it gives `Lm`. -/
theorem sdiff_iUnion_union_iUnion_crossingChange
    (hS : S \ φ '' standardBall = Lp \ φ '' standardBall)
    (hp : Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hm : Lm ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall))
    (hpm : Lp \ φ '' standardBall = Lm \ φ '' standardBall) (ε : Fin 1 → Bool) :
    (S \ ⋃ _ : Fin 1, φ '' standardBall) ∪
        ⋃ j : Fin 1, φ '' ((if ε j then crossingTangle else oppositeCrossingTangle) ∩
          standardBall) = if ε 0 then Lp else Lm := by
  have hU : ∀ f : Fin 1 → Set M, ⋃ j, f j = f 0 := fun f => by
    ext x
    simp only [mem_iUnion, Fin.exists_fin_one]
  rw [hU, hU, hS]
  cases ε 0
  · rw [if_neg (by simp), if_neg (by simp), hpm, ← hm, sdiff_union_inter]
  · rw [if_pos rfl, if_pos rfl, ← hp, sdiff_union_inter]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- If the sets `Lp` and `Lm` differ by a change of crossing in the cube of `φ`, each of them is
swept out by a family of bands of which the two bands of its crossing are lengthwise pieces,
and `S` agrees with them outside the cube, then each of the two sets obtained from `S` by
emptying the cube and putting one of the crossings into it is swept out by such a family. -/
theorem exists_bands_crossingChange
    (hbp : ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M), IsBandFamily I b ∧ Lp = bandSet b ∧
      IsCrossStrip b φ overStrip ∧ IsCrossStrip b φ underStrip)
    (hbm : ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M), IsBandFamily I b ∧ Lm = bandSet b ∧
      IsCrossStrip b φ oppositeOverStrip ∧ IsCrossStrip b φ oppositeUnderStrip)
    (hS : S \ φ '' standardBall = Lp \ φ '' standardBall)
    (hp : Lp ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hm : Lm ∩ φ '' standardBall = φ '' (oppositeCrossingTangle ∩ standardBall))
    (hpm : Lp \ φ '' standardBall = Lm \ φ '' standardBall) (ε : Fin 1 → Bool) :
    ∃ (m : ℕ) (b : Fin m → ℝ × ℝ → M), IsBandFamily I b ∧
      (S \ ⋃ _ : Fin 1, φ '' standardBall) ∪
        ⋃ j : Fin 1, φ '' ((if ε j then crossingTangle else oppositeCrossingTangle) ∩
          standardBall) = bandSet b ∧
      ∀ j : Fin 1, IsCrossStrip b φ (if ε j then overStrip else oppositeOverStrip) ∧
        IsCrossStrip b φ (if ε j then underStrip else oppositeUnderStrip) := by
  rw [sdiff_iUnion_union_iUnion_crossingChange hS hp hm hpm ε]
  cases h : ε 0
  · obtain ⟨m, b, hb, hL, h1, h2⟩ := hbm
    refine ⟨m, b, hb, by simpa using hL, fun j => ?_⟩
    rw [Fin.fin_one_eq_zero j, h]
    exact ⟨h1, h2⟩
  · obtain ⟨m, b, hb, hL, h1, h2⟩ := hbp
    refine ⟨m, b, hb, by simpa using hL, fun j => ?_⟩
    rw [Fin.fin_one_eq_zero j, h]
    exact ⟨h1, h2⟩

end CrossingChange

end Skein
