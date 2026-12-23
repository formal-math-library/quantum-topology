/-
The coproduct of a collared stated tangle of the bigon, squeezed into the right half.
-/
import Canon.Skein.StatedAlgebra
import Canon.Lemmas.Skein.BigonCollarEnds
import Canon.Lemmas.Skein.BigonHalves
import Canon.Lemmas.Skein.JointTransverse
import Canon.Lemmas.Skein.BigonSqueeze
import Canon.Lemmas.Skein.BigonSqueezeLifts

/-!
# The state sum of a collared tangle squeezed to the right

Let `T` be a collared stated tangle of the bigon: over the collar `x ≤ δ` of the left boundary
line its bands are the flat ones, at the levels `k < nL`.  A squeezing function `φ` is an
increasing function of the line with `φ 0 = 0` that agrees with `x ↦ (x + 1) / 2` from `δ` on.
The stretching `((x, y), h) ↦ ((φ x, y), h)` carries `T` to an isotopic stated tangle `TR`, whose
part over the right half of the strip is `T` itself and whose part over the left half consists
of flat bands.  The tangle `TR` crosses the middle line vertically and transversally, at the
points that come from the collar, so a coproduct of the stated skein algebra of the bigon is
computed on it by the state sum: the lifts of `TR` to the two halves are the pairs of the flat
parallel arcs with the states of the left ends of `T` on the left and any states `ν` on the
right, and of `T` with the states `ν` on its left ends.

## Main results

* `Skein.Bigon.IsSqueezeRight`: the properties of a squeezing function that are used.
* `Skein.Bigon.IsCollaredParam.isVerticalCrossing_stretch`: the squeezed tangle crosses the
  middle line vertically and transversally.
* `Skein.Bigon.IsCollaredParam.isFaceLift_stretch_iff`: the lifts of the squeezed tangle.
* `Skein.Bigon.IsCollaredParam.coproduct_eq_sum_left`: the coproduct of the class of a collared
  stated tangle is the sum over `ν` of `α (leftState T) ν ⊗ [T with ν on its left ends]`.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein.Bigon

/-! ### Squeezing functions -/

/-- A function on the line *squeezes the strip to the right* past the collar of width `δ`: it is
continuous and strictly increasing, fixes `0`, has a positive derivative everywhere, and agrees
with `x ↦ (x + 1) / 2` from `δ` on. -/
structure IsSqueezeRight (δ : ℝ) (φ : ℝ → ℝ) : Prop where
  /-- The function is continuous. -/
  continuous : Continuous φ
  /-- The function is strictly increasing. -/
  strictMono : StrictMono φ
  /-- The function fixes `0`. -/
  map_zero : φ 0 = 0
  /-- The function has a positive derivative at every point. -/
  hasDerivAt : ∀ x, ∃ d : ℝ, 0 < d ∧ HasDerivAt φ d x
  /-- From `δ` on the function is `x ↦ (x + 1) / 2`. -/
  eq_of_le : ∀ x, δ ≤ x → φ x = (x + 1) / 2

/-- The squeezing function `squeezeRight δ` squeezes the strip to the right past the collar of
width `δ`. -/
theorem isSqueezeRight_squeezeRight {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    IsSqueezeRight δ (squeezeRight δ) := by
  obtain ⟨hsm, h0, -, hd, hmono, haff⟩ := squeezeRight_spec hδ hδ1
  exact ⟨hsm.continuous, hmono, h0, fun x => ⟨deriv (squeezeRight δ) x, hd x,
    ((hsm.differentiable (by simp)) x).hasDerivAt⟩, haff⟩

namespace IsSqueezeRight

variable {δ : ℝ} {φ : ℝ → ℝ}

/-- A squeezing function fixes `1`. -/
theorem map_one (hφ : IsSqueezeRight δ φ) (hδ : δ ≤ 1) : φ 1 = 1 := by
  rw [hφ.eq_of_le 1 hδ]
  norm_num

/-- The first coordinate of the image of a point under the stretching by a squeezing function:
it is not cut off. -/
theorem stretch_fst_coe (hφ : IsSqueezeRight δ φ) (hδ : δ ≤ 1) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    (((stretch φ p).1.1 : Icc (0 : ℝ) 1) : ℝ) = φ (p.1.1 : ℝ) :=
  coe_projIcc_of_strictMono hφ.strictMono hφ.map_zero (hφ.map_one hδ) p.1.1

/-- A point that the squeezing sends to the left half lies in the collar. -/
theorem lt_of_map_le_half (hφ : IsSqueezeRight δ φ) (hδ0 : 0 < δ) {x : ℝ} (hx : φ x ≤ 1 / 2) :
    x < δ := by
  by_contra h
  have := hφ.eq_of_le x (not_lt.1 h)
  linarith [not_lt.1 h]

/-- Every value between `0` and `(δ + 1) / 2` is taken in the collar. -/
theorem exists_map_eq (hφ : IsSqueezeRight δ φ) (hδ0 : 0 < δ) {y : ℝ} (hy0 : 0 ≤ y)
    (hy : y < (δ + 1) / 2) : ∃ x, 0 ≤ x ∧ x < δ ∧ φ x = y := by
  have hδφ : φ δ = (δ + 1) / 2 := hφ.eq_of_le δ le_rfl
  have hmem : y ∈ Icc (φ 0) (φ δ) := by
    rw [hφ.map_zero, hδφ]; exact ⟨hy0, hy.le⟩
  obtain ⟨x, hx, hxy⟩ := intermediate_value_Icc hδ0.le hφ.continuous.continuousOn hmem
  refine ⟨x, hx.1, lt_of_le_of_ne hx.2 ?_, hxy⟩
  rintro rfl
  rw [hδφ] at hxy
  exact hy.ne' hxy

end IsSqueezeRight

/-! ### The squeezed tangle and the middle line -/

section Collar

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {φ : ℝ → ℝ}

/-- Two points of the bands of a collared tangle over the same point of the left collar, at the
same height, are equal: there the bands are the flat ones. -/
theorem IsCollaredParam.eq_of_left (hcol : IsCollaredParam δ nL nR c a)
    {p q : (Icc (0 : ℝ) 1 × ℝ) × ℝ} (hp : p ∈ bandSystemSet c a) (hq : q ∈ bandSystemSet c a)
    (hpδ : (p.1.1 : ℝ) ≤ δ) (hx : p.1.1 = q.1.1) (hh : p.2 = q.2) : p = q := by
  obtain ⟨k, -, hk, hk'⟩ := (hcol.left p hpδ).1 hp
  obtain ⟨k', -, hk2, hk2'⟩ := (hcol.left q (hx ▸ hpδ)).1 hq
  have hkk : k = k' := by
    have h1 := abs_le.1 hk'
    have h2 := abs_le.1 hk2'
    rw [hh] at h1
    have h3 : |(k : ℝ) - (k' : ℝ)| < 1 := by
      rw [abs_lt]; constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
    have h4 : |((k : ℤ) : ℝ) - ((k' : ℤ) : ℝ)| < 1 := by simpa using h3
    rw [← Int.cast_sub, ← Int.cast_abs, ← Int.cast_one, Int.cast_lt, Int.abs_lt_one_iff,
      sub_eq_zero] at h4
    exact_mod_cast h4
  subst hkk
  exact Prod.ext (Prod.ext hx (hk.trans hk2.symm)) hh

/-- **The squeezed tangle crosses the middle line vertically and transversally.**  For a collared
parametrisation whose closed components stay off the left collar, the image under the stretching
by a squeezing function is parametrised by bands that cross the middle line of the strip
vertically and transversally, at pairwise distinct heights: the crossing points come from the
left collar, where the bands are flat. -/
theorem IsCollaredParam.isVerticalCrossing_stretch (hcol : IsCollaredParam δ nL nR c a)
    (hφ : IsSqueezeRight δ φ)
    (hclosed : ∀ (i : Fin n) (p : ℝ × ℝ), p.2 ∈ Icc (-1 : ℝ) 1 → δ < ((c i p).1.1 : ℝ)) :
    (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (stretch φ (c i p)).1 ∈ midLine →
      IsVerticalCrossing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) midLine (fun q => stretch φ (c i q)) p) ∧
    (∀ j, ∀ p ∈ bandRect, (stretch φ (a j p)).1 ∈ midLine →
      IsVerticalCrossing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) midLine (fun q => stretch φ (a j q)) p) ∧
    ∀ p ∈ stretch φ '' bandSystemSet c a, ∀ q ∈ stretch φ '' bandSystemSet c a,
      p.1 ∈ midLine → q.1 ∈ midLine → p.2 = q.2 → p = q := by
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  have hmid : ∀ z : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (stretch φ z).1 ∈ midLine →
      0 < (z.1.1 : ℝ) ∧ (z.1.1 : ℝ) < δ := by
    intro z hz
    have h1 : φ (z.1.1 : ℝ) = 1 / 2 := by rw [← hφ.stretch_fst_coe hδ1 z]; exact hz
    refine ⟨?_, hφ.lt_of_map_le_half hcol.pos h1.le⟩
    rcases z.1.1.2.1.eq_or_lt with h0 | h0
    · rw [← h0, hφ.map_zero] at h1
      norm_num at h1
    · exact h0
  refine ⟨fun i p hp hz => ?_, fun j p hp hz => ?_, ?_⟩
  · exact absurd (hmid _ hz).2 (not_lt.2 (hclosed i p hp).le)
  · obtain ⟨hz0, hzδ⟩ := hmid _ hz
    obtain ⟨h1, h2, d, hd, hder⟩ := hcol.vertical j p hp (Or.inl ⟨hz0, hzδ.le⟩)
    refine ⟨fun s hs => ?_, h2, ?_⟩
    · show (stretch φ (a j (p.1, s))).1 = (stretch φ (a j p)).1
      simp only [stretch]
      rw [h1 s hs]
    · obtain ⟨d', hd', hder'⟩ := hφ.hasDerivAt ((a j p).1.1 : ℝ)
      refine ⟨univ, Filter.univ_mem, fun z => (z.1 : ℝ) - 1 / 2, ?_, ?_, d' * d,
        mul_ne_zero hd'.ne' hd, ?_⟩
      · have e1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun q : Icc (0 : ℝ) 1 × ℝ => (q.1 : ℝ)) :=
          contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have e2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - 1 / 2) :=
          (contDiff_id.sub contDiff_const).contMDiff
        exact (e2.comp e1).contMDiffOn
      · ext z
        simp [midLine, sub_eq_zero]
      · have e3 : ((fun z : Icc (0 : ℝ) 1 × ℝ => (z.1 : ℝ) - 1 / 2) ∘
            fun t => (stretch φ (a j (t, p.2))).1) =
            fun t => φ ((a j (t, p.2)).1.1 : ℝ) - 1 / 2 := by
          funext t
          show ((stretch φ (a j (t, p.2))).1.1 : ℝ) - 1 / 2 = _
          rw [hφ.stretch_fst_coe hδ1]
        rw [e3]
        have e4 : HasDerivAt (fun t => φ ((a j (t, p.2)).1.1 : ℝ)) (d' * d) p.1 :=
          HasDerivAt.comp p.1 hder' hder
        exact e4.sub_const _
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpm hqm hh
    have hpx := hmid p hpm
    have e1 : φ (p.1.1 : ℝ) = φ (q.1.1 : ℝ) := by
      rw [← hφ.stretch_fst_coe hδ1 p, ← hφ.stretch_fst_coe hδ1 q]
      exact (show ((stretch φ p).1.1 : ℝ) = 1 / 2 from hpm).trans
        (show ((stretch φ q).1.1 : ℝ) = 1 / 2 from hqm).symm
    have e2 : p.1.1 = q.1.1 := Subtype.ext (hφ.strictMono.injective e1)
    rw [hcol.eq_of_left hp hq hpx.2.le e2 hh]

end Collar

/-! ### The two halves of the squeezed tangle -/

section Lifts

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {φ : ℝ → ℝ}

/-- The part of the squeezed tangle over the left half of the strip consists of the flat
bands. -/
theorem IsCollaredParam.preimage_half_zero_stretch (hcol : IsCollaredParam δ nL nR c a)
    (hφ : IsSqueezeRight δ φ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (IsCoproduct.half 0) id ⁻¹' (stretch φ '' bandSystemSet c a) ↔
      ∃ k : ℕ, k < nL ∧ q.1.2 = k ∧ |q.2 - k| ≤ 1 / 4 := by
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  have hq0 := q.1.1.2.1
  have hq1 := q.1.1.2.2
  constructor
  · rintro ⟨p, hp, hpq⟩
    have e1 : φ (p.1.1 : ℝ) = (q.1.1 : ℝ) / 2 := by
      rw [← hφ.stretch_fst_coe hδ1 p, hpq]
      exact half_zero_fst q.1
    have e2 : p.1.2 = q.1.2 := by
      show (stretch φ p).1.2 = (Prod.map (IsCoproduct.half 0) id q).1.2
      rw [hpq]
    have e3 : p.2 = q.2 := by
      show (stretch φ p).2 = (Prod.map (IsCoproduct.half 0) id q).2
      rw [hpq]
    have hpδ : (p.1.1 : ℝ) < δ := hφ.lt_of_map_le_half hcol.pos (by rw [e1]; linarith)
    obtain ⟨k, hk, hk1, hk2⟩ := (hcol.left p hpδ.le).1 hp
    exact ⟨k, hk, e2 ▸ hk1, e3 ▸ hk2⟩
  · rintro ⟨k, hk, hk1, hk2⟩
    obtain ⟨x, hx0, hxδ, hx⟩ := hφ.exists_map_eq hcol.pos
      (show (0 : ℝ) ≤ (q.1.1 : ℝ) / 2 by linarith)
      (show (q.1.1 : ℝ) / 2 < (δ + 1) / 2 by linarith [hcol.pos])
    have hx1 : x ≤ 1 := by linarith
    refine ⟨((⟨x, hx0, hx1⟩, q.1.2), q.2), (hcol.left _ hxδ.le).2 ⟨k, hk, hk1, hk2⟩, ?_⟩
    refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
    rw [hφ.stretch_fst_coe hδ1]
    show φ x = ((IsCoproduct.half 0 q.1).1 : ℝ)
    rw [hx, half_zero_fst]

/-- The part of the squeezed tangle over the right half of the strip is the tangle itself. -/
theorem IsCollaredParam.preimage_half_one_stretch (hcol : IsCollaredParam δ nL nR c a)
    (hφ : IsSqueezeRight δ φ) :
    Prod.map (IsCoproduct.half 1) id ⁻¹' (stretch φ '' bandSystemSet c a) =
      bandSystemSet c a := by
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  ext q
  have hq0 := q.1.1.2.1
  have hq1 := q.1.1.2.2
  constructor
  · rintro ⟨p, hp, hpq⟩
    have e1 : φ (p.1.1 : ℝ) = ((q.1.1 : ℝ) + 1) / 2 := by
      rw [← hφ.stretch_fst_coe hδ1 p, hpq]
      exact half_one_fst q.1
    have e2 : p.1.2 = q.1.2 := by
      show (stretch φ p).1.2 = (Prod.map (IsCoproduct.half 1) id q).1.2
      rw [hpq]
    have e3 : p.2 = q.2 := by
      show (stretch φ p).2 = (Prod.map (IsCoproduct.half 1) id q).2
      rw [hpq]
    rcases le_or_gt δ (p.1.1 : ℝ) with hpδ | hpδ
    · rw [hφ.eq_of_le _ hpδ] at e1
      have e4 : p.1.1 = q.1.1 := Subtype.ext (by linarith)
      rw [← show p = q from Prod.ext (Prod.ext e4 e2) e3]
      exact hp
    · have hlt : φ (p.1.1 : ℝ) < φ δ := hφ.strictMono hpδ
      rw [e1, hφ.eq_of_le δ le_rfl] at hlt
      have hqδ : (q.1.1 : ℝ) < δ := by linarith
      obtain ⟨k, hk, hk1, hk2⟩ := (hcol.left p hpδ.le).1 hp
      exact (hcol.left q hqδ.le).2 ⟨k, hk, e2 ▸ hk1, e3 ▸ hk2⟩
  · intro hq
    rcases le_or_gt δ (q.1.1 : ℝ) with hqδ | hqδ
    · refine ⟨q, hq, Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl⟩
      rw [hφ.stretch_fst_coe hδ1, hφ.eq_of_le _ hqδ]
      exact (half_one_fst q.1).symm
    · obtain ⟨k, hk, hk1, hk2⟩ := (hcol.left q hqδ.le).1 hq
      obtain ⟨x, hx0, hxδ, hx⟩ := hφ.exists_map_eq hcol.pos
        (show (0 : ℝ) ≤ ((q.1.1 : ℝ) + 1) / 2 by linarith)
        (show ((q.1.1 : ℝ) + 1) / 2 < (δ + 1) / 2 by linarith)
      have hx1 : x ≤ 1 := by linarith
      refine ⟨((⟨x, hx0, hx1⟩, q.1.2), q.2), (hcol.left _ hxδ.le).2 ⟨k, hk, hk1, hk2⟩, ?_⟩
      refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
      rw [hφ.stretch_fst_coe hδ1]
      show φ x = ((IsCoproduct.half 1 q.1).1 : ℝ)
      rw [hx, half_one_fst]

end Lifts

/-! ### The lifts of the squeezed tangle -/

section Coproduct

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {φ : ℝ → ℝ}

/-- **The lifts of the squeezed tangle.**  Let `T` be a collared stated tangle and `TR` its image
under the stretching by a squeezing function, with the states of `T`.  The lifts of `TR` to the
two halves of the strip are the pairs of the flat parallel arcs, with the states of the left
ends of `T` on the left and any states `ν` on the right, and of `T` with the states `ν` on its
left ends. -/
theorem IsCollaredParam.isFaceLift_stretch_iff (hcol : IsCollaredParam δ nL nR c a)
    (hφ : IsSqueezeRight δ φ) (hB : T.1.1 = bandSystemSet c a)
    {TR : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hTR1 : TR.1.1 = stretch φ '' T.1.1) (hTR2 : TR.1.2 = T.1.2)
    {Tν : (Fin nL → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (hTν : ∀ ν, IsStdRelabel 0 ν T (Tν ν))
    (T₀ : Fin 2 → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)) :
    StatedTangle.IsFaceLift IsCoproduct.half TR T₀ ↔
      ∃ ν : Fin nL → ℤˣ,
        T₀ = ![arcs.tangle 1 (fun k : Fin nL => leftState T k) ν, Tν ν] := by
  -- the ends of the tangle on the left boundary line
  have hleft : ∀ (l : ℤˣ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ), (p.1.1 : ℝ) = 0 →
      (p ∈ T.1.2 l ↔ p ∈ T.1.1 ∧ ∃ k : Fin nL, p.1.2 = ((k : ℕ) : ℝ) ∧ leftState T k = l) :=
    fun l p hp => hcol.mem_ends_left_iff hB l hp
  -- the flat bands over the left collar, in terms of `Fin nL`
  have hflat : ∀ q : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (q.1.1 : ℝ) = 0 →
      (q ∈ T.1.1 ↔ ∃ j : Fin nL, q.1.2 = ((j : ℕ) : ℝ) ∧ |q.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4) := by
    intro q hq
    rw [hB, hcol.left q (by rw [hq]; exact hcol.pos.le)]
    exact ⟨fun ⟨k, hk, h1, h2⟩ => ⟨⟨k, hk⟩, h1, h2⟩, fun ⟨j, h1, h2⟩ => ⟨j, j.2, h1, h2⟩⟩
  have hcast : ∀ {j k : Fin nL}, ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ) → j = k := fun h =>
    Fin.ext (Nat.cast_injective h)
  -- the states of the relabelled tangle on its left ends
  have hstd0 : ∀ (ν : Fin nL → ℤˣ) (l : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ), (q.1.1 : ℝ) = 0 →
      (q ∈ (Tν ν).1.2 l ↔
        ∃ j : Fin nL, q.1.2 = ((j : ℕ) : ℝ) ∧ |q.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4 ∧ ν j = l) := by
    intro ν l q hq
    rw [(hTν ν).2 l q, hflat q hq]
    constructor
    · rintro ⟨⟨j, hj, hj'⟩, ⟨h1, -⟩ | ⟨-, k, hk, hkl⟩⟩
      · rw [hq] at h1; norm_num at h1
      · obtain rfl : j = k := hcast (hj.symm.trans hk)
        exact ⟨j, hj, hj', hkl⟩
    · rintro ⟨j, hj, hj', hjl⟩
      exact ⟨⟨j, hj, hj'⟩, Or.inr ⟨hq, j, hj, hjl⟩⟩
  -- the states of the relabelled tangle on its right ends
  have hstd1 : ∀ (ν : Fin nL → ℤˣ) (l : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ), (q.1.1 : ℝ) = 1 →
      (q ∈ (Tν ν).1.2 l ↔ q ∈ T.1.2 l) := by
    intro ν l q hq
    rw [(hTν ν).2 l q]
    constructor
    · rintro ⟨-, ⟨-, h⟩ | ⟨h0, -⟩⟩
      · exact h
      · rw [hq] at h0; norm_num at h0
    · intro h
      exact ⟨(T.ends_subset_inter_boundary l h).1, Or.inl ⟨by rw [hq]; norm_num, h⟩⟩
  -- the states of the flat arcs
  have harc0 : ∀ (ν : Fin nL → ℤˣ) (l : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ), (q.1.1 : ℝ) = 0 →
      (q ∈ (arcs.tangle 1 (fun k : Fin nL => leftState T k) ν).1.2 l ↔ q ∈ T.1.2 l) := by
    intro ν l q hq
    rw [mem_arcs_tangle_one_ends, hleft l q hq, hflat q hq]
    constructor
    · rintro ⟨j, hj, hj', ⟨hjl, -⟩ | ⟨-, h1⟩⟩
      · exact ⟨⟨j, hj, hj'⟩, j, hj, hjl⟩
      · rw [hq] at h1; norm_num at h1
    · rintro ⟨⟨j, hj, hj'⟩, k, hk, hkl⟩
      obtain rfl : j = k := hcast (hj.symm.trans hk)
      exact ⟨j, hj, hj', Or.inl ⟨hkl, hq⟩⟩
  have harc1 : ∀ (ν : Fin nL → ℤˣ) (l : ℤˣ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ), (q.1.1 : ℝ) = 1 →
      (q ∈ (arcs.tangle 1 (fun k : Fin nL => leftState T k) ν).1.2 l ↔
        ∃ j : Fin nL, q.1.2 = ((j : ℕ) : ℝ) ∧ |q.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4 ∧ ν j = l) := by
    intro ν l q hq
    rw [mem_arcs_tangle_one_ends]
    refine exists_congr fun j => and_congr_right fun _ => and_congr_right fun _ => ?_
    constructor
    · rintro (⟨-, h0⟩ | ⟨h, -⟩)
      · rw [hq] at h0; norm_num at h0
      · exact h
    · exact fun h => Or.inr ⟨h, hq⟩
  -- the bands of the two halves
  have hband0 : ∀ η μ : Fin nL → ℤˣ, (arcs.tangle 1 η μ).1.1 =
      Prod.map (IsCoproduct.half 0) id ⁻¹' TR.1.1 := by
    intro η μ
    ext q
    rw [mem_arcs_tangle_one_bands, hTR1, hB, hcol.preimage_half_zero_stretch hφ]
  have hband1 : T.1.1 = Prod.map (IsCoproduct.half 1) id ⁻¹' TR.1.1 := by
    rw [hTR1, hB, hcol.preimage_half_one_stretch hφ]
  constructor
  · rintro ⟨hb, hX, hg⟩
    have hB0 : (T₀ 0).1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
        (band (fun j : Fin nL => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ))
          fun j => ((j : ℕ) : ℝ)) :=
      (hb 0).trans (hband0 (fun _ => 1) fun _ => 1).symm
    obtain ⟨σ₀, hσ₀⟩ := (T₀ 0).exists_labels_of_bands_eq
      (isTangleParam_band (fun _ _ h => one_le_abs_units_mul_sub 1 h)
        (fun _ _ h => one_le_abs_sub h) _) hB0
    have hη : ∀ j : Fin nL, σ₀ j false = leftState T j := by
      intro j
      have hx : (((leftPoint j j).1.1 : Icc (0 : ℝ) 1) : ℝ) = 0 := leftPoint_fst_coe _ _
      have hmem : leftPoint j j ∈ (T₀ 0).1.2 (σ₀ j false) := by
        rw [hσ₀, mem_bandEnds_band]
        exact ⟨j, rfl, Or.inl ⟨rfl, hx, by simp [leftPoint]⟩⟩
      have h2 := (hX 0 _ (leftPoint j j) ((half_zero_mem_boundary_iff _).2 hx)).1 hmem
      rw [half_zero_eq_self hx, hTR2] at h2
      obtain ⟨-, k, hk, hkl⟩ := (hleft _ _ hx).1 h2
      obtain rfl : j = k := hcast hk
      exact hkl.symm
    refine ⟨fun j => σ₀ j true, ?_⟩
    funext f
    revert f
    refine Fin.forall_fin_two.2 ⟨?_, ?_⟩
    · have e : σ₀ = fun j e => bif e then σ₀ j true else leftState T j := by
        funext j e
        cases e
        · exact hη j
        · rfl
      refine Subtype.ext (Prod.ext hB0 ?_)
      show (T₀ 0).1.2 = bandEnds
        (band (fun j : Fin nL => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) fun j => ((j : ℕ) : ℝ))
        (fun j e => bif e then σ₀ j true else leftState T j)
      rw [hσ₀, ← e]
    · show T₀ 1 = Tν fun j => σ₀ j true
      refine IsStdRelabel.unique ⟨(hb 1).trans hband1.symm, fun l p => ?_⟩ (hTν _)
      have hx1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
      -- the point of the left half glued to `p`, when `p` lies on the left boundary line
      have hglue : (p.1.1 : ℝ) = 0 →
          (p ∈ (T₀ 1).1.2 l ↔ ((⟨1, hx1⟩, p.1.2), p.2) ∈ (T₀ 0).1.2 l) := fun hp0 =>
        (hg 0 1 l ((⟨1, hx1⟩, p.1.2), p.2) p
          ((half_zero_eq_half_one_iff _ _).2 ⟨rfl, hp0, rfl⟩) rfl).symm
      have hq1 : ∀ q : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (q.1.1 : ℝ) = 1 →
          (q ∈ (T₀ 0).1.2 l ↔ ∃ j : Fin nL, q.1.2 = ((j : ℕ) : ℝ) ∧
            |q.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4 ∧ σ₀ j true = l) := by
        intro q hq
        rw [hσ₀, mem_bandEnds_band]
        refine exists_congr fun j => and_congr_right fun _ => ?_
        constructor
        · rintro (⟨-, h0, -⟩ | ⟨h, -, h'⟩)
          · rw [hq] at h0; norm_num at h0
          · exact ⟨h', h⟩
        · exact fun ⟨h', h⟩ => Or.inr ⟨h, hq, h'⟩
      constructor
      · intro hp
        have hpb := (T₀ 1).ends_subset_inter_boundary l hp
        have hpT : p ∈ T.1.1 := by rw [← (hb 1).trans hband1.symm]; exact hpb.1
        refine ⟨hpT, ?_⟩
        rcases (mem_boundary_strip_iff p.1).1 (TangleStack.mem_boundary_prod_real_iff.1 hpb.2)
          with hp0 | hp1
        · obtain ⟨j, hj, -, hjl⟩ := (hq1 _ rfl).1 ((hglue hp0).1 hp)
          exact Or.inr ⟨hp0, j, hj, hjl⟩
        · have h2 := (hX 1 l p ((half_one_mem_boundary_iff _).2 hp1)).1 hp
          rw [half_one_eq_self hp1, hTR2] at h2
          exact Or.inl ⟨by rw [hp1]; norm_num, h2⟩
      · rintro ⟨hpT, ⟨hp1, hl⟩ | ⟨hp0, k, hk, hkl⟩⟩
        · have hp1' : (p.1.1 : ℝ) = 1 := by rw [hp1]; norm_num
          refine (hX 1 l p ((half_one_mem_boundary_iff _).2 hp1')).2 ?_
          rw [half_one_eq_self hp1', hTR2]
          exact hl
        · obtain ⟨j, hj, hj'⟩ := (hflat p hp0).1 hpT
          obtain rfl : j = k := hcast (hj.symm.trans hk)
          exact (hglue hp0).2 ((hq1 _ rfl).2 ⟨j, hj, hj', hkl⟩)
  · rintro ⟨ν, rfl⟩
    refine ⟨Fin.forall_fin_two.2 ⟨hband0 _ _, (hTν ν).1.trans hband1⟩, ?_, ?_⟩
    · refine Fin.forall_fin_two.2 ⟨fun l p hp => ?_, fun l p hp => ?_⟩
      · have hp0 := (half_zero_mem_boundary_iff _).1 hp
        rw [half_zero_eq_self hp0, hTR2]
        exact harc0 ν l p hp0
      · have hp1 := (half_one_mem_boundary_iff _).1 hp
        rw [half_one_eq_self hp1, hTR2]
        exact hstd1 ν l p hp1
    · refine Fin.forall_fin_two.2 ⟨Fin.forall_fin_two.2 ⟨?_, ?_⟩, Fin.forall_fin_two.2 ⟨?_, ?_⟩⟩
      · intro l p q hpq hh
        have e : p = q := Prod.ext ((isClosedEmbedding_half 0).injective hpq) hh
        rw [e]
      · intro l p q hpq hh
        obtain ⟨hp1, hq0, hy⟩ := (half_zero_eq_half_one_iff _ _).1 hpq
        show p ∈ (arcs.tangle 1 (fun k : Fin nL => leftState T k) ν).1.2 l ↔ q ∈ (Tν ν).1.2 l
        rw [harc1 ν l p hp1, hstd0 ν l q hq0, hy, hh]
      · intro l p q hpq hh
        obtain ⟨hq1, hp0, hy⟩ := (half_zero_eq_half_one_iff _ _).1 hpq.symm
        show p ∈ (Tν ν).1.2 l ↔ q ∈ (arcs.tangle 1 (fun k : Fin nL => leftState T k) ν).1.2 l
        rw [harc1 ν l q hq1, hstd0 ν l p hp0, hy, hh]
      · intro l p q hpq hh
        have e : p = q := Prod.ext ((isClosedEmbedding_half 1).injective hpq) hh
        rw [e]

end Coproduct

/-! ### The state sum -/

section Sum

variable {δ : ℝ} {nL nR n m : ℕ} {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)} {φ : ℝ → ℝ}

/-- **The coproduct of a collared tangle, squeezed to the right.**  Let `T` be a collared stated
tangle of the bigon, with `nL` ends on the left boundary line.  A coproduct of the stated skein
algebra of the bigon sends the class of `T` to the sum, over the states `ν` on the middle line,
of the tensor products of the class of the `nL` flat parallel arcs with the states of the left
ends of `T` on the left and the states `ν` on the right, and of the class of `T` with the states
`ν` on its left ends.  The coproduct is computed on the image of `T` under the stretching by the
squeezing function, which is isotopic to `T` and vertically transverse to the middle line. -/
theorem IsCollaredParam.coproduct_eq_sum_left (hcol : IsCollaredParam δ nL nR c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : T.1 = (bandSystemSet c a, bandEnds a σ))
    (R : Type*) [CommRing R] (r : Rˣ)
    (Δ : StatedSkein orientation R r →ₐ[R] ⨂[R] _ : Fin 2, StatedSkein orientation R r)
    (hΔ : IsCoproduct R r Δ)
    (Tν : (Fin nL → ℤˣ) → StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
    (hTν : ∀ ν, IsStdRelabel 0 ν T (Tν ν)) :
    Δ (StatedSkein.mk orientation R r T) =
      ∑ ν : Fin nL → ℤˣ, PiTensorProduct.tprod R
        ![arcs R r (fun k : Fin nL => leftState T k) ν, StatedSkein.mk orientation R r (Tν ν)] := by
  classical
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  have hφ : IsSqueezeRight δ (squeezeRight δ) := isSqueezeRight_squeezeRight hcol.pos hδ1
  obtain ⟨hsm, hs0, hs1, hsd, -, -⟩ := squeezeRight_spec hcol.pos hδ1
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_isInteriorDiffeotopy_stretch hsm hs0 hs1 hsd
  obtain ⟨TR, hiso, hTR1, hTR2⟩ := T.exists_isotopicB_image hΦ
  rw [hΦ1] at hTR1
  have hB : T.1.1 = bandSystemSet c a := congrArg Prod.fst hT
  have hE : T.1.2 = bandEnds a σ := congrArg Prod.snd hT
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the squeezed tangle is vertically transverse to the middle line
  have hvt : TR.IsVerticallyTransverse midLine := by
    have hpar := h.comp_diffeotopy hΦ h11
    have hends := h.bandEnds_comp_diffeotopy hΦ h11 σ
    rw [hΦ1] at hpar hends
    obtain ⟨v1, v2, v3⟩ := hcol.isVerticalCrossing_stretch hφ
      fun i p hp => (hcol.lt_closed_lt h i hp).1
    refine ⟨n, m, fun i => stretch (squeezeRight δ) ∘ c i,
      fun j => stretch (squeezeRight δ) ∘ a j, σ, hpar, ?_, v1, v2, ?_⟩
    · refine Prod.ext ?_ ?_
      · show TR.1.1 = bandSystemSet (fun i => stretch (squeezeRight δ) ∘ c i)
          fun j => stretch (squeezeRight δ) ∘ a j
        rw [TangleStack.bandSystemSet_comp, hTR1, hB]
      · show TR.1.2 = bandEnds (fun j => stretch (squeezeRight δ) ∘ a j) σ
        rw [hends, hTR2, hE]
    · rw [hTR1, hB]
      exact v3
  rw [StatedSkein.mk_eq_of_isotopic hiso, hΔ.2 TR (hvt.isJointlyVerticallyTransverse fun e =>
    image_connectedComponentIn_eq_midLine half_fst_snd e.2.1 e.2.2)]
  simp only [IsTriangularDecomposition.lifts, Set.mem_ofPred_eq]
  -- the lifts are indexed by the states on the middle line
  set G : (Fin nL → ℤˣ) → Fin 2 →
      StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
    fun ν => ![arcs.tangle 1 (fun k : Fin nL => leftState T k) ν, Tν ν] with hG
  have hGinj : Function.Injective G := fun ν ν' hνν' =>
    arcs_tangle_one_right_injective _ (congrFun hνν' 0)
  have hset : {T₀ | StatedTangle.IsFaceLift IsCoproduct.half TR T₀} = range G := by
    ext T₀
    rw [mem_ofPred_eq, hcol.isFaceLift_stretch_iff hφ hB hTR1 hTR2 hTν, mem_range]
    exact ⟨fun ⟨ν, hν⟩ => ⟨ν, hν.symm⟩, fun ⟨ν, hν⟩ => ⟨ν, hν.symm⟩⟩
  have hsum : ∑ᶠ (T₀ : Fin 2 →
        StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ))
        (_ : StatedTangle.IsFaceLift IsCoproduct.half TR T₀),
        PiTensorProduct.tprod R (fun f => StatedSkein.mk orientation R r (T₀ f)) =
      ∑ᶠ T₀ ∈ range G,
        PiTensorProduct.tprod R (fun f => StatedSkein.mk orientation R r (T₀ f)) := by
    rw [← hset]
    rfl
  rw [hsum, finsum_mem_range hGinj, finsum_eq_sum_of_fintype]
  refine Finset.sum_congr rfl fun ν _ => ?_
  congr 1
  funext f
  revert f
  exact Fin.forall_fin_two.2 ⟨rfl, rfl⟩

end Sum

end Skein.Bigon
