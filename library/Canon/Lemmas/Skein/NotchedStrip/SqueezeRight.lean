/-
The coaction of the middle line on a collared stated tangle of the strip without points of its
right edge, squeezed into the right half.
-/
import Canon.Lemmas.Skein.BigonSqueezeRight
import Canon.Lemmas.Skein.NotchedStrip.CollarDefs
import Canon.Lemmas.Skein.NotchedStrip.MidCoaction
import Canon.Lemmas.Skein.NotchedStrip.Stretch

/-!
# The state sum of a collared tangle of the notched strip squeezed to the right

Let `N` be a closed set of real numbers and `T` a stated tangle of the strip without the points
`(1, y)`, `y ∈ N` (`Skein.NotchedStrip.surface N`), which read in the strip is collared for `N`:
over the collar `x ≤ δ` of the left boundary line its bands are the flat ones, at the levels
`k < nL`.  The stretching `((x, y), h) ↦ ((φ x, y), h)` by a squeezing function `φ`
(`Skein.Bigon.IsSqueezeRight`) carries `T` to an isotopic stated tangle `TR`, whose part over
the right half of the surface is `T` itself and whose part over the left half consists of flat
bands.  The tangle `TR` crosses the middle line vertically and transversally, at the points that
come from the collar, so the coaction of the middle line is computed on it by the state sum: the
pairs of stated tangles into which the two halves cut `TR` are the flat parallel arcs, with the
states of the left ends of `T` on the left and any states `ν` on the right, together with `T`
carrying the states `ν` on its left ends.  Among them the pair of the flat arcs with the states
of the left ends of `T` on both sides and of `T` itself is the only one that a counit of the
bigon does not kill.  Only the left collar is used, so the positions of the ends on the right
edge play no role.

## Main results

* `Skein.NotchedStrip.IsCollaredParam.isVerticalCrossing_stretch`: the squeezed tangle crosses
  the middle line vertically and transversally.
* `Skein.NotchedStrip.IsCollaredParam.exists_eq_arcs_of_isGluing`: the left piece of the
  squeezed tangle consists of flat parallel arcs with the states of the left ends of `T` on the
  left.
* `Skein.NotchedStrip.eq_of_isGluing_halves`: the left piece determines the right piece.
* `Skein.NotchedStrip.IsCollaredParam.isGluing_arcs_self`: the flat parallel arcs with the
  states of the left ends of `T` on both sides, and `T`, are the two pieces of the squeezed
  tangle.
* `Skein.NotchedStrip.IsCollaredParam.counit_midCoaction`: a counit of the bigon contracts the
  coaction of the class of a collared stated tangle to the class itself.
-/

open scoped Manifold ContDiff TensorProduct
open Set

noncomputable section

namespace Skein.NotchedStrip


/-! ### The left collar, in the strip -/

section Strip

variable {N : TopologicalSpace.Closeds ℝ} {δ : ℝ} {nL nR n m : ℕ} {Y : ℕ → ℝ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {φ : ℝ → ℝ}
  {F : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- Two points of the bands of a tangle collared for `N` over the same point of the
left collar, at the same height, are equal: there the bands are the flat ones. -/
theorem IsCollaredParam.eq_of_left (hcol : IsCollaredParam N δ nL nR Y c a)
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

/-- **The closed components of a tangle collared for `N` stay off the left collar.**  A
flat band over the collar is connected and reaches the boundary line, so it does not meet a
closed component. -/
theorem IsCollaredParam.lt_closed (hcol : IsCollaredParam N δ nL nR Y c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a) (i : Fin n) {p : ℝ × ℝ}
    (hp : p.2 ∈ Icc (-1 : ℝ) 1) : δ < ((c i p).1.1 : ℝ) := by
  have hqc : c i p ∈ bandSet c := ⟨i, p.1, p.2, abs_le.2 hp, rfl⟩
  have hx01 := (c i p).1.1.2
  have hint : ∀ z ∈ bandSet c, ¬ ((z.1.1 : ℝ) = 0 ∨ (z.1.1 : ℝ) = 1) := by
    rintro z ⟨i', s, t, ht, rfl⟩ hz
    exact ((((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).prod 𝓘(ℝ, ℝ)).isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.1.1.2.2.2.2 i' s t ht) ((Bigon.mem_boundary_thickStrip_iff _).2 hz)
  have hcont : Continuous fun x : ℝ =>
      (((projIcc 0 1 zero_le_one x, (c i p).1.2), (c i p).2) : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :=
    (continuous_projIcc.prodMk continuous_const).prodMk continuous_const
  have hself : (((projIcc 0 1 zero_le_one ((c i p).1.1 : ℝ), (c i p).1.2), (c i p).2) :
      (Icc (0 : ℝ) 1 × ℝ) × ℝ) = c i p :=
    Prod.ext (Prod.ext (projIcc_val zero_le_one _) rfl) rfl
  refine lt_of_not_ge fun hle => ?_
  -- the flat band from the left boundary line to the point
  obtain ⟨k, hk, hy, hh⟩ := (hcol.left _ hle).1 (Or.inl hqc)
  have hsub : (fun x : ℝ => (((projIcc 0 1 zero_le_one x, (c i p).1.2), (c i p).2) :
      (Icc (0 : ℝ) 1 × ℝ) × ℝ)) '' Icc 0 ((c i p).1.1 : ℝ) ⊆ bandSystemSet c a := by
    rintro _ ⟨x, hx, rfl⟩
    refine (hcol.left _ ?_).2 ⟨k, hk, hy, hh⟩
    show ((projIcc 0 1 zero_le_one x : Icc (0 : ℝ) 1) : ℝ) ≤ δ
    rw [projIcc_of_mem zero_le_one ⟨hx.1, hx.2.trans hx01.2⟩]
    exact hx.2.trans hle
  have h0 := Bigon.subset_bandSet_of_isPreconnected h
    (isPreconnected_Icc.image _ hcont.continuousOn) hsub ⟨_, right_mem_Icc.2 hx01.1, hself⟩ hqc
    ⟨0, left_mem_Icc.2 hx01.1, rfl⟩
  exact hint _ h0 (Or.inl (by simp))

/-- The part of the squeezed tangle over the left half of the strip consists of the flat
bands. -/
theorem IsCollaredParam.preimage_half_zero_stretch (hcol : IsCollaredParam N δ nL nR Y c a)
    (hφ : Bigon.IsSqueezeRight δ φ) (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (Bigon.IsCoproduct.half 0) id ⁻¹' (Bigon.stretch φ '' bandSystemSet c a) ↔
      ∃ k : ℕ, k < nL ∧ q.1.2 = k ∧ |q.2 - k| ≤ 1 / 4 := by
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  have hq0 := q.1.1.2.1
  have hq1 := q.1.1.2.2
  constructor
  · rintro ⟨p, hp, hpq⟩
    have e1 : φ (p.1.1 : ℝ) = (q.1.1 : ℝ) / 2 := by
      rw [← hφ.stretch_fst_coe hδ1 p, hpq]
      exact Bigon.half_zero_fst q.1
    have e2 : p.1.2 = q.1.2 := by
      show (Bigon.stretch φ p).1.2 = (Prod.map (Bigon.IsCoproduct.half 0) id q).1.2
      rw [hpq]
    have e3 : p.2 = q.2 := by
      show (Bigon.stretch φ p).2 = (Prod.map (Bigon.IsCoproduct.half 0) id q).2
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
    show φ x = ((Bigon.IsCoproduct.half 0 q.1).1 : ℝ)
    rw [hx, Bigon.half_zero_fst]

/-- The part of the squeezed tangle over the right half of the strip is the tangle itself. -/
theorem IsCollaredParam.preimage_half_one_stretch (hcol : IsCollaredParam N δ nL nR Y c a)
    (hφ : Bigon.IsSqueezeRight δ φ) :
    Prod.map (Bigon.IsCoproduct.half 1) id ⁻¹' (Bigon.stretch φ '' bandSystemSet c a) =
      bandSystemSet c a := by
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  ext q
  have hq0 := q.1.1.2.1
  have hq1 := q.1.1.2.2
  constructor
  · rintro ⟨p, hp, hpq⟩
    have e1 : φ (p.1.1 : ℝ) = ((q.1.1 : ℝ) + 1) / 2 := by
      rw [← hφ.stretch_fst_coe hδ1 p, hpq]
      exact Bigon.half_one_fst q.1
    have e2 : p.1.2 = q.1.2 := by
      show (Bigon.stretch φ p).1.2 = (Prod.map (Bigon.IsCoproduct.half 1) id q).1.2
      rw [hpq]
    have e3 : p.2 = q.2 := by
      show (Bigon.stretch φ p).2 = (Prod.map (Bigon.IsCoproduct.half 1) id q).2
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
      exact (Bigon.half_one_fst q.1).symm
    · obtain ⟨k, hk, hk1, hk2⟩ := (hcol.left q hqδ.le).1 hq
      obtain ⟨x, hx0, hxδ, hx⟩ := hφ.exists_map_eq hcol.pos
        (show (0 : ℝ) ≤ ((q.1.1 : ℝ) + 1) / 2 by linarith)
        (show ((q.1.1 : ℝ) + 1) / 2 < (δ + 1) / 2 by linarith)
      have hx1 : x ≤ 1 := by linarith
      refine ⟨((⟨x, hx0, hx1⟩, q.1.2), q.2), (hcol.left _ hxδ.le).2 ⟨k, hk, hk1, hk2⟩, ?_⟩
      refine Prod.ext (Prod.ext (Subtype.ext ?_) rfl) rfl
      rw [hφ.stretch_fst_coe hδ1]
      show φ x = ((Bigon.IsCoproduct.half 1 q.1).1 : ℝ)
      rw [hx, Bigon.half_one_fst]

/-- **The ends on the left boundary line of a stated tangle of the strip collared for
`N`**: a point over `x = 0` has the state `l` exactly when it is a point of the bands, over
some `(0, k)` with `k < nL`, and `l` is the state `Bigon.leftState F k` of the level `k`. -/
theorem IsCollaredParam.mem_ends_left_iff (hcol : IsCollaredParam N δ nL nR Y c a)
    (hB : F.1.1 = bandSystemSet c a) (l : ℤˣ) {p : (Icc (0 : ℝ) 1 × ℝ) × ℝ}
    (hp : (p.1.1 : ℝ) = 0) :
    p ∈ F.1.2 l ↔
      p ∈ F.1.1 ∧ ∃ k : Fin nL, p.1.2 = ((k : ℕ) : ℝ) ∧ Bigon.leftState F k = l := by
  have hN : ∀ q : (Icc (0 : ℝ) 1 × ℝ) × ℝ, q.1.1 = ⟨0, left_mem_Icc.2 zero_le_one⟩ →
      (q ∈ F.1.1 ↔ ∃ k : ℕ, k < nL ∧ q.1.2 = k ∧ |q.2 - k| ≤ 1 / 4) := fun q hq => by
    rw [hB]
    exact hcol.left q (by rw [hq]; exact hcol.pos.le)
  have hp' : p.1.1 = ⟨0, left_mem_Icc.2 zero_le_one⟩ := Subtype.ext hp
  rw [Bigon.mem_ends_iff_centre (Or.inl rfl) hN l hp']
  refine and_congr_right fun _ => exists_congr fun k => and_congr_right fun _ => ?_
  rw [← Bigon.leftPoint_eq]
  refine (Bigon.ite_mem_ends_eq_iff ?_ ((Bigon.mem_boundary_thickStrip_iff _).2
    (Or.inl (Bigon.leftPoint_fst_coe _ _))) l).symm
  rw [Bigon.leftPoint_eq]
  exact (hN _ rfl).2 ⟨k, k.2, rfl, by simp⟩

end Strip

/-! ### The squeezed tangle and the middle line -/

section Crossing

variable {N : TopologicalSpace.Closeds ℝ} {δ : ℝ} {nL nR n m : ℕ} {Y : ℕ → ℝ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {φ : ℝ → ℝ}

namespace SqueezeRight

/-- The first coordinate of the image of a point of the thickened surface under the stretching
by a squeezing function. -/
theorem stretch_fst_coe (hφ : Bigon.IsSqueezeRight δ φ) (hδ : δ ≤ 1) (z : surface N × ℝ) :
    ((((stretch N φ z).1 : Icc (0 : ℝ) 1 × ℝ).1 : Icc (0 : ℝ) 1) : ℝ) =
      φ (((z.1 : Icc (0 : ℝ) 1 × ℝ).1 : Icc (0 : ℝ) 1) : ℝ) := by
  have e := incl_stretch hφ.strictMono hφ.map_zero (hφ.map_one hδ) z
  have e' := hφ.stretch_fst_coe hδ (incl N z)
  rw [← e] at e'
  exact e'

/-- The images under the stretching of the thickened surface, read in the thickened strip, are
the images under the stretching of the thickened strip. -/
theorem incl_image_stretch (hφ : Bigon.IsSqueezeRight δ φ) (hδ : δ ≤ 1)
    (A : Set (surface N × ℝ)) :
    incl N '' (stretch N φ '' A) = Bigon.stretch φ '' (incl N '' A) := by
  rw [image_image, image_image]
  exact image_congr fun p _ => incl_stretch hφ.strictMono hφ.map_zero (hφ.map_one hδ) p

end SqueezeRight

/-- **The squeezed tangle crosses the middle line vertically and transversally.**  Let `c'`, `a'`
parametrise a system of bands of the thickened surface which, read in the thickened strip, is
collared for `N`.  Its image under the stretching by a squeezing function is
parametrised by bands that cross the middle line of the surface vertically and transversally,
at pairwise distinct heights: the crossing points come from the left collar, where the bands are
flat. -/
theorem IsCollaredParam.isVerticalCrossing_stretch (hcol : IsCollaredParam N δ nL nR Y c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hφ : Bigon.IsSqueezeRight δ φ)
    {c' : Fin n → ℝ × ℝ → surface N × ℝ} {a' : Fin m → ℝ × ℝ → surface N × ℝ}
    (hc' : ∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → incl N (c' i p) = c i p)
    (ha' : ∀ j, ∀ p ∈ bandRect, incl N (a' j p) = a j p) :
    (∀ i, ∀ p : ℝ × ℝ, p.2 ∈ Icc (-1 : ℝ) 1 → (stretch N φ (c' i p)).1 ∈ midLine N →
      IsVerticalCrossing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (midLine N) (fun q => stretch N φ (c' i q)) p) ∧
    (∀ j, ∀ p ∈ bandRect, (stretch N φ (a' j p)).1 ∈ midLine N →
      IsVerticalCrossing ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (midLine N) (fun q => stretch N φ (a' j q)) p) ∧
    ∀ p ∈ stretch N φ '' bandSystemSet c' a', ∀ q ∈ stretch N φ '' bandSystemSet c' a',
      p.1 ∈ midLine N → q.1 ∈ midLine N → p.2 = q.2 → p = q := by
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  have hmid : ∀ z : surface N × ℝ, (stretch N φ z).1 ∈ midLine N →
      0 < ((z.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) ∧ ((z.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) < δ := by
    intro z hz
    have h1 : φ ((z.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = 1 / 2 := by
      rw [← SqueezeRight.stretch_fst_coe hφ hδ1 z]; exact hz
    refine ⟨?_, hφ.lt_of_map_le_half hcol.pos h1.le⟩
    rcases (z.1 : Icc (0 : ℝ) 1 × ℝ).1.2.1.eq_or_lt with h0 | h0
    · rw [← h0, hφ.map_zero] at h1
      norm_num at h1
    · exact h0
  have hincl : ∀ p ∈ bandSystemSet c' a', incl N p ∈ bandSystemSet c a := by
    rintro p (⟨i, s, t, ht, rfl⟩ | hp)
    · exact Or.inl ⟨i, s, t, ht, (hc' i (s, t) (abs_le.1 ht)).symm⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.1 hp
      obtain ⟨q, hq, rfl⟩ := hj
      exact Or.inr (mem_iUnion.2 ⟨j, q, hq, (ha' j q hq).symm⟩)
  refine ⟨fun i p hp hz => ?_, fun j p hp hz => ?_, ?_⟩
  · have hlt := (hmid _ hz).2
    have e : ((c i p).1.1 : ℝ) = (((c' i p).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
      rw [← hc' i p hp]; rfl
    exact absurd hlt (not_lt.2 (e ▸ (hcol.lt_closed h i hp).le))
  · obtain ⟨hz0, hzδ⟩ := hmid _ hz
    have e : ((a j p).1.1 : ℝ) = (((a' j p).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
      rw [← ha' j p hp]; rfl
    rw [← e] at hz0 hzδ
    obtain ⟨h1, h2, d, hd, hder⟩ := hcol.vertical j p hp (Or.inl ⟨hz0, hzδ.le⟩)
    -- the parameter is not at an end of the rectangle
    have hp01 : p.1 ∈ Ioo (0 : ℝ) 1 := by
      have hb : ¬ (p.1 = 0 ∨ p.1 = 1) := fun hb => by
        have hbd := (Bigon.mem_boundary_thickStrip_iff _).1 ((h.1.2.2.2.2.1 j p hp).2 hb)
        rcases hbd with hbd | hbd
        · exact hz0.ne' hbd
        · linarith [hcol.lt]
      exact ⟨lt_of_le_of_ne hp.1.1 fun h0 => hb (Or.inl h0.symm),
        lt_of_le_of_ne hp.1.2 fun h1 => hb (Or.inr h1)⟩
    refine ⟨fun s hs => ?_, ?_, ?_⟩
    · show (toSurface N (Bigon.stretch φ (incl N (a' j (p.1, s)))).1, (a' j (p.1, s)).2).1 =
        (toSurface N (Bigon.stretch φ (incl N (a' j p))).1, (a' j p).2).1
      rw [ha' j (p.1, s) ⟨hp.1, hs⟩, ha' j p hp]
      simp only [Bigon.stretch]
      rw [h1 s hs]
    · refine h2.congr fun s hs => ?_
      show (a j (p.1, s)).2 = (a' j (p.1, s)).2
      rw [← ha' j (p.1, s) ⟨hp.1, hs⟩]
      rfl
    · obtain ⟨d', hd', hder'⟩ := hφ.hasDerivAt ((a j p).1.1 : ℝ)
      refine ⟨univ, Filter.univ_mem, fun z => ((z : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) - 1 / 2, ?_, ?_,
        d' * d, mul_ne_zero hd'.ne' hd, ?_⟩
      · have e0 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) ∞
            (Subtype.val : surface N → Icc (0 : ℝ) 1 × ℝ) := contMDiff_subtype_val
        have e1 : ContMDiff ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
            (fun q : Icc (0 : ℝ) 1 × ℝ => (q.1 : ℝ)) :=
          contMDiff_subtypeVal_Icc.comp contMDiff_fst
        have e2 : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) ∞ (fun x : ℝ => x - 1 / 2) :=
          (contDiff_id.sub contDiff_const).contMDiff
        exact (e2.comp (e1.comp e0)).contMDiffOn
      · ext z
        simp only [mem_inter_iff, mem_univ, and_true, true_and, mem_ofPred_eq, mem_midLine_iff,
          sub_eq_zero]
      · have e4 : HasDerivAt (fun t => φ ((a j (t, p.2)).1.1 : ℝ) - 1 / 2) (d' * d) p.1 :=
          (HasDerivAt.comp p.1 hder' hder).sub_const _
        refine e4.congr_of_eventuallyEq (Filter.mem_of_superset (Ioo_mem_nhds hp01.1 hp01.2)
          fun t ht => ?_)
        show (((stretch N φ (a' j (t, p.2))).1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) - 1 / 2 =
          φ ((a j (t, p.2)).1.1 : ℝ) - 1 / 2
        rw [SqueezeRight.stretch_fst_coe hφ hδ1, ← ha' j (t, p.2) ⟨⟨ht.1.le, ht.2.le⟩, hp.2⟩]
        rfl
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hpm hqm hh
    have hpx := hmid p hpm
    have e1 : φ ((p.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) = φ ((q.1 : Icc (0 : ℝ) 1 × ℝ).1 : ℝ) := by
      rw [← SqueezeRight.stretch_fst_coe hφ hδ1 p, ← SqueezeRight.stretch_fst_coe hφ hδ1 q]
      exact ((mem_midLine_iff _).1 hpm).trans ((mem_midLine_iff _).1 hqm).symm
    have e2 : (incl N p).1.1 = (incl N q).1.1 := Subtype.ext (hφ.strictMono.injective e1)
    rw [incl_injective (hcol.eq_of_left (hincl p hp) (hincl q hq) hpx.2.le e2 hh)]

end Crossing

/-! ### The two pieces of the squeezed tangle -/

section Pieces

variable {N : TopologicalSpace.Closeds ℝ} {δ : ℝ} {nL nR n m : ℕ} {Y : ℕ → ℝ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {φ : ℝ → ℝ}
  {T TR : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}
  {F : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}

/-- The part of the squeezed tangle over the left half of the surface consists of the flat
bands. -/
theorem IsCollaredParam.preimage_halfLeft_stretch (hcol : IsCollaredParam N δ nL nR Y c a)
    (hφ : Bigon.IsSqueezeRight δ φ) (hB : incl N '' T.1.1 = bandSystemSet c a)
    (q : (Icc (0 : ℝ) 1 × ℝ) × ℝ) :
    q ∈ Prod.map (halfLeft N) id ⁻¹' (stretch N φ '' T.1.1) ↔
      ∃ k : ℕ, k < nL ∧ q.1.2 = k ∧ |q.2 - k| ≤ 1 / 4 := by
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  rw [← hcol.preimage_half_zero_stretch hφ q, ← hB, ← SqueezeRight.incl_image_stretch hφ hδ1]
  exact (incl_injective.mem_set_image (a := (halfLeft N q.1, q.2))).symm

/-- The part of the squeezed tangle over the right half of the surface is the tangle itself. -/
theorem IsCollaredParam.preimage_halfRight_stretch (hcol : IsCollaredParam N δ nL nR Y c a)
    (hφ : Bigon.IsSqueezeRight δ φ) (hB : incl N '' T.1.1 = bandSystemSet c a) :
    Prod.map (halfRight N) id ⁻¹' (stretch N φ '' T.1.1) = T.1.1 := by
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  ext q
  have e : q ∈ Prod.map (halfRight N) id ⁻¹' (stretch N φ '' T.1.1) ↔
      incl N q ∈ Prod.map (Bigon.IsCoproduct.half 1) id ⁻¹'
        (Bigon.stretch φ '' bandSystemSet c a) := by
    rw [← hB, ← SqueezeRight.incl_image_stretch hφ hδ1]
    exact (incl_injective.mem_set_image (a := (halfRight N q.1, q.2))).symm
  rw [e, hcol.preimage_half_one_stretch hφ, ← hB]
  exact incl_injective.mem_set_image

/-- **The left piece determines the right piece.**  Two pairs of stated tangles into which the
two halves cut a stated tangle of the surface, with the same stated tangle of the strip as left
piece, are equal: the ends of the right piece over the right boundary line have the states of
the tangle, and those over the left boundary line the states of the ends of the left piece to
which they are glued. -/
theorem eq_of_isGluing_halves {Q₁ Q₁' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}
    {Q₀ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    (h : StatedTangle.IsGluing (halfLeft N) (halfRight N) TR Q₀ Q₁)
    (h' : StatedTangle.IsGluing (halfLeft N) (halfRight N) TR Q₀ Q₁') : Q₁ = Q₁' := by
  have key : ∀ {Q Q' : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)},
      StatedTangle.IsGluing (halfLeft N) (halfRight N) TR Q₀ Q →
      StatedTangle.IsGluing (halfLeft N) (halfRight N) TR Q₀ Q' → ∀ l, Q.1.2 l ⊆ Q'.1.2 l := by
    rintro Q Q' ⟨-, -, -, -, hX, hg⟩ ⟨-, -, -, -, hX', hg'⟩ l p hp
    have hpb := (Q.ends_subset_inter_boundary l hp).2
    rcases (mem_boundary_iff p.1).1 (TangleStack.mem_boundary_prod_real_iff.1 hpb) with
      hp0 | hp1
    · -- the end is glued to a point of the left piece over the right boundary line
      have e : halfLeft N (⟨1, right_mem_Icc.2 zero_le_one⟩, (p.1 : Icc (0 : ℝ) 1 × ℝ).2) =
          halfRight N p.1 :=
        Subtype.ext ((Bigon.half_zero_eq_half_one_iff _ _).2 ⟨rfl, hp0, rfl⟩)
      exact (hg' l ((⟨1, right_mem_Icc.2 zero_le_one⟩, (p.1 : Icc (0 : ℝ) 1 × ℝ).2), p.2) p e
        rfl).1 ((hg l ((⟨1, right_mem_Icc.2 zero_le_one⟩, (p.1 : Icc (0 : ℝ) 1 × ℝ).2), p.2) p e
        rfl).2 hp)
    · have hb := (halfRight_mem_boundary_iff p.1).2 hp1
      exact (hX' l p hb).2 ((hX l p hb).1 hp)
  refine Subtype.ext (Prod.ext (h.2.2.1.trans h'.2.2.1.symm) ?_)
  funext l
  exact Subset.antisymm (key h h' l) (key h' h l)

variable (hcol : IsCollaredParam N δ nL nR Y c a) (hφ : Bigon.IsSqueezeRight δ φ)
  (hF : F.1.1 = bandSystemSet c a) (hB : incl N '' T.1.1 = bandSystemSet c a)
  (hE : ∀ l, incl N '' T.1.2 l = F.1.2 l) (hTR1 : TR.1.1 = stretch N φ '' T.1.1)
  (hTR2 : TR.1.2 = T.1.2)

include hcol hφ hF hB hE hTR1 hTR2

/-- **The left piece of the squeezed tangle.**  Let `T` be a stated tangle of the surface which,
read in the strip, is the stated tangle `F` collared for `N`, and `TR` its image under
the stretching by a squeezing function, with the states of `T`.  In every pair of stated tangles
into which the two halves cut `TR`, the left piece consists of the flat parallel arcs with the
states of the left ends of `T` on the left. -/
theorem IsCollaredParam.exists_eq_arcs_of_isGluing
    {Q₀ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ)}
    {Q₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}
    (hQ : StatedTangle.IsGluing (halfLeft N) (halfRight N) TR Q₀ Q₁) :
    ∃ ν : Fin nL → ℤˣ,
      Q₀ = Bigon.arcs.tangle 1 (fun k : Fin nL => Bigon.leftState F k) ν := by
  obtain ⟨-, hb0, -, hX0, -, -⟩ := hQ
  have hband0 : (Bigon.arcs.tangle 1 (fun _ : Fin nL => (1 : ℤˣ)) fun _ => 1).1.1 =
      Prod.map (halfLeft N) id ⁻¹' TR.1.1 := by
    ext q
    rw [Bigon.mem_arcs_tangle_one_bands, hTR1, hcol.preimage_halfLeft_stretch hφ hB]
  have hB0 : Q₀.1.1 = bandSystemSet (fun i : Fin 0 => i.elim0)
      (Bigon.band (fun j : Fin nL => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ))
        fun j => ((j : ℕ) : ℝ)) :=
    hb0.trans hband0.symm
  obtain ⟨σ₀, hσ₀⟩ := Q₀.exists_labels_of_bands_eq
    (Bigon.isTangleParam_band (fun _ _ h => Bigon.one_le_abs_units_mul_sub 1 h)
      (fun _ _ h => Bigon.one_le_abs_sub h) _) hB0
  have hη : ∀ j : Fin nL, σ₀ j false = Bigon.leftState F j := by
    intro j
    have hx : (((Bigon.leftPoint j j).1.1 : Icc (0 : ℝ) 1) : ℝ) = 0 :=
      Bigon.leftPoint_fst_coe _ _
    have hmem : Bigon.leftPoint j j ∈ Q₀.1.2 (σ₀ j false) := by
      rw [hσ₀, Bigon.mem_bandEnds_band]
      exact ⟨j, rfl, Or.inl ⟨rfl, hx, by simp [Bigon.leftPoint]⟩⟩
    have h2 := (hX0 _ (Bigon.leftPoint j j) ((halfLeft_mem_boundary_iff _).2 hx)).1 hmem
    rw [hTR2] at h2
    have h3 : Bigon.leftPoint j j ∈ F.1.2 (σ₀ j false) := by
      rw [← hE]
      exact ⟨_, h2, Prod.ext (Bigon.half_zero_eq_self hx) rfl⟩
    obtain ⟨-, k, hk, hkl⟩ := (hcol.mem_ends_left_iff hF _ hx).1 h3
    obtain rfl : j = k := Fin.ext (Nat.cast_injective (R := ℝ) hk)
    exact hkl.symm
  refine ⟨fun j => σ₀ j true, ?_⟩
  have e : σ₀ = fun j e => bif e then σ₀ j true else Bigon.leftState F j := by
    funext j e
    cases e
    · exact hη j
    · rfl
  refine Subtype.ext (Prod.ext hB0 ?_)
  show Q₀.1.2 = bandEnds
    (Bigon.band (fun j : Fin nL => (((1 : ℤˣ) : ℤ) : ℝ) * ((j : ℕ) : ℝ)) fun j => ((j : ℕ) : ℝ))
    (fun j e => bif e then σ₀ j true else Bigon.leftState F j)
  rw [hσ₀, ← e]

/-- **The squeezed tangle is glued from flat arcs and the tangle.**  Let `T` be a stated tangle
of the triangle which, read in the strip, is the stated tangle `F` collared for `N`,
and `TR` its image under the stretching by a squeezing function, with the states of `T`.  The
two halves cut `TR` into the flat parallel arcs with the states of the left ends of `T` on both
sides, and `T` itself. -/
theorem IsCollaredParam.isGluing_arcs_self :
    StatedTangle.IsGluing (halfLeft N) (halfRight N) TR
      (Bigon.arcs.tangle 1 (fun k : Fin nL => Bigon.leftState F k)
        fun k => Bigon.leftState F k) T := by
  have hTE : ∀ (l : ℤˣ) (q : surface N × ℝ), q ∈ T.1.2 l ↔ incl N q ∈ F.1.2 l := fun l q => by
    rw [← hE]
    exact incl_injective.mem_set_image.symm
  have hleft : ∀ (l : ℤˣ) (p : (Icc (0 : ℝ) 1 × ℝ) × ℝ), (p.1.1 : ℝ) = 0 →
      (p ∈ F.1.2 l ↔
        p ∈ F.1.1 ∧ ∃ k : Fin nL, p.1.2 = ((k : ℕ) : ℝ) ∧ Bigon.leftState F k = l) :=
    fun l p hp => hcol.mem_ends_left_iff hF l hp
  have hflat : ∀ q : (Icc (0 : ℝ) 1 × ℝ) × ℝ, (q.1.1 : ℝ) = 0 →
      (q ∈ F.1.1 ↔ ∃ j : Fin nL, q.1.2 = ((j : ℕ) : ℝ) ∧ |q.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4) := by
    intro q hq
    rw [hF, hcol.left q (by rw [hq]; exact hcol.pos.le)]
    exact ⟨fun ⟨k, hk, h1, h2⟩ => ⟨⟨k, hk⟩, h1, h2⟩, fun ⟨j, h1, h2⟩ => ⟨j, j.2, h1, h2⟩⟩
  have hcast : ∀ {j k : Fin nL}, ((j : ℕ) : ℝ) = ((k : ℕ) : ℝ) → j = k := fun h =>
    Fin.ext (Nat.cast_injective h)
  refine ⟨isBoundaryGluing_half, ?_, ?_, ?_, ?_, ?_⟩
  · ext q
    rw [Bigon.mem_arcs_tangle_one_bands, hTR1, hcol.preimage_halfLeft_stretch hφ hB]
  · rw [hTR1, hcol.preimage_halfRight_stretch hφ hB]
  · intro l p hp
    have hp0 := (halfLeft_mem_boundary_iff _).1 hp
    have e : incl N (halfLeft N p.1, p.2) = p := Prod.ext (Bigon.half_zero_eq_self hp0) rfl
    rw [hTR2, hTE, e, Bigon.mem_arcs_tangle_one_ends, hleft l p hp0, hflat p hp0]
    constructor
    · rintro ⟨j, hj, hj', ⟨hjl, -⟩ | ⟨hjl, -⟩⟩
      · exact ⟨⟨j, hj, hj'⟩, j, hj, hjl⟩
      · exact ⟨⟨j, hj, hj'⟩, j, hj, hjl⟩
    · rintro ⟨⟨j, hj, hj'⟩, k, hk, hkl⟩
      obtain rfl : j = k := hcast (hj.symm.trans hk)
      exact ⟨j, hj, hj', Or.inl ⟨hkl, hp0⟩⟩
  · intro l p hp
    have hp1 := (halfRight_mem_boundary_iff _).1 hp
    have e : (halfRight N p.1, p.2) = p :=
      Prod.ext (Subtype.ext (Bigon.half_one_eq_self hp1)) rfl
    rw [hTR2, e]
  · intro l p q hpq hh
    obtain ⟨hp1, hq0, hy⟩ :=
      (Bigon.half_zero_eq_half_one_iff _ _).1 (congrArg Subtype.val hpq)
    rw [Bigon.mem_arcs_tangle_one_ends, hTE, hleft l (incl N q) hq0, hflat (incl N q) hq0]
    constructor
    · rintro ⟨j, hj, hj', ⟨-, h0⟩ | ⟨hjl, -⟩⟩
      · rw [hp1] at h0
        norm_num at h0
      · have hj2 : |(incl N q).2 - ((j : ℕ) : ℝ)| ≤ 1 / 4 := by
          show |q.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4
          rw [← hh]
          exact hj'
        exact ⟨⟨j, hy.symm.trans hj, hj2⟩, j, hy.symm.trans hj, hjl⟩
    · rintro ⟨⟨j, hj, hj'⟩, k, hk, hkl⟩
      obtain rfl : j = k := hcast (hj.symm.trans hk)
      have hj2 : |p.2 - ((j : ℕ) : ℝ)| ≤ 1 / 4 := by
        rw [hh]
        exact hj'
      exact ⟨j, hy.trans hj, hj2, Or.inr ⟨hkl, hp1⟩⟩

end Pieces

/-! ### The state sum -/

section Sum

variable {R : Type*} [CommRing R] {r : Rˣ}
variable {N : TopologicalSpace.Closeds ℝ} {δ : ℝ} {nL nR n m : ℕ} {Y : ℕ → ℝ}
  {c : Fin n → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ}
  {a : Fin m → ℝ × ℝ → (Icc (0 : ℝ) 1 × ℝ) × ℝ} {σ : Fin m → Bool → ℤˣ}
  {T₁ : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N)}
  {Δ : StatedSkein (orientation N) R r →ₗ[R]
    StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r}

/-- **A counit of the bigon contracts the coaction of a collared tangle to its class.**  Let `T₁`
be a stated tangle of the surface which, read in the strip, is collared for `N`,
and `ε` a linear form on the stated skein module of the bigon that takes the value `1` on the
flat parallel arcs with the same states on both sides and `0` on those with different states.
Then `ε` applied to the left factor of the coaction of the middle line on the class of `T₁`
gives back the class of `T₁`.  The coaction is computed on the image of the tangle under the
stretching by the squeezing function, which is isotopic to it and vertically transverse to the
middle line: the left pieces are flat parallel arcs with the states of the left ends of the
tangle on the left, `ε` kills all of them but the one with the same states on the right, and the
right piece that goes with it is the tangle. -/
theorem IsCollaredParam.counit_midCoaction (hcol : IsCollaredParam N δ nL nR Y c a)
    (h : IsTangleParam ((𝓡∂ 1).prod 𝓘(ℝ, ℝ))
      (((𝓡∂ 1).prod 𝓘(ℝ, ℝ)).boundary (Icc (0 : ℝ) 1 × ℝ)) c a)
    (hT : incl N '' T₁.1.1 = bandSystemSet c a) (hT' : ∀ l, incl N '' T₁.1.2 l = bandEnds a σ l)
    (hΔ : IsMidCoaction N R r Δ) (ε : StatedSkein Bigon.orientation R r →ₗ[R] R)
    (hε : ∀ (n : ℕ) (η μ : Fin n → ℤˣ), ε (Bigon.arcs R r η μ) = if η = μ then 1 else 0) :
    TensorProduct.lid R (StatedSkein (orientation N) R r)
        (LinearMap.rTensor (StatedSkein (orientation N) R r) ε
          (Δ (StatedSkein.mk (orientation N) R r T₁))) =
      StatedSkein.mk (orientation N) R r T₁ := by
  classical
  have hδ1 : δ ≤ 1 := by linarith [hcol.lt]
  have hφ : Bigon.IsSqueezeRight δ (Bigon.squeezeRight δ) :=
    Bigon.isSqueezeRight_squeezeRight hcol.pos hδ1
  obtain ⟨hsm, hs0, hs1, hsd, -, -⟩ := Bigon.squeezeRight_spec hcol.pos hδ1
  obtain ⟨Φ, hΦ, hΦ1⟩ := exists_isInteriorDiffeotopy_stretch hsm hs0 hs1 hsd
  obtain ⟨TR, hiso, hTR1, hTR2⟩ := T₁.exists_isotopicB_image hΦ
  rw [hΦ1] at hTR1
  obtain ⟨c', a', hpar', hT1, hc', ha'⟩ := exists_param_of_incl h hT hT'
  have hB' : T₁.1.1 = bandSystemSet c' a' := congrArg Prod.fst hT1
  have hE' : T₁.1.2 = bandEnds a' σ := congrArg Prod.snd hT1
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := right_mem_Icc.2 zero_le_one
  -- the squeezed tangle is vertically transverse to the middle line
  have hvt : TR.IsVerticallyTransverse (midLine N) := by
    have hp := hpar'.comp_diffeotopy hΦ h11
    have hends := hpar'.bandEnds_comp_diffeotopy hΦ h11 σ
    rw [hΦ1] at hp hends
    obtain ⟨v1, v2, v3⟩ := hcol.isVerticalCrossing_stretch h hφ hc' ha'
    refine ⟨n, m, fun i => stretch N (Bigon.squeezeRight δ) ∘ c' i,
      fun j => stretch N (Bigon.squeezeRight δ) ∘ a' j, σ, hp, ?_, v1, v2, ?_⟩
    · refine Prod.ext ?_ ?_
      · show TR.1.1 = bandSystemSet (fun i => stretch N (Bigon.squeezeRight δ) ∘ c' i)
          fun j => stretch N (Bigon.squeezeRight δ) ∘ a' j
        rw [TangleStack.bandSystemSet_comp, hTR1, hB']
      · show TR.1.2 = bandEnds (fun j => stretch N (Bigon.squeezeRight δ) ∘ a' j) σ
        rw [hends, hTR2, hE']
    · rw [hTR1, hB']
      exact v3
  -- the tangle read in the strip
  let F : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) :=
    ⟨(bandSystemSet c a, bandEnds a σ), n, m, c, a, σ, h, rfl, rfl⟩
  have hF : F.1.1 = bandSystemSet c a := rfl
  have hE : ∀ l, incl N '' T₁.1.2 l = F.1.2 l := hT'
  have harcs := fun {Q₀ Q₁} hQ =>
    hcol.exists_eq_arcs_of_isGluing hφ hF hT hE hTR1 hTR2 (Q₀ := Q₀) (Q₁ := Q₁) hQ
  have hself := hcol.isGluing_arcs_self hφ hF hT hE hTR1 hTR2
  -- the pairs of pieces are finitely many: the left piece determines the right one
  have hfin : {q : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) ×
      StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N) |
      StatedTangle.IsGluing (halfLeft N) (halfRight N) TR q.1 q.2}.Finite := by
    refine Set.finite_coe_iff.1 (Finite.of_injective
      (fun q : {q : StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (Icc (0 : ℝ) 1 × ℝ) ×
          StatedSurfaceTangle ((𝓡∂ 1).prod 𝓘(ℝ, ℝ)) (surface N) |
          StatedTangle.IsGluing (halfLeft N) (halfRight N) TR q.1 q.2} => (harcs q.2).choose) ?_)
    rintro ⟨q, hq⟩ ⟨q', hq'⟩ hqq
    have e1 : q.1 = q'.1 := by
      rw [(harcs hq).choose_spec, (harcs hq').choose_spec]
      exact congrArg _ hqq
    have hq2 : StatedTangle.IsGluing (halfLeft N) (halfRight N) TR q.1 q'.2 := e1 ▸ hq'
    exact Subtype.ext (Prod.ext e1 (eq_of_isGluing_halves hq hq2))
  set Λ : StatedSkein Bigon.orientation R r ⊗[R] StatedSkein (orientation N) R r →ₗ[R]
      StatedSkein (orientation N) R r :=
    (TensorProduct.lid R (StatedSkein (orientation N) R r)).toLinearMap ∘ₗ
      LinearMap.rTensor (StatedSkein (orientation N) R r) ε with hΛdef
  have hΛ : ∀ x y, Λ (x ⊗ₜ[R] y) = ε x • y := fun x y => by simp [Λ]
  show Λ (Δ (StatedSkein.mk (orientation N) R r T₁)) = _
  rw [show StatedSkein.mk (orientation N) R r T₁ = StatedSkein.mk (orientation N) R r TR from
    StatedSkein.mk_eq_of_isotopic hiso, hΔ TR hvt, ← StatedSkein.mk_eq_of_isotopic hiso]
  refine (Λ.toAddMonoidHom.map_finsum_mem _ hfin).trans ?_
  -- only the pair of the flat arcs with the same states on both sides and of the tangle counts
  rw [finsum_mem_inter_support_eq _ _
    {(Bigon.arcs.tangle 1 (fun k : Fin nL => Bigon.leftState F k)
      (fun k => Bigon.leftState F k), T₁)}, finsum_mem_singleton]
  · show Λ (Bigon.arcs R r (fun k : Fin nL => Bigon.leftState F k) (fun k => Bigon.leftState F k)
      ⊗ₜ[R] StatedSkein.mk (orientation N) R r T₁) = _
    rw [hΛ, hε, if_pos rfl, one_smul]
  · ext q
    constructor
    · rintro ⟨hq, hne⟩
      refine ⟨?_, hne⟩
      obtain ⟨ν, hν⟩ := harcs hq
      by_cases hνμ : ν = fun k : Fin nL => Bigon.leftState F k
      · subst hνμ
        have hq2 : StatedTangle.IsGluing (halfLeft N) (halfRight N) TR
            (Bigon.arcs.tangle 1 (fun k : Fin nL => Bigon.leftState F k)
              fun k => Bigon.leftState F k) q.2 := hν ▸ hq
        exact Prod.ext hν (eq_of_isGluing_halves hq2 hself)
      · exfalso
        apply hne
        show Λ (StatedSkein.mk Bigon.orientation R r q.1 ⊗ₜ[R]
          StatedSkein.mk (orientation N) R r q.2) = 0
        rw [hΛ, hν]
        show ε (Bigon.arcs R r (fun k : Fin nL => Bigon.leftState F k) ν) • _ = 0
        rw [hε, if_neg (Ne.symm hνμ), zero_smul]
    · rintro ⟨hq, hne⟩
      rw [mem_singleton_iff] at hq
      subst hq
      exact ⟨hself, hne⟩

end Sum

end Skein.NotchedStrip
