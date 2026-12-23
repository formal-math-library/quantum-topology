/-
The total self-linking number modulo 4 of three framed links of Euclidean 3-space which differ by
the standard crossing of two vertical ribbons and its two smoothings.
-/
import Canon.Lemmas.Skein.RibbonPictureSets
import Canon.Lemmas.Skein.RectangleStrips
import Canon.Lemmas.Skein.SkeinTripleLinking

/-!
# Self-linking numbers at a crossing of two ribbons

Let three framed links `L₊`, `L₀`, `L∞` of Euclidean 3-space coincide outside a coordinate cube,
in which they are the standard crossing of two vertical ribbons, its `0`-smoothing and its
`∞`-smoothing, the two ribbons of the crossing being pieces of bands of `L₊` run through
lengthwise.  Then the numbers of components and the total self-linking numbers modulo `4`
(`Skein.FramedLink.selfLinking`) of the three links are related exactly as for a skein triple of
flat bands (`Skein.IsSkeinTriple.selfLinking_cases`).

The pictures are written out as sets of points, so that the result can be used beneath the file
which names them.  The proof goes through the chart composed with the inverse of the flattening
diffeomorphism `Skein.ribbonFlatten`, in which the ribbons leave the cube as flat bands and the
local formula for the total linking integral applies.

## Main results

* `Skein.exists_int_totalLinkingIntegral_flatZero_of_ne`: smoothing a crossing of two different
  ribbons lowers the total linking integral by `4π` times the sign of the chart.
* `Skein.mul_eq_one_of_flatCrossing_of_eq`: at a crossing of a ribbon with itself, run through
  twice in the same direction, the same edge of the ribbon is up on both strands.
* `Skein.exists_int_totalLinkingIntegral_flatSmoothings_of_eq`: the two smoothings of a crossing
  of a ribbon with itself.
* `Skein.ribbonTriple_selfLinking_cases`: the table of the three cases.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {ψ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-! ### In the flattened chart -/

/-- **Smoothing a crossing of two different ribbons.**  Let `b` be a band family of Euclidean
3-space which meets the cube `ψ '' standardBall` in the image of the flattened crossing of two
ribbons, the upper ribbon and the lower ribbon being lengthwise pieces of two different bands of
`b`, where `ψ` is smooth, injective on the standard ball, with Jacobian determinant of the sign
of `ε`.  If a band family `b₀` sweeps out the set which agrees with `bandSet b` outside the cube
and is the image of the flattened `0`-smoothing inside, then `b₀` has one band less than `b`,
and its total linking integral is the one of `b` minus `4π` times the sign of `ε`, up to an
integer multiple of `16π`. -/
theorem exists_int_totalLinkingIntegral_flatZero_of_ne
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hψ : ContDiff ℝ ∞ ψ)
    (hinj : InjOn ψ standardBall) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap ψ) p (1, 0, 0)) (fderiv ℝ (cubeMap ψ) p (0, 1, 0))
      (fderiv ℝ (cubeMap ψ) p (0, 0, 1)))
    {io iu : Fin n} (hne : io ≠ iu) {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, e₁ * s) = ψ (flatOver (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, e₂ * s) = ψ (flatUnder (y, s)))
    (hP : bandSet b ∩ ψ '' standardBall = ψ '' flatCrossing)
    {n₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (h0 : bandSet b₀ ∩ ψ '' standardBall = ψ '' flatZeroSmoothing)
    (hout : bandSet b \ ψ '' standardBall = bandSet b₀ \ ψ '' standardBall) :
    n₀ + 1 = n ∧ ∃ z : ℤ, totalLinkingIntegral b₀ =
      totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z := by
  obtain ⟨b', t₁', c₁', t₂', c₂', hb', hset, hc₁', hc₂', hover', hunder'⟩ :=
    exists_bandFamily_rectangles_of_ne hb hne hc₁ hc₂ he₁ he₂ (σ := 1) (Or.inl rfl) hover hunder
  obtain ⟨m, bZ, S, hS, hSout⟩ := exists_isStripSystem_of_ne_of_rectangles hb' hψ.contMDiff hinj
    flatOver_injective flatUnder_injective (fun q hq => flatOver_mem_standardBall hq)
    (fun q hq => flatUnder_mem_standardBall hq) hc₁' hc₂' (Or.inl rfl) hover' hunder'
    (by rw [hset]; exact hP) hne
  have ha : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![fun t => flatOver (3, t), fun t => flatUnder (3, 1 * t)] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t ∈ flatCrossing ∩ flatZeroSmoothing := by
    intro i t ht
    fin_cases i
    · exact ⟨(flatOver_end_mem ht (Or.inl rfl)).1, (flatOver_end_mem ht (Or.inl rfl)).2.1⟩
    · show flatUnder (3, 1 * t) ∈ _
      rw [one_mul]
      exact ⟨(flatUnder_end_mem ht (Or.inl rfl)).1, (flatUnder_end_mem ht (Or.inl rfl)).2.1⟩
  have hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![fun t => flatOver (-3, t), fun t => flatUnder (-3, 1 * t)] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t ∈ flatCrossing ∩ flatZeroSmoothing := by
    intro i t ht
    fin_cases i
    · exact ⟨(flatOver_end_mem ht (Or.inr rfl)).1, (flatOver_end_mem ht (Or.inr rfl)).2.1⟩
    · show flatUnder (-3, 1 * t) ∈ _
      rw [one_mul]
      exact ⟨(flatUnder_end_mem ht (Or.inr rfl)).1, (flatUnder_end_mem ht (Or.inr rfl)).2.1⟩
  have hU := hS.eq_union (X := bandSet b') (T := flatCrossing) (by rw [hset]; exact hP) hSout
    (fun i t ht => (ha i t ht).1) (fun i t ht => (hc i t ht).1)
  have hU₀ := hS.eq_union (X := bandSet b₀) (T := flatZeroSmoothing) h0
    (by rw [← hout, ← hset]; exact hSout)
    (fun i t ht => (ha i t ht).2) (fun i t ht => (hc i t ht).2)
  obtain ⟨hn, hn₀, z, hz⟩ := hS.exists_int_totalLinkingIntegral_flatZero_of_split hε
    (fun t _ => rfl)
    (fun t _ => by
      show flatUnder (-3, 1 * t) = flatUnder (-3, t)
      rw [one_mul])
    (fun t _ => rfl)
    (fun t _ => by
      show flatUnder (3, 1 * t) = flatUnder (3, t)
      rw [one_mul])
    hb' hb₀ hU hU₀
  obtain ⟨w, hw⟩ := hb.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb' hset
  refine ⟨by omega, z + w, ?_⟩
  rw [hz, hw]
  push_cast
  ring

/-- The rectangle `[0, 1] × [-1, 1]`, run through backwards and turned over, sweeps out the
flattened ribbon from the positive first axis to the negative second axis. -/
theorem image_flatArc_rot :
    (fun p : ℝ × ℝ => flatArc 1 (-1) (3 - 6 * p.1, -p.2)) '' (Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1) =
      flatArc 1 (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    exact ⟨(3 - 6 * p.1, -p.2), ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩,
      ⟨by linarith [hp.2.2], by linarith [hp.2.1]⟩⟩, rfl⟩
  · rintro ⟨⟨u, s⟩, ⟨hu, hs⟩, rfl⟩
    refine ⟨((3 - u) / 6, -s), ⟨⟨by linarith [hu.2], by linarith [hu.1]⟩,
      ⟨by linarith [hs.2], by linarith [hs.1]⟩⟩, ?_⟩
    show flatArc 1 (-1) (3 - 6 * ((3 - u) / 6), - -s) = flatArc 1 (-1) (u, s)
    rw [neg_neg]
    congr 2
    ring

/-- **The same edge is up, for strands run through in the same direction.**  Let `b` be a band
family of Euclidean 3-space which meets the cube `ψ '' standardBall` in the image of the
flattened crossing of two ribbons, the upper ribbon and the lower ribbon being lengthwise pieces
of the same band of `b`, run through in the same direction, with transverse signs `e₁` and `e₂`.
If some band family sweeps out the set which agrees with `bandSet b` outside the cube and is the
image of the flattened `0`-smoothing inside, then `e₁ * e₂ = 1`: otherwise this set would
contain a Möbius band as a connected component. -/
theorem mul_eq_one_of_flatCrossing_of_eq
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hψ : ContDiff ℝ ∞ ψ)
    (hinj : InjOn ψ standardBall)
    {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hcc : 0 < c₁ * c₂) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = ψ (flatOver (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = ψ (flatUnder (y, s)))
    (hP : bandSet b ∩ ψ '' standardBall = ψ '' flatCrossing)
    {n₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (h0 : bandSet b₀ ∩ ψ '' standardBall = ψ '' flatZeroSmoothing)
    (hout0 : bandSet b \ ψ '' standardBall = bandSet b₀ \ ψ '' standardBall) :
    e₁ * e₂ = 1 := by
  obtain ⟨b', t₁', c₁', t₂', c₂', hb', hset, hc₁', hc₂', hover', hunder'⟩ :=
    exists_bandFamily_rectangles_of_eq hb hcc he₁ hover hunder
  have hσ : e₁ * e₂ = 1 ∨ e₁ * e₂ = -1 := by
    have h : |e₁ * e₂| = 1 := by rw [abs_mul, he₁, he₂, one_mul]
    rcases abs_eq_abs.1 (h.trans abs_one.symm) with h | h
    · exact Or.inl h
    · exact Or.inr h
  obtain ⟨m, bZ, S, hS, hSout⟩ := exists_isStripSystem_of_eq_of_rectangles hb' hψ.contMDiff hinj
    (fun q hq => flatOver_mem_standardBall hq) (fun q hq => flatUnder_mem_standardBall hq)
    (fun q hq q' hq' => flatOver_ne_flatUnder (abs_le.2 hq.2) (abs_le.2 hq'.2)) hc₁' hc₂' hσ
    hover' hunder' (by rw [hset]; exact hP)
  have hU₀ := hS.eq_union (X := bandSet b₀) (T := flatZeroSmoothing) h0
    (by rw [← hout0, ← hset]; exact hSout)
    (fun j t ht => by
      fin_cases j
      · exact (flatUnder_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).2.1
      · exact (flatOver_end_mem ht (Or.inl rfl)).2.1)
    (fun j t ht => by
      fin_cases j
      · exact (flatOver_end_mem ht (Or.inr rfl)).2.1
      · exact (flatUnder_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).2.1)
  rcases hσ with hσ | hσ
  · exact hσ
  · exfalso
    have h1 : |(1 : ℝ)| = 1 := abs_one
    have h1' : |(-1 : ℝ)| = 1 := by rw [abs_neg, abs_one]
    have h3 : (3 : ℝ) = 3 ∨ (3 : ℝ) = -3 := Or.inl rfl
    have hm3 : (-3 : ℝ) = 3 ∨ (-3 : ℝ) = -3 := Or.inr rfl
    have hneg : ∀ t ∈ Icc (-1 : ℝ) 1, -t ∈ Icc (-1 : ℝ) 1 := fun t ht =>
      ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hR3 : ∀ p : ℝ × ℝ, p ∈ Icc (0 : ℝ) 1 ×ˢ Icc (-1 : ℝ) 1 →
        ((3 - 6 * p.1, -p.2) : ℝ × ℝ) ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1 := fun p hp =>
      ⟨⟨by linarith [hp.1.2], by linarith [hp.1.1]⟩, hneg _ hp.2⟩
    refine hS.not_twisted_of_rectangle
      (T₀ := flatArc (-1) 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
      (K := fun p => flatArc 1 (-1) (3 - 6 * p.1, -p.2))
      ((isCompact_Icc.prod isCompact_Icc).image (contDiff_flatArc _ _).continuous) ?_
      ((contDiff_flatArc 1 (-1)).continuous.comp (by fun_prop)).continuousOn ?_
      (fun p hp => flatArc_mem_standardBall h1 h1' (hR3 p hp)) ?_ ?_ ?_ ?_ ?_ hb₀ ?_
    · rintro _ ⟨q, hq, rfl⟩
      exact flatArc_mem_standardBall h1' h1 hq
    · intro p _ q _ hpq
      have h2 := flatArc_injective h1 h1' hpq
      rw [Prod.mk.injEq] at h2
      exact Prod.ext (by linarith [h2.1]) (by linarith [h2.2])
    · rw [Set.disjoint_left]
      rintro _ ⟨q, -, rfl⟩ ⟨p, -, hp⟩
      have hne := flatArc_ne_neg (α := -1) (β := 1) h1' h1 q (3 - 6 * p.1, -p.2)
      rw [neg_neg] at hne
      exact hne hp.symm
    · intro t ht
      have ht' := sign_mul_mem_Icc (Or.inr hσ : e₁ * e₂ = 1 ∨ e₁ * e₂ = -1) ht
      refine ⟨(3, e₁ * e₂ * t), ⟨⟨by norm_num, le_rfl⟩, ht'⟩, ?_⟩
      show flatArc (-1) 1 (3, e₁ * e₂ * t) = flatUnder (3, e₁ * e₂ * t)
      rw [flatArc_three h1 (abs_le.2 ht'), flatUnder_end h3 (abs_le.2 ht'), mul_one]
    · intro t ht
      refine ⟨(-3, t), ⟨⟨le_rfl, by norm_num⟩, ht⟩, ?_⟩
      show flatArc (-1) 1 (-3, t) = flatOver (-3, t)
      rw [flatArc_neg_three h1' (abs_le.2 ht), flatOver_end hm3 (abs_le.2 ht)]
      norm_num
    · intro t ht
      show flatArc 1 (-1) (3 - 6 * 0, -t) = flatUnder (-3, e₁ * e₂ * t)
      rw [hσ, neg_one_mul, flatUnder_end hm3 (abs_le.2 (hneg t ht)), mul_zero, sub_zero,
        flatArc_three h1' (abs_le.2 (hneg t ht))]
      norm_num
    · intro t ht
      show flatArc 1 (-1) (3 - 6 * 1, -t) = flatOver (3, -t)
      rw [flatOver_end h3 (abs_le.2 (hneg t ht)), ← mul_one (3 : ℝ),
        ← flatArc_neg_three (β := -1) h1 (abs_le.2 (hneg t ht))]
      norm_num
    · rw [hU₀, image_flatArc_rot]
      rfl

/-- **Smoothing a crossing of a ribbon with itself.**  Let `b` be a band family of Euclidean
3-space which meets the cube `ψ '' standardBall` in the image of the flattened crossing of two
ribbons, the upper ribbon and the lower ribbon being lengthwise pieces of the same band of `b`,
run through in the same direction, where `ψ` is smooth, injective on the standard ball, with
Jacobian determinant of the sign of `ε`.  If band families `b₀` and `b₁` sweep out the sets
which agree with `bandSet b` outside the cube and are the images of the flattened `0`-smoothing,
respectively `∞`-smoothing, inside, then `b₀` has one band more than `b`, `b₁` has as many bands
as `b`, the total linking integral of `b₀` is the one of `b` minus `4π` times the sign of `ε`,
and the one of `b₁` equals the one of `b₀`, both up to integer multiples of `16π`. -/
theorem exists_int_totalLinkingIntegral_flatSmoothings_of_eq
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hψ : ContDiff ℝ ∞ ψ)
    (hinj : InjOn ψ standardBall) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap ψ) p (1, 0, 0)) (fderiv ℝ (cubeMap ψ) p (0, 1, 0))
      (fderiv ℝ (cubeMap ψ) p (0, 0, 1)))
    {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hcc : 0 < c₁ * c₂) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = ψ (flatOver (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = ψ (flatUnder (y, s)))
    (hP : bandSet b ∩ ψ '' standardBall = ψ '' flatCrossing)
    {n₀ n₁ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₁ : Fin n₁ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (h0 : bandSet b₀ ∩ ψ '' standardBall = ψ '' flatZeroSmoothing)
    (h1 : bandSet b₁ ∩ ψ '' standardBall = ψ '' flatInftySmoothing)
    (hout0 : bandSet b \ ψ '' standardBall = bandSet b₀ \ ψ '' standardBall)
    (hout1 : bandSet b \ ψ '' standardBall = bandSet b₁ \ ψ '' standardBall) :
    n₀ = n + 1 ∧ n₁ = n ∧
      (∃ z : ℤ, totalLinkingIntegral b₀ =
        totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z) ∧
      ∃ z : ℤ, totalLinkingIntegral b₁ = totalLinkingIntegral b₀ + 16 * Real.pi * z := by
  have hσ' : e₁ * e₂ = 1 :=
    mul_eq_one_of_flatCrossing_of_eq hb hψ hinj hcc he₁ he₂ hover hunder hP hb₀ h0 hout0
  have hσ : e₁ * e₂ = 1 ∨ e₁ * e₂ = -1 := Or.inl hσ'
  obtain ⟨b', t₁', c₁', t₂', c₂', hb', hset, hc₁', hc₂', hover', hunder'⟩ :=
    exists_bandFamily_rectangles_of_eq hb hcc he₁ hover hunder
  obtain ⟨m, bZ, S, hS, hSout⟩ := exists_isStripSystem_of_eq_of_rectangles hb' hψ.contMDiff hinj
    (fun q hq => flatOver_mem_standardBall hq) (fun q hq => flatUnder_mem_standardBall hq)
    (fun q hq q' hq' => flatOver_ne_flatUnder (abs_le.2 hq.2) (abs_le.2 hq'.2)) hc₁' hc₂' hσ
    hover' hunder' (by rw [hset]; exact hP)
  have ha : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![fun t => flatUnder (3, e₁ * e₂ * t), fun t => flatOver (3, t)] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t ∈
        flatCrossing ∩ (flatZeroSmoothing ∩ flatInftySmoothing) := by
    intro j t ht
    fin_cases j
    · exact ⟨(flatUnder_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).1,
        (flatUnder_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).2⟩
    · exact ⟨(flatOver_end_mem ht (Or.inl rfl)).1, (flatOver_end_mem ht (Or.inl rfl)).2⟩
  have hc : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![fun t => flatOver (-3, t), fun t => flatUnder (-3, e₁ * e₂ * t)] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t ∈
        flatCrossing ∩ (flatZeroSmoothing ∩ flatInftySmoothing) := by
    intro j t ht
    fin_cases j
    · exact ⟨(flatOver_end_mem ht (Or.inr rfl)).1, (flatOver_end_mem ht (Or.inr rfl)).2⟩
    · exact ⟨(flatUnder_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).1,
        (flatUnder_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).2⟩
  have hU := hS.eq_union (X := bandSet b') (T := flatCrossing) (by rw [hset]; exact hP) hSout
    (fun j t ht => (ha j t ht).1) (fun j t ht => (hc j t ht).1)
  have hU₀ := hS.eq_union (X := bandSet b₀) (T := flatZeroSmoothing) h0
    (by rw [← hout0, ← hset]; exact hSout)
    (fun j t ht => (ha j t ht).2.1) (fun j t ht => (hc j t ht).2.1)
  have hU₁ := hS.eq_union (X := bandSet b₁) (T := flatInftySmoothing) h1
    (by rw [← hout1, ← hset]; exact hSout)
    (fun j t ht => (ha j t ht).2.2) (fun j t ht => (hc j t ht).2.2)
  obtain ⟨hn, hn₀, z, hz⟩ := hS.exists_int_totalLinkingIntegral_flatZero_of_join hε
    (fun t _ => rfl)
    (fun t _ => by
      show flatUnder (-3, e₁ * e₂ * t) = flatUnder (-3, t)
      rw [hσ', one_mul])
    (fun t _ => by
      show flatUnder (3, e₁ * e₂ * t) = flatUnder (3, t)
      rw [hσ', one_mul])
    (fun t _ => rfl) hb' hb₀ hU hU₀
  obtain ⟨-, hn₁, z', hz'⟩ := hS.flip.exists_int_totalLinkingIntegral_flatInfty
    (fun t _ => rfl) (fun t _ => rfl)
    (fun t _ => by
      show flatUnder (3, e₁ * e₂ * t) = flatUnder (3, t)
      rw [hσ', one_mul])
    (fun t _ => by
      show flatUnder (-3, e₁ * e₂ * t) = flatUnder (-3, t)
      rw [hσ', one_mul])
    hb₀ hb₁
    (by
      show bandSet b₀ = bandSet bZ ∪ (S 0 '' _ ∪ (fun p : ℝ × ℝ => S 1 (1 - p.1, p.2)) '' _) ∪ _
      rw [twistedStrip_image_flip]
      exact hU₀)
    (by
      show bandSet b₁ = bandSet bZ ∪ (S 0 '' _ ∪ (fun p : ℝ × ℝ => S 1 (1 - p.1, p.2)) '' _) ∪ _
      rw [twistedStrip_image_flip]
      exact hU₁)
  obtain ⟨w, hw⟩ := hb.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb' hset
  refine ⟨by omega, by omega, ⟨z + w, ?_⟩, z', hz'⟩
  rw [hz, hw]
  push_cast
  ring

/-! ### In the chart of the vertical ribbons -/

variable {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-- A set which is, inside the cube, the image of a picture under the chart is the image of the
flattened picture under the chart composed with the inverse of the flattening diffeomorphism. -/
theorem inter_image_comp_ribbonChart {X : Set (EuclideanSpace ℝ (Fin 3))}
    {T F : Set (EuclideanSpace ℝ (Fin 3))} (hT : ribbonFlatten '' (T ∩ standardBall) = F)
    (h : X ∩ φ '' standardBall = φ '' (T ∩ standardBall)) :
    X ∩ (φ ∘ ribbonChart) '' standardBall = (φ ∘ ribbonChart) '' F := by
  rw [image_comp_ribbonChart_standardBall, ← hT, image_comp_ribbonChart]
  exact h

/-- **Smoothing a crossing of two different vertical ribbons.**  Let `b` be a band family of
Euclidean 3-space which meets the cube `φ '' standardBall` in the image of the standard crossing
of two vertical ribbons, the upper ribbon and the lower ribbon being lengthwise pieces of two
different bands of `b`, where `φ` is smooth, injective on the standard ball, with Jacobian
determinant of the sign of `ε`.  If a band family `b₀` sweeps out the set which agrees with
`bandSet b` outside the cube and is the image of the standard `0`-smoothing of the crossing of
ribbons inside, then `b₀` has one band less than `b`, and its total linking integral is the one
of `b` minus `4π` times the sign of `ε`, up to an integer multiple of `16π`. -/
theorem exists_int_totalLinkingIntegral_ribbonZero_of_ne
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    {io iu : Fin n} (hne : io ≠ iu) {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, e₁ * s) = φ !₂[x, 0, hill x + s / 4])
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, e₂ * s) = φ !₂[0, y, -hill y + s / 4])
    (hP : bandSet b ∩ φ '' standardBall =
      φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩ standardBall))
    {n₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (h0 : bandSet b₀ ∩ φ '' standardBall =
      φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩ standardBall))
    (hout : bandSet b \ φ '' standardBall = bandSet b₀ \ φ '' standardBall) :
    n₀ + 1 = n ∧ ∃ z : ℤ, totalLinkingIntegral b₀ =
      totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z := by
  refine exists_int_totalLinkingIntegral_flatZero_of_ne hb (hφ.comp contDiff_ribbonChart)
    (injOn_comp_ribbonChart hinj) (pos_det3_comp_ribbonChart hφ hε) hne (t₁ := t₁) (t₂ := t₂)
    hc₁ hc₂ he₁ he₂ (fun x hx s hs => ?_) (fun y hy s hs => ?_)
    (inter_image_comp_ribbonChart image_ribbonFlatten_crossing hP) hb₀
    (inter_image_comp_ribbonChart image_ribbonFlatten_zeroSmoothing h0) ?_
  · rw [Function.comp_apply, ribbonChart_flatOver]
    exact hover x hx s hs
  · rw [Function.comp_apply, ribbonChart_flatUnder]
    exact hunder y hy s hs
  · rw [image_comp_ribbonChart_standardBall]
    exact hout

/-- **Smoothing a crossing of a vertical ribbon with itself.**  Let `b` be a band family of
Euclidean 3-space which meets the cube `φ '' standardBall` in the image of the standard crossing
of two vertical ribbons, the upper ribbon and the lower ribbon being lengthwise pieces of the
same band of `b`, run through in the same direction, where `φ` is smooth, injective on the
standard ball, with Jacobian determinant of the sign of `ε`.  If band families `b₀` and `b₁`
sweep out the sets which agree with `bandSet b` outside the cube and are the images of the
standard `0`-smoothing, respectively `∞`-smoothing, of the crossing of ribbons inside, then `b₀`
has one band more than `b`, `b₁` has as many bands as `b`, the total linking integral of `b₀` is
the one of `b` minus `4π` times the sign of `ε`, and the one of `b₁` equals the one of `b₀`, both
up to integer multiples of `16π`. -/
theorem exists_int_totalLinkingIntegral_ribbonSmoothings_of_eq
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hcc : 0 < c₁ * c₂) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = φ !₂[x, 0, hill x + s / 4])
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = φ !₂[0, y, -hill y + s / 4])
    (hP : bandSet b ∩ φ '' standardBall =
      φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩ standardBall))
    {n₀ n₁ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₁ : Fin n₁ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (h0 : bandSet b₀ ∩ φ '' standardBall =
      φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩ standardBall))
    (h1 : bandSet b₁ ∩ φ '' standardBall =
      φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩ standardBall))
    (hout0 : bandSet b \ φ '' standardBall = bandSet b₀ \ φ '' standardBall)
    (hout1 : bandSet b \ φ '' standardBall = bandSet b₁ \ φ '' standardBall) :
    n₀ = n + 1 ∧ n₁ = n ∧
      (∃ z : ℤ, totalLinkingIntegral b₀ =
        totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z) ∧
      ∃ z : ℤ, totalLinkingIntegral b₁ = totalLinkingIntegral b₀ + 16 * Real.pi * z := by
  refine exists_int_totalLinkingIntegral_flatSmoothings_of_eq hb (hφ.comp contDiff_ribbonChart)
    (injOn_comp_ribbonChart hinj) (pos_det3_comp_ribbonChart hφ hε) (i := i) (t₁ := t₁)
    (t₂ := t₂) hcc he₁ he₂ (fun x hx s hs => ?_) (fun y hy s hs => ?_)
    (inter_image_comp_ribbonChart image_ribbonFlatten_crossing hP) hb₀ hb₁
    (inter_image_comp_ribbonChart image_ribbonFlatten_zeroSmoothing h0)
    (inter_image_comp_ribbonChart image_ribbonFlatten_inftySmoothing h1) ?_ ?_
  · rw [Function.comp_apply, ribbonChart_flatOver]
    exact hover x hx s hs
  · rw [Function.comp_apply, ribbonChart_flatUnder]
    exact hunder y hy s hs
  · rw [image_comp_ribbonChart_standardBall]
    exact hout0
  · rw [image_comp_ribbonChart_standardBall]
    exact hout1

/-! ### The table -/

/-- **The self-linking numbers at a crossing of two vertical ribbons.**  Let `L₊`, `L₀`, `L∞` be
framed links of Euclidean 3-space and `φ` a smooth map, injective on the standard ball, whose
Jacobian determinant has the sign `e = ±1`, such that the three links coincide outside the cube
`φ '' standardBall` and are, inside it, the images of the standard crossing of two vertical
ribbons (the ribbon over the first axis passing over the ribbon over the second), of its
`0`-smoothing and of its `∞`-smoothing, the two ribbons of the crossing being lengthwise pieces
of bands of a band family sweeping out `L₊`.  Write `c` for the number of components and `σ` for
the total self-linking number modulo `4`.  Then one of the following holds:

* the crossing is between two components of `L₊`: `c(L₀) = c(L∞) = c(L₊) - 1`,
  `σ(L₀) = σ(L₊) - e` and `σ(L∞) = σ(L₊) + e`;
* the crossing is a self-crossing and `L₀` has one component more:
  `c(L₀) = c(L₊) + 1`, `c(L∞) = c(L₊)`, `σ(L₀) = σ(L∞) = σ(L₊) - e`;
* the crossing is a self-crossing and `L∞` has one component more:
  `c(L₀) = c(L₊)`, `c(L∞) = c(L₊) + 1`, `σ(L₀) = σ(L∞) = σ(L₊) + e`.

This is the table of a skein triple of flat bands (`Skein.IsSkeinTriple.selfLinking_cases`): the
vertical framing and the flat framing of a crossing give the same self-linking numbers. -/
theorem ribbonTriple_selfLinking_cases
    {Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (hφ : ContDiff ℝ ∞ φ) (hinj : InjOn φ standardBall) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hε : ∀ p : ℝ × ℝ × ℝ, 0 < (e : ℝ) * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0))
      (fderiv ℝ (cubeMap φ) p (0, 1, 0)) (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hLp : (Lp : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b)
    (hover : IsCrossStrip b φ (fun p : ℝ × ℝ =>
      (!₂[p.1, 0, hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))
    (hunder : IsCrossStrip b φ (fun p : ℝ × ℝ =>
      (!₂[0, p.1, -hill p.1 + p.2 / 4] : EuclideanSpace ℝ (Fin 3))))
    (hP : (Lp : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' (({p | p 1 = 0 ∧ |p 2 - Real.smoothTransition (1 - p 0 * p 0)| ≤ 1 / 4} ∪
        {p | p 0 = 0 ∧ |p 2 + Real.smoothTransition (1 - p 1 * p 1)| ≤ 1 / 4}) ∩ standardBall))
    (h0 : (L0 : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 1 - p 0| = smoothAbs (p 0 + p 1)} ∩ standardBall))
    (hi : (Li : Set (EuclideanSpace ℝ (Fin 3))) ∩ φ '' standardBall =
      φ '' ({p | |p 2| ≤ 1 / 4 ∧ |p 0 + p 1| = smoothAbs (p 1 - p 0)} ∩ standardBall))
    (hout0 : (Lp : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (L0 : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall)
    (houti : (Lp : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall =
      (Li : Set (EuclideanSpace ℝ (Fin 3))) \ φ '' standardBall) :
    (L0.numComponentsB + 1 = Lp.numComponentsB ∧ Li.numComponentsB + 1 = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking + e) ∨
      (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking - e) ∨
      (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1 ∧
        L0.selfLinking = Lp.selfLinking + e ∧ Li.selfLinking = Lp.selfLinking + e) := by
  obtain ⟨io, t₁, c₁, e₁, hc₁, he₁, hover⟩ := hover
  obtain ⟨iu, t₂, c₂, e₂, hc₂, he₂, hunder⟩ := hunder
  have hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, e₁ * s) = φ !₂[x, 0, hill x + s / 4] := hover
  have hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, e₂ * s) = φ !₂[0, y, -hill y + s / 4] := hunder
  obtain ⟨n₀, b₀, hb₀, hL0⟩ := L0.exists_bands
  obtain ⟨n₁, b₁, hb₁, hLi⟩ := Li.exists_bands
  have hL0' : (L0 : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₀ := hL0
  have hLi' : (Li : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₁ := hLi
  rw [hLp] at hP hout0 houti
  rw [hL0'] at h0 hout0
  rw [hLi'] at hi houti
  -- the mirrored chart: the crossing with the two smoothings exchanged, and the opposite sign
  have hψc : ContDiff ℝ ∞ (φ ∘ crossingMirror) := hφ.comp crossingMirror.contDiff
  have hψi := injOn_comp_crossingMirror hinj
  have hψε : ∀ p, 0 < ((-e : ℤ) : ℝ) *
      det3 (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (1, 0, 0))
        (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (0, 1, 0))
        (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (0, 0, 1)) := by
    intro p
    rw [det3_fderiv_cubeMap_comp_crossingMirror hφ p]
    have := hε (coords3 (crossingMirror (ofCoords3 p)))
    push_cast
    linarith
  have hψover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + -c₁ * x, e₁ * s) = (φ ∘ crossingMirror) !₂[x, 0, hill x + s / 4] := by
    intro x hx s hs
    rw [Function.comp_apply, crossingMirror_ribbonOver,
      ← hover (-x) ⟨by linarith [hx.2], by linarith [hx.1]⟩ s hs]
    congr 2
    ring
  have hψunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, e₂ * s) = (φ ∘ crossingMirror) !₂[0, y, -hill y + s / 4] := by
    intro y hy s hs
    rw [Function.comp_apply, crossingMirror_ribbonUnder]
    exact hunder y hy s hs
  have hψP := inter_image_comp_crossingMirror image_crossingMirror_ribbonCrossing hP
  have hψ0 := inter_image_comp_crossingMirror image_crossingMirror_ribbonZero hi
  have hψ1 := inter_image_comp_crossingMirror image_crossingMirror_ribbonInfty h0
  have hψout0 : bandSet b \ (φ ∘ crossingMirror) '' standardBall =
      bandSet b₁ \ (φ ∘ crossingMirror) '' standardBall := by
    rw [image_comp_crossingMirror_standardBall]
    exact houti
  have hψout1 : bandSet b \ (φ ∘ crossingMirror) '' standardBall =
      bandSet b₀ \ (φ ∘ crossingMirror) '' standardBall := by
    rw [image_comp_crossingMirror_standardBall]
    exact hout0
  have he' : -e = 1 ∨ -e = -1 := by
    rcases he with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [FramedLink.numComponents_eq hb hLp, FramedLink.numComponents_eq hb₀ hL0',
    FramedLink.numComponents_eq hb₁ hLi']
  by_cases hio : io = iu
  · subst hio
    by_cases hcc : 0 < c₁ * c₂
    · obtain ⟨k0, k1, r0, r1⟩ := exists_int_totalLinkingIntegral_ribbonSmoothings_of_eq hb hφ
        hinj hε hcc he₁ he₂ hover hunder hP hb₀ hb₁ h0 hi hout0 houti
      have s0 := FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral hb hLp hb₀ hL0' he r0
      have s1 := FramedLink.selfLinking_eq_of_totalLinkingIntegral hb₀ hL0' hb₁ hLi' r1
      exact Or.inr (Or.inl ⟨k0, k1, s0, s1.trans s0⟩)
    · have hcc' : 0 < -c₁ * c₂ := by
        have h1 := lt_of_le_of_ne (not_lt.1 hcc) (mul_ne_zero hc₁ hc₂)
        linarith
      obtain ⟨k1, k0, r1, r0⟩ := exists_int_totalLinkingIntegral_ribbonSmoothings_of_eq hb hψc
        hψi hψε hcc' he₁ he₂ hψover hψunder hψP hb₁ hb₀ hψ0 hψ1 hψout0 hψout1
      have s1 := FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral hb hLp hb₁ hLi' he' r1
      have s0 := FramedLink.selfLinking_eq_of_totalLinkingIntegral hb₁ hLi' hb₀ hL0' r0
      have s1' : Li.selfLinking = Lp.selfLinking + e := by
        rw [s1]
        push_cast
        ring
      exact Or.inr (Or.inr ⟨k0, k1, s0.trans s1', s1'⟩)
  · obtain ⟨k0, r0⟩ := exists_int_totalLinkingIntegral_ribbonZero_of_ne hb hφ hinj hε hio
      hc₁ hc₂ he₁ he₂ hover hunder hP hb₀ h0 hout0
    obtain ⟨k1, r1⟩ := exists_int_totalLinkingIntegral_ribbonZero_of_ne hb hψc hψi hψε hio
      (neg_ne_zero.2 hc₁) hc₂ he₁ he₂ hψover hψunder hψP hb₁ hψ0 hψout0
    have s0 := FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral hb hLp hb₀ hL0' he r0
    have s1 := FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral hb hLp hb₁ hLi' he' r1
    refine Or.inl ⟨k0, k1, s0, ?_⟩
    rw [s1]
    push_cast
    ring

end Skein
