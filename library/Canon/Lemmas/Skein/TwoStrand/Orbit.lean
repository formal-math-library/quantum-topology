/-
The skein expansion of the orbit picture of two strands.
-/
import Canon.Lemmas.Skein.TwoStrand.ChartWindows
import Canon.Lemmas.Skein.TwoStrand.Strips
import Canon.Lemmas.Skein.TwoStrand.CrossCharts
import Canon.Lemmas.Skein.TwoStrand.Smoothings
import Canon.Lemmas.Skein.Kauffman.SmoothingOpens
import Canon.Lemmas.Skein.StripTurn

/-!
# The skein expansion of the orbit picture

Two parallel strands which are twisted once about each other can be drawn, up to isotopy, as
the *orbit picture* `Skein.TwoStrand.orbitPair`: two bands over the straight pair which cross
twice, the strand running towards smaller `v` being the upper one at both crossings.  This file
expands the orbit picture in the Kauffman bracket skein module of an open subset `U` of `ℝ³`:
if the framed links `L`, `Ls` and `Le` differ only inside a chart, where they are the orbit
picture, the straight pair and the two turn-backs `Skein.TwoStrand.capPair`, then

`[L] = A² [Ls] + (1 - A⁻⁴) [Le]`

(`Skein.SkeinModule.mk_orbitPair_eq_opens`), provided `A⁴ - 1` and `A⁴ + 1` are units.

## The proof

Smoothing both crossings of a picture `pairSet e₁ e₂` of two strands crossing twice gives four
pictures `smoothPair a b`: the two strands going through (isotopic to the straight pair), the
two turn-backs with a small loop between them, and two mixed pictures `x`, `y`.  The skein
relation at both crossings expresses the orbit picture (the strands alternate) and the two
pictures in which one strand passes over the other at both crossings, which are isotopic to the
straight pair, through the same four classes:

* `[L] = A² [Ls] + x + y - A⁻² (A² + A⁻²) [Le]`,
* `[Ls] = A² x + [Ls] - (A² + A⁻²) [Le] + A⁻² y`,
* `[Ls] = A² y - (A² + A⁻²) [Le] + [Ls] + A⁻² x`.

The last two give `(A⁴ - 1) (x - y) = 0` and `(A⁴ + 1) (x - [Le]) = 0`, whence `x = y = [Le]`
and the expansion (`Skein.TwoStrand.orbit_expansion`).

## The steps

* `Skein.TwoStrand.IsPairWindow`: a family of bands runs through a coordinate ball as a pair of
  graph strips.
* `Skein.TwoStrand.IsPairWindow.exists_bands`, `Skein.TwoStrand.IsPairWindow.exists_bands_at`,
  `Skein.TwoStrand.IsPairWindow.bandIsotopic`: the two strips are replaced by the strips of a
  pair family (`Skein.TwoStrand.IsPairFamily`), at one time or along an isotopy.
* `Skein.TwoStrand.IsPairWindow.core_iff`: the cores of the bands after such a replacement.
* `Skein.TwoStrand.refill`: the set swept out by the bands with the ball refilled by a picture.
* `Skein.TwoStrand.IsPairWindow.exists_crossings`: the bands of a picture of two strands
  crossing twice, with its two crossings in standard position (`Skein.TwoStrand.IsCrossingPair`).
* `Skein.TwoStrand.IsPairWindow.exists_smoothings`: the skein relation at both crossings.
* `Skein.TwoStrand.IsPairWindow.mk_orbitPair`: the expansion in a coordinate ball.
* `Skein.exists_isOrientedBall_opens_of_contDiffOn`, `Skein.TwoStrand.exists_isPairWindow_opens`:
  from a chart given as a map of `ℝ³` to an oriented coordinate ball of `U`.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

open TwoStrand KauffmanSphere

variable {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
  {b : Fin n → ℝ × ℝ → U} {φ : EuclideanSpace ℝ (Fin 3) → U} {ι : Fin 2 → Fin n}
  {t₀ c e : Fin 2 → ℝ}

namespace TwoStrand

/-- The family of bands `b` of the open subset `U` of `ℝ³` runs through the coordinate ball `φ`
as the pair of graph strips `F₀ 1` and `F₀ (-1)`: these are lengthwise pieces of its bands `ι 0`
and `ι 1`, and nothing else of the family lies in the ball. -/
structure IsPairWindow (F₀ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (b : Fin n → ℝ × ℝ → U)
    (φ : EuclideanSpace ℝ (Fin 3) → U) (ι : Fin 2 → Fin n) (t₀ c e : Fin 2 → ℝ) : Prop where
  /-- The speeds of the two pieces do not vanish. -/
  speed : ∀ j, c j ≠ 0
  /-- The transverse signs of the two pieces are signs. -/
  sign : ∀ j, |e j| = 1
  /-- The two strips are lengthwise pieces of the bands `ι 0` and `ι 1`. -/
  window : ∀ j, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
    b (ι j) (t₀ j + c j * u, e j * s) = φ (F₀ (![1, -1] j) (u, s))
  /-- The family of bands meets the ball in the two strips. -/
  inter : bandSet b ∩ φ '' standardBall =
    φ '' (F₀ 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      F₀ (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))
  /-- The strips are graph strips: the first coordinate of a point is its first parameter. -/
  fst : ∀ ς q, F₀ ς q 0 = q.1

/-- The two signs of the strands. -/
theorem sign_cases (j : Fin 2) : (![1, -1] j : ℝ) = 1 ∨ (![1, -1] j : ℝ) = -1 := by
  fin_cases j
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- The set swept out by a pair family, as a union over the two strands. -/
theorem iUnion_pairFamily (F : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (τ : ℝ) :
    (⋃ j : Fin 2, (fun q : ℝ × ℝ => F (![1, -1] j) (τ, q)) ''
      (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) = pairImage F τ := by
  ext x
  simp only [mem_iUnion, Fin.exists_fin_two, pairImage, mem_union]
  rfl

/-- The set swept out by a pair family at the time `0`. -/
theorem pairImage_zero {F : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {F₀ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF₀ : ∀ ς q, F ς (0, q) = F₀ ς q) :
    pairImage F 0 = F₀ 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      F₀ (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) := by
  rw [pairImage]
  congr 1
  · exact image_congr fun q _ => hF₀ 1 q
  · exact image_congr fun q _ => hF₀ (-1) q

/-- **Replacing a pair of strips by the strips of a pair family.**  If a family of bands of `U`
runs through an oriented coordinate ball as a pair of graph strips, then for every pair family
starting at these strips there is a smooth family of maps which at every good time of the pair
family is a family of bands of `ℝ³`, sweeping out the old bands outside the ball and the two
strips of the pair family inside, these being lengthwise pieces of its bands with the parameters
of the old strips; and it agrees with the old family wherever that lies outside the part
`|p 0| < 5/2` of the ball. -/
theorem IsPairWindow.exists_bands {F₀ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hb : IsBandFamily (𝓡 3) b) (h : IsPairWindow F₀ b φ ι t₀ c e)
    {F : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} (hF : IsPairFamily F S)
    (hF₀ : ∀ ς q, F ς (0, q) = F₀ ς q) (h0 : (0 : ℝ) ∈ S) :
    ∃ G : ℝ → Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      (∀ i, ContDiff ℝ ∞ fun p : ℝ × ℝ × ℝ => G p.1 i p.2) ∧
      (∀ τ ∈ S, IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (G τ)) ∧
      (∀ τ ∈ S, bandSet (G τ) =
        Subtype.val '' ((bandSet b \ φ '' standardBall) ∪ φ '' pairImage F τ)) ∧
      (∀ τ j, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        G τ (ι j) (t₀ j + c j * u, e j * s) = (φ (F (![1, -1] j) (τ, u, s)) : U)) ∧
      ∀ τ ∈ S, ∀ i s t, |t| ≤ 1 →
        b i (s, t) ∉ φ '' {p | p ∈ standardBall ∧ |p 0| < 5 / 2} →
        G τ i (s, t) = (b i (s, t) : U) := by
  have hφ₀ : IsOrientedBall (Manifold.Orientation.euclidean 3) (Subtype.val ∘ φ) :=
    hφ.comp contMDiff_subtype_val Subtype.val_injective
      (Manifold.Orientation.restrictOpens_preserves _ U)
  have hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      fun i p => (b i p : EuclideanSpace ℝ (Fin 3)) := hb.subtype_val
  have hvi : Function.Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val_injective
  have hset : bandSet (fun i p => (b i p : EuclideanSpace ℝ (Fin 3))) =
      Subtype.val '' bandSet b := bandSet_comp Subtype.val b
  obtain ⟨G, hG, hband, hsetG, hwinG, hoffG⟩ := exists_bands_of_chart_windows hφ₀.contDiff
    hφ₀.2.2 (fun p _ => hφ₀.injective_fderiv p) hb₀ (fun j => F (![1, -1] j))
    (fun j => hF.contDiff _) ι t₀ c e h.speed h.sign
    (fun j u hu s hs => by
      rw [hF₀]
      exact congrArg Subtype.val (h.window j u hu s hs))
    (by
      rw [iUnion_pairFamily, pairImage_zero hF₀, hset, image_comp, ← image_inter hvi, h.inter,
        image_comp])
    (δ := 1 / 2) (by norm_num)
    (fun j τ u s hu hu' hs => hF.ends _ (sign_cases j) τ u s hu hu' hs) h0
    (fun τ hτ j q hq => hF.mem τ hτ _ (sign_cases j) q hq)
    (fun τ hτ j q hq => hF.imm τ hτ _ (sign_cases j) q hq)
    (fun τ hτ j j' q hq q' hq' hqq => by
      obtain ⟨h1, h2⟩ := hF.inj τ hτ _ (sign_cases j) _ (sign_cases j') q hq q' hq' hqq
      refine ⟨?_, h2⟩
      fin_cases j <;> fin_cases j' <;> first | rfl | (exfalso; norm_num at h1))
  refine ⟨G, hG, hband, fun τ hτ => ?_, hwinG, fun τ hτ i s t ht hout => ?_⟩
  · rw [hsetG τ hτ, iUnion_pairFamily, hset, image_union, image_sdiff hvi, image_comp,
      image_comp]
  · by_cases hex : ∃ j, ∃ k : ℤ, ∃ u, ι j = i ∧ u ∈ Icc (-3 : ℝ) 3 ∧ s = t₀ j + c j * u + k
    · obtain ⟨j, k, u, rfl, hu, rfl⟩ := hex
      have hee : e j * (e j * t) = t := by
        rw [← mul_assoc, ← abs_mul_abs_self (e j), h.sign, one_mul, one_mul]
      have het : e j * t ∈ Icc (-1 : ℝ) 1 :=
        abs_le.1 (by rw [abs_mul, h.sign, one_mul]; exact ht)
      have hb1 : b (ι j) (t₀ j + c j * u + k, t) = φ (F₀ (![1, -1] j) (u, e j * t)) := by
        rw [apply_add_int_of_periodic (hb.2.1 (ι j)) k, ← h.window j u hu (e j * t) het, hee]
      have hmem0 : F₀ (![1, -1] j) (u, e j * t) ∈ standardBall := by
        rw [← hF₀]
        exact hF.mem 0 h0 _ (sign_cases j) _ ⟨hu, het⟩
      have hu' : ¬ |u| < 5 / 2 := fun hlt =>
        hout ⟨_, ⟨hmem0, by rw [h.fst]; exact hlt⟩, hb1.symm⟩
      have hends : u ≤ -3 + 1 / 2 ∨ 3 - 1 / 2 ≤ u := by
        rcases le_abs.1 (not_lt.1 hu') with h1 | h1
        · right
          linarith
        · left
          linarith
      have hG1 : G τ (ι j) (t₀ j + c j * u + k, t) =
          G τ (ι j) (t₀ j + c j * u, e j * (e j * t)) := by
        rw [hee]
        exact apply_add_int_of_periodic ((hband τ hτ).2.1 (ι j)) k _ _
      rw [hG1, hwinG τ j u hu (e j * t) het,
        hF.ends _ (sign_cases j) τ u (e j * t) hu hends (abs_le.2 het), hF₀, hb1]
      rfl
    · exact hoffG τ i s t fun j k u hji hu hs => hex ⟨j, k, u, hji, hu, hs⟩

/-- The set swept out by the family of bands `b` with the coordinate ball `φ` refilled by the
picture `P`. -/
def refill (b : Fin n → ℝ × ℝ → U) (φ : EuclideanSpace ℝ (Fin 3) → U)
    (P : Set (EuclideanSpace ℝ (Fin 3))) : Set U :=
  (bandSet b \ φ '' standardBall) ∪ φ '' P

/-- The part of a refilled set in the image of a subset of the ball. -/
theorem refill_inter (hφ : InjOn φ standardBall) {P Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P ⊆ standardBall) (hQ : Q ⊆ standardBall) :
    refill b φ P ∩ φ '' Q = φ '' (P ∩ Q) := by
  ext x
  constructor
  · rintro ⟨⟨-, hx⟩ | ⟨p, hp, rfl⟩, q, hq, hqx⟩
    · exact absurd ⟨q, hQ hq, hqx⟩ hx
    · obtain rfl := hφ (hQ hq) (hP hp) hqx
      exact ⟨q, ⟨hp, hq⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hq⟩, rfl⟩
    exact ⟨Or.inr ⟨p, hp, rfl⟩, p, hq, rfl⟩

/-- Removing the image of a subset of the ball from a refilled set. -/
theorem refill_diff (hφ : InjOn φ standardBall) {P Q : Set (EuclideanSpace ℝ (Fin 3))}
    (hP : P ⊆ standardBall) (hQ : Q ⊆ standardBall) :
    refill b φ P \ φ '' Q = refill b φ (P \ Q) := by
  ext x
  constructor
  · rintro ⟨⟨hx, hx'⟩ | ⟨p, hp, rfl⟩, hxQ⟩
    · exact Or.inl ⟨hx, hx'⟩
    · exact Or.inr ⟨p, ⟨hp, fun hq => hxQ ⟨p, hq, rfl⟩⟩, rfl⟩
  · rintro (⟨hx, hx'⟩ | ⟨p, ⟨hp, hpQ⟩, rfl⟩)
    · exact ⟨Or.inl ⟨hx, hx'⟩, fun ⟨q, hq, hqx⟩ => hx' ⟨q, hQ hq, hqx⟩⟩
    · refine ⟨Or.inr ⟨p, hp, rfl⟩, ?_⟩
      rintro ⟨q, hq, hqx⟩
      obtain rfl := hφ (hQ hq) (hP hp) hqx
      exact hpQ hq

/-- Adding the image of a set to a refilled set. -/
theorem refill_union (b : Fin n → ℝ × ℝ → U) (φ : EuclideanSpace ℝ (Fin 3) → U)
    (P Q : Set (EuclideanSpace ℝ (Fin 3))) : refill b φ P ∪ φ '' Q = refill b φ (P ∪ Q) := by
  rw [refill, refill, image_union, union_assoc]

/-- Refilling the ball with the pair of strips of a family of bands gives back the family. -/
theorem IsPairWindow.refill_base {F₀ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (h : IsPairWindow F₀ b φ ι t₀ c e) :
    refill b φ (F₀ 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      F₀ (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1)) = bandSet b := by
  rw [refill, ← h.inter, sdiff_union_inter]

/-- **The strips of a pair family as bands.**  If a family of bands of `U` runs through an
oriented coordinate ball as a pair of graph strips, then at every good time of a pair family
starting at these strips the old bands outside the ball and the two strips of the pair family
inside are swept out by a family of bands of `U`, of which the two strips are lengthwise pieces
with the parameters of the old strips, and which agrees with the old family wherever that lies
outside the part `|p 0| < 5/2` of the ball. -/
theorem IsPairWindow.exists_bands_at {F₀ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hb : IsBandFamily (𝓡 3) b) (h : IsPairWindow F₀ b φ ι t₀ c e)
    {F : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {S : Set ℝ} (hF : IsPairFamily F S)
    (hF₀ : ∀ ς q, F ς (0, q) = F₀ ς q) (h0 : (0 : ℝ) ∈ S) {τ : ℝ} (hτ : τ ∈ S) :
    ∃ b' : Fin n → ℝ × ℝ → U, IsBandFamily (𝓡 3) b' ∧
      bandSet b' = refill b φ (pairImage F τ) ∧
      (∀ j, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' (ι j) (t₀ j + c j * u, e j * s) = φ (F (![1, -1] j) (τ, u, s))) ∧
      ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' {p | p ∈ standardBall ∧ |p 0| < 5 / 2} →
        b' i (s, t) = b i (s, t) := by
  obtain ⟨G, -, hband, hset, hwin, hoff⟩ := h.exists_bands hφ hb hF hF₀ h0
  have hmem : ∀ i s t, |t| ≤ 1 → G τ i (s, t) ∈ U := by
    intro i s t ht
    have h1 : G τ i (s, t) ∈ bandSet (G τ) := ⟨i, s, t, ht, rfl⟩
    rw [hset τ hτ] at h1
    obtain ⟨y, -, hy⟩ := h1
    rw [← hy]
    exact y.2
  obtain ⟨b', hb', hbb⟩ := (hband τ hτ).exists_opens hmem
  refine ⟨b', hb', ?_, fun j u hu s hs => Subtype.ext ?_, fun i s t ht hout => Subtype.ext ?_⟩
  · have hval : Subtype.val '' bandSet b' = bandSet (G τ) := image_val_bandSet hbb
    exact Subtype.val_injective.image_injective (hval.trans (hset τ hτ))
  · rw [hbb _ _ _ (by rw [abs_mul, h.sign, one_mul]; exact abs_le.2 hs)]
    exact hwin τ j u hu s hs
  · rw [hbb _ _ _ ht]
    exact hoff τ hτ i s t ht hout

/-- **The cores of the bands after a replacement of the pair of strips.**  Let a family of
bands `b` of `U` run through a coordinate ball as a pair of graph strips, and let `b'` be a
family of bands which agrees with `b` wherever that lies outside the ball, and of which two
strips `G 1` and `G (-1)` in the ball are lengthwise pieces with the parameters of the old
strips.  Then the cores of `b'` are the cores of `b` outside the ball, together with the images
of the centre lines of the two strips. -/
theorem IsPairWindow.core_iff {F₀ G : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily (𝓡 3) b) (h : IsPairWindow F₀ b φ ι t₀ c e) {b' : Fin n → ℝ × ℝ → U}
    (hb' : IsBandFamily (𝓡 3) b')
    (hwin : ∀ j, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' (ι j) (t₀ j + c j * u, e j * s) = φ (G (![1, -1] j) (u, s)))
    (hoff : ∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' standardBall → b' i (s, t) = b i (s, t))
    (x : U) :
    (∃ i s, b' i (s, 0) = x) ↔
      ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' standardBall) ∨
        ∃ j, ∃ u ∈ Icc (-3 : ℝ) 3, φ (G (![1, -1] j) (u, 0)) = x := by
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h0' : |(0 : ℝ)| ≤ 1 := by rw [abs_zero]; exact zero_le_one
  have hwin0 : ∀ j, ∀ u ∈ Icc (-3 : ℝ) 3,
      b' (ι j) (t₀ j + c j * u, 0) = φ (G (![1, -1] j) (u, 0)) := by
    intro j u hu
    have h1 := hwin j u hu 0 h0
    rwa [mul_zero] at h1
  constructor
  · rintro ⟨i, s, rfl⟩
    by_cases hex : ∃ j, ∃ k : ℤ, ∃ u, ι j = i ∧ u ∈ Icc (-3 : ℝ) 3 ∧ s = t₀ j + c j * u + k
    · -- a point of the core in one of the two windows
      obtain ⟨j, k, u, rfl, hu, rfl⟩ := hex
      refine Or.inr ⟨j, u, hu, ?_⟩
      rw [← hwin0 j u hu]
      exact (apply_add_int_of_periodic (hb'.2.1 (ι j)) k _ _).symm
    · -- a point of the core off the two windows: the old band is outside the ball there
      have hout : b i (s, 0) ∉ φ '' standardBall := by
        intro hin
        have hmem : b i (s, 0) ∈ bandSet b ∩ φ '' standardBall := ⟨⟨i, s, 0, h0', rfl⟩, hin⟩
        rw [h.inter] at hmem
        have key : ∀ j, ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
            φ (F₀ (![1, -1] j) q) = b i (s, 0) → False := by
          rintro j ⟨u, s'⟩ ⟨hu, hs'⟩ hq
          obtain ⟨hij, -, k, hk⟩ := hb.2.2.2.1 (ι j) i _ _ s 0
            (by rw [abs_mul, h.sign, one_mul]; exact abs_le.2 hs') h0'
            ((h.window j u hu s' hs').trans hq)
          exact hex ⟨j, k, u, hij, hu, hk⟩
        obtain ⟨p, hp | hp, hpx⟩ := hmem
        · obtain ⟨q, hq, rfl⟩ := hp
          exact key 0 q hq hpx
        · obtain ⟨q, hq, rfl⟩ := hp
          exact key 1 q hq hpx
      rw [hoff i s 0 h0' hout]
      exact Or.inl ⟨⟨i, s, rfl⟩, hout⟩
  · rintro (⟨⟨i, s, rfl⟩, hout⟩ | ⟨j, u, hu, rfl⟩)
    · exact ⟨i, s, hoff i s 0 h0' hout⟩
    · exact ⟨ι j, t₀ j + c j * u, hwin0 j u hu⟩

/-- **Moving a pair of strips along a pair family.**  If a family of bands of `U` runs through
an oriented coordinate ball as a pair of graph strips and all times of `[0, 1]` are good times
of a pair family starting at these strips, then the framed link of the bands is joined by an
isotopy of bands to the framed link in which the pair of strips is replaced by the strips of the
pair family at the time `1`. -/
theorem IsPairWindow.bandIsotopic {F₀ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hb : IsBandFamily (𝓡 3) b) (h : IsPairWindow F₀ b φ ι t₀ c e)
    {F : ℝ → ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF : IsPairFamily F (Icc 0 1))
    (hF₀ : ∀ ς q, F ς (0, q) = F₀ ς q)
    {K₀ K₁ : FramedLink (𝓡 3) U} (h0 : (K₀ : Set U) = bandSet b)
    (h1 : (K₁ : Set U) = refill b φ (pairImage F 1)) : K₀.BandIsotopic K₁ := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  obtain ⟨G, hG, hband, hset, -, -⟩ := h.exists_bands hφ hb hF hF₀ h00
  have hmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ i s t, |t| ≤ 1 → G u i (s, t) ∈ U := by
    intro u hu i s t ht
    have h1 : G u i (s, t) ∈ bandSet (G u) := ⟨i, s, t, ht, rfl⟩
    rw [hset u hu] at h1
    obtain ⟨y, -, hy⟩ := h1
    rw [← hy]
    exact y.2
  obtain ⟨G', hG', hband', hG0, hG1⟩ := exists_bands_opens_of_family
    (fun i => (hG i).contMDiff) hband hmem
  refine ⟨n, G', hG', fun u _ => hband' u, ?_, ?_⟩
  · have hval : Subtype.val '' bandSet (G' 0) = bandSet (G 0) := image_val_bandSet hG0
    apply Subtype.val_injective.image_injective
    rw [hval, hset 0 h00, pairImage_zero hF₀, h0]
    exact congrArg _ h.refill_base.symm
  · have hval : Subtype.val '' bandSet (G' 1) = bandSet (G 1) := image_val_bandSet hG1
    apply Subtype.val_injective.image_injective
    rw [hval, hset 1 h11, h1]
    rfl

/-- The index of the strand with the sign `ε`. -/
def strandOf (ε : ℝ) : Fin 2 :=
  if ε = 1 then 0 else 1

/-- The sign of the strand with the sign `ε`. -/
theorem sign_strandOf {ε : ℝ} (h : ε = 1 ∨ ε = -1) : (![1, -1] (strandOf ε) : ℝ) = ε := by
  rcases h with rfl | rfl
  · simp [strandOf]
  · have h1 : ¬ ((-1 : ℝ) = 1) := by norm_num
    simp [strandOf, h1]

/-- The family of bands `b` of the open subset `U` of `ℝ³` has two crossings in standard
position, in the disjoint oriented coordinate balls `φ₁` and `φ₂`, with its bands face up on all
four strands: the hypotheses on a family of bands under which both crossings can be smoothed. -/
structure IsCrossingPair (b : Fin n → ℝ × ℝ → U) (φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → U) :
    Prop where
  /-- The first ball is an oriented coordinate ball. -/
  ball₁ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₁
  /-- The second ball is an oriented coordinate ball. -/
  ball₂ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₂
  /-- The two balls are disjoint. -/
  disjoint : Disjoint (φ₁ '' standardBall) (φ₂ '' standardBall)
  /-- The upper strip of the first crossing is a lengthwise piece of a band. -/
  over₁ : IsCrossStrip b φ₁ overStrip
  /-- The lower strip of the first crossing is a lengthwise piece of a band. -/
  under₁ : IsCrossStrip b φ₁ underStrip
  /-- The bands lie face up at the first crossing. -/
  face₁ : FaceUp b φ₁
  /-- The family meets the first ball in the standard crossing. -/
  inter₁ : bandSet b ∩ φ₁ '' standardBall = φ₁ '' (crossingTangle ∩ standardBall)
  /-- The upper strip of the second crossing is a lengthwise piece of a band. -/
  over₂ : IsCrossStrip b φ₂ overStrip
  /-- The lower strip of the second crossing is a lengthwise piece of a band. -/
  under₂ : IsCrossStrip b φ₂ underStrip
  /-- The bands lie face up at the second crossing. -/
  face₂ : FaceUp b φ₂
  /-- The family meets the second ball in the standard crossing. -/
  inter₂ : bandSet b ∩ φ₂ '' standardBall = φ₂ '' (crossingTangle ∩ standardBall)

/-- **The bands of a picture of two strands crossing twice.**  Let a family of bands of `U` be
the straight pair in an oriented coordinate ball, both straight strips lying face up.  Then the
old bands outside the ball and the picture `pairSet e₁ e₂` inside are swept out by a family of
bands of which the two strands `orbitStrip e₁ e₂ (±1)` of the picture are lengthwise pieces with
the parameters of the old strips, which agrees with the old family wherever that lies outside
the part `|p 0| < 5/2` of the ball, and which has its two crossings in standard position in the
balls of the charts `crossChart (-1) e₁` and `crossChart 1 (-e₂)`, with its bands face up. -/
theorem IsPairWindow.exists_crossings
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hb : IsBandFamily (𝓡 3) b) (h : IsPairWindow (fun ς => strip ς (1 / 16)) b φ ι t₀ c e)
    (hface : ∀ j, 0 < c j * e j) {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1) :
    ∃ b' : Fin n → ℝ × ℝ → U, IsBandFamily (𝓡 3) b' ∧
      bandSet b' = refill b φ (pairSet e₁ e₂) ∧
      (∀ j, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
        b' (ι j) (t₀ j + c j * u, e j * s) = φ (orbitStrip e₁ e₂ (![1, -1] j) (u, s))) ∧
      (∀ i s t, |t| ≤ 1 → b i (s, t) ∉ φ '' {p | p ∈ standardBall ∧ |p 0| < 5 / 2} →
        b' i (s, t) = b i (s, t)) ∧
      IsCrossingPair b' (fun p => φ (crossChart (-1) e₁ p)) fun p => φ (crossChart 1 (-e₂) p) := by
  have hn₁ : -e₁ = 1 ∨ -e₁ = -1 := by rcases h₁ with rfl | rfl <;> norm_num
  have hn₂ : -e₂ = 1 ∨ -e₂ = -1 := by rcases h₂ with rfl | rfl <;> norm_num
  have hs₁ : e₁ * e₁ = 1 := by rcases h₁ with rfl | rfl <;> norm_num
  have hs₂ : e₂ * e₂ = 1 := by rcases h₂ with rfl | rfl <;> norm_num
  have ha₁ : |e₁| = 1 := by rcases h₁ with rfl | rfl <;> simp
  have ha₂ : |e₂| = 1 := by rcases h₂ with rfl | rfl <;> simp
  -- the bands of the picture
  obtain ⟨b', hb', hset', hwin', hoff'⟩ := h.exists_bands_at hφ hb (isPairFamily_placeFamily h₁ h₂)
    (fun ς q => placeFamily_zero e₁ e₂ ς q) (show (0 : ℝ) ∈ ({0, 1} : Set ℝ) by simp) (τ := 1)
    (by simp)
  rw [pairImage_placeFamily_one e₁ e₂] at hset'
  have hwin : ∀ j, ∀ u ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' (ι j) (t₀ j + c j * u, e j * s) = φ (orbitStrip e₁ e₂ (![1, -1] j) (u, s)) := by
    intro j u hu s hs
    rw [hwin' j u hu s hs, placeFamily_one]
  -- the balls of the two crossings
  have hsub₁ : crossChart (-1) e₁ '' standardBall ⊆ standardBall := by
    rintro _ ⟨p, hp, rfl⟩
    exact crossChart_mem_standardBall (by norm_num) h₁ hp
  have hsub₂ : crossChart 1 (-e₂) '' standardBall ⊆ standardBall := by
    rintro _ ⟨p, hp, rfl⟩
    exact crossChart_mem_standardBall (by norm_num) hn₂ hp
  have himg₁ : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => φ (crossChart (-1) e₁ p)) '' T = φ '' (crossChart (-1) e₁ '' T) :=
    fun T => (image_image _ _ _).symm
  have himg₂ : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => φ (crossChart 1 (-e₂) p)) '' T = φ '' (crossChart 1 (-e₂) '' T) :=
    fun T => (image_image _ _ _).symm
  -- the four bands of the two crossings
  have hov₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' (ι (strandOf e₁)) (t₀ (strandOf e₁) + c (strandOf e₁) * (-1) +
        c (strandOf e₁) / 8 * t, e (strandOf e₁) * s) =
      φ (crossChart (-1) e₁ (overStrip (t, s))) := by
    intro t ht s hs
    have h3 := hwin (strandOf e₁) (-1 + t / 8) ⟨by linarith [ht.1], by linarith [ht.2]⟩ s hs
    rw [sign_strandOf h₁] at h3
    rw [crossChart_neg_one_overStrip h₁ e₂ ht hs, ← h3]
    congr 2
    ring
  have hun₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' (ι (strandOf (-e₁))) (t₀ (strandOf (-e₁)) + c (strandOf (-e₁)) * (-1) +
        c (strandOf (-e₁)) * e₁ / 8 * t, -e₁ * e (strandOf (-e₁)) * s) =
      φ (crossChart (-1) e₁ (underStrip (t, s))) := by
    intro t ht s hs
    have hu : -1 + e₁ * t / 8 ∈ Icc (-3 : ℝ) 3 := by
      rcases h₁ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
    have hs' : -e₁ * s ∈ Icc (-1 : ℝ) 1 := by
      rcases h₁ with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
    have h3 := hwin (strandOf (-e₁)) (-1 + e₁ * t / 8) hu (-e₁ * s) hs'
    rw [sign_strandOf hn₁] at h3
    rw [crossChart_neg_one_underStrip h₁ e₂ ht hs, ← h3]
    congr 2 <;> ring
  have hov₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' (ι (strandOf e₂)) (t₀ (strandOf e₂) + c (strandOf e₂) * 1 +
        c (strandOf e₂) / 8 * t, e (strandOf e₂) * s) =
      φ (crossChart 1 (-e₂) (overStrip (t, s))) := by
    intro t ht s hs
    have h3 := hwin (strandOf e₂) (1 + t / 8) ⟨by linarith [ht.1], by linarith [ht.2]⟩ s hs
    rw [sign_strandOf h₂] at h3
    rw [crossChart_one_overStrip e₁ h₂ ht hs, ← h3]
    congr 2
    ring
  have hun₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b' (ι (strandOf (-e₂))) (t₀ (strandOf (-e₂)) + c (strandOf (-e₂)) * 1 +
        -(c (strandOf (-e₂)) * e₂) / 8 * t, e₂ * e (strandOf (-e₂)) * s) =
      φ (crossChart 1 (-e₂) (underStrip (t, s))) := by
    intro t ht s hs
    have hu : 1 - e₂ * t / 8 ∈ Icc (-3 : ℝ) 3 := by
      rcases h₂ with rfl | rfl <;> constructor <;> linarith [ht.1, ht.2]
    have hs' : e₂ * s ∈ Icc (-1 : ℝ) 1 := by
      rcases h₂ with rfl | rfl <;> constructor <;> linarith [hs.1, hs.2]
    have h3 := hwin (strandOf (-e₂)) (1 - e₂ * t / 8) hu (e₂ * s) hs'
    rw [sign_strandOf hn₂] at h3
    rw [crossChart_one_underStrip e₁ h₂ ht hs, ← h3]
    congr 2 <;> ring
  have hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))
      fun i p => (b' i p : EuclideanSpace ℝ (Fin 3)) := hb'.subtype_val
  have hc8 : ∀ j, c j / 8 ≠ 0 := fun j => div_ne_zero (h.speed j) (by norm_num)
  have hP := pairSet_subset_standardBall h₁ h₂
  refine ⟨b', hb', hset', hwin, hoff',
    hφ.comp_euclidean (isOrientedBall_crossChart (-1) h₁) hsub₁,
    hφ.comp_euclidean (isOrientedBall_crossChart 1 hn₂) hsub₂, ?_,
    ⟨_, _, _, _, hc8 _, h.sign _, hov₁⟩,
    ⟨_, _, _, _, div_ne_zero (mul_ne_zero (h.speed _) (by rcases h₁ with rfl | rfl <;> norm_num))
      (by norm_num), by rw [abs_mul, abs_neg, ha₁, h.sign, one_mul], hun₁⟩, ?_, ?_,
    ⟨_, _, _, _, hc8 _, h.sign _, hov₂⟩,
    ⟨_, _, _, _, div_ne_zero (neg_ne_zero.2 (mul_ne_zero (h.speed _)
      (by rcases h₂ with rfl | rfl <;> norm_num))) (by norm_num),
      by rw [abs_mul, ha₂, h.sign, one_mul], hun₂⟩, ?_, ?_⟩
  · rw [himg₁, himg₂, disjoint_iff_inter_eq_empty, ← hφ.2.2.image_inter hsub₁ hsub₂,
      (disjoint_image_crossChart h₁ hn₂).inter_eq, image_empty]
  · refine faceUp_subtype_val_iff.1 (faceUp_of_witness hb₀ (h.sign (strandOf e₁))
      (show |-e₁ * e (strandOf (-e₁))| = 1 by rw [abs_mul, abs_neg, ha₁, h.sign, one_mul])
      (fun x hx s hs => congrArg Subtype.val (hov₁ x hx s hs))
      (fun x hx s hs => congrArg Subtype.val (hun₁ x hx s hs)) ?_ ?_)
    · have := hface (strandOf e₁)
      linarith
    · have := hface (strandOf (-e₁))
      have e3 : c (strandOf (-e₁)) * e₁ / 8 * (-e₁ * e (strandOf (-e₁))) =
          -((e₁ * e₁) * (c (strandOf (-e₁)) * e (strandOf (-e₁)))) / 8 := by ring
      rw [e3, hs₁]
      linarith
  · rw [hset', himg₁, himg₁, refill_inter hφ.2.2 hP hsub₁,
      pairSet_inter_image_crossChart_neg_one h₁ e₂]
  · refine faceUp_subtype_val_iff.1 (faceUp_of_witness hb₀ (h.sign (strandOf e₂))
      (show |e₂ * e (strandOf (-e₂))| = 1 by rw [abs_mul, ha₂, h.sign, one_mul])
      (fun x hx s hs => congrArg Subtype.val (hov₂ x hx s hs))
      (fun x hx s hs => congrArg Subtype.val (hun₂ x hx s hs)) ?_ ?_)
    · have := hface (strandOf e₂)
      linarith
    · have := hface (strandOf (-e₂))
      have e3 : -(c (strandOf (-e₂)) * e₂) / 8 * (e₂ * e (strandOf (-e₂))) =
          -((e₂ * e₂) * (c (strandOf (-e₂)) * e (strandOf (-e₂)))) / 8 := by ring
      rw [e3, hs₂]
      linarith
  · rw [hset', himg₂, himg₂, refill_inter hφ.2.2 hP hsub₂,
      pairSet_inter_image_crossChart_one e₁ h₂]

/-- **Smoothing both crossings of a picture of two strands.**  If a set is the old bands outside
a coordinate ball and the picture `pairSet e₁ e₂` inside, then cutting the boxes of the two
crossing charts out of it and gluing smoothings in gives the old bands and the picture
`smoothPair`, the crossing over `u = -1` being smoothed in the way `i` or `1 - i`, according to
the sign `e₁`, and the crossing over `u = 1` in the way `1 - j` or `j`, according to the
sign `e₂`. -/
theorem refill_smoothings (hφ : InjOn φ standardBall) {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1)
    (h₂ : e₂ = 1 ∨ e₂ = -1) {S : Set U} (hS : S = refill b φ (pairSet e₁ e₂)) (i j : Fin 2) :
    (S \ ((fun p => φ (crossChart (-1) e₁ p)) '' crossBox ∪
          (fun p => φ (crossChart 1 (-e₂) p)) '' crossBox)) ∪
        (fun p => φ (crossChart (-1) e₁ p)) '' (![zeroSmoothing, inftySmoothing] i ∩ crossBox) ∪
        (fun p => φ (crossChart 1 (-e₂) p)) '' (![zeroSmoothing, inftySmoothing] j ∩ crossBox) =
      refill b φ (smoothPair (if e₁ = 1 then i else 1 - i) (if e₂ = 1 then 1 - j else j)) := by
  have hn₂ : -e₂ = 1 ∨ -e₂ = -1 := by rcases h₂ with rfl | rfl <;> norm_num
  have hbox₁ : crossChart (-1) e₁ '' crossBox ⊆ standardBall := by
    rintro _ ⟨p, hp, rfl⟩
    exact crossChart_mem_standardBall (by norm_num) h₁ (crossBox_subset_standardBall hp)
  have hbox₂ : crossChart 1 (-e₂) '' crossBox ⊆ standardBall := by
    rintro _ ⟨p, hp, rfl⟩
    exact crossChart_mem_standardBall (by norm_num) hn₂ (crossBox_subset_standardBall hp)
  have himg₁ : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => φ (crossChart (-1) e₁ p)) '' T = φ '' (crossChart (-1) e₁ '' T) :=
    fun T => (image_image _ _ _).symm
  have himg₂ : ∀ T : Set (EuclideanSpace ℝ (Fin 3)),
      (fun p => φ (crossChart 1 (-e₂) p)) '' T = φ '' (crossChart 1 (-e₂) '' T) :=
    fun T => (image_image _ _ _).symm
  rw [hS, himg₁, himg₁, himg₂, himg₂, ← image_union,
    refill_diff hφ (pairSet_subset_standardBall h₁ h₂) (union_subset hbox₁ hbox₂), refill_union,
    refill_union, refill_pairSet h₁ h₂ i j]

/-- **The double smoothings of a picture of two strands crossing twice.**  Let a family of bands
of `U` be the straight pair in an oriented coordinate ball, both straight strips lying face up,
and let the framed link `L` be obtained by replacing the straight pair by the picture
`pairSet e₁ e₂`.  Then the four links obtained by replacing it by the pictures `smoothPair a b`
exist, and `[L] = A² [K₀₀] + [K₀₁] + [K₁₀] + A⁻² [K₁₁]`, where `K i j` carries the picture in which
the crossing over `u = -1` is smoothed in the way `i` or `1 - i`, according to the sign `e₁`, and
the crossing over `u = 1` in the way `1 - j` or `j`, according to the sign `e₂`. -/
theorem IsPairWindow.exists_smoothings (R : Type*) [CommRing R] (A : Rˣ)
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hb : IsBandFamily (𝓡 3) b) (h : IsPairWindow (fun ς => strip ς (1 / 16)) b φ ι t₀ c e)
    (hface : ∀ j, 0 < c j * e j) {e₁ e₂ : ℝ} (h₁ : e₁ = 1 ∨ e₁ = -1) (h₂ : e₂ = 1 ∨ e₂ = -1)
    {L : FramedLink (𝓡 3) U} (hL : (L : Set U) = refill b φ (pairSet e₁ e₂)) :
    ∃ K : Fin 2 → Fin 2 → FramedLink (𝓡 3) U,
      (∀ i j, (K i j : Set U) =
        refill b φ (smoothPair (if e₁ = 1 then i else 1 - i) (if e₂ = 1 then 1 - j else j))) ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L =
        ((A : R) * (A : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 0 0) +
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 0 1) +
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 1 0) +
          (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 1 1) := by
  obtain ⟨b', hb', hset', -, -, hc⟩ := h.exists_crossings hφ hb hface h₁ h₂
  have hLb : (L : Set U) = bandSet b' := hL.trans hset'.symm
  obtain ⟨K, hK, hrel⟩ := exists_double_smoothings_opens U R A hb' hLb hc.ball₁ hc.ball₂
    hc.disjoint hc.over₁ hc.under₁ hc.face₁ (hLb ▸ hc.inter₁) hc.over₂ hc.under₂ hc.face₂
    (hLb ▸ hc.inter₂)
  exact ⟨K, fun i j => (hK i j).trans (refill_smoothings hφ.2.2 h₁ h₂ hL i j), hrel⟩

/-- The algebra of the skein expansion of the orbit picture: from the expansions of the three
pictures in the four double smoothings, two of the pictures and one of the smoothings having the
class `S` and the double turn-back the class `-(A² + A⁻²) E`. -/
theorem orbit_expansion {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {a a' : R}
    (haa : a * a' = 1) (hu : IsUnit (a ^ 4 - 1)) (hu' : IsUnit (a ^ 4 + 1)) {L S E x y : M}
    (hr : L = (a * a) • S + x + y + (a' * a') • (-((a * a + a' * a') • E)))
    (hr' : S = (a * a) • x + S + (-((a * a + a' * a') • E)) + (a' * a') • y)
    (hr'' : S = (a * a) • y + (-((a * a + a' * a') • E)) + S + (a' * a') • x) :
    L = a ^ 2 • S + (1 - a' ^ 4) • E := by
  have e1 : a ^ 4 - 1 = (a * a) * (a * a) - (a * a) * (a' * a') := by
    linear_combination (a * a' + 1) * haa
  have e2 : a ^ 4 + 1 = (a * a) * (a * a) + (a * a) * (a' * a') := by
    linear_combination (-(a * a') - 1) * haa
  have h1 : (a ^ 4 - 1) • (x - y) = 0 := by
    rw [e1]
    linear_combination (norm := module) (a * a) • hr'' - (a * a) • hr'
  have hxy : x = y := sub_eq_zero.1 ((hu.smul_eq_zero).1 h1)
  subst hxy
  have h2 : (a ^ 4 + 1) • (x - E) = 0 := by
    rw [e2]
    linear_combination (norm := module) (-(a * a)) • hr'
  have hxE : x = E := sub_eq_zero.1 ((hu'.smul_eq_zero).1 h2)
  subst hxE
  have e3 : (1 : R) - a' ^ 4 = 2 - (a' * a') * (a * a + a' * a') := by
    linear_combination (a * a' + 1) * haa
  rw [hr, e3]
  module

/-- **The skein expansion of the orbit picture in a coordinate ball.**  Let a family of bands of
`U`, sweeping out the framed link `Ls`, be the straight pair in an oriented coordinate ball, both
straight strips lying face up.  If `L` is obtained from `Ls` by replacing the straight pair by
the orbit picture and `Le` by replacing it by the two turn-backs, then
`[L] = A² [Ls] + (1 - A⁻⁴) [Le]`, provided `A⁴ - 1` and `A⁴ + 1` are units. -/
theorem IsPairWindow.mk_orbitPair (R : Type*) [CommRing R] (A : Rˣ)
    (hu : IsUnit ((A : R) ^ 4 - 1)) (hu' : IsUnit ((A : R) ^ 4 + 1))
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hb : IsBandFamily (𝓡 3) b) (h : IsPairWindow (fun ς => strip ς (1 / 16)) b φ ι t₀ c e)
    (hface : ∀ j, 0 < c j * e j)
    {Ls L Le : FramedLink (𝓡 3) U} (hLs : (Ls : Set U) = bandSet b)
    (hL : (L : Set U) = refill b φ orbitPair) (hLe : (Le : Set U) = refill b φ capPair) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L =
      (A : R) ^ 2 • SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Ls +
        (1 - ((A⁻¹ : Rˣ) : R) ^ 4) •
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  have h00 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  have hne : ¬ ((-1 : ℝ) = 1) := by norm_num
  -- the two pictures in which one strand passes over the other at both crossings
  have hex : ∀ ε : ℝ, ε = 1 ∨ ε = -1 → ∃ L' : FramedLink (𝓡 3) U,
      (L' : Set U) = refill b φ (pairSet ε ε) ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Ls =
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' := by
    intro ε hε
    obtain ⟨b', hb', hset', -, -⟩ := h.exists_bands_at hφ hb (isPairFamily_moveFamily hε)
      (fun ς q => moveFamily_zero ε ς q) h00 h11
    have hL' : ((⟨bandSet b', n, b', hb', rfl⟩ : FramedLink (𝓡 3) U) : Set U) =
        refill b φ (pairImage (moveFamily ε) 1) := hset'
    refine ⟨⟨bandSet b', n, b', hb', rfl⟩, by rw [hL', pairImage_moveFamily_one], ?_⟩
    exact SkeinModule.mk_eq_of_isotopic _ R A
      (h.bandIsotopic hφ hb (isPairFamily_moveFamily hε) (fun ς q => moveFamily_zero ε ς q) hLs
        hL').isotopic
  obtain ⟨L', hL', hS'⟩ := hex 1 hp
  obtain ⟨L'', hL'', hS''⟩ := hex (-1) hm
  -- the three expansions
  obtain ⟨K, hK, hr⟩ := h.exists_smoothings R A hφ hb hface hp hm hL
  obtain ⟨K', hK', hr'⟩ := h.exists_smoothings R A hφ hb hface hp hp hL'
  obtain ⟨K'', hK'', hr''⟩ := h.exists_smoothings R A hφ hb hface hm hm hL''
  simp only [if_true, if_neg hne] at hK hK' hK''
  have e00 : K' 0 0 = K 0 1 := FramedLink.ext (by rw [hK', hK]; rfl)
  have e01 : K' 0 1 = K 0 0 := FramedLink.ext (by rw [hK', hK]; rfl)
  have e10 : K' 1 0 = K 1 1 := FramedLink.ext (by rw [hK', hK]; rfl)
  have e11 : K' 1 1 = K 1 0 := FramedLink.ext (by rw [hK', hK]; rfl)
  have f00 : K'' 0 0 = K 1 0 := FramedLink.ext (by rw [hK'', hK]; rfl)
  have f01 : K'' 0 1 = K 1 1 := FramedLink.ext (by rw [hK'', hK]; rfl)
  have f10 : K'' 1 0 = K 0 0 := FramedLink.ext (by rw [hK'', hK]; rfl)
  have f11 : K'' 1 1 = K 0 1 := FramedLink.ext (by rw [hK'', hK]; rfl)
  rw [e00, e01, e10, e11, ← hS'] at hr'
  rw [f00, f01, f10, f11, ← hS''] at hr''
  -- the through-going smoothing is the straight pair
  have hthrough : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Ls =
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 0 0) :=
    SkeinModule.mk_eq_of_isotopic _ R A
      (h.bandIsotopic hφ hb isPairFamily_throughFamily (fun ς q => throughFamily_zero ς q) hLs
        (by rw [hK, pairImage_throughFamily_one, smoothPair_zero_zero])).isotopic
  -- the double turn-back is the turn-backs and a loop
  have hloop : SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 1 1) =
      -(((A : R) * (A : R) + ((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
        SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le) := by
    refine SkeinModule.mk_union_diamondLoop_opens U R A hφ
      (by rw [hK, smoothPair_one_one, hLe, refill_union]) ?_
    have hcube : {p : EuclideanSpace ℝ (Fin 3) | ∀ k, |p k| < 1} ⊆ standardBall :=
      fun p hp k => (hp k).le.trans (by norm_num)
    rw [hLe, disjoint_iff_inter_eq_empty, refill_inter hφ.2.2 capPair_subset_standardBall hcube,
      disjoint_capPair_unitCube.inter_eq, image_empty]
  rw [← hthrough, hloop] at hr hr' hr''
  exact orbit_expansion A.mul_inv hu hu' hr hr' hr''

end TwoStrand

/-- A map `χ` of `ℝ³` which, on an open set `Z` containing the standard ball, is smooth and
injective, has positive Jacobian determinant and takes its values in the open subset `U`, agrees
on the standard ball with an oriented coordinate ball of `U`. -/
theorem exists_isOrientedBall_opens_of_contDiffOn
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → U,
      IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ ∧
      ∀ p ∈ standardBall, (φ p : EuclideanSpace ℝ (Fin 3)) = χ p := by
  classical
  have h0ball : (0 : EuclideanSpace ℝ (Fin 3)) ∈ standardBall := fun k => by simp
  set u₀ : U := ⟨χ 0, hχU (hball h0ball)⟩ with hu₀
  set c : EuclideanSpace ℝ (Fin 3) → U := fun p =>
    if h : χ p ∈ (U : Set (EuclideanSpace ℝ (Fin 3))) then ⟨χ p, h⟩ else u₀ with hcdef
  have hcχ : ∀ p ∈ Z, (c p : EuclideanSpace ℝ (Fin 3)) = χ p := fun p hp => by
    simp only [hcdef, dif_pos (hχU hp)]
  have hc : ContMDiffOn (𝓡 3) (𝓡 3) ∞ c Z := fun p hp =>
    (ContMDiffWithinAt.subtypeVal_comp_iff U c Z p).1
      ((hχ.contMDiffOn p hp).congr (fun q hq => hcχ q hq) (hcχ p hp))
  have hco : ∀ p ∈ Z, (Manifold.Orientation.euclidean 3).PreservesAt
      ((Manifold.Orientation.euclidean 3).restrictOpens U) c p := by
    intro p hp
    refine preservesAt_restrictOpens_of_comp
      ((hc.contMDiffAt (hZ.mem_nhds hp)).mdifferentiableAt (by simp)) ?_
    rw [Manifold.Orientation.euclidean_preservesAt_iff_det_pos]
    have hev : (fun y => (c y : EuclideanSpace ℝ (Fin 3))) =ᶠ[nhds p] χ := by
      filter_upwards [hZ.mem_nhds hp] with y hy
      exact hcχ y hy
    rw [hev.fderiv_eq]
    exact hχdet p hp
  have hci : InjOn c Z := fun p hp q hq hpq => hχi hp hq (by rw [← hcχ p hp, ← hcχ q hq, hpq])
  obtain ⟨φ, hφ, hφc⟩ := exists_isOrientedBall_of_contMDiffOn _ hZ hball hc hco (hci.mono hball)
  exact ⟨φ, hφ, fun p hp => by rw [hφc p hp, hcχ p (hball hp)]⟩

namespace TwoStrand

/-- The refilled set in the coordinates of the ambient space, for a coordinate ball which
agrees with the map `χ` on the standard ball. -/
theorem image_val_refill {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hφχ : ∀ p ∈ standardBall, (φ p : EuclideanSpace ℝ (Fin 3)) = χ p)
    {P : Set (EuclideanSpace ℝ (Fin 3))} (hP : P ⊆ standardBall) :
    Subtype.val '' refill b φ P = (Subtype.val '' bandSet b \ χ '' standardBall) ∪ χ '' P := by
  rw [refill, image_union, image_sdiff Subtype.val_injective, image_image, image_image]
  congr 1
  · congr 1
    exact image_congr fun p hp => hφχ p hp
  · exact image_congr fun p hp => hφχ p (hP hp)

/-- **A pair of strips in a chart is a pair of strips in an oriented coordinate ball.**  Let
`χ` be a chart of the open subset `U` of `ℝ³` on an open set `Z` containing the standard ball:
smooth, injective, of positive Jacobian determinant.  If a family of bands of `U` meets the image
of the standard ball in the image of a pair of graph strips of the standard ball, the two strips
being lengthwise pieces of its bands, then it runs as this pair of strips through an oriented
coordinate ball of `U` which agrees with `χ` on the standard ball. -/
theorem exists_isPairWindow_opens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z) {n : ℕ} {b : Fin n → ℝ × ℝ → U}
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1) {F₀ : ℝ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hmem : ∀ ς : ℝ, ς = 1 ∨ ς = -1 → ∀ q ∈ Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1,
      F₀ ς q ∈ standardBall)
    (hfst : ∀ ς q, F₀ ς q 0 = q.1)
    (hwin₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (F₀ 1 (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) = χ (F₀ (-1) (t, s)))
    (hin : Subtype.val '' bandSet b ∩ χ '' standardBall =
      χ '' (F₀ 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
        F₀ (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1))) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → U,
      IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ ∧
      (∀ p ∈ standardBall, (φ p : EuclideanSpace ℝ (Fin 3)) = χ p) ∧
      IsPairWindow F₀ b φ ![i₁, i₂] ![t₁, t₂] ![c₁, c₂] ![e₁, e₂] := by
  obtain ⟨φ, hφ, hφχ⟩ := exists_isOrientedBall_opens_of_contDiffOn U hZ hχ hχU hχdet hχi hball
  have hvi : Function.Injective (Subtype.val : U → EuclideanSpace ℝ (Fin 3)) :=
    Subtype.val_injective
  have hval : ∀ S : Set (EuclideanSpace ℝ (Fin 3)), S ⊆ standardBall →
      Subtype.val '' (φ '' S) = χ '' S := fun S hS => by
    rw [image_image]
    exact image_congr fun p hp => hφχ p (hS hp)
  have hsub : F₀ 1 '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ∪
      F₀ (-1) '' (Icc (-3 : ℝ) 3 ×ˢ Icc (-1 : ℝ) 1) ⊆ standardBall := by
    rintro _ (⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩)
    · exact hmem 1 (Or.inl rfl) q hq
    · exact hmem (-1) (Or.inr rfl) q hq
  refine ⟨φ, hφ, hφχ, fun j => ?_, fun j => ?_, fun j u hu s hs => ?_, ?_, hfst⟩
  · fin_cases j
    · exact hc₁
    · exact hc₂
  · fin_cases j
    · exact he₁
    · exact he₂
  · fin_cases j
    · refine Subtype.ext ?_
      show (b i₁ (t₁ + c₁ * u, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = φ (F₀ 1 (u, s))
      rw [hwin₁ u hu s hs, hφχ _ (hmem 1 (Or.inl rfl) _ ⟨hu, hs⟩)]
    · refine Subtype.ext ?_
      show (b i₂ (t₂ + c₂ * u, e₂ * s) : EuclideanSpace ℝ (Fin 3)) = φ (F₀ (-1) (u, s))
      rw [hwin₂ u hu s hs, hφχ _ (hmem (-1) (Or.inr rfl) _ ⟨hu, hs⟩)]
  · apply hvi.image_injective
    rw [image_inter hvi, hval _ subset_rfl, hval _ hsub, hin]

/-- The straight pair in a chart is the straight pair in an oriented coordinate ball: the case
of the straight strips of `Skein.TwoStrand.exists_isPairWindow_opens`. -/
theorem exists_isPairWindow_straightPair_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z) {n : ℕ} {b : Fin n → ℝ × ℝ → U}
    {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0)
    (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (strip 1 (1 / 16) (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) = χ (strip (-1) (1 / 16) (t, s)))
    (hin : Subtype.val '' bandSet b ∩ χ '' standardBall = χ '' straightPair 1 (1 / 16) 3) :
    ∃ φ : EuclideanSpace ℝ (Fin 3) → U,
      IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ ∧
      (∀ p ∈ standardBall, (φ p : EuclideanSpace ℝ (Fin 3)) = χ p) ∧
      IsPairWindow (fun ς => strip ς (1 / 16)) b φ ![i₁, i₂] ![t₁, t₂] ![c₁, c₂] ![e₁, e₂] := by
  refine exists_isPairWindow_opens U hZ hχ hχU hχdet hχi hball hc₁ he₁ hc₂ he₂
    (F₀ := fun ς => strip ς (1 / 16)) (fun ς hς q hq => ?_) (fun _ _ => rfl) hwin₁ hwin₂
    (by rw [hin, straightPair_eq_union (by norm_num) (by norm_num)])
  rw [mem_standardBall_iff, strip_apply_zero, strip_apply_one, strip_apply_two]
  refine ⟨abs_le.2 hq.1, ?_, by simp⟩
  rcases hς with rfl | rfl <;> rw [abs_le] <;> constructor <;> linarith [hq.2.1, hq.2.2]

/-- **The framed link with the orbit picture in a chart exists.**  Let `χ` be a chart of the
open subset `U` of `ℝ³` on an open set `Z` containing the standard ball: smooth, injective, of
positive Jacobian determinant.  If the framed link `L` of `U`, swept out by the family of bands
`b`, meets the image of the standard ball in the image of the straight pair, the two straight
strips being lengthwise pieces of bands of `b`, then there is a framed link which coincides with
`L` outside the image of the standard ball and meets it in the image of the orbit picture. -/
theorem exists_framedLink_orbitPair (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z)
    {L : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hL : (L : Set U) = bandSet b) {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0)
    (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0) (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) = χ (strip 1 (1 / 16) (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) = χ (strip (-1) (1 / 16) (t, s)))
    (hin : Subtype.val '' (L : Set U) ∩ χ '' standardBall = χ '' straightPair 1 (1 / 16) 3) :
    ∃ LO : FramedLink (𝓡 3) U,
      Subtype.val '' (LO : Set U) ∩ χ '' standardBall = χ '' orbitPair ∧
      Subtype.val '' (LO : Set U) \ χ '' standardBall =
        Subtype.val '' (L : Set U) \ χ '' standardBall := by
  have hp : (1 : ℝ) = 1 ∨ (1 : ℝ) = -1 := Or.inl rfl
  have hm : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨φ, hφ, hφχ, hsp⟩ := exists_isPairWindow_straightPair_opens U hZ hχ hχU hχdet hχi hball
    hc₁ he₁ hc₂ he₂ hwin₁ hwin₂ (by rw [← hL]; exact hin)
  obtain ⟨b', hb', hset', -, -⟩ := hsp.exists_bands_at hφ hb (isPairFamily_placeFamily hp hm)
    (fun ς q => placeFamily_zero 1 (-1) ς q) (show (0 : ℝ) ∈ ({0, 1} : Set ℝ) by simp) (τ := 1)
    (by simp)
  have hP : orbitPair ⊆ standardBall := pairSet_subset_standardBall hp hm
  have hcar : Subtype.val '' bandSet b' =
      (Subtype.val '' bandSet b \ χ '' standardBall) ∪ χ '' orbitPair := by
    rw [hset', pairImage_placeFamily_one]
    exact image_val_refill hφχ hP
  refine ⟨⟨bandSet b', n, b', hb', rfl⟩, ?_, ?_⟩
  · show Subtype.val '' bandSet b' ∩ _ = _
    rw [hcar, union_inter_distrib_right, sdiff_inter_self, empty_union]
    exact inter_eq_left.2 (image_mono hP)
  · show Subtype.val '' bandSet b' \ _ = _
    rw [hcar, union_sdiff_distrib, sdiff_sdiff, union_self, sdiff_eq_empty.2 (image_mono hP),
      union_empty, hL]

end TwoStrand

open TwoStrand in
/-- **The skein expansion of the orbit picture of two strands.**  Let `χ` be a chart of the open
subset `U` of `ℝ³` on an open set `Z` containing the standard ball: smooth, injective, of
positive Jacobian determinant.  Let the framed link `Ls` of `U`, swept out by the family of
bands `b`, meet the image of the standard ball in the image of the straight pair, the two
straight strips being lengthwise pieces of bands of `b` which show the same side if they lie on
one band.  Let the framed links `L` and `Le` coincide with `Ls` outside the image of the
standard ball and meet it in the image of the orbit picture and of the two turn-backs.  Then
`[L] = A² [Ls] + (1 - A⁻⁴) [Le]` in the Kauffman bracket skein module of `U`, provided `A⁴ - 1`
and `A⁴ + 1` are units. -/
theorem SkeinModule.mk_orbitPair_eq_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*) [CommRing R] (A : Rˣ)
    (hu : IsUnit ((A : R) ^ 4 - 1)) (hu' : IsUnit ((A : R) ^ 4 + 1))
    {Z : Set (EuclideanSpace ℝ (Fin 3))} (hZ : IsOpen Z)
    {χ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)} (hχ : ContDiffOn ℝ ∞ χ Z)
    (hχU : MapsTo χ Z (U : Set (EuclideanSpace ℝ (Fin 3))))
    (hχdet : ∀ p ∈ Z, 0 < (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis.det
      fun j => fderiv ℝ χ p (EuclideanSpace.single j (1 : ℝ)))
    (hχi : InjOn χ Z) (hball : standardBall ⊆ Z)
    {Ls L Le : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hLs : (Ls : Set U) = bandSet b) {i₁ i₂ : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0)
    (he₁ : |e₁| = 1) (hc₂ : c₂ ≠ 0) (he₂ : |e₂| = 1)
    (hwin₁ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₁ (t₁ + c₁ * t, e₁ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip 1 (1 / 16) (t, s)))
    (hwin₂ : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      (b i₂ (t₂ + c₂ * t, e₂ * s) : EuclideanSpace ℝ (Fin 3)) =
        χ (TwoStrand.strip (-1) (1 / 16) (t, s)))
    (hside : i₁ = i₂ → 0 < c₁ * e₁ * (c₂ * e₂))
    (hins : Subtype.val '' (Ls : Set U) ∩ χ '' standardBall = χ '' straightPair 1 (1 / 16) 3)
    (hin : Subtype.val '' (L : Set U) ∩ χ '' standardBall = χ '' orbitPair)
    (hout : Subtype.val '' (Ls : Set U) \ χ '' standardBall =
      Subtype.val '' (L : Set U) \ χ '' standardBall)
    (hine : Subtype.val '' (Le : Set U) ∩ χ '' standardBall = χ '' capPair)
    (houte : Subtype.val '' (Ls : Set U) \ χ '' standardBall =
      Subtype.val '' (Le : Set U) \ χ '' standardBall) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L =
      ((A ^ 2 : Rˣ) : R) •
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Ls +
        (1 - (((A ^ 4)⁻¹ : Rˣ) : R)) •
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A Le := by
  classical
  -- turning the bands over so that both strips lie face up
  set δ : Fin n → ℝ := fun i =>
    if i = i₁ then speedSign (c₁ * e₁) else if i = i₂ then speedSign (c₂ * e₂) else 1 with hδ
  have hδ1 : ∀ i, δ i = 1 ∨ δ i = -1 := by
    intro i
    simp only [hδ]
    split_ifs
    · exact speedSign_eq_or _
    · exact speedSign_eq_or _
    · exact Or.inl rfl
  have hδδ : ∀ i, δ i * δ i = 1 := fun i => by rcases hδ1 i with h | h <;> rw [h] <;> norm_num
  have hδa : ∀ i, |δ i| = 1 := fun i => by rcases hδ1 i with h | h <;> rw [h] <;> simp
  have hδ₁ : δ i₁ = speedSign (c₁ * e₁) := by simp only [hδ, if_true]
  have hδ₂ : δ i₂ = speedSign (c₂ * e₂) := by
    simp only [hδ, if_true]
    split_ifs with h12
    · exact speedSign_eq_of_mul_pos (hside h12.symm)
    · rfl
  have hpos : ∀ x : ℝ, x ≠ 0 → 0 < speedSign x * x := by
    intro x hx
    have h1 := speedSign_mul_abs x
    have h2 := speedSign_mul_self x
    have h3 : speedSign x * x = |x| := by
      calc speedSign x * x = speedSign x * (speedSign x * |x|) := by rw [h1]
        _ = |x| := by rw [← mul_assoc, h2, one_mul]
    rw [h3]
    exact abs_pos.2 hx
  have he₁0 : e₁ ≠ 0 := fun h0 => by rw [h0, abs_zero] at he₁; exact zero_ne_one he₁
  have he₂0 : e₂ ≠ 0 := fun h0 => by rw [h0, abs_zero] at he₂; exact zero_ne_one he₂
  have hb₂ : IsBandFamily (𝓡 3) fun i p => b i ((fun _ => (1 : ℝ)) i * p.1, δ i * p.2) :=
    hb.mulSigns (fun _ => Or.inl rfl) hδ1
  have hset₂ : bandSet (fun i p => b i ((fun _ => (1 : ℝ)) i * p.1, δ i * p.2)) = bandSet b :=
    bandSet_mulSigns b (fun _ => Or.inl rfl) hδ1
  obtain ⟨φ, hφ, hφχ, hsp⟩ := exists_isPairWindow_straightPair_opens U hZ hχ hχU hχdet hχi hball
    (b := fun i p => b i ((fun _ => (1 : ℝ)) i * p.1, δ i * p.2)) (i₁ := i₁) (i₂ := i₂)
    (t₁ := t₁) (t₂ := t₂) (e₁ := δ i₁ * e₁) (e₂ := δ i₂ * e₂) hc₁
    (by rw [abs_mul, he₁, hδa, mul_one]) hc₂ (by rw [abs_mul, he₂, hδa, mul_one])
    (fun u hu s hs => by
      show (b i₁ (1 * (t₁ + c₁ * u), δ i₁ * (δ i₁ * e₁ * s)) : EuclideanSpace ℝ (Fin 3)) = _
      rw [one_mul, ← mul_assoc, ← mul_assoc, hδδ, one_mul, hwin₁ u hu s hs])
    (fun u hu s hs => by
      show (b i₂ (1 * (t₂ + c₂ * u), δ i₂ * (δ i₂ * e₂ * s)) : EuclideanSpace ℝ (Fin 3)) = _
      rw [one_mul, ← mul_assoc, ← mul_assoc, hδδ, one_mul, hwin₂ u hu s hs])
    (by rw [hset₂, ← hLs, hins])
  have hface : ∀ j, 0 < (![c₁, c₂] j : ℝ) * (![δ i₁ * e₁, δ i₂ * e₂] j : ℝ) := by
    intro j
    fin_cases j
    · show 0 < c₁ * (δ i₁ * e₁)
      rw [hδ₁, show c₁ * (speedSign (c₁ * e₁) * e₁) = speedSign (c₁ * e₁) * (c₁ * e₁) by ring]
      exact hpos _ (mul_ne_zero hc₁ he₁0)
    · show 0 < c₂ * (δ i₂ * e₂)
      rw [hδ₂, show c₂ * (speedSign (c₂ * e₂) * e₂) = speedSign (c₂ * e₂) * (c₂ * e₂) by ring]
      exact hpos _ (mul_ne_zero hc₂ he₂0)
  -- the carriers of the links
  have hcar : ∀ (K : FramedLink (𝓡 3) U) (P : Set (EuclideanSpace ℝ (Fin 3))),
      P ⊆ standardBall → Subtype.val '' (K : Set U) ∩ χ '' standardBall = χ '' P →
      Subtype.val '' (Ls : Set U) \ χ '' standardBall =
        Subtype.val '' (K : Set U) \ χ '' standardBall →
      (K : Set U) = refill (fun i p => b i ((fun _ => (1 : ℝ)) i * p.1, δ i * p.2)) φ P := by
    intro K P hP hKin hKout
    apply Subtype.val_injective.image_injective
    rw [image_val_refill hφχ hP, hset₂, ← hLs, hKout, ← hKin, sdiff_union_inter]
  have h := hsp.mk_orbitPair R A hu hu' hφ hb₂ hface (hLs.trans hset₂.symm)
    (hcar L orbitPair (pairSet_subset_standardBall (Or.inl rfl) (Or.inr rfl)) hin hout)
    (hcar Le capPair capPair_subset_standardBall hine houte)
  rw [h, Units.val_pow_eq_pow_val, ← inv_pow, Units.val_pow_eq_pow_val]

end Skein
