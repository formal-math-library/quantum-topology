/-
One band of a family of bands replaced by another band.
-/
import Canon.Lemmas.Skein.Kauffman.Unlink
import Canon.Lemmas.Skein.BandAnnulus
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Analysis.GaussLinking.Values
import Canon.Lemmas.Skein.UpdateComp

/-!
# Replacing one band of a family of bands

These are the facts behind the twist of the framing of one component of a framed oriented link:
the band of one component is replaced by a band with the same centre line.

## Main results

* `Skein.not_strictMono_of_forall_exists_int`: no strictly increasing real function has only
  integer values; `Skein.IsBandFamily.not_strictAnti_of_core_eq`: a change of parameter which
  carries the centre line of a band to itself is not decreasing.
* `Skein.IsBandFamily.update_reverse`, `Skein.bandSet_update_reverse`: one band of a family may
  be run backwards; `Skein.bandSet_update_comp_mul`: running it at another speed does not change
  the set swept out.
* `Skein.IsFramingTwist.image`: a smooth injective orientation-preserving map carries a positive
  twist of the framing to a positive twist of the framing.
* `Skein.framingIntegral_update`: the framing integral after one band is replaced.
* `Skein.IsFramingTwist.framingIntegral_eq`: a positive twist of the framing adds `4π` to the
  framing integral.
* `Skein.KauffmanSphere.Unlink.isFramingTwist_update_flatBands`: the flat bands about the circles
  of the standard unlink, and the same bands with one of them replaced by the band
  `Skein.KauffmanSphere.Unlink.turnedBand` making one right-handed turn, are related by a
  positive twist of the framing.
-/

open Set
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- No strictly increasing function of a real variable takes integer values only. -/
theorem not_strictMono_of_forall_exists_int {g : ℝ → ℝ} (hg : ∀ s, ∃ m : ℤ, g s = m) :
    ¬ StrictMono g := by
  intro hmono
  choose f hf using hg
  have hfmono : StrictMono f := fun s s' h => by
    have := hmono h
    rw [hf s, hf s'] at this
    exact_mod_cast this
  obtain ⟨x, -, y, -, hxy, h⟩ := (Icc_infinite (zero_lt_one' ℝ)).exists_ne_map_eq_of_mapsTo
    (t := Icc (f 0) (f 1)) (fun x hx => ⟨hfmono.monotone hx.1, hfmono.monotone hx.2⟩)
    (finite_Icc _ _)
  exact hxy (hfmono.injective h)

section Bands

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ} {b : Fin n → ℝ × ℝ → M} {k : Fin n} {a : ℝ × ℝ → M}

/-- If a change of parameter `ρ` carries the centre line of a band of a family to itself, then
`ρ` is not strictly decreasing. -/
theorem IsBandFamily.not_strictAnti_of_core_eq (hb : IsBandFamily I b) (i : Fin n) {ρ : ℝ → ℝ}
    (h : ∀ s, b i (s, 0) = b i (ρ s, 0)) : ¬ StrictAnti ρ := by
  intro hρ
  refine not_strictMono_of_forall_exists_int (g := fun s => s - ρ s) (fun s => ?_)
    fun s s' hs => by have := hρ hs; linarith
  obtain ⟨-, -, m, hm⟩ := hb.2.2.2.1 i i s 0 (ρ s) 0 (by simp) (by simp) (h s)
  exact ⟨-m, by rw [hm]; push_cast; ring⟩

/-- A band which has taken the place of the `j`-th band of a family, and whose centre line meets
the centre line of the `k`-th band of the old family, has taken the place of that band:
`j = k`. -/
theorem IsBandFamily.eq_of_update_core_eq {j : Fin n}
    (hb : IsBandFamily I (Function.update b j a)) {s s' : ℝ} (h : a (s, 0) = b k (s', 0)) :
    j = k := by
  by_contra hjk
  have h' : Function.update b j a j (s, 0) = Function.update b j a k (s', 0) := by
    rw [Function.update_self, Function.update_of_ne (Ne.symm hjk)]
    exact h
  exact hjk (hb.2.2.2.1 j k s 0 s' 0 (by simp) (by simp) h').1

omit [TopologicalSpace M] in
/-- The family in which the band `a` in the `k`-th place is run backwards, written with signs. -/
theorem update_reverse_eq (b : Fin n → ℝ × ℝ → M) (k : Fin n) (a : ℝ × ℝ → M) :
    Function.update b k (fun p => a (-p.1, p.2)) = fun i p =>
      Function.update b k a i ((Function.update (fun _ => (1 : ℝ)) k (-1) : Fin n → ℝ) i * p.1,
        p.2) := by
  funext i p
  by_cases hi : i = k
  · subst hi
    simp
  · simp [Function.update_of_ne hi]

/-- One band of a family of bands may be run backwards: if the bands `b`, with `a` in the `k`-th
place, form a family of bands, so do the bands `b` with `(s, t) ↦ a (-s, t)` in the `k`-th
place. -/
theorem IsBandFamily.update_reverse [IsManifold I ∞ M]
    (hb : IsBandFamily I (Function.update b k a)) :
    IsBandFamily I (Function.update b k fun p => a (-p.1, p.2)) := by
  rw [update_reverse_eq]
  refine hb.mulSign fun i => ?_
  by_cases hi : i = k
  · subst hi
    simp
  · simp [Function.update_of_ne hi]

omit [TopologicalSpace M] in
/-- Running one band of a family backwards does not change the set swept out. -/
theorem bandSet_update_reverse (b : Fin n → ℝ × ℝ → M) (k : Fin n) (a : ℝ × ℝ → M) :
    bandSet (Function.update b k fun p => a (-p.1, p.2)) = bandSet (Function.update b k a) := by
  rw [update_reverse_eq]
  refine bandSet_mulSign _ fun i => ?_
  by_cases hi : i = k
  · subst hi
    simp
  · simp [Function.update_of_ne hi]

omit [TopologicalSpace M] in
/-- Running a band of a family at another speed does not change the set swept out. -/
theorem bandSet_update_comp_mul (b : Fin n → ℝ × ℝ → M) (k : Fin n) (a : ℝ × ℝ → M) {c : ℝ}
    (hc : c ≠ 0) :
    bandSet (Function.update b k fun p => a (c * p.1, p.2)) = bandSet (Function.update b k a) := by
  ext x
  constructor
  · rintro ⟨i, s, t, ht, rfl⟩
    by_cases hi : i = k
    · subst hi
      exact ⟨i, c * s, t, ht, by simp⟩
    · exact ⟨i, s, t, ht, by simp [Function.update_of_ne hi]⟩
  · rintro ⟨i, s, t, ht, rfl⟩
    by_cases hi : i = k
    · subst hi
      exact ⟨i, s / c, t, ht, by simp [mul_div_cancel₀ s hc]⟩
    · exact ⟨i, s, t, ht, by simp [Function.update_of_ne hi]⟩

end Bands

section Image

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' ∞ M']
  {o : Manifold.Orientation I M} {o' : Manifold.Orientation I' M'}

/-- **A twist of the framing under an embedding.**  Let `j : M → M'` be a smooth injective
orientation-preserving map.  If the framed link `L₁` of `M` is obtained from `L` by a positive
twist of the framing, then the same holds for framed links of `M'` whose underlying sets are the
images of `L` and `L₁`. -/
theorem IsFramingTwist.image {L L₁ : FramedLink I M} (h : IsFramingTwist o L L₁) {j : M → M'}
    (hj : ContMDiff I I' ∞ j) (hinj : Function.Injective j) (ho : o.Preserves o' j)
    {L' L₁' : FramedLink I' M'} (hL : (L' : Set M') = j '' (L : Set M))
    (hL₁ : (L₁' : Set M') = j '' (L₁ : Set M)) : IsFramingTwist o' L' L₁' := by
  have h0 : bandSet (Fin.elim0 : Fin 0 → ℝ × ℝ → M') = ∅ :=
    Set.eq_empty_of_forall_notMem fun x ⟨i, _⟩ => i.elim0
  refine h.image_union hj hinj ho (c := (Fin.elim0 : Fin 0 → ℝ × ℝ → M'))
    ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
    (by rw [h0]; exact Set.disjoint_empty _) (by rw [h0, Set.union_empty, hL])
    (by rw [h0, Set.union_empty, hL₁])

end Image

section Euclidean

open Knot (coords3)

open GaussLinking

variable {n : ℕ}

/-- The framing integral after one band is replaced: the Gauss linking integral of the two edges
of the old band gives way to that of the two edges of the new band. -/
theorem framingIntegral_update (b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (k : Fin n)
    (a : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) :
    framingIntegral (Function.update b k a) - framingIntegral b =
      gaussLinking 1 (fun s => coords3 (a (s, 1))) (fun s => coords3 (a (s, -1))) -
        gaussLinking 1 (fun s => coords3 (b k (s, 1))) fun s => coords3 (b k (s, -1)) := by
  have e1 : ∀ t, edgeCurve (Function.update b k a) k t = fun s => coords3 (a (s, t)) :=
    fun t => by
      funext s
      simp [edgeCurve]
  have e2 : ∀ i, i ≠ k → ∀ t, edgeCurve (Function.update b k a) i t = edgeCurve b i t :=
    fun i hi t => by
      funext s
      simp [edgeCurve, Function.update_of_ne hi]
  have e3 : (fun s => coords3 (b k (s, 1))) = edgeCurve b k 1 := rfl
  have e4 : (fun s => coords3 (b k (s, -1))) = edgeCurve b k (-1) := rfl
  unfold framingIntegral
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k), e1, e1, e3, e4,
    Finset.sum_congr rfl fun i hi => by
      rw [e2 i (Finset.ne_of_mem_erase hi) 1, e2 i (Finset.ne_of_mem_erase hi) (-1)]]
  ring

/-- **A positive twist of the framing adds `4π` to the framing integral.**  If the framed link
`L'` of `ℝ³` is obtained from `L` by a positive twist of the framing, then the framing integral
of a family of bands sweeping out `L'` is `4π` more than that of a family sweeping out `L`. -/
theorem IsFramingTwist.framingIntegral_eq {n' : ℕ}
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L')
    {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b)
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b') :
    framingIntegral b' = framingIntegral b + 4 * Real.pi := by
  rw [L.framingIntegral_eq hb hL, L'.framingIntegral_eq hb' hL',
    KauffmanSphere.IsFramingTwist.framing_eq h]
  push_cast
  ring

/-- In `ℝ³` a positive twist of the framing cannot be undone by a positive twist. -/
theorem IsFramingTwist.not_symm
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsFramingTwist (Manifold.Orientation.euclidean 3) L L') :
    ¬ IsFramingTwist (Manifold.Orientation.euclidean 3) L' L := fun h' => by
  have h1 := KauffmanSphere.IsFramingTwist.framing_eq h
  have h2 := KauffmanSphere.IsFramingTwist.framing_eq h'
  omega

namespace KauffmanSphere

namespace Unlink

/-- The band about the `i`-th circle of the standard unlink which makes one full right-handed
turn about the circle: its cross-sections turn by the angle `2π twistStair s`, which follows the
angle of the twisted strip for `|s| ≤ 1/4π` and is constant modulo `2π` on the rest of a
period. -/
def turnedBand (i : ℕ) : ℝ × ℝ → E3 :=
  twistBand i (fun s => Real.cos (2 * Real.pi * twistStair s))
    fun s => Real.sin (2 * Real.pi * twistStair s)

/-- The centre line of a twisted band does not depend on its field of directions: it is the
circle, run once around by the angle `2π s`. -/
theorem twistBand_zero (i : ℕ) (C S C' S' : ℝ → ℝ) (s : ℝ) :
    twistBand i C S (s, 0) = twistBand i C' S' (s, 0) := by
  simp [twistBand_apply]

/-- The turned band and the flat band about a circle have the same centre line. -/
theorem turnedBand_zero (n : ℕ) (i : Fin n) (s : ℝ) :
    turnedBand i (s, 0) = flatBands n i (s, 0) :=
  twistBand_zero i _ _ _ _ s

/-- The direction fields of the flat bands with the `i`-th one replaced by the turned band. -/
theorem update_flatBands (n : ℕ) (i : Fin n) :
    Function.update (flatBands n) i (turnedBand i) = fun j : Fin n =>
      twistBand j
        (Function.update (fun _ _ => (1 : ℝ)) i (fun s => Real.cos (2 * Real.pi * twistStair s)) j)
        (Function.update (fun _ _ => (0 : ℝ)) i (fun s => Real.sin (2 * Real.pi * twistStair s))
          j) := by
  funext j
  by_cases hj : j = i
  · subst hj
    simp [turnedBand]
  · simp [Function.update_of_ne hj, flatBands]

/-- The flat bands about the circles of the standard unlink, with the `i`-th one replaced by the
turned band, form a family of pairwise disjoint embedded annuli. -/
theorem isBandFamily_update_flatBands (n : ℕ) (i : Fin n) :
    IsBandFamily 𝓘(ℝ, E3) (Function.update (flatBands n) i (turnedBand i)) := by
  rw [update_flatBands]
  refine isBandFamily_twistBand (fun j => ?_) (fun j => ?_) (fun j s => ?_) (fun j s => ?_)
    fun j s => ?_
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact Real.contDiff_cos.comp (contDiff_const.mul contDiff_twistStair)
    · simp only [Function.update_of_ne hj]
      exact contDiff_const
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact Real.contDiff_sin.comp (contDiff_const.mul contDiff_twistStair)
    · simp only [Function.update_of_ne hj]
      exact contDiff_const
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, twistStair_add_one, mul_add, mul_one, Real.cos_add_two_pi]
    · simp only [Function.update_of_ne hj]
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, twistStair_add_one, mul_add, mul_one, Real.sin_add_two_pi]
    · simp only [Function.update_of_ne hj]
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact Real.cos_sq_add_sin_sq _
    · simp only [Function.update_of_ne hj]
      norm_num

/-- **One turn of a flat band of the standard unlink is a positive twist of the framing.**  The
framed link swept out by the flat bands about the circles of the standard unlink, and the framed
link swept out by the same bands with the `i`-th one replaced by the turned band, are related by
a positive twist of the framing. -/
theorem isFramingTwist_update_flatBands (n : ℕ) (i : Fin n) {L L' : FramedLink 𝓘(ℝ, E3) E3}
    (hL : (L : Set E3) = bandSet (flatBands n))
    (hL' : (L' : Set E3) = bandSet (Function.update (flatBands n) i (turnedBand i))) :
    IsFramingTwist (Manifold.Orientation.euclidean 3) L L' := by
  have hpi := Real.pi_gt_three
  have hlt : 1 / (4 * Real.pi) < 1 / 4 := by
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith
  rw [update_flatBands] at hL'
  refine isFramingTwist_twistBand (C := fun _ _ => 1) (S := fun _ _ => 0)
    (isBandFamily_flatBands n) (fun _ _ => rfl) (fun _ _ => rfl) (fun j s => ?_) (fun j s => ?_)
    (fun _ _ => by norm_num) (fun j s => ?_) i (fun _ _ => ⟨rfl, rfl⟩) (fun s hs => ?_)
    (fun s hs => ?_) (fun j hj => ?_) hL hL'
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, twistStair_add_one, mul_add, mul_one, Real.cos_add_two_pi]
    · simp only [Function.update_of_ne hj]
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self, twistStair_add_one, mul_add, mul_one, Real.sin_add_two_pi]
    · simp only [Function.update_of_ne hj]
  · by_cases hj : j = i
    · subst hj
      simp only [Function.update_self]
      exact Real.cos_sq_add_sin_sq _
    · simp only [Function.update_of_ne hj]
      norm_num
  · simp only [Function.update_self]
    rw [twistStair_eq_twistStep (hs.trans (by norm_num)), two_pi_mul_twistStep]
    exact ⟨rfl, rfl⟩
  · obtain ⟨m, hm⟩ := exists_twistStair_eq_int (hlt.le.trans hs)
    simp only [Function.update_self, hm]
    rw [show 2 * Real.pi * (m : ℝ) = 0 + m * (2 * Real.pi) by ring, Real.cos_add_int_mul_two_pi,
      Real.sin_add_int_mul_two_pi, Real.cos_zero, Real.sin_zero]
    exact ⟨rfl, rfl⟩
  · simp [Function.update_of_ne hj]

/-- **A flat band is untwisted.**  The two edges of a flat band about a circle of the standard
unlink lie in the plane of the circle, so their Gauss linking integral vanishes. -/
theorem gaussLinking_flatBands (n : ℕ) (i : Fin n) :
    gaussLinking 1 (fun s => coords3 (flatBands n i (s, 1)))
      (fun s => coords3 (flatBands n i (s, -1))) = 0 :=
  gaussLinking_eq_zero_of_coplanar (k := 0)
    (fun s => by simp [flatBands, twistBand_apply, unlinkCentre, Knot.coords3_apply])
    (fun s => by simp [flatBands, twistBand_apply, unlinkCentre, Knot.coords3_apply])

end Unlink

end KauffmanSphere

end Euclidean

end Skein
