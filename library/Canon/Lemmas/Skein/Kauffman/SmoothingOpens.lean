/-
The smoothings of a crossing of a framed link of an open subset of three-space.
-/
import Canon.Lemmas.Manifold.Orientation.Opens
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.Embedding
import Canon.Lemmas.Skein.Kauffman.SmoothingBands
import Canon.Lemmas.Skein.Kauffman.StandardQuadruple
import Canon.Lemmas.Skein.ModuleLift
import Canon.Lemmas.Skein.OpensRestrict

/-!
# Smoothing crossings of a framed link of an open subset of `ℝ³`

A framed link of an open subset `U` of `ℝ³` which is the standard crossing in an oriented
coordinate ball of `U`, with its two bands lying face up, can be smoothed there in the two
standard ways.  This file gives the smoothed links together with their bands — the lengthwise
pieces of the old bands away from the box of the crossing are lengthwise pieces of the new
bands, with the same side up — the skein relation between the three links, and the four double
smoothings at two crossings in disjoint balls.

## Main results

* `Skein.exists_smoothing_opens_cores`, `Skein.exists_smoothing_opens`: a smoothing of a
  crossing, with its bands and their cores.
* `Skein.exists_double_smoothing_bands_opens_cores`: a double smoothing at two crossings in
  disjoint balls, with its bands and their cores.
* `Skein.SkeinModule.mk_eq_of_smoothings_opens`: the skein relation `[L] = A [L₀] + A⁻¹ [L∞]`
  for links given by their sets.
* `Skein.exists_double_smoothings_opens`: two crossings in disjoint balls:
  `[L] = A² [L₀₀] + [L₀∞] + [L∞₀] + A⁻² [L∞∞]`.
-/

open scoped Manifold ContDiff

open Set Skein.KauffmanSphere

noncomputable section

namespace Skein

/-- A set which is the standard crossing in the standard ball of a chart which is injective on
the standard ball is the standard crossing in the box of the chart. -/
theorem inter_image_crossBox_of_inter_image_standardBall {W : Type*}
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hinj : InjOn φ standardBall) {S : Set W}
    (hS : S ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall)) :
    S ∩ φ '' crossBox = φ '' (crossingTangle ∩ crossBox) := by
  ext x
  constructor
  · rintro ⟨hx, p, hp, rfl⟩
    have hmem : φ p ∈ S ∩ φ '' standardBall :=
      ⟨hx, mem_image_of_mem _ (crossBox_subset_standardBall hp)⟩
    rw [hS] at hmem
    obtain ⟨p', ⟨hp', hball'⟩, hpe⟩ := hmem
    obtain rfl : p' = p := hinj hball' (crossBox_subset_standardBall hp) hpe
    exact ⟨p', ⟨hp', hp⟩, rfl⟩
  · rintro ⟨p, ⟨hp, hbox⟩, rfl⟩
    have hmem : φ p ∈ φ '' (crossingTangle ∩ standardBall) :=
      ⟨p, ⟨hp, crossBox_subset_standardBall hbox⟩, rfl⟩
    rw [← hS] at hmem
    exact ⟨hmem.1, mem_image_of_mem _ hbox⟩

/-- **A smoothing of a crossing of a framed link of an open subset of `ℝ³`, with its bands and
their cores.**  Let the framed link `L` of the open subset `U`, swept out by the family of bands
`b`, be the standard crossing in the oriented coordinate ball `φ` of `U`, the two bands of the
crossing being lengthwise pieces of bands of `b` which lie face up.  Then replacing the crossing,
in the box of the ball, by one of its two standard smoothings gives a framed link of `U`, swept
out by a family of bands whose cores are the cores of `b` outside the box and the cores of the
smoothing inside, and in which every lengthwise piece of a band of `b` whose core misses the box
is a lengthwise piece of a band, in its full width and with the same side up. -/
theorem exists_smoothing_opens_cores (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {L : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hL : (L : Set U) = bandSet b) {φ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hface : FaceUp b φ)
    (hin : (L : Set U) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {T C : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (L' : FramedLink (𝓡 3) U) (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) b' ∧
      (L' : Set U) = bandSet b' ∧
      (L' : Set U) = ((L : Set U) \ φ '' crossBox) ∪ φ '' (T ∩ crossBox) ∧
      (∀ x : U, (∃ i s, b' i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ '' crossBox) ∨ x ∈ φ '' (C ∩ crossBox)) ∧
      ∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, b i (s, 0) ∉ φ '' crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ 0 < w * e ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t) := by
  -- the picture in `ℝ³`
  have hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) fun i p => (b i p : E3) :=
    hb.subtype_val
  have hφ₀ : IsOrientedBall (Manifold.Orientation.euclidean 3) (Subtype.val ∘ φ) :=
    hφ.comp contMDiff_subtype_val Subtype.val_injective
      (Manifold.Orientation.restrictOpens_preserves _ U)
  have hinj₀ : InjOn (Subtype.val ∘ φ) standardBall := hφ₀.2.2
  have hover₀ : IsCrossStrip (fun i p => (b i p : E3)) (Subtype.val ∘ φ) overStrip := by
    obtain ⟨i, t₀, c, e, hc, he, h⟩ := hover
    exact ⟨i, t₀, c, e, hc, he, fun t ht s hs => congrArg Subtype.val (h t ht s hs)⟩
  have hunder₀ : IsCrossStrip (fun i p => (b i p : E3)) (Subtype.val ∘ φ) underStrip := by
    obtain ⟨i, t₀, c, e, hc, he, h⟩ := hunder
    exact ⟨i, t₀, c, e, hc, he, fun t ht s hs => congrArg Subtype.val (h t ht s hs)⟩
  have hface₀ : FaceUp (fun i p => (b i p : E3)) (Subtype.val ∘ φ) :=
    ⟨fun i t c e hc he h => hface.1 i t c e hc he fun x hx s hs => Subtype.ext (h x hx s hs),
      fun i t c e hc he h => hface.2 i t c e hc he fun x hx s hs => Subtype.ext (h x hx s hs)⟩
  have hLb : Subtype.val '' (L : Set U) = bandSet fun i p => (b i p : E3) := by
    rw [hL]
    exact image_val_bandSet fun _ _ _ _ => rfl
  have hin₀ : (bandSet fun i p => (b i p : E3)) ∩ (Subtype.val ∘ φ) '' standardBall =
      (Subtype.val ∘ φ) '' (crossingTangle ∩ standardBall) := by
    rw [← hLb, image_comp, image_comp, ← image_inter Subtype.val_injective, hin]
  obtain ⟨n', b', hb', hset, hcore, -, hwin⟩ := exists_bands_of_smoothing_box hb₀ hφ₀.contDiff
    hinj₀ (fun p _ => hφ₀.injective_fderiv p) hover₀ hunder₀
    (inter_image_crossBox_of_inter_image_standardBall hinj₀ hin₀) hface₀.sameSideUp hT
  -- the new bands lie in `U`
  have hmem : ∀ i s t, |t| ≤ 1 → b' i (s, t) ∈ U := by
    intro i s t ht
    have h1 : b' i (s, t) ∈ bandSet b' := ⟨i, s, t, ht, rfl⟩
    rw [hset] at h1
    rcases h1 with ⟨⟨j, s', t', -, h2⟩, -⟩ | ⟨p, -, h2⟩
    · rw [← h2]
      exact (b j (s', t')).2
    · rw [← h2]
      exact (φ p).2
  obtain ⟨b'', hb'', hbb⟩ := hb'.exists_opens hmem
  have hval : Subtype.val '' bandSet b'' = bandSet b' := image_val_bandSet hbb
  have himg : ∀ (S : Set (EuclideanSpace ℝ (Fin 3))) (x : U),
      (x : EuclideanSpace ℝ (Fin 3)) ∈ (Subtype.val ∘ φ) '' S ↔ x ∈ φ '' S := by
    intro S x
    constructor
    · rintro ⟨p, hp, hpe⟩
      exact ⟨p, hp, Subtype.ext hpe⟩
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p, hp, rfl⟩
  refine ⟨⟨bandSet b'', n', b'', hb'', rfl⟩, n', b'', hb'', rfl, ?_, fun x => ?_,
    fun i α β hαβ hmiss => ?_⟩
  · apply Subtype.val_injective.image_injective
    rw [image_union, image_sdiff Subtype.val_injective, ← image_comp, ← image_comp, hLb]
    exact hval.trans hset
  · have h1 : (∃ i s, b'' i (s, 0) = x) ↔ ∃ i s, b' i (s, 0) = (x : EuclideanSpace ℝ (Fin 3)) := by
      constructor
      · rintro ⟨i, s, rfl⟩
        exact ⟨i, s, (hbb i s 0 (by simp)).symm⟩
      · rintro ⟨i, s, h⟩
        exact ⟨i, s, Subtype.ext ((hbb i s 0 (by simp)).trans h)⟩
    have h2 : (∃ i s, (b i (s, 0) : EuclideanSpace ℝ (Fin 3)) = x) ↔ ∃ i s, b i (s, 0) = x := by
      constructor
      · rintro ⟨i, s, h⟩
        exact ⟨i, s, Subtype.ext h⟩
      · rintro ⟨i, s, rfl⟩
        exact ⟨i, s, rfl⟩
    rw [h1, hcore, h2, himg, himg]
  · obtain ⟨i', a, w, e, hw, he, hwe, hdown⟩ := hwin i α β hαβ fun s hs h => by
      obtain ⟨p, hp, hpe⟩ := h
      exact hmiss s hs ⟨p, hp, Subtype.ext hpe⟩
    have he0 : e ≠ 0 := fun h0 => by
      rw [h0, abs_zero] at he
      exact zero_ne_one he
    refine ⟨i', a, w, e, hw, he, lt_of_le_of_ne
      (not_lt.1 fun hneg => hface₀.not_faceDown i (hdown hneg)) (mul_ne_zero hw he0).symm,
      fun s hs t ht => Subtype.ext ?_⟩
    rw [hbb i' _ _ (by rw [abs_mul, he, one_mul]; exact abs_le.2 ht)]
    exact hwe s hs t ht

/-- **A smoothing of a crossing of a framed link of an open subset of `ℝ³`, with its bands.**
Let the framed link `L` of the open subset `U`, swept out by the family of bands `b`, be the
standard crossing in the oriented coordinate ball `φ` of `U`, the two bands of the crossing
being lengthwise pieces of bands of `b` which lie face up.  Then replacing the crossing, in the
box of the ball, by one of its two standard smoothings gives a framed link of `U`, swept out by
a family of bands in which every lengthwise piece of a band of `b` whose core misses the box is
a lengthwise piece of a band, in its full width and with the same side up. -/
theorem exists_smoothing_opens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    {L : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hL : (L : Set U) = bandSet b) {φ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hface : FaceUp b φ)
    (hin : (L : Set U) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T = zeroSmoothing ∨ T = inftySmoothing) :
    ∃ (L' : FramedLink (𝓡 3) U) (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) b' ∧
      (L' : Set U) = bandSet b' ∧
      (L' : Set U) = ((L : Set U) \ φ '' crossBox) ∪ φ '' (T ∩ crossBox) ∧
      ∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, b i (s, 0) ∉ φ '' crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ 0 < w * e ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t) := by
  classical
  have hT' : (T = zeroSmoothing ∧ (if T = zeroSmoothing then zeroArcs else inftyArcs) = zeroArcs) ∨
      (T = inftySmoothing ∧
        (if T = zeroSmoothing then zeroArcs else inftyArcs) = inftyArcs) := by
    by_cases h0 : T = zeroSmoothing
    · exact Or.inl ⟨h0, if_pos h0⟩
    · exact Or.inr ⟨hT.resolve_left h0, if_neg h0⟩
  obtain ⟨L', n', b', hb', hL', hset, -, hwin⟩ :=
    exists_smoothing_opens_cores U hb hL hφ hover hunder hface hin hT'
  exact ⟨L', n', b', hb', hL', hset, hwin⟩

/-- **The skein relation for the two smoothings of a crossing of a link of an open subset of
`ℝ³`.**  If the framed link `L` of `U` is the standard crossing in the oriented coordinate ball
`φ`, the two bands of the crossing being lengthwise pieces of bands of `L`, and `L₀`, `L₁` are
`L` with the box of the crossing refilled by the `0`-smoothing and by the `∞`-smoothing, then
`[L] = A [L₀] + A⁻¹ [L₁]`. -/
theorem SkeinModule.mk_eq_of_smoothings_opens
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) (R : Type*) [CommRing R] (A : Rˣ)
    {L L₀ L₁ : FramedLink (𝓡 3) U} {n : ℕ} {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b)
    (hL : (L : Set U) = bandSet b) {φ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ)
    (hover : IsCrossStrip b φ overStrip) (hunder : IsCrossStrip b φ underStrip)
    (hin : (L : Set U) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (h₀ : (L₀ : Set U) = ((L : Set U) \ φ '' crossBox) ∪ φ '' (zeroSmoothing ∩ crossBox))
    (h₁ : (L₁ : Set U) = ((L : Set U) \ φ '' crossBox) ∪ φ '' (inftySmoothing ∩ crossBox)) :
    SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L =
      (A : R) • SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₀ +
        ((A⁻¹ : Rˣ) : R) •
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L₁ := by
  refine SkeinModule.mk_skeinTriple _ R A ⟨φ, hφ, ⟨n, b, hb, hL, hover, hunder⟩, hin, ?_, ?_, ?_,
    ?_⟩
  · rw [h₀]
    exact refill_inter_image_standardBall hφ.2.2 hin
      fun _ => mem_zeroSmoothing_iff_of_notMem_crossBox
  · rw [h₁]
    exact refill_inter_image_standardBall hφ.2.2 hin
      fun _ => mem_inftySmoothing_iff_of_notMem_crossBox
  · rw [h₀, refill_diff_image_standardBall]
  · rw [h₁, refill_diff_image_standardBall]

/-- The bands of a family of maps into an open subset lie face up at a crossing exactly when
they do as maps into `ℝ³`. -/
theorem faceUp_subtype_val_iff {U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))} {n : ℕ}
    {b : Fin n → ℝ × ℝ → U} {φ : EuclideanSpace ℝ (Fin 3) → U} :
    FaceUp (fun i p => (b i p : EuclideanSpace ℝ (Fin 3))) (Subtype.val ∘ φ) ↔ FaceUp b φ :=
  ⟨fun h => ⟨fun i t c e hc he h' => h.1 i t c e hc he fun x hx s hs =>
      congrArg Subtype.val (h' x hx s hs),
    fun i t c e hc he h' => h.2 i t c e hc he fun x hx s hs =>
      congrArg Subtype.val (h' x hx s hs)⟩,
  fun h => ⟨fun i t c e hc he h' => h.1 i t c e hc he fun x hx s hs =>
      Subtype.ext (h' x hx s hs),
    fun i t c e hc he h' => h.2 i t c e hc he fun x hx s hs => Subtype.ext (h' x hx s hs)⟩⟩

/-- A band of a standard picture seen through a chart, which is a lengthwise piece of a band of
the family `b`, is a lengthwise piece of a band of the family `b'`, with the same side up, if
the lengthwise pieces of the bands of `b` whose cores miss a set `B` away from the standard ball
of the chart are lengthwise pieces of bands of `b'` with the same side up. -/
private lemma exists_crossStrip_of_windows {W : Type*} {n n' : ℕ} {b : Fin n → ℝ × ℝ → W}
    {b' : Fin n' → ℝ × ℝ → W} {φ : EuclideanSpace ℝ (Fin 3) → W} {B : Set W}
    (hB : Disjoint B (φ '' standardBall))
    (hwin : ∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, b i (s, 0) ∉ B) →
      ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ 0 < w * e ∧
        ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t))
    {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hσ : ∀ t ∈ Icc (-3 : ℝ) 3, σ (t, 0) ∈ standardBall)
    {i : Fin n} {t₀ c e : ℝ} (hc : c ≠ 0) (he : |e| = 1)
    (h : ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b i (t₀ + c * t, e * s) = φ (σ (t, s))) :
    ∃ (i' : Fin n') (t₀' c' e' : ℝ), c' ≠ 0 ∧ |e'| = 1 ∧ 0 < c' * e' * (c * e) ∧
      ∀ t ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1, b' i' (t₀' + c' * t, e' * s) = φ (σ (t, s)) := by
  have hc0 : 0 < |c| := abs_pos.2 hc
  have he0 : e ≠ 0 := fun h0 => by
    rw [h0, abs_zero] at he
    exact zero_ne_one he
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hmem : ∀ t ∈ Icc (-3 : ℝ) 3, t₀ + c * t ∈ Icc (t₀ - 3 * |c|) (t₀ + 3 * |c|) := by
    intro t ht
    have h1 : |c * t| ≤ 3 * |c| := by
      rw [abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (abs_le.2 ht) hc0.le
    have h2 := abs_le.1 h1
    exact ⟨by linarith [h2.1], by linarith [h2.2]⟩
  obtain ⟨i', a, w, e', hw, he', hwe, hwin'⟩ := hwin i (t₀ - 3 * |c|) (t₀ + 3 * |c|)
    (by linarith) fun s hs hsB => by
      have ht : (s - t₀) / c ∈ Icc (-3 : ℝ) 3 := by
        have h1 : |s - t₀| ≤ 3 * |c| := abs_le.2 ⟨by linarith [hs.1], by linarith [hs.2]⟩
        have h2 : |(s - t₀) / c| ≤ 3 := by
          rw [abs_div, div_le_iff₀ hc0]
          exact h1
        exact abs_le.1 h2
      have h3 := h _ ht 0 h0
      rw [mul_div_cancel₀ _ hc, add_sub_cancel, mul_zero] at h3
      exact disjoint_left.1 hB hsB ⟨_, hσ _ ht, h3.symm⟩
  refine ⟨i', a + w * t₀, w * c, e' * e, mul_ne_zero hw hc, by rw [abs_mul, he', he, one_mul], ?_,
    fun t ht s hs => ?_⟩
  · have h1 : w * c * (e' * e) * (c * e) = w * e' * (c * e) ^ 2 := by ring
    rw [h1]
    exact mul_pos hwe (sq_pos_of_ne_zero (mul_ne_zero hc he0))
  · have h1 := hwin' _ (hmem t ht) (e * s)
      (abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 hs))
    rw [← h t ht s hs, ← h1]
    congr 2
    · ring
    · ring

/-- A standard smoothing comes with its core arcs. -/
private lemma exists_arcs_of_smoothing {T : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : T = zeroSmoothing ∨ T = inftySmoothing) :
    ∃ C, (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs) := by
  rcases hT with h | h
  · exact ⟨zeroArcs, Or.inl ⟨h, rfl⟩⟩
  · exact ⟨inftyArcs, Or.inr ⟨h, rfl⟩⟩

/-- **A smoothing at the first of two crossings in disjoint balls.**  Let the framed link `L`
of `U`, swept out by the family of bands `b`, be the standard crossing in each of two oriented
coordinate balls with disjoint images, the bands of the two crossings being lengthwise pieces of
bands of `b` which lie face up.  Then a smoothing of the first crossing, with its bands and
their cores as in `Skein.exists_smoothing_opens_cores`, is still the standard crossing in the
second ball, the bands of this crossing being lengthwise pieces of the new bands which lie face
up. -/
theorem exists_smoothing_opens_of_disjoint
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) {L : FramedLink (𝓡 3) U} {n : ℕ}
    {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b) (hL : (L : Set U) = bandSet b)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ₁ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₁)
    (hdisj : Disjoint (φ₁ '' standardBall) (φ₂ '' standardBall))
    (hover₁ : IsCrossStrip b φ₁ overStrip) (hunder₁ : IsCrossStrip b φ₁ underStrip)
    (hface₁ : FaceUp b φ₁)
    (hin₁ : (L : Set U) ∩ φ₁ '' standardBall = φ₁ '' (crossingTangle ∩ standardBall))
    (hover₂ : IsCrossStrip b φ₂ overStrip) (hunder₂ : IsCrossStrip b φ₂ underStrip)
    (hface₂ : FaceUp b φ₂)
    (hin₂ : (L : Set U) ∩ φ₂ '' standardBall = φ₂ '' (crossingTangle ∩ standardBall))
    {T C : Set (EuclideanSpace ℝ (Fin 3))}
    (hT : (T = zeroSmoothing ∧ C = zeroArcs) ∨ (T = inftySmoothing ∧ C = inftyArcs)) :
    ∃ (L' : FramedLink (𝓡 3) U) (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) b' ∧
      (L' : Set U) = bandSet b' ∧
      (L' : Set U) = ((L : Set U) \ φ₁ '' crossBox) ∪ φ₁ '' (T ∩ crossBox) ∧
      (∀ x : U, (∃ i s, b' i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ₁ '' crossBox) ∨ x ∈ φ₁ '' (C ∩ crossBox)) ∧
      (∀ (i : Fin n) (α β : ℝ), α ≤ β → (∀ s ∈ Icc α β, b i (s, 0) ∉ φ₁ '' crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ 0 < w * e ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t)) ∧
      IsCrossStrip b' φ₂ overStrip ∧ IsCrossStrip b' φ₂ underStrip ∧ FaceUp b' φ₂ ∧
      (L' : Set U) ∩ φ₂ '' standardBall = φ₂ '' (crossingTangle ∩ standardBall) := by
  obtain ⟨L', n', b', hb', hL', hset, hcore, hwin⟩ :=
    exists_smoothing_opens_cores U hb hL hφ₁ hover₁ hunder₁ hface₁ hin₁ hT
  have hB : Disjoint (φ₁ '' crossBox) (φ₂ '' standardBall) :=
    hdisj.mono_left (image_mono crossBox_subset_standardBall)
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  -- the second crossing in the new bands
  obtain ⟨i₁, t₁, c₁, e₁, hc₁, he₁, ho⟩ := hover₂
  obtain ⟨i₂, t₂, c₂, e₂, hc₂, he₂, hu⟩ := hunder₂
  obtain ⟨i₁', t₁', c₁', e₁', hc₁', he₁', hs₁, ho'⟩ := exists_crossStrip_of_windows hB hwin
    (σ := overStrip) (fun t ht => overStrip_mem_standardBall ⟨ht, h0⟩) hc₁ he₁ ho
  obtain ⟨i₂', t₂', c₂', e₂', hc₂', he₂', hs₂, hu'⟩ := exists_crossStrip_of_windows hB hwin
    (σ := underStrip) (fun t ht => underStrip_mem_standardBall ⟨ht, h0⟩) hc₂ he₂ hu
  refine ⟨L', n', b', hb', hL', hset, hcore, hwin, ⟨i₁', t₁', c₁', e₁', hc₁', he₁', ho'⟩,
    ⟨i₂', t₂', c₂', e₂', hc₂', he₂', hu'⟩, ?_, ?_⟩
  · refine faceUp_subtype_val_iff.1 (faceUp_of_witness hb'.subtype_val he₁' he₂'
      (fun x hx s hs => congrArg Subtype.val (ho' x hx s hs))
      (fun x hx s hs => congrArg Subtype.val (hu' x hx s hs)) ?_ ?_)
    · exact pos_of_mul_pos_left hs₁ (hface₂.1 i₁ t₁ c₁ e₁ hc₁ he₁ ho).le
    · by_contra hneg
      have h1 := hface₂.2 i₂ t₂ c₂ e₂ hc₂ he₂ hu
      nlinarith [mul_nonneg (not_lt.1 hneg) (neg_nonneg.2 h1.le)]
  · rw [hset, ← hin₂]
    ext x
    simp only [mem_inter_iff, mem_union, mem_sdiff]
    constructor
    · rintro ⟨⟨hx, -⟩ | hx, hx2⟩
      · exact ⟨hx, hx2⟩
      · exact absurd hx2 (disjoint_left.1 hB (image_mono inter_subset_right hx))
    · rintro ⟨hx, hx2⟩
      exact ⟨Or.inl ⟨hx, fun h => disjoint_left.1 hB h hx2⟩, hx2⟩

/-- Refilling the boxes of two charts with disjoint standard balls one after the other refills
both. -/
private lemma refill_refill {W : Type*} {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → W}
    (hdisj : Disjoint (φ₁ '' standardBall) (φ₂ '' standardBall)) (S : Set W)
    (T : Set (EuclideanSpace ℝ (Fin 3))) (Y : Set W) :
    ((S \ φ₁ '' crossBox ∪ φ₁ '' (T ∩ crossBox)) \ φ₂ '' crossBox) ∪ Y =
      (S \ (φ₁ '' crossBox ∪ φ₂ '' crossBox)) ∪ φ₁ '' (T ∩ crossBox) ∪ Y := by
  have hB' : ∀ x, x ∈ φ₁ '' (T ∩ crossBox) → x ∉ φ₂ '' crossBox := fun x hx hx2 =>
    disjoint_left.1 hdisj (image_mono (inter_subset_right.trans crossBox_subset_standardBall) hx)
      (image_mono crossBox_subset_standardBall hx2)
  ext x
  simp only [mem_union, mem_sdiff]
  constructor
  · rintro (⟨⟨hx, h1⟩ | hx, h2⟩ | hx)
    · exact Or.inl (Or.inl ⟨hx, fun h => h.elim h1 h2⟩)
    · exact Or.inl (Or.inr hx)
    · exact Or.inr hx
  · rintro ((⟨hx, h1⟩ | hx) | hx)
    · exact Or.inl ⟨Or.inl ⟨hx, fun h => h1 (Or.inl h)⟩, fun h => h1 (Or.inr h)⟩
    · exact Or.inl ⟨Or.inr hx, hB' x hx⟩
    · exact Or.inr hx

/-- **A double smoothing at two crossings, with its bands and their cores.**  Let the framed
link `L` of `U`, swept out by the family of bands `b`, be the standard crossing in each of two
oriented coordinate balls with disjoint images, the bands of the two crossings being lengthwise
pieces of bands of `b` which lie face up.  Then replacing both crossings, in the boxes of the
balls, by standard smoothings gives a framed link of `U`, swept out by a family of bands whose
cores are the cores of `b` outside the two boxes and the cores of the smoothings inside, and in
which every lengthwise piece of a band of `b` whose core misses both boxes is a lengthwise piece
of a band, in its full width and with the same side up. -/
theorem exists_double_smoothing_bands_opens_cores
    (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3))) {L : FramedLink (𝓡 3) U} {n : ℕ}
    {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b) (hL : (L : Set U) = bandSet b)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ₁ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₁)
    (hφ₂ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₂)
    (hdisj : Disjoint (φ₁ '' standardBall) (φ₂ '' standardBall))
    (hover₁ : IsCrossStrip b φ₁ overStrip) (hunder₁ : IsCrossStrip b φ₁ underStrip)
    (hface₁ : FaceUp b φ₁)
    (hin₁ : (L : Set U) ∩ φ₁ '' standardBall = φ₁ '' (crossingTangle ∩ standardBall))
    (hover₂ : IsCrossStrip b φ₂ overStrip) (hunder₂ : IsCrossStrip b φ₂ underStrip)
    (hface₂ : FaceUp b φ₂)
    (hin₂ : (L : Set U) ∩ φ₂ '' standardBall = φ₂ '' (crossingTangle ∩ standardBall))
    {T₁ C₁ T₂ C₂ : Set (EuclideanSpace ℝ (Fin 3))}
    (hT₁ : (T₁ = zeroSmoothing ∧ C₁ = zeroArcs) ∨ (T₁ = inftySmoothing ∧ C₁ = inftyArcs))
    (hT₂ : (T₂ = zeroSmoothing ∧ C₂ = zeroArcs) ∨ (T₂ = inftySmoothing ∧ C₂ = inftyArcs)) :
    ∃ (K : FramedLink (𝓡 3) U) (n' : ℕ) (b' : Fin n' → ℝ × ℝ → U), IsBandFamily (𝓡 3) b' ∧
      (K : Set U) = bandSet b' ∧
      (K : Set U) = ((L : Set U) \ (φ₁ '' crossBox ∪ φ₂ '' crossBox)) ∪
        φ₁ '' (T₁ ∩ crossBox) ∪ φ₂ '' (T₂ ∩ crossBox) ∧
      (∀ x : U, (∃ i s, b' i (s, 0) = x) ↔
        ((∃ i s, b i (s, 0) = x) ∧ x ∉ φ₁ '' crossBox ∧ x ∉ φ₂ '' crossBox) ∨
          x ∈ φ₁ '' (C₁ ∩ crossBox) ∨ x ∈ φ₂ '' (C₂ ∩ crossBox)) ∧
      ∀ (i : Fin n) (α β : ℝ), α ≤ β →
        (∀ s ∈ Icc α β, b i (s, 0) ∉ φ₁ '' crossBox ∧ b i (s, 0) ∉ φ₂ '' crossBox) →
        ∃ (i' : Fin n') (a w e : ℝ), w ≠ 0 ∧ |e| = 1 ∧ 0 < w * e ∧
          ∀ s ∈ Icc α β, ∀ t ∈ Icc (-1 : ℝ) 1, b' i' (a + w * s, e * t) = b i (s, t) := by
  obtain ⟨L', n', b', hb', hL', hset, hcore, hwin, hover', hunder', hface', hin'⟩ :=
    exists_smoothing_opens_of_disjoint U hb hL hφ₁ hdisj hover₁ hunder₁ hface₁ hin₁ hover₂
      hunder₂ hface₂ hin₂ hT₁
  obtain ⟨K, n'', b'', hb'', hK, hKset, hcore', hwin'⟩ :=
    exists_smoothing_opens_cores U hb' hL' hφ₂ hover' hunder' hface' hin' hT₂
  refine ⟨K, n'', b'', hb'', hK, ?_, fun x => ?_, fun i α β hαβ hmiss => ?_⟩
  · rw [hKset, hset]
    exact refill_refill hdisj _ _ _
  · have hB' : x ∈ φ₁ '' (C₁ ∩ crossBox) → x ∉ φ₂ '' crossBox := fun hx hx2 =>
      disjoint_left.1 hdisj
        (image_mono (inter_subset_right.trans crossBox_subset_standardBall) hx)
        (image_mono crossBox_subset_standardBall hx2)
    rw [hcore', hcore]
    constructor
    · rintro (⟨⟨hx, h1⟩ | hx, h2⟩ | hx)
      · exact Or.inl ⟨hx, h1, h2⟩
      · exact Or.inr (Or.inl hx)
      · exact Or.inr (Or.inr hx)
    · rintro (⟨hx, h1, h2⟩ | hx | hx)
      · exact Or.inl ⟨Or.inl ⟨hx, h1⟩, h2⟩
      · exact Or.inl ⟨Or.inr hx, hB' hx⟩
      · exact Or.inr hx
  · obtain ⟨i', a, w, e, hw, he, hwe, h1⟩ := hwin i α β hαβ fun s hs => (hmiss s hs).1
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    -- the piece of the band of `b'`, run through in the increasing direction
    have hmem : ∀ s ∈ Icc α β, a + w * s ∈ Icc (min (a + w * α) (a + w * β))
        (max (a + w * α) (a + w * β)) := by
      intro s hs
      rcases le_total 0 w with hw0 | hw0
      · exact ⟨(min_le_left _ _).trans (by nlinarith [hs.1]),
          le_trans (by nlinarith [hs.2]) (le_max_right _ _)⟩
      · exact ⟨(min_le_right _ _).trans (by nlinarith [hs.2]),
          le_trans (by nlinarith [hs.1]) (le_max_left _ _)⟩
    obtain ⟨i'', a', w', e', hw', he', hwe', h2⟩ := hwin' i' (min (a + w * α) (a + w * β))
      (max (a + w * α) (a + w * β)) (min_le_max) fun s' hs' => by
        have hs : (s' - a) / w ∈ Icc α β := by
          rcases lt_or_gt_of_ne hw with hw0 | hw0
          · rw [min_eq_right (by nlinarith), max_eq_left (by nlinarith)] at hs'
            constructor
            · rw [le_div_iff_of_neg hw0]
              linarith [hs'.2]
            · rw [div_le_iff_of_neg hw0]
              linarith [hs'.1]
          · rw [min_eq_left (by nlinarith), max_eq_right (by nlinarith)] at hs'
            constructor
            · rw [le_div_iff₀ hw0]
              linarith [hs'.1]
            · rw [div_le_iff₀ hw0]
              linarith [hs'.2]
        have h3 := h1 _ hs 0 h0
        rw [mul_div_cancel₀ _ hw, add_sub_cancel, mul_zero] at h3
        rw [h3]
        exact (hmiss _ hs).2
    refine ⟨i'', a' + w' * a, w' * w, e' * e, mul_ne_zero hw' hw,
      by rw [abs_mul, he', he, one_mul], ?_, fun s hs t ht => ?_⟩
    · have h3 : w' * w * (e' * e) = w' * e' * (w * e) := by ring
      rw [h3]
      exact mul_pos hwe' hwe
    · have h3 := h2 _ (hmem s hs) (e * t)
        (abs_le.1 (by rw [abs_mul, he, one_mul]; exact abs_le.2 ht))
      rw [← h1 s hs t ht, ← h3]
      congr 2
      · ring
      · ring

/-- One smoothing at the first of two crossings in disjoint balls, and the two smoothings of the
result at the second crossing, with the skein relation between them. -/
private lemma exists_smoothing_pair (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (R : Type*) [CommRing R] (A : Rˣ) {L : FramedLink (𝓡 3) U} {n : ℕ}
    {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b) (hL : (L : Set U) = bandSet b)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ₁ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₁)
    (hφ₂ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₂)
    (hdisj : Disjoint (φ₁ '' standardBall) (φ₂ '' standardBall))
    (hover₁ : IsCrossStrip b φ₁ overStrip) (hunder₁ : IsCrossStrip b φ₁ underStrip)
    (hface₁ : FaceUp b φ₁)
    (hin₁ : (L : Set U) ∩ φ₁ '' standardBall = φ₁ '' (crossingTangle ∩ standardBall))
    (hover₂ : IsCrossStrip b φ₂ overStrip) (hunder₂ : IsCrossStrip b φ₂ underStrip)
    (hface₂ : FaceUp b φ₂)
    (hin₂ : (L : Set U) ∩ φ₂ '' standardBall = φ₂ '' (crossingTangle ∩ standardBall))
    {T : Set (EuclideanSpace ℝ (Fin 3))} (hT : T = zeroSmoothing ∨ T = inftySmoothing) :
    ∃ L' K₀ K₁ : FramedLink (𝓡 3) U,
      (L' : Set U) = ((L : Set U) \ φ₁ '' crossBox) ∪ φ₁ '' (T ∩ crossBox) ∧
      (K₀ : Set U) = ((L : Set U) \ (φ₁ '' crossBox ∪ φ₂ '' crossBox)) ∪ φ₁ '' (T ∩ crossBox) ∪
        φ₂ '' (zeroSmoothing ∩ crossBox) ∧
      (K₁ : Set U) = ((L : Set U) \ (φ₁ '' crossBox ∪ φ₂ '' crossBox)) ∪ φ₁ '' (T ∩ crossBox) ∪
        φ₂ '' (inftySmoothing ∩ crossBox) ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L' =
        (A : R) • SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₀ +
          ((A⁻¹ : Rˣ) : R) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A K₁ := by
  obtain ⟨C, hC⟩ := exists_arcs_of_smoothing hT
  obtain ⟨L', n', b', hb', hL', hset, -, -, hover', hunder', hface', hin'⟩ :=
    exists_smoothing_opens_of_disjoint U hb hL hφ₁ hdisj hover₁ hunder₁ hface₁ hin₁ hover₂
      hunder₂ hface₂ hin₂ hC
  obtain ⟨K₀, -, -, -, -, hK₀, -⟩ :=
    exists_smoothing_opens U hb' hL' hφ₂ hover' hunder' hface' hin' (Or.inl rfl)
  obtain ⟨K₁, -, -, -, -, hK₁, -⟩ :=
    exists_smoothing_opens U hb' hL' hφ₂ hover' hunder' hface' hin' (Or.inr rfl)
  have hset' : ∀ Y : Set U, ((L' : Set U) \ φ₂ '' crossBox) ∪ Y =
      ((L : Set U) \ (φ₁ '' crossBox ∪ φ₂ '' crossBox)) ∪ φ₁ '' (T ∩ crossBox) ∪ Y := by
    intro Y
    rw [hset]
    exact refill_refill hdisj _ _ _
  exact ⟨L', K₀, K₁, hset, hK₀.trans (hset' _), hK₁.trans (hset' _),
    SkeinModule.mk_eq_of_smoothings_opens U R A hb' hL' hφ₂ hover' hunder' hin' hK₀ hK₁⟩

/-- **The double smoothings at two crossings of a link of an open subset of `ℝ³`.**  Let the
framed link `L` of `U` be the standard crossing in each of two oriented coordinate balls with
disjoint images, the bands of the two crossings being lengthwise pieces of bands of `L` which
lie face up.  Then the four links obtained by smoothing both crossings exist, and
`[L] = A² [L₀₀] + [L₀∞] + [L∞₀] + A⁻² [L∞∞]`. -/
theorem exists_double_smoothings_opens (U : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 3)))
    (R : Type*) [CommRing R] (A : Rˣ) {L : FramedLink (𝓡 3) U} {n : ℕ}
    {b : Fin n → ℝ × ℝ → U} (hb : IsBandFamily (𝓡 3) b) (hL : (L : Set U) = bandSet b)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → U}
    (hφ₁ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₁)
    (hφ₂ : IsOrientedBall ((Manifold.Orientation.euclidean 3).restrictOpens U) φ₂)
    (hdisj : Disjoint (φ₁ '' standardBall) (φ₂ '' standardBall))
    (hover₁ : IsCrossStrip b φ₁ overStrip) (hunder₁ : IsCrossStrip b φ₁ underStrip)
    (hface₁ : FaceUp b φ₁)
    (hin₁ : (L : Set U) ∩ φ₁ '' standardBall = φ₁ '' (crossingTangle ∩ standardBall))
    (hover₂ : IsCrossStrip b φ₂ overStrip) (hunder₂ : IsCrossStrip b φ₂ underStrip)
    (hface₂ : FaceUp b φ₂)
    (hin₂ : (L : Set U) ∩ φ₂ '' standardBall = φ₂ '' (crossingTangle ∩ standardBall)) :
    ∃ K : Fin 2 → Fin 2 → FramedLink (𝓡 3) U,
      (∀ i j, (K i j : Set U) = ((L : Set U) \ (φ₁ '' crossBox ∪ φ₂ '' crossBox)) ∪
        φ₁ '' (![zeroSmoothing, inftySmoothing] i ∩ crossBox) ∪
        φ₂ '' (![zeroSmoothing, inftySmoothing] j ∩ crossBox)) ∧
      SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A L =
        ((A : R) * (A : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 0 0) +
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 0 1) +
          SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 1 0) +
          (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) •
            SkeinModule.mk ((Manifold.Orientation.euclidean 3).restrictOpens U) R A (K 1 1) := by
  obtain ⟨L₀, K₀₀, K₀₁, h0, h00, h01, r0⟩ := exists_smoothing_pair U R A hb hL hφ₁ hφ₂ hdisj
    hover₁ hunder₁ hface₁ hin₁ hover₂ hunder₂ hface₂ hin₂ (T := zeroSmoothing) (Or.inl rfl)
  obtain ⟨L₁, K₁₀, K₁₁, h1, h10, h11, r1⟩ := exists_smoothing_pair U R A hb hL hφ₁ hφ₂ hdisj
    hover₁ hunder₁ hface₁ hin₁ hover₂ hunder₂ hface₂ hin₂ (T := inftySmoothing) (Or.inr rfl)
  have r := SkeinModule.mk_eq_of_smoothings_opens U R A hb hL hφ₁ hover₁ hunder₁ hin₁ h0 h1
  have hA : (A : R) * ((A⁻¹ : Rˣ) : R) = 1 := by
    rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
  have hA' : ((A⁻¹ : Rˣ) : R) * (A : R) = 1 := by
    rw [← Units.val_mul, inv_mul_cancel, Units.val_one]
  refine ⟨![![K₀₀, K₀₁], ![K₁₀, K₁₁]], fun i j => ?_, ?_⟩
  · fin_cases i <;> fin_cases j
    · exact h00
    · exact h01
    · exact h10
    · exact h11
  · change SkeinModule.mk _ R A L = ((A : R) * (A : R)) • SkeinModule.mk _ R A K₀₀ +
      SkeinModule.mk _ R A K₀₁ + SkeinModule.mk _ R A K₁₀ +
        (((A⁻¹ : Rˣ) : R) * ((A⁻¹ : Rˣ) : R)) • SkeinModule.mk _ R A K₁₁
    rw [r, r0, r1, smul_add, smul_add, smul_smul, smul_smul, smul_smul, smul_smul, hA, hA',
      one_smul, one_smul]
    abel

end Skein
