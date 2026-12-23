import Mathlib.Analysis.Complex.Circle
import Mathlib.Topology.UnitInterval
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Sliding the core of a collar

A collar of a circle in a Hausdorff space `X` is a map `c : Circle × ℝ → X` that is continuous
and injective on `Circle × [-1, 1]` and maps `Circle × (-1, 1)` onto an open set. Such a collar
carries an isotopy of `X`, the identity off the collar, that moves the core `c (z, 0)` to the
level `s / 2` at the time `s`: on the collar it is the push `y ↦ y + s / 2 * (1 - |y|)` of the
fibres, which fixes the two ends of the interval `[-1, 1]`.

The argument is point-set topology: the collar is the image of a compact space, hence closed,
and a map of its image is continuous as soon as its composition with `c` is; the push is then
pasted with the identity on the closed complement of the open collar. It is carried out for
maps of `T × [-1, 1]`, `T` compact, that may collapse whole fibres `{t} × [-1, 1]` to points, so
that it also applies to the collars of arcs that are pinched at their two ends.

## Main statements

* `MarkedSurface.exists_continuous_push`: a continuous family of maps of `[-1, 1]` that fix the
  end points induces a continuous family of maps of the space through a collar.
* `MarkedSurface.exists_isotopy_of_collar`: a collar, possibly with collapsed fibres, carries an
  isotopy that slides its core.
* `MarkedSurface.exists_isotopy_of_collar_circle`: the isotopy of a collar of a circle.
-/

namespace MarkedSurface

variable {X : Type*} [TopologicalSpace X] [T2Space X] {T : Type*} [TopologicalSpace T]
  [CompactSpace T] {P : Type*} [TopologicalSpace P] [CompactSpace P] [T2Space P]

/-- **A continuous push along the fibres of a collar.** Let `c` be a continuous map from the
product of a compact space `T` and the interval `[-1, 1]` to a Hausdorff space, injective except
that it may collapse whole fibres `{t} × [-1, 1]` to points, and let `U` be an open set inside
its image whose complement in the image consists of points of the two ends `T × {-1}`,
`T × {1}` and of collapsed fibres. A continuous family `g s` of maps of `[-1, 1]` to itself that
fix the two end points induces a continuous family of maps of the space: `c (t, y)` goes to
`c (t, g (s, y))`, and the points off the image stay. -/
theorem exists_continuous_push {c : T × ℝ → X}
    (hc : ContinuousOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hfib : ∀ t y t' y', y ∈ Set.Icc (-1 : ℝ) 1 → y' ∈ Set.Icc (-1 : ℝ) 1 →
      c (t, y) = c (t', y') → (t = t' ∧ y = y') ∨
        ((∀ w ∈ Set.Icc (-1 : ℝ) 1, c (t, w) = c (t, y)) ∧
          ∀ w ∈ Set.Icc (-1 : ℝ) 1, c (t', w) = c (t', y')))
    {U : Set X} (hU : IsOpen U) (hUc : U ⊆ c '' (Set.univ ×ˢ Set.Icc (-1) 1))
    (hbd : ∀ t, ∀ y ∈ Set.Icc (-1 : ℝ) 1, c (t, y) ∉ U →
      y = -1 ∨ y = 1 ∨ ∀ w ∈ Set.Icc (-1 : ℝ) 1, c (t, w) = c (t, y))
    {g : P × ℝ → ℝ} (hg : ContinuousOn g (Set.univ ×ˢ Set.Icc (-1) 1))
    (hgI : ∀ s, ∀ y ∈ Set.Icc (-1 : ℝ) 1, g (s, y) ∈ Set.Icc (-1 : ℝ) 1)
    (hg0 : ∀ s, g (s, -1) = -1) (hg1 : ∀ s, g (s, 1) = 1) :
    ∃ F : P × X → X, Continuous F ∧
      (∀ s t, ∀ y ∈ Set.Icc (-1 : ℝ) 1, F (s, c (t, y)) = c (t, g (s, y))) ∧
      ∀ s, ∀ x ∉ c '' (Set.univ ×ˢ Set.Icc (-1) 1), F (s, x) = x := by
  classical
  let F : P × X → X := fun p =>
    if h : ∃ q : T × ℝ, q.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c q = p.2 then
      c ((Classical.choose h).1, g (p.1, (Classical.choose h).2)) else p.2
  have hF1 : ∀ s t, ∀ y ∈ Set.Icc (-1 : ℝ) 1, F (s, c (t, y)) = c (t, g (s, y)) := by
    intro s t y hy
    have h : ∃ q : T × ℝ, q.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c q = c (t, y) := ⟨(t, y), hy, rfl⟩
    have hFs : F (s, c (t, y)) = c ((Classical.choose h).1, g (s, (Classical.choose h).2)) :=
      dif_pos h
    have hspec := Classical.choose_spec h
    rw [hFs]
    generalize Classical.choose h = q at hspec ⊢
    obtain ⟨t₀, y₀⟩ := q
    obtain ⟨hq2, hq⟩ := hspec
    rcases hfib t₀ y₀ t y hq2 hy hq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · show c (t₀, g (s, y₀)) = c (t, g (s, y))
      rw [h1 _ (hgI s _ hq2), h2 _ (hgI s _ hy)]
      exact hq
  have hF2 : ∀ s, ∀ x ∉ c '' (Set.univ ×ˢ Set.Icc (-1) 1), F (s, x) = x := by
    intro s x hx
    have h : ¬ ∃ q : T × ℝ, q.2 ∈ Set.Icc (-1 : ℝ) 1 ∧ c q = x := by
      rintro ⟨q, hq2, hq⟩
      exact hx ⟨q, ⟨Set.mem_univ _, hq2⟩, hq⟩
    exact dif_neg h
  refine ⟨F, ?_, hF1, hF2⟩
  have hZ : IsCompact ((Set.univ : Set P) ×ˢ ((Set.univ : Set T) ×ˢ Set.Icc (-1 : ℝ) 1)) :=
    isCompact_univ.prod (isCompact_univ.prod isCompact_Icc)
  have hKc : IsCompact (c '' (Set.univ ×ˢ Set.Icc (-1) 1)) :=
    (isCompact_univ.prod isCompact_Icc).image_of_continuousOn hc
  -- off `U` the push is the identity
  have hFB : ∀ p : P × X, p.2 ∉ U → F p = p.2 := by
    rintro ⟨s, x⟩ hx
    by_cases hxK : x ∈ c '' (Set.univ ×ˢ Set.Icc (-1) 1)
    · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hxK
      rw [hF1 s t y hy]
      rcases hbd t y hy hx with h | h | h
      · rw [h, hg0]
      · rw [h, hg1]
      · exact h _ (hgI s y hy)
    · exact hF2 s x hxK
  have hcontB : ContinuousOn F {p : P × X | p.2 ∉ U} :=
    continuous_snd.continuousOn.congr fun p hp => hFB p hp
  have hclB : IsClosed {p : P × X | p.2 ∉ U} := (hU.preimage continuous_snd).isClosed_compl
  have hclA : IsClosed {p : P × X | p.2 ∈ c '' (Set.univ ×ˢ Set.Icc (-1) 1)} :=
    hKc.isClosed.preimage continuous_snd
  -- on the image of the collar the push is continuous, the collar being a quotient of a compact
  -- space
  have hG : ContinuousOn (fun z : P × T × ℝ => c (z.2.1, g (z.1, z.2.2)))
      (Set.univ ×ˢ (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)) := by
    refine hc.comp ?_ ?_
    · refine (continuous_fst.comp continuous_snd).continuousOn.prodMk ?_
      refine hg.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn ?_
      rintro ⟨s, t, y⟩ ⟨-, -, hy⟩
      exact ⟨Set.mem_univ _, hy⟩
    · rintro ⟨s, t, y⟩ ⟨-, -, hy⟩
      exact ⟨Set.mem_univ _, hgI s y hy⟩
  have hπ : ContinuousOn (fun z : P × T × ℝ => (z.1, c z.2))
      (Set.univ ×ˢ (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)) := by
    refine continuous_fst.continuousOn.prodMk (hc.comp continuous_snd.continuousOn ?_)
    rintro ⟨s, t, y⟩ ⟨-, -, hy⟩
    exact ⟨Set.mem_univ _, hy⟩
  have hcontA : ContinuousOn F {p : P × X | p.2 ∈ c '' (Set.univ ×ˢ Set.Icc (-1) 1)} := by
    rw [continuousOn_iff_isClosed]
    intro C hC
    refine ⟨(fun z : P × T × ℝ => (z.1, c z.2)) ''
      ((Set.univ ×ˢ (Set.univ ×ˢ Set.Icc (-1 : ℝ) 1)) ∩
        (fun z : P × T × ℝ => c (z.2.1, g (z.1, z.2.2))) ⁻¹' C), ?_, ?_⟩
    · have hD := hG.preimage_isClosed_of_isClosed
        (isClosed_univ.prod (isClosed_univ.prod isClosed_Icc)) hC
      exact ((hZ.of_isClosed_subset hD Set.inter_subset_left).image_of_continuousOn
        (hπ.mono Set.inter_subset_left)).isClosed
    · ext ⟨s, x⟩
      constructor
      · rintro ⟨hFC, hxK⟩
        obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hxK
        refine ⟨⟨(s, t, y), ⟨⟨Set.mem_univ _, Set.mem_univ _, hy⟩, ?_⟩, rfl⟩,
          ⟨(t, y), ⟨Set.mem_univ _, hy⟩, rfl⟩⟩
        show c (t, g (s, y)) ∈ C
        rw [← hF1 s t y hy]
        exact hFC
      · rintro ⟨⟨⟨s', t, y⟩, ⟨⟨-, -, hy⟩, hGC⟩, heq⟩, hxK⟩
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        refine ⟨?_, hxK⟩
        show F (s', c (t, y)) ∈ C
        rw [hF1 s' t y hy]
        exact hGC
  have hcov : {p : P × X | p.2 ∈ c '' (Set.univ ×ˢ Set.Icc (-1) 1)} ∪ {p : P × X | p.2 ∉ U} =
      Set.univ := by
    refine Set.eq_univ_of_forall fun p => ?_
    by_cases h : p.2 ∈ c '' (Set.univ ×ˢ Set.Icc (-1) 1)
    · exact Or.inl h
    · exact Or.inr fun hU' => h (hUc hU')
  rw [← continuousOn_univ, ← hcov]
  exact hcontA.union_of_isClosed hcontB hclA hclB

/-! ### The push of the interval `[-1, 1]` -/

/-- The push `y ↦ y + s / 2 * (1 - |y|)`, for `s` in `[0, 1]`, maps the interval `[-1, 1]` into
itself. -/
theorem add_half_mul_one_sub_abs_mem_Icc {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {y : ℝ}
    (hy : y ∈ Set.Icc (-1 : ℝ) 1) : y + s / 2 * (1 - |y|) ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hy0, hy1⟩ := hy
  have h1 : 0 ≤ 1 - |y| := sub_nonneg.2 (abs_le.2 ⟨hy0, hy1⟩)
  have h2 : 0 ≤ s / 2 * (1 - |y|) := mul_nonneg (by linarith) h1
  have h3 : s / 2 * (1 - |y|) ≤ 1 * (1 - |y|) := mul_le_mul_of_nonneg_right (by linarith) h1
  constructor
  · linarith
  · linarith [le_abs_self y]

private theorem pull_eq_of_nonneg {s w : ℝ} (h : 0 ≤ w - s / 2) :
    max (w - s / 2) 0 / (1 - s / 2) + min (w - s / 2) 0 / (1 + s / 2) =
      (w - s / 2) / (1 - s / 2) := by
  rw [max_eq_left h, min_eq_right h, zero_div, add_zero]

private theorem pull_eq_of_nonpos {s w : ℝ} (h : w - s / 2 ≤ 0) :
    max (w - s / 2) 0 / (1 - s / 2) + min (w - s / 2) 0 / (1 + s / 2) =
      (w - s / 2) / (1 + s / 2) := by
  rw [max_eq_right h, min_eq_left h, zero_div, zero_add]

private theorem pull_mem {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) {w : ℝ}
    (hw : w ∈ Set.Icc (-1 : ℝ) 1) :
    max (w - s / 2) 0 / (1 - s / 2) + min (w - s / 2) 0 / (1 + s / 2) ∈ Set.Icc (-1 : ℝ) 1 := by
  obtain ⟨hs0, hs1⟩ := hs
  obtain ⟨hw0, hw1⟩ := hw
  have hd1 : 0 < 1 - s / 2 := by linarith
  have hd2 : 0 < 1 + s / 2 := by linarith
  rcases le_total 0 (w - s / 2) with h | h
  · rw [pull_eq_of_nonneg h]
    exact ⟨by linarith [div_nonneg h hd1.le], by rw [div_le_one hd1]; linarith⟩
  · rw [pull_eq_of_nonpos h]
    exact ⟨by rw [le_div_iff₀ hd2]; linarith, by linarith [div_nonpos_of_nonpos_of_nonneg h hd2.le]⟩

private theorem pull_push {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (y : ℝ) :
    max (y + s / 2 * (1 - |y|) - s / 2) 0 / (1 - s / 2) +
      min (y + s / 2 * (1 - |y|) - s / 2) 0 / (1 + s / 2) = y := by
  obtain ⟨hs0, hs1⟩ := hs
  have hd1 : 0 < 1 - s / 2 := by linarith
  have hd2 : 0 < 1 + s / 2 := by linarith
  rcases le_total 0 y with h | h
  · have h1 : y + s / 2 * (1 - |y|) - s / 2 = y * (1 - s / 2) := by
      rw [abs_of_nonneg h]
      ring
    rw [pull_eq_of_nonneg (by rw [h1]; exact mul_nonneg h hd1.le), h1,
      mul_div_cancel_right₀ _ hd1.ne']
  · have h1 : y + s / 2 * (1 - |y|) - s / 2 = y * (1 + s / 2) := by
      rw [abs_of_nonpos h]
      ring
    rw [pull_eq_of_nonpos (by rw [h1]; exact mul_nonpos_of_nonpos_of_nonneg h hd2.le), h1,
      mul_div_cancel_right₀ _ hd2.ne']

private theorem push_pull {s : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (w : ℝ) :
    (max (w - s / 2) 0 / (1 - s / 2) + min (w - s / 2) 0 / (1 + s / 2)) +
      s / 2 * (1 - |max (w - s / 2) 0 / (1 - s / 2) + min (w - s / 2) 0 / (1 + s / 2)|) = w := by
  obtain ⟨hs0, hs1⟩ := hs
  have hd1 : 0 < 1 - s / 2 := by linarith
  have hd2 : 0 < 1 + s / 2 := by linarith
  rcases le_total 0 (w - s / 2) with h | h
  · rw [pull_eq_of_nonneg h, abs_of_nonneg (div_nonneg h hd1.le)]
    linear_combination div_mul_cancel₀ (w - s / 2) hd1.ne'
  · rw [pull_eq_of_nonpos h, abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg h hd2.le)]
    linear_combination div_mul_cancel₀ (w - s / 2) hd2.ne'

/-! ### The isotopy of a collar -/

/-- **A collar carries an isotopy that slides its core.** Let `c` be a continuous map from the
product of a compact space `T` and the interval `[-1, 1]` to a Hausdorff space, injective except
that it may collapse whole fibres `{t} × [-1, 1]` to points, and let `U` be an open set inside
its image whose complement in the image consists of points of the two ends `T × {-1}`,
`T × {1}` and of collapsed fibres. Then there is an isotopy of the space, the identity at the
time `0` and off the image of `c`, that moves `c (t, y)` to `c (t, y + s / 2 * (1 - |y|))` at
the time `s`; in particular it moves the core `c (t, 0)` to the level `s / 2`. -/
theorem exists_isotopy_of_collar {c : T × ℝ → X}
    (hc : ContinuousOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hfib : ∀ t y t' y', y ∈ Set.Icc (-1 : ℝ) 1 → y' ∈ Set.Icc (-1 : ℝ) 1 →
      c (t, y) = c (t', y') → (t = t' ∧ y = y') ∨
        ((∀ w ∈ Set.Icc (-1 : ℝ) 1, c (t, w) = c (t, y)) ∧
          ∀ w ∈ Set.Icc (-1 : ℝ) 1, c (t', w) = c (t', y')))
    {U : Set X} (hU : IsOpen U) (hUc : U ⊆ c '' (Set.univ ×ˢ Set.Icc (-1) 1))
    (hbd : ∀ t, ∀ y ∈ Set.Icc (-1 : ℝ) 1, c (t, y) ∉ U →
      y = -1 ∨ y = 1 ∨ ∀ w ∈ Set.Icc (-1 : ℝ) 1, c (t, w) = c (t, y)) :
    ∃ Φ : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => Φ x.1 x.2) ∧
      Φ 0 = Homeomorph.refl X ∧
      (∀ s, ∀ x ∉ c '' (Set.univ ×ˢ Set.Icc (-1) 1), Φ s x = x) ∧
      ∀ (s : unitInterval) (t : T), ∀ y ∈ Set.Icc (-1 : ℝ) 1,
        Φ s (c (t, y)) = c (t, y + (s : ℝ) / 2 * (1 - |y|)) := by
  obtain ⟨F, hFc, hF1, hF2⟩ := exists_continuous_push hc hfib hU hUc hbd (P := unitInterval)
    (g := fun p => p.2 + (p.1 : ℝ) / 2 * (1 - |p.2|)) (by fun_prop)
    (fun s y hy => add_half_mul_one_sub_abs_mem_Icc s.2 hy) (fun s => by norm_num)
    (fun s => by norm_num)
  obtain ⟨F', hF'c, hF'1, hF'2⟩ := exists_continuous_push hc hfib hU hUc hbd (P := unitInterval)
    (g := fun p => max (p.2 - (p.1 : ℝ) / 2) 0 / (1 - (p.1 : ℝ) / 2) +
      min (p.2 - (p.1 : ℝ) / 2) 0 / (1 + (p.1 : ℝ) / 2))
    (Continuous.continuousOn (by
      refine Continuous.add (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
        (Continuous.div (by fun_prop) (by fun_prop) fun p => ?_)
      · have := p.1.2.2
        exact ne_of_gt (by linarith)
      · have := p.1.2.1
        exact ne_of_gt (by linarith)))
    (fun s y hy => pull_mem s.2 hy)
    (fun s => by
      have h := s.2.1
      rw [pull_eq_of_nonpos (by linarith), div_eq_iff (by linarith)]
      ring)
    (fun s => by
      have h := s.2.2
      rw [pull_eq_of_nonneg (by linarith), div_eq_iff (by linarith)]
      ring)
  have hleft : ∀ s x, F' (s, F (s, x)) = x := by
    intro s x
    by_cases hx : x ∈ c '' (Set.univ ×ˢ Set.Icc (-1) 1)
    · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hx
      rw [hF1 s t y hy, hF'1 s t _ (add_half_mul_one_sub_abs_mem_Icc s.2 hy), pull_push s.2 y]
    · rw [hF2 s x hx, hF'2 s x hx]
  have hright : ∀ s x, F (s, F' (s, x)) = x := by
    intro s x
    by_cases hx : x ∈ c '' (Set.univ ×ˢ Set.Icc (-1) 1)
    · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hx
      rw [hF'1 s t y hy, hF1 s t _ (pull_mem s.2 hy), push_pull s.2 y]
    · rw [hF'2 s x hx, hF2 s x hx]
  refine ⟨fun s =>
    { toFun := fun x => F (s, x)
      invFun := fun x => F' (s, x)
      left_inv := hleft s
      right_inv := hright s
      continuous_toFun := hFc.comp (continuous_const.prodMk continuous_id)
      continuous_invFun := hF'c.comp (continuous_const.prodMk continuous_id) },
    hFc, ?_, fun s x hx => hF2 s x hx, fun s t y hy => hF1 s t y hy⟩
  refine Homeomorph.ext fun x => ?_
  show F (0, x) = x
  by_cases hx : x ∈ c '' (Set.univ ×ˢ Set.Icc (-1) 1)
  · obtain ⟨⟨t, y⟩, ⟨-, hy⟩, rfl⟩ := hx
    rw [hF1 0 t y hy]
    simp
  · exact hF2 0 x hx

/-- A collar of a circle carries an isotopy, the identity off the collar, that
moves the core to the level `s / 2`. -/
theorem exists_isotopy_of_collar_circle {c : Circle × ℝ → X}
    (hc : ContinuousOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hinj : Set.InjOn c (Set.univ ×ˢ Set.Icc (-1) 1))
    (hopen : IsOpen (c '' (Set.univ ×ˢ Set.Ioo (-1) 1))) :
    ∃ Φ : unitInterval → X ≃ₜ X, Continuous (fun x : unitInterval × X => Φ x.1 x.2) ∧
      Φ 0 = Homeomorph.refl X ∧
      (∀ s, ∀ x ∉ c '' (Set.univ ×ˢ Set.Icc (-1) 1), Φ s x = x) ∧
      ∀ (s : unitInterval) (z : Circle), Φ s (c (z, 0)) = c (z, (s : ℝ) / 2) := by
  obtain ⟨Φ, hΦ, h0, hoff, hon⟩ := exists_isotopy_of_collar hc
    (fun t y t' y' hy hy' h => Or.inl
      (Prod.mk.inj (hinj ⟨Set.mem_univ _, hy⟩ ⟨Set.mem_univ _, hy'⟩ h)))
    hopen (Set.image_mono (Set.prod_mono le_rfl Set.Ioo_subset_Icc_self))
    (fun t y hy hnot => by
      rcases eq_or_lt_of_le hy.1 with h | h
      · exact Or.inl h.symm
      · rcases eq_or_lt_of_le hy.2 with h' | h'
        · exact Or.inr (Or.inl h')
        · exact absurd ⟨(t, y), ⟨Set.mem_univ _, h, h'⟩, rfl⟩ hnot)
  refine ⟨Φ, hΦ, h0, hoff, fun s z => ?_⟩
  rw [hon s z 0 ⟨by norm_num, by norm_num⟩]
  simp

end MarkedSurface
