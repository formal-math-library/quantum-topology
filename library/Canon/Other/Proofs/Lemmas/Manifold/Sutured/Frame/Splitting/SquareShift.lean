import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Homeomorph.Defs
import Mathlib.Topology.OpenPartialHomeomorph.Continuity

/-!
# A set moved along vertical lines in boxes

Two sets agree off disjoint chart boxes and in each box consist of what lies over two graphs with
values in `[0, 1]`, equal at the sides of the box. Stretching the vertical lines below height two
carries one onto the other, and one graph onto the other, by moves over the lower graph.

## Main results

* `Canon.exists_homeomorph_lineShift`
-/

noncomputable section

open Set Filter Function Topology

namespace Canon

/-- The line above `a` stretched onto that above `b`, fixed from height two on. -/
private def lineShift (a b v : ℝ) : ℝ := v + max 0 ((2 - v) / (2 - a)) * (b - a)

private theorem lineShift_spec {a b v : ℝ} (ha : a ≤ 1) (hb : b ≤ 1) (hv : a ≤ v) :
    b ≤ lineShift a b v ∧ (v ≤ 2 → lineShift a b v ≤ 2) ∧ (2 ≤ v → lineShift a b v = v) ∧
      lineShift b a (lineShift a b v) = v := by
  have h2a : 0 < 2 - a := by linarith
  have h2b : 0 < 2 - b := by linarith
  rcases le_total v 2 with h | h
  · have hw : lineShift a b v = 2 - (2 - v) * (2 - b) / (2 - a) := by
      rw [lineShift, max_eq_right (div_nonneg (sub_nonneg.2 h) h2a.le)]
      field_simp
      ring
    have hle : lineShift a b v ≤ 2 := by
      rw [hw]
      linarith [div_nonneg (mul_nonneg (sub_nonneg.2 h) h2b.le) h2a.le]
    refine ⟨?_, fun _ => hle, fun h' => ?_, ?_⟩
    · rw [hw]
      have : (2 - v) * (2 - b) / (2 - a) ≤ 2 - b := by
        rw [div_le_iff₀ h2a]
        nlinarith
      linarith
    · simp [lineShift, le_antisymm h h']
    · rw [lineShift, max_eq_right (div_nonneg (sub_nonneg.2 hle) h2b.le), hw]
      field_simp
      ring
  · have hw : lineShift a b v = v := by
      rw [lineShift, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h2a.le), zero_mul,
        add_zero]
    refine ⟨by rw [hw]; linarith, fun h' => by rw [hw]; linarith, fun _ => hw, ?_⟩
    rw [hw, lineShift, max_eq_left (div_nonpos_of_nonpos_of_nonneg (by linarith) h2b.le), zero_mul,
      add_zero]

/-- The vertical line of a point moved by the fraction `s` of the stretch. -/
private def boxShift (a b : ℝ × ℝ → ℝ) (s : ℝ) (p : ℂ × ℝ) : ℂ × ℝ :=
  (p.1 + (s * (lineShift (a (p.1.re, p.2)) (b (p.1.re, p.2)) p.1.im - p.1.im) : ℝ) • Complex.I, p.2)

private theorem continuous_boxShift {a b : ℝ × ℝ → ℝ} (ha : Continuous a) (hb : Continuous b)
    (ha1 : ∀ z, a z ≤ 1) : Continuous fun q : ℝ × (ℂ × ℝ) => boxShift a b q.1 q.2 := by
  have hne : ∀ q : ℝ × (ℂ × ℝ), 2 - a (q.2.1.re, q.2.2) ≠ 0 := fun q => by
    linarith [ha1 (q.2.1.re, q.2.2)]
  unfold boxShift lineShift
  fun_prop (disch := assumption)

section

variable {X ι : Type*} [TopologicalSpace X]
  {e : ι → OpenPartialHomeomorph (ℂ × ℝ) X} {a b : ι → ℝ × ℝ → ℝ} {A B : Set X}

/-- The stretch of the lines in every box. -/
private def chartShift (e : ι → OpenPartialHomeomorph (ℂ × ℝ) X) (a b : ι → ℝ × ℝ → ℝ) (s : ℝ)
    (x : X) : X :=
  open Classical in
  if h : ∃ j, x ∈ (e j).target then e h.choose (boxShift (a h.choose) (b h.choose) s
    ((e h.choose).symm x)) else x

variable (hd : ∀ {j k x}, x ∈ (e j).target → x ∈ (e k).target → j = k)
  (hbox : ∀ j, {p : ℂ × ℝ | |p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧ |p.2| ≤ 1} ⊆ (e j).source)
  (ha : ∀ j, Continuous (a j)) (hb : ∀ j, Continuous (b j))
  (ha1 : ∀ j z, a j z ∈ Icc (0 : ℝ) 1) (hb1 : ∀ j z, b j z ∈ Icc (0 : ℝ) 1)
  (hab : ∀ j z, 1 ≤ |z.1| ∨ 1 ≤ |z.2| → a j z = b j z)
  (hA : ∀ j, ∀ p ∈ (e j).source, e j p ∈ A ↔ a j (p.1.re, p.2) ≤ p.1.im)

include ha1 hb1 hab in
private theorem boxShift_cases {j : ι} {p : ℂ × ℝ} (hp : a j (p.1.re, p.2) ≤ p.1.im) {s : ℝ}
    (hs : s ∈ Icc (0 : ℝ) 1) : boxShift (a j) (b j) s p = p ∨
      (|p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧ |p.2| ≤ 1) ∧
        (|(boxShift (a j) (b j) s p).1.re| ≤ 1 ∧ (boxShift (a j) (b j) s p).1.im ∈ Icc 0 2 ∧
          |(boxShift (a j) (b j) s p).2| ≤ 1) := by
  set z : ℝ × ℝ := (p.1.re, p.2)
  by_cases hz : 1 ≤ |p.1.re| ∨ 1 ≤ |p.2|
  · exact .inl (by simp [boxShift, lineShift, ← hab j z hz, z])
  push Not at hz
  obtain ⟨hsb, hs2, hsfix, -⟩ := lineShift_spec (ha1 j z).2 (hb1 j z).2 hp
  rcases le_total 2 p.1.im with h2 | h2
  · exact .inl (by simp [boxShift, z, hsfix h2])
  have hv : 0 ≤ p.1.im := (ha1 j z).1.trans hp
  refine .inr ⟨⟨hz.1.le, ⟨hv, h2⟩, hz.2.le⟩, by simpa [boxShift] using hz.1.le, ?_,
    by simpa [boxShift] using hz.2.le⟩
  simp only [boxShift, Complex.add_im, Complex.smul_im, Complex.I_im, smul_eq_mul, mul_one]
  have := (hb1 j z).1
  constructor <;> nlinarith [hs.1, hs.2, hs2 h2]

include hd in
private theorem chartShift_apply (s : ℝ) {j : ι} {x : X} (hx : x ∈ (e j).target) :
    chartShift e a b s x = e j (boxShift (a j) (b j) s ((e j).symm x)) := by
  have h : ∃ k, x ∈ (e k).target := ⟨j, hx⟩
  rw [chartShift, dif_pos h, hd h.choose_spec hx]

include hd hbox ha hb ha1 hb1 hab hA in
private theorem continuousOn_chartShift [T2Space X] [Finite ι] :
    ContinuousOn (fun q : ℝ × X => chartShift e a b q.1 q.2) (Icc (0 : ℝ) 1 ×ˢ A) := by
  rintro ⟨s, x⟩ ⟨hs, hx⟩
  by_cases hex : ∃ j, x ∈ (e j).target
  · obtain ⟨j, hj⟩ := hex
    have hev : ∀ᶠ q in 𝓝 (s, x), q.2 ∈ (e j).target :=
      (continuous_snd.tendsto (s, x)).eventually_mem ((e j).open_target.mem_nhds hj)
    set p := (e j).symm x
    have hp : p ∈ (e j).source := (e j).map_target hj
    have hle : a j (p.1.re, p.2) ≤ p.1.im :=
      (hA j p hp).1 ((e j).right_inv hj ▸ hx)
    have hsrc : boxShift (a j) (b j) s p ∈ (e j).source := by
      rcases boxShift_cases ha1 hb1 hab hle hs with h | h
      exacts [h.symm ▸ hp, hbox j h.2]
    refine ContinuousAt.continuousWithinAt (ContinuousAt.congr_of_eventuallyEq ?_
      (hev.mono fun q hq => chartShift_apply hd q.1 hq))
    exact ContinuousAt.comp (g := e j) ((e j).continuousAt hsrc)
      ((continuous_boxShift (ha j) (hb j) fun z => (ha1 j z).2).continuousAt.comp
        (continuousAt_fst.prodMk (ContinuousAt.comp (g := (e j).symm) (f := fun q : ℝ × X => q.2)
          ((e j).continuousAt_symm hj) continuousAt_snd)))
  · push Not at hex
    have hclosed : ∀ j, IsClosed (e j '' {p : ℂ × ℝ | |p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧
        |p.2| ≤ 1}) := fun j => by
      refine (IsCompact.image_of_continuousOn ?_ ((e j).continuousOn.mono (hbox j))).isClosed
      convert (isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)).image
        (f := fun r : ℝ × ℝ × ℝ => ((r.1 : ℂ) + (r.2.1 : ℂ) * Complex.I, r.2.2))
        (s := Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 2 ×ˢ Icc (-1 : ℝ) 1) (by fun_prop) using 1
      refine Subset.antisymm (fun p ⟨h1, h2, h3⟩ => ⟨(p.1.re, p.1.im, p.2),
        ⟨abs_le.1 h1, h2, abs_le.1 h3⟩, Prod.ext (Complex.re_add_im p.1) rfl⟩) ?_
      rintro _ ⟨⟨u, v, t⟩, ⟨hu, hv, ht⟩, rfl⟩
      exact ⟨by simpa using abs_le.2 hu, by simpa using hv, abs_le.2 ht⟩
    have hev : ∀ᶠ q in 𝓝[Icc (0 : ℝ) 1 ×ˢ A] (s, x), chartShift e a b q.1 q.2 = q.2 := by
      have hmem : ∀ᶠ y in 𝓝 x, ∀ j, y ∉ e j '' {p : ℂ × ℝ | |p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧
          |p.2| ≤ 1} := eventually_all.2 fun j => (hclosed j).isOpen_compl.mem_nhds
        fun ⟨p, hp, (hpx : e j p = x)⟩ => hex j (hpx ▸ (e j).map_source (hbox j hp))
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds ((continuous_snd.tendsto (s, x)).eventually hmem)] with q hq hqn
      by_cases h : ∃ j, q.2 ∈ (e j).target
      · obtain ⟨j, hj⟩ := h
        rw [chartShift_apply hd _ hj]
        have hp := (e j).map_target hj
        rcases boxShift_cases ha1 hb1 hab
          ((hA j _ hp).1 (by rw [(e j).right_inv hj]; exact hq.2)) hq.1 with h' | h'
        · rw [h', (e j).right_inv hj]
        · exact (hqn j ⟨_, h'.1, (e j).right_inv hj⟩).elim
      · exact dif_neg h
    refine continuousWithinAt_snd.congr_of_eventuallyEq hev ?_
    exact dif_neg (by push Not; exact hex)

include hd hbox ha1 hb1 hab hA in
private theorem chartShift_one (hB : ∀ j, ∀ p ∈ (e j).source,
      e j p ∈ B ↔ b j (p.1.re, p.2) ≤ p.1.im)
    (hout : ∀ x, (∀ j, x ∉ (e j).target) → (x ∈ A ↔ x ∈ B)) {x : X} (hx : x ∈ A) :
    chartShift e a b 1 x ∈ B ∧ chartShift e b a 1 (chartShift e a b 1 x) = x ∧
      ∀ j, ∀ p ∈ (e j).source, e j p = x → p.1.im = a j (p.1.re, p.2) →
        ∃ q ∈ (e j).source, e j q = chartShift e a b 1 x ∧ q.1.im = b j (q.1.re, q.2) := by
  by_cases hex : ∃ j, x ∈ (e j).target
  swap
  · push Not at hex
    rw [chartShift, dif_neg (by push Not; exact hex)]
    exact ⟨(hout x hex).1 hx, dif_neg (by push Not; exact hex),
      fun j p hp hpx => (hex j (hpx ▸ (e j).map_source hp)).elim⟩
  obtain ⟨j, hj⟩ := hex
  set p := (e j).symm x
  have hp : p ∈ (e j).source := (e j).map_target hj
  have hle : a j (p.1.re, p.2) ≤ p.1.im := (hA j p hp).1 ((e j).right_inv hj ▸ hx)
  obtain ⟨hsb, -, -, hinv⟩ := lineShift_spec (ha1 j (p.1.re, p.2)).2 (hb1 j (p.1.re, p.2)).2 hle
  rw [chartShift_apply hd 1 hj]
  set q := boxShift (a j) (b j) 1 p
  have hq : q ∈ (e j).source := by
    rcases boxShift_cases ha1 hb1 hab hle (right_mem_Icc.2 zero_le_one) with h | h
    exacts [(show q = p from h) ▸ hp, hbox j h.2]
  have hre : q.1.re = p.1.re ∧ q.2 = p.2 ∧
      q.1.im = lineShift (a j (p.1.re, p.2)) (b j (p.1.re, p.2)) p.1.im := by
    simp [q, boxShift]
  refine ⟨(hB j q hq).2 (by rw [hre.1, hre.2.1, hre.2.2]; exact hsb), ?_,
    fun k p' hp' hpx heq => ?_⟩
  · rw [chartShift_apply hd 1 ((e j).map_source hq), (e j).left_inv hq]
    conv_rhs => rw [← (e j).right_inv hj]
    refine congrArg (e j) (Prod.ext (Complex.ext ?_ ?_) hre.2.1)
    · simp [boxShift, hre.1, p]
    · simp [boxShift, hre.1, hre.2.1, hre.2.2, hinv, p]
  · obtain rfl : k = j := hd (hpx ▸ (e k).map_source hp') hj
    obtain rfl : p' = p := (e k).injOn hp' hp (hpx.trans ((e k).right_inv hj).symm)
    refine ⟨q, hq, rfl, ?_⟩
    have hne : (2 : ℝ) - a k (p.1.re, p.2) ≠ 0 := by linarith [(ha1 k (p.1.re, p.2)).2]
    rw [hre.1, hre.2.1, hre.2.2, lineShift, heq, div_self hne, max_eq_right zero_le_one]
    ring

end

/-- The part over one graph is carried onto that over the other along vertical lines, the one graph
onto the other, by moves that stay over the lower graph. -/
theorem exists_homeomorph_lineShift {X ι : Type*} [TopologicalSpace X] [T2Space X] [Finite ι]
    {e : ι → OpenPartialHomeomorph (ℂ × ℝ) X} {a b : ι → ℝ × ℝ → ℝ} {A B E E' S : Set X}
    (hd : ∀ {j k x}, x ∈ (e j).target → x ∈ (e k).target → j = k)
    (hbox : ∀ j, {p : ℂ × ℝ | |p.1.re| ≤ 1 ∧ p.1.im ∈ Icc 0 2 ∧ |p.2| ≤ 1} ⊆ (e j).source)
    (ha : ∀ j, Continuous (a j)) (hb : ∀ j, Continuous (b j))
    (ha1 : ∀ j z, a j z ∈ Icc (0 : ℝ) 1) (hb1 : ∀ j z, b j z ∈ Icc (0 : ℝ) 1)
    (hab : ∀ j z, 1 ≤ |z.1| ∨ 1 ≤ |z.2| → a j z = b j z)
    (hA : ∀ j, ∀ p ∈ (e j).source, e j p ∈ A ↔ a j (p.1.re, p.2) ≤ p.1.im)
    (hB : ∀ j, ∀ p ∈ (e j).source, e j p ∈ B ↔ b j (p.1.re, p.2) ≤ p.1.im)
    (hE : ∀ j, ∀ p ∈ (e j).source, e j p ∈ E ↔ p.1.im = a j (p.1.re, p.2))
    (hE' : ∀ j, ∀ p ∈ (e j).source, e j p ∈ E' ↔ p.1.im = b j (p.1.re, p.2))
    (hout : ∀ x, (∀ j, x ∉ (e j).target) → (x ∈ A ↔ x ∈ B) ∧ (x ∈ E ↔ x ∈ E'))
    (hAS : A ⊆ S) (hS : ∀ j, ∀ p ∈ (e j).source, 0 ≤ p.1.im → e j p ∈ S) :
    ∃ (Q : A ≃ₜ B) (R : ℝ × X → X), ContinuousOn R (Icc (0 : ℝ) 1 ×ˢ A) ∧
      MapsTo R (Icc (0 : ℝ) 1 ×ˢ A) S ∧ (∀ x : A, R (0, x) = x ∧ R (1, x) = Q x) ∧
      ∀ x : A, ((x : X) ∈ E ↔ (Q x : X) ∈ E') := by
  have hd' : ∀ {j k x}, x ∈ (e j).target → x ∈ (e k).target → j = k := hd
  have hba : ∀ j z, 1 ≤ |z.1| ∨ 1 ≤ |z.2| → b j z = a j z := fun j z h => (hab j z h).symm
  have hfw := fun x (hx : x ∈ A) => chartShift_one (B := B) hd hbox ha1 hb1 hab hA hB
    (fun y hy => (hout y hy).1) hx
  have hbw := fun x (hx : x ∈ B) => chartShift_one (B := A) hd hbox hb1 ha1 hba hB hA
    (fun y hy => (hout y hy).1.symm) hx
  have hcA := continuousOn_chartShift hd hbox ha hb ha1 hb1 hab hA
  have hcB := continuousOn_chartShift hd hbox hb ha hb1 ha1 hba hB
  let Q : A ≃ₜ B :=
    { toFun := fun x => ⟨chartShift e a b 1 x, (hfw x x.2).1⟩
      invFun := fun y => ⟨chartShift e b a 1 y, (hbw y y.2).1⟩
      left_inv := fun x => Subtype.ext (hfw x x.2).2.1
      right_inv := fun y => Subtype.ext (hbw y y.2).2.1
      continuous_toFun := (hcA.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun x => ⟨right_mem_Icc.2 zero_le_one, x.2⟩).subtype_mk _
      continuous_invFun := (hcB.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        fun x => ⟨right_mem_Icc.2 zero_le_one, x.2⟩).subtype_mk _ }
  refine ⟨Q, fun q => chartShift e a b q.1 q.2, hcA, fun q ⟨hs, hq⟩ => ?_,
    fun x => ⟨?_, rfl⟩, fun x => ?_⟩
  · by_cases hex : ∃ j, q.2 ∈ (e j).target
    · obtain ⟨j, hj⟩ := hex
      have hle := (hA j _ ((e j).map_target hj)).1 (by rw [(e j).right_inv hj]; exact hq)
      show chartShift e a b q.1 q.2 ∈ S
      rw [chartShift_apply hd q.1 hj]
      rcases boxShift_cases ha1 hb1 hab hle hs with h | h
      · rw [h, (e j).right_inv hj]
        exact hAS hq
      · exact hS j _ (hbox j h.2) h.2.2.1.1
    · show chartShift e a b q.1 q.2 ∈ S
      rw [chartShift, dif_neg hex]
      exact hAS hq
  · show chartShift e a b 0 (x : X) = x
    by_cases hex : ∃ j, (x : X) ∈ (e j).target
    · obtain ⟨j, hj⟩ := hex
      rw [chartShift_apply hd 0 hj]
      simp [boxShift, (e j).right_inv hj]
    · exact dif_neg hex
  · by_cases hex : ∃ j, (x : X) ∈ (e j).target
    swap
    · show (x : X) ∈ E ↔ chartShift e a b 1 (x : X) ∈ E'
      rw [chartShift, dif_neg hex]
      exact (hout _ (by push Not at hex; exact hex)).2
    obtain ⟨j, hj⟩ := hex
    refine ⟨fun hxE => ?_, fun hxE => ?_⟩
    · obtain ⟨q, hq, hqQ, hqi⟩ := (hfw x x.2).2.2 j _ ((e j).map_target hj) ((e j).right_inv hj)
        ((hE j _ ((e j).map_target hj)).1 (by rw [(e j).right_inv hj]; exact hxE))
      exact (show e j q = (Q x : X) from hqQ) ▸ (hE' j q hq).2 hqi
    · have hQj : (Q x : X) ∈ (e j).target := by
        show chartShift e a b 1 (x : X) ∈ _
        rw [chartShift_apply hd 1 hj]
        rcases boxShift_cases ha1 hb1 hab
          ((hA j _ ((e j).map_target hj)).1 (by rw [(e j).right_inv hj]; exact x.2))
          (right_mem_Icc.2 zero_le_one) with h | h
        · rw [h, (e j).right_inv hj]
          exact hj
        · exact (e j).map_source (hbox j h.2)
      obtain ⟨q, hq, hqQ, hqi⟩ := (hbw _ (Q x).2).2.2 j _ ((e j).map_target hQj)
        ((e j).right_inv hQj) ((hE' j _ ((e j).map_target hQj)).1
          (by rw [(e j).right_inv hQj]; exact hxE))
      have hback : chartShift e b a 1 (Q x : X) = x := (hfw x x.2).2.1
      rw [hback] at hqQ
      exact hqQ ▸ (hE j q hq).2 hqi

end Canon

end
