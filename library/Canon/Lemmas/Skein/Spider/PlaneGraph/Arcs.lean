/-
The arcs of a labelled plane graph near its points.
-/
import Canon.Lemmas.Skein.Spider.Drawing.LabelledIsotopy
import Canon.Lemmas.Skein.Spider.PlaneGraph.Point
import Canon.Lemmas.Skein.Spider.StarGraph.Basic
import Canon.Lemmas.Skein.Spider.StarGraph.Trimmed

/-!
# The arcs of a labelled plane graph near its points

Near each of its points a labelled plane graph consists of finitely many arcs that begin there: two
arcs at an inner point of an edge, one arc at an end on the real line, and any number at a vertex. A
compact graph has finitely many vertices.

## Main definitions

* `Skein.IsCurveGerm`: near a point a set consists of curves that begin there.

## Main results

* `Skein.WebDrawing.Numbers.IsGraph.exists_isCurveGerm`,
  `Skein.WebDrawing.Numbers.exists_isStar_point`: a diagram near its points and at a vertex.
* `Skein.PlanarWebSignature.IsWebPoint.exists_arcs`: the arcs near a point.
* `Skein.PlanarWebSignature.finite_vertices`: the vertices of a compact graph.
* `Skein.PlanarWebSignature.IsWebPoint.exists_end`: the ends on the real line.
-/

open Complex Set Topology Filter

namespace Skein

/-- Near the point `z` the set `G` consists of the curves `P i`, which begin at `z`. The function
`T` is the position on the curves. -/
structure IsCurveGerm (G : Set ℂ) (z : ℂ) {m : ℕ} (P : Fin m → ℝ → ℂ) (T : ℂ → ℝ) : Prop where
  /-- The position is continuous. -/
  continuous_position : Continuous T
  /-- The position grows from `0` on. -/
  nonneg : ∀ w, 0 ≤ T w
  /-- The position of the point. -/
  position_self : T z = 0
  /-- The curves are continuous. -/
  continuous : ∀ i, Continuous (P i)
  /-- The curves begin at the point. -/
  apply_zero : ∀ i, P i 0 = z
  /-- The position on a curve. -/
  position : ∀ i s, 0 ≤ s → T (P i s) = s
  /-- Different curves meet only at the point. -/
  ne : ∀ i j, i ≠ j → ∀ s, 0 < s → P i s ≠ P j s
  /-- The set near the point. -/
  eventually_iff : ∀ᶠ w in 𝓝 z, w ∈ G ↔ w = z ∨ ∃ i, P i (T w) = w

/-- The curves can be cut off near the point. -/
theorem IsCurveGerm.exists_arcs {G : Set ℂ} {z : ℂ} {m : ℕ} {P : Fin m → ℝ → ℂ} {T : ℂ → ℝ}
    (h : IsCurveGerm G z P T) : ∃ γ : Fin m → ℝ → ℂ,
      (∀ i, ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧ γ i 0 = z ∧
        MapsTo (γ i) (Icc 0 1) G) ∧
      (∀ i j, i ≠ j → γ i '' Icc 0 1 ∩ γ j '' Icc 0 1 ⊆ {z}) ∧
      {z} ∪ ⋃ i, γ i '' Ico 0 1 ∈ 𝓝[G] z := by
  have h₁ : ∀ᶠ s : ℝ in 𝓝 0, ∀ i, P i s ∈ G ↔ P i s = z ∨ ∃ j, P j (T (P i s)) = P i s := by
    refine eventually_all.2 fun i => ?_
    have := (h.continuous i).tendsto 0
    rw [h.apply_zero] at this
    exact this.eventually h.eventually_iff
  obtain ⟨δ, hδ, hδG⟩ := Metric.eventually_nhds_iff.1 h₁
  have hs {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : 0 ≤ δ / 2 * s ∧ dist (δ / 2 * s) 0 < δ := by
    have h₀ := mul_nonneg hδ.le hs.1
    have h₁ := mul_le_mul_of_nonneg_left hs.2 hδ.le
    rw [Real.dist_0_eq_abs, abs_of_nonneg (by linarith)]
    constructor <;> linarith
  refine ⟨fun i s => P i (δ / 2 * s), fun i => ⟨?_, fun s hs₁ s' hs₂ e => ?_, ?_, fun s hs₁ => ?_⟩,
    fun i j hij => ?_, ?_⟩
  · exact ((h.continuous i).comp (continuous_const.mul continuous_id)).continuousOn
  · have := congrArg T e
    simp only at this
    rw [h.position i _ (hs hs₁).1, h.position i _ (hs hs₂).1] at this
    exact mul_left_cancel₀ (by positivity) this
  · simp [h.apply_zero]
  · exact (hδG (hs hs₁).2 i).2 (.inr ⟨i, by rw [h.position i _ (hs hs₁).1]⟩)
  · rintro - ⟨⟨s, hs₁, rfl⟩, s', hs₂, e⟩
    have := congrArg T e
    simp only at this e
    rw [h.position i _ (hs hs₁).1, h.position j _ (hs hs₂).1] at this
    rw [this] at e
    rcases (hs hs₁).1.eq_or_lt with h0 | h0
    · simp only [mem_singleton_iff, ← h0, h.apply_zero]
    · exact absurd e.symm (h.ne i j hij _ h0)
  · have h₂ : ∀ᶠ w in 𝓝 z, T w < δ / 2 :=
      h.continuous_position.continuousAt.eventually_lt_const (by rw [h.position_self]; positivity)
    filter_upwards [nhdsWithin_le_nhds h.eventually_iff, nhdsWithin_le_nhds h₂, self_mem_nhdsWithin]
      with w hw hw' hwG
    rcases hw.1 hwG with rfl | ⟨i, hi⟩
    · exact .inl rfl
    · refine .inr (mem_iUnion.2 ⟨i, T w / (δ / 2), ⟨div_nonneg (h.nonneg w) (by positivity),
        (div_lt_one (by positivity)).2 hw'⟩, ?_⟩)
      simp only
      rw [mul_div_cancel₀ _ (by positivity), hi]

/-- The arcs form a star. -/
theorem IsCurveGerm.exists_isStar {G : Set ℂ} {z : ℂ} {m : ℕ} {P : Fin m → ℝ → ℂ} {T : ℂ → ℝ}
    (h : IsCurveGerm G z P T) : ∃ γ : Fin m → ℝ → ℂ, IsStar G z γ := by
  obtain ⟨γ, h₁, h₂, h₃⟩ := h.exists_arcs
  exact (Skein.exists_isStar (h.eventually_iff.self_of_nhds.2 (.inl rfl)) h₁ h₂ h₃ univ_mem).imp
    fun δ hδ => hδ.1

/-- The preimage under a homeomorphism. -/
theorem IsCurveGerm.comap {G G' : Set ℂ} {z : ℂ} {m : ℕ} {P : Fin m → ℝ → ℂ} {T : ℂ → ℝ}
    {ψ : ℂ ≃ₜ ℂ} (h : IsCurveGerm G' (ψ z) P T) (hψ : ∀ᶠ w in 𝓝 z, w ∈ G ↔ ψ w ∈ G') :
    IsCurveGerm G z (fun i => ψ.symm ∘ P i) (T ∘ ψ) where
  continuous_position := h.continuous_position.comp ψ.continuous
  nonneg w := h.nonneg _
  position_self := h.position_self
  continuous i := ψ.symm.continuous.comp (h.continuous i)
  apply_zero i := by simp [h.apply_zero]
  position i s hs := by simp [h.position i s hs]
  ne i j hij s hs := fun e => h.ne i j hij s hs (ψ.symm.injective e)
  eventually_iff := by
    filter_upwards [hψ, ψ.continuous.continuousAt.eventually h.eventually_iff] with w h₁ h₂
    simp [h₁, h₂, ψ.symm_apply_eq]

namespace WebDrawing.Numbers

variable {W : Numbers} {V : Set ℕ} {z : ℂ}

/-- A graph of a function of the height, up and down from a point. -/
theorem isCurveGerm_graph {G : Set ℂ} {f : C(ℝ, ℝ)} (hf : z.re = f z.im)
    (hG : ∀ᶠ w in 𝓝 z, w ∈ G ↔ w.re = f w.im) :
    IsCurveGerm G z (fun (i : Fin 2) s => (⟨f (z.im + (if i = 0 then s else -s)),
      z.im + (if i = 0 then s else -s)⟩ : ℂ)) fun w => |w.im - z.im| where
  continuous_position := by fun_prop
  nonneg w := abs_nonneg _
  position_self := by simp
  continuous i := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun s : ℝ => (_, _)) ?_
    split_ifs <;> fun_prop
  apply_zero i := Complex.ext (by simp [hf]) (by simp)
  position i s hs := by split_ifs <;> simp [abs_of_nonneg hs]
  ne i j hij s hs e := by
    have := congrArg im e
    fin_cases i <;> fin_cases j <;> simp at hij this <;> linarith
  eventually_iff := by
    filter_upwards [hG] with w hw
    rw [hw]
    constructor
    · intro h
      right
      rcases le_total z.im w.im with h₁ | h₁
      · refine ⟨0, Complex.ext ?_ ?_⟩
        · simp [abs_of_nonneg (sub_nonneg.2 h₁), h]
        · simp [abs_of_nonneg (sub_nonneg.2 h₁)]
      · refine ⟨1, Complex.ext ?_ ?_⟩
        · simp [abs_of_nonpos (sub_nonpos.2 h₁), h]
        · simp [abs_of_nonpos (sub_nonpos.2 h₁)]
    · rintro (rfl | ⟨i, hi⟩)
      · exact hf
      · rw [← hi]

/-- A graph of a function of the height, down from a point. -/
theorem isCurveGerm_top {G : Set ℂ} {f : C(ℝ, ℝ)} (hf : z.re = f z.im) (h0 : z.im = 0)
    (hG : ∀ᶠ w in 𝓝 z, w ∈ G ↔ w.im ≤ 0 ∧ w.re = f w.im) :
    IsCurveGerm G z (fun (_ : Fin 1) s => (⟨f (-s), -s⟩ : ℂ)) fun w => |w.im| where
  continuous_position := by fun_prop
  nonneg w := abs_nonneg _
  position_self := by simp [h0]
  continuous i := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun s : ℝ => (_, _)) ?_
    fun_prop
  apply_zero i := Complex.ext (by simp [hf, h0]) (by simp [h0])
  position i s hs := by simp [abs_of_nonneg hs]
  ne i j hij := absurd (Subsingleton.elim i j) hij
  eventually_iff := by
    filter_upwards [hG] with w hw
    rw [hw]
    constructor
    · rintro ⟨h₁, h₂⟩
      exact .inr ⟨0, Complex.ext (by simp [abs_of_nonpos h₁, h₂]) (by simp [abs_of_nonpos h₁])⟩
    · rintro (rfl | ⟨i, hi⟩)
      · exact ⟨h0.le, hf⟩
      · rw [← hi]
        simp

/-- Straight legs that go up, or down, from a point. -/
theorem isCurveGerm_legs {G : Set ℂ} {n : ℕ} {ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (hG : ∀ᶠ w in 𝓝 z, w ∈ G ↔ w = z ∨ 0 ≤ ε * (w.im - z.im) ∧ ∃ i < n,
      w.re = z.re + ε * (w.im - z.im) * (i - (n - 1) / 2)) :
    IsCurveGerm G z (fun (i : Fin n) s => (⟨z.re + s * (i - (n - 1) / 2), z.im + ε * s⟩ : ℂ))
      fun w => |w.im - z.im| where
  continuous_position := by fun_prop
  nonneg w := abs_nonneg _
  position_self := by simp
  continuous i := by
    refine Complex.equivRealProdCLM.symm.continuous.comp (f := fun s : ℝ => (_, _)) ?_
    fun_prop
  apply_zero i := Complex.ext (by simp) (by simp)
  position i s hs := by rcases hε with rfl | rfl <;> simp [abs_of_nonneg hs]
  ne i j hij s hs e := hij (Fin.ext (by
    have h₁ := congrArg re e
    simp only [add_right_inj, mul_right_inj' hs.ne', sub_left_inj] at h₁
    exact_mod_cast h₁))
  eventually_iff := by
    filter_upwards [hG] with w hw
    have hε' : ε * ε = 1 := by rcases hε with rfl | rfl <;> norm_num
    rw [hw]
    refine or_congr_right ⟨?_, ?_⟩
    · rintro ⟨h₁, i, hi, h₂⟩
      have h₃ : |w.im - z.im| = ε * (w.im - z.im) := by
        rcases hε with rfl | rfl
        · rw [abs_of_nonneg (by linarith), one_mul]
        · rw [abs_of_nonpos (by linarith), neg_one_mul]
      refine ⟨⟨i, hi⟩, Complex.ext ?_ ?_⟩
      · simp only
        rw [h₃, h₂]
      · simp only
        rw [h₃, ← mul_assoc, hε']
        ring
    · rintro ⟨i, hi⟩
      have h₁ := congrArg re hi
      have h₂ := congrArg im hi
      simp only at h₁ h₂
      have h₃ : ε * (w.im - z.im) = |w.im - z.im| := by
        have : w.im - z.im = ε * |w.im - z.im| := by linarith
        rw [this, ← mul_assoc, hε', one_mul, ← this]
      rw [h₃]
      exact ⟨abs_nonneg _, i, i.2, h₁.symm⟩

/-- The number of arcs that begin at a vertex of a diagram. -/
theorem exists_isStar_point {j : ℕ} (hj : j < W.length) (hl : W.lower j = 0) :
    ∃ γ : Fin (W.upper j) → ℝ → ℂ, IsStar W.drawing (W.point j) γ :=
  (isCurveGerm_legs (.inl rfl) (by simpa [hl] using eventually_point hj)).exists_isStar

/-- A diagram near one of its points consists of curves. -/
theorem IsGraph.exists_isCurveGerm (hW : W.IsGraph V) (h₀ : W.drawing ⊆ {z | z.im ≤ 0})
    (hz : z ∈ W.drawing) : ∃ (m : ℕ) (P : Fin m → ℝ → ℂ) (T : ℂ → ℝ), IsCurveGerm W.drawing z P T ∧
      (z ∉ W.nodes V → z.im < 0 → m = 2) ∧ (z.im = 0 → m = 1) := by
  by_cases hp : ∀ j < W.length, z ≠ W.point j
  · obtain ⟨f, hf, h⟩ := exists_eventually_iff hz hp
    rcases (show z.im ≤ 0 from h₀ hz).eq_or_lt with h0 | h0
    · refine ⟨1, _, _, isCurveGerm_top hf h0 ?_, fun _ h => absurd h0 h.ne, fun _ => rfl⟩
      filter_upwards [h] with w hw
      exact ⟨fun h => ⟨h₀ h, (hw (h₀ h)).1 h⟩, fun h => (hw h.1).2 h.2⟩
    · refine ⟨2, _, _, isCurveGerm_graph hf ?_, fun _ _ => rfl, fun h => absurd h h0.ne⟩
      filter_upwards [h, continuous_im.continuousAt.eventually_lt_const h0] with w hw hw'
      exact hw hw'.le
  · push Not at hp
    obtain ⟨j, hj, rfl⟩ := hp
    have him : (W.point j).im < 0 := by
      have h₁ : W.height (j + 1) ≤ 0 := height_length (W := W) ▸ height_le_height.2 hj
      rw [height_succ] at h₁
      simp only [point]
      linarith
    have h := eventually_point hj
    obtain ⟨hV, hl⟩ | ⟨-, ⟨hl, hu⟩ | ⟨hl, hu⟩⟩ := hW j hj
    · refine ⟨W.upper j, _, _, isCurveGerm_legs (.inl rfl) ?_,
        fun h => absurd ⟨j, hj, hV, rfl⟩ h, fun h => absurd h him.ne⟩
      simpa [hl] using h
    · refine ⟨2, _, _, isCurveGerm_legs (.inl rfl) ?_, fun _ _ => rfl, fun h => absurd h him.ne⟩
      simpa [hl, hu] using h
    · refine ⟨2, _, _, isCurveGerm_legs (.inr rfl) ?_, fun _ _ => rfl, fun h => absurd h him.ne⟩
      filter_upwards [h] with w hw
      rw [hw, hl, hu]
      refine or_congr_right ?_
      simp only [Nat.not_lt_zero, false_and, exists_false, and_false, or_false]
      refine and_congr (by constructor <;> intro h <;> linarith) ?_
      refine exists_congr fun i => and_congr_right fun _ => Eq.congr_right ?_
      push_cast
      ring

end WebDrawing.Numbers

namespace PlanarWebSignature

open WebDrawing

variable {S : PlanarWebSignature} {G : Set ℂ} {ν : ℂ → ℂ → Set (S.Colour ⊕ S.Vertex)} {z : ℂ}

/-- **A labelled plane graph consists of arcs near each of its points**: of two arcs at an inner
point of an edge, and of one arc at an end. -/
theorem IsWebPoint.exists_arcs (h : IsWebPoint G ν z) (hz : z ∈ G) :
    ∃ (m : ℕ) (γ : Fin m → ℝ → ℂ), (ν z z = ∅ → z.im < 0 → m = 2) ∧ (z.im = 0 → m = 1) ∧
      (∀ i, ContinuousOn (γ i) (Icc 0 1) ∧ InjOn (γ i) (Icc 0 1) ∧ γ i 0 = z ∧
        MapsTo (γ i) (Icc 0 1) G) ∧
      (∀ i j, i ≠ j → γ i '' Icc 0 1 ∩ γ j '' Icc 0 1 ⊆ {z}) ∧
      {z} ∪ ⋃ i, γ i '' Ico 0 1 ∈ 𝓝[G] z := by
  obtain ⟨t, d, ψ, hfix, hψ⟩ := h
  have h₁ := hψ.self_of_nhds
  have h₂ := (h₁.2 hz).self_of_nhdsWithin hz
  have hzd := h₁.1.1 hz
  rw [drawing_eq] at hzd
  obtain ⟨m, P, T, hP, hm, hm'⟩ := (isGraph_numbers d).exists_isCurveGerm (fun w hw =>
    im_nonpos_of_mem_drawing (d := d.1) (drawing_eq d ▸ hw)) hzd
  obtain ⟨γ, hγ⟩ := (hP.comap (G := G) (hψ.mono fun w hw => by rw [hw.1, drawing_eq])).exists_arcs
  refine ⟨m, γ, fun hν hneg => hm (fun hn => ?_) (im_neg_of_fix hfix hneg), fun h0 => hm' ?_, hγ⟩
  · rw [← nodes_eq, ← nonempty_view_self_iff, ← h₂, hν] at hn
    exact not_nonempty_empty hn
  · rw [hfix z h0.ge, h0]

/-- A drawn web has finitely many vertices. -/
theorem finite_nodes {t : List S.Colour} (d : S.Web [] t) : (nodes d.1).Finite := by
  refine ((finite_lt_nat d.1.length).image (numbers d).point).subset fun z hz => ?_
  obtain ⟨j, x, v, hx, -, rfl⟩ := (mem_nodes_iff d).1 hz
  exact mem_image_of_mem _ (List.getElem?_eq_some_iff.1 hx).1

/-- **A compact labelled plane graph has finitely many vertices**, and they lie below the real
line. -/
theorem finite_vertices (hG : IsCompact G) (h : ∀ z ∈ G, IsWebPoint G ν z) :
    {z ∈ G | (ν z z).Nonempty}.Finite ∧ ∀ z ∈ G, (ν z z).Nonempty → z.im < 0 := by
  have key {z : ℂ} {t : List S.Colour} {d : S.Web [] t} {ψ : ℂ ≃ₜ ℂ} (hz : z ∈ G)
      (hψ : ∀ᶠ w' in 𝓝[G] z, ν z w' = view d.1 (ψ z) (ψ w')) :
      (ν z z).Nonempty ↔ ψ z ∈ nodes d.1 := by
    rw [hψ.self_of_nhdsWithin hz, nonempty_view_self_iff]
  refine ⟨?_, fun z hz hν => ?_⟩
  · suffices (G ∩ {z | (ν z z).Nonempty}).Finite from this
    refine hG.induction_on (p := fun A => (A ∩ {z | (ν z z).Nonempty}).Finite) (by simp)
      (fun A B hAB hB => hB.subset (inter_subset_inter_left _ hAB))
      (fun A B hA hB => by rw [union_inter_distrib_right]; exact hA.union hB) fun z hz => ?_
    obtain ⟨t, d, ψ, -, hψ⟩ := h z hz
    refine ⟨_, inter_mem_nhdsWithin G hψ, ?_⟩
    refine ((finite_nodes d).preimage ψ.injective.injOn).subset ?_
    rintro w ⟨⟨hw, hw'⟩, hν⟩
    exact (key hw (hw'.2 hw)).1 hν
  · obtain ⟨t, d, ψ, hfix, hψ⟩ := h z hz
    obtain ⟨v, hv⟩ := (mem_nodes_iff_exists_labels d).1 ((key hz (hψ.self_of_nhds.2 hz)).1 hν)
    exact (im_neg_iff_of_fix hfix).1 ((im_le_of_mem_labels hv).trans_lt neg_one_lt_zero)

/-- The ends of a labelled plane graph on the real line lie at natural numbers, and each has a
colour. -/
theorem IsWebPoint.exists_end (h : IsWebPoint G ν z) (hz : z ∈ G) (h0 : z.im = 0) :
    ∃ (k : ℕ) (c : S.Colour), z = k ∧ ∀ᶠ w in 𝓝[G] z, w ≠ z → ν z w = {.inl (S.dual c)} := by
  obtain ⟨t, d, ψ, hfix, hψ⟩ := h
  have hz' : ψ z = z := hfix z h0.ge
  have h₁ := hψ.self_of_nhds
  have hzd := h₁.1.1 hz
  rw [hz'] at hzd
  obtain ⟨k, hk, hp, c, -, hV⟩ := exists_top d hzd h0
  obtain ⟨f, hf, hD⟩ := Numbers.exists_eventually_iff (W := numbers d) (drawing_eq d ▸ hzd) hp
  have ht : Tendsto ψ (𝓝[G] z) (𝓝[drawing d.1] z) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · conv_rhs => rw [← hz']
      exact ψ.continuous.continuousWithinAt
    · filter_upwards [nhdsWithin_le_nhds hψ, self_mem_nhdsWithin] with w hw hwG
      exact hw.1.1 hwG
  refine ⟨k, c, hk, ?_⟩
  filter_upwards [h₁.2 hz, ht.eventually hV, (ht.mono_right nhdsWithin_le_nhds).eventually hD,
    ht.eventually self_mem_nhdsWithin] with w h₂ h₃ h₄ h₅ hne
  have h₆ := im_nonpos_of_mem_drawing h₅
  have h₇ : (ψ w).im < 0 := h₆.lt_of_ne fun e => hne (ψ.injective (hz'.symm ▸ Complex.ext
    (by rw [(h₄ h₆).1 (drawing_eq d ▸ h₅), e, hf, h0]) (e.trans h0.symm)))
  rw [h₂, hz', h₃, h0]
  simp [h₇, h₇.not_gt]

end PlanarWebSignature

end Skein
