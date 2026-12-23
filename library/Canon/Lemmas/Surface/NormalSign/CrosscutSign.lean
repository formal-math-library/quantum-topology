import Canon.Lemmas.Jordan.ArcChain
import Canon.Lemmas.Jordan.ConvexCrosscut
import Canon.Surface.IdealTriangulation

/-!
# The sign of a crosscut of the triangle

An arc of the triangle of barycentric coordinates which joins two different sides through the
open triangle cuts off the corner between the two sides.  This file gives a function on the
complement of the arc in the closed triangle with the values `1` and `-1`, continuous, taking
both values near every point of the arc, and equal to `-1` on the boundary of the triangle
exactly between the corner and the two ends of the arc.

The triangle is laid in the plane with the corner at `0`, the arc is moved onto the chord
between its ends by a homeomorphism of the plane that fixes the points off the open triangle
(`Jordan.exists_homeomorph_crosscut_of_convex`), and the function is the sign of the affine
form of the chord after this homeomorphism.

## Main statements

* `Surface.exists_sign_of_crosscut`: the sign function of a crosscut of the triangle.
-/

open Set Topology

namespace Surface

/-- The closed triangle of the plane with the vertices `0`, `1` and `i`. -/
def cornerTriangle : Set ℂ :=
  {z | 0 ≤ z.re ∧ 0 ≤ z.im ∧ z.re + z.im ≤ 1}

/-- The closed plane triangle is convex. -/
theorem convex_cornerTriangle : Convex ℝ cornerTriangle := by
  intro z hz w hw a b ha hb hab
  refine ⟨?_, ?_, ?_⟩
  · simpa using add_nonneg (mul_nonneg ha hz.1) (mul_nonneg hb hw.1)
  · simpa using add_nonneg (mul_nonneg ha hz.2.1) (mul_nonneg hb hw.2.1)
  · have h1 := mul_le_mul_of_nonneg_left hz.2.2 ha
    have h2 := mul_le_mul_of_nonneg_left hw.2.2 hb
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, Complex.add_im, Complex.mul_im, add_zero]
    linarith

/-- The closed plane triangle is compact. -/
theorem isCompact_cornerTriangle : IsCompact cornerTriangle := by
  refine Metric.isCompact_of_isClosed_isBounded ?_ ?_
  · exact (isClosed_le continuous_const Complex.continuous_re).inter
      ((isClosed_le continuous_const Complex.continuous_im).inter
        (isClosed_le (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  · refine (Metric.isBounded_closedBall (x := (0 : ℂ)) (r := 1)).subset fun z hz => ?_
    rw [mem_closedBall_zero_iff]
    refine (Complex.norm_le_abs_re_add_abs_im z).trans ?_
    rw [abs_of_nonneg hz.1, abs_of_nonneg hz.2.1]
    exact hz.2.2

/-- The interior of the closed plane triangle is the open triangle. -/
theorem interior_cornerTriangle :
    interior cornerTriangle = {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1} := by
  refine Subset.antisymm (fun z hz => ?_) (interior_maximal (fun z hz => ?_) ?_)
  · obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 (mem_interior_iff_mem_nhds.1 hz)
    have hmem : ∀ w : ℂ, ‖w‖ < ε → z + w ∈ cornerTriangle := fun w hw =>
      hball (by rwa [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left])
    have hε2 : ‖((ε / 2 : ℝ) : ℂ)‖ < ε := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity)]
      linarith
    have h1 := (hmem (-((ε / 2 : ℝ) : ℂ)) (by rwa [norm_neg])).1
    have h2 := (hmem (-(((ε / 2 : ℝ) : ℂ) * Complex.I)) (by
      rwa [norm_neg, norm_mul, Complex.norm_I, mul_one])).2.1
    have h3 := (hmem ((ε / 2 : ℝ) : ℂ) hε2).2.2
    simp only [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.add_im, Complex.neg_im,
      Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      add_zero] at h1 h2 h3
    exact ⟨by linarith, by linarith, by linarith⟩
  · exact ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩
  · exact (isOpen_lt continuous_const Complex.continuous_re).inter
      ((isOpen_lt continuous_const Complex.continuous_im).inter
        (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))

/-- The sum of the three barycentric coordinates, for any enumeration of the three indices. -/
theorem sum_fin_three_eq_of_ne {v α β : Fin 3} (hvα : v ≠ α) (hvβ : v ≠ β) (hαβ : α ≠ β)
    (x : Fin 3 → ℝ) : ∑ i, x i = x v + x α + x β := by
  have huniv : (Finset.univ : Finset (Fin 3)) = {v, α, β} := by
    revert v α β
    decide
  rw [huniv, Finset.sum_insert (by simp [hvα, hvβ]), Finset.sum_insert (by simp [hαβ]),
    Finset.sum_singleton, add_assoc]

/-- The sign function of a crosscut of the triangle, for an enumeration `v`, `α`, `β` of the
three indices: the arc runs from the side `x α = 0` to the side `x β = 0`, round the vertex
`v`. -/
theorem exists_sign_of_crosscut_of_ne {y : ℝ → Fin 3 → ℝ} {v α β : Fin 3} (hvα : v ≠ α)
    (hvβ : v ≠ β) (hαβ : α ≠ β) (hc : ContinuousOn y (Icc 0 1)) (hinj : InjOn y (Icc 0 1))
    (hmem : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ idealTriangle)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y u i) (h0 : y 0 α = 0) (h1 : y 1 β = 0) :
    ∃ s : (Fin 3 → ℝ) → ℝ,
      ContinuousOn s (stdSimplex ℝ (Fin 3) \ y '' Icc 0 1) ∧
      (∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, s x = 1 ∨ s x = -1) ∧
      (∀ z ∈ y '' Icc 0 1, ∀ W ∈ 𝓝 z,
        (∃ x ∈ W ∩ (idealTriangle \ y '' Icc 0 1), s x = 1) ∧
          ∃ x ∈ W ∩ (idealTriangle \ y '' Icc 0 1), s x = -1) ∧
      ∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, (∃ i, x i = 0) →
        (s x = -1 ↔ (x α = 0 ∧ y 0 v < x v) ∨ (x β = 0 ∧ y 1 v < x v)) := by
  have hall : ∀ i : Fin 3, i = v ∨ i = α ∨ i = β :=
    (by decide : ∀ v α β : Fin 3, v ≠ α → v ≠ β → α ≠ β → ∀ i : Fin 3, i = v ∨ i = α ∨ i = β)
      v α β hvα hvβ hαβ
  have hsum := sum_fin_three_eq_of_ne hvα hvβ hαβ
  -- the two ends of the arc
  have hy0 := hmem 0 (left_mem_Icc.2 zero_le_one)
  have hy1 := hmem 1 (right_mem_Icc.2 zero_le_one)
  have hP1 : y 0 v + y 0 β = 1 := by
    have h := hy0.1.2
    rw [hsum, h0] at h
    linarith
  have hQ1 : y 1 v + y 1 α = 1 := by
    have h := hy1.1.2
    rw [hsum, h1] at h
    linarith
  have hP : 0 < y 0 v ∧ y 0 v < 1 := by
    refine ⟨lt_of_le_of_ne (hy0.1.1 v) fun h => hy0.2 β (by linarith),
      lt_of_le_of_ne ?_ (hy0.2 v)⟩
    linarith [hy0.1.1 β]
  have hQ : 0 < y 1 v ∧ y 1 v < 1 := by
    refine ⟨lt_of_le_of_ne (hy1.1.1 v) fun h => hy1.2 α (by linarith),
      lt_of_le_of_ne ?_ (hy1.2 v)⟩
    linarith [hy1.1.1 α]
  set P : ℝ := y 0 v with hPdef
  set Q : ℝ := y 1 v with hQdef
  -- the triangle in the plane, the vertex `v` at the origin
  set π : (Fin 3 → ℝ) → ℂ := fun x => (x α : ℂ) + (x β : ℂ) * Complex.I with hπdef
  set ι : ℂ → Fin 3 → ℝ := fun z i =>
    if i = α then z.re else if i = β then z.im else 1 - z.re - z.im with hιdef
  have hπc : Continuous π :=
    (Complex.continuous_ofReal.comp (continuous_apply α)).add
      ((Complex.continuous_ofReal.comp (continuous_apply β)).mul continuous_const)
  have hιc : Continuous ι := by
    refine continuous_pi fun i => ?_
    simp only [hιdef]
    split_ifs
    · exact Complex.continuous_re
    · exact Complex.continuous_im
    · exact (continuous_const.sub Complex.continuous_re).sub Complex.continuous_im
  have hπre : ∀ x, (π x).re = x α := fun x => by simp [hπdef]
  have hπim : ∀ x, (π x).im = x β := fun x => by simp [hπdef]
  have hια : ∀ z, ι z α = z.re := fun z => by simp [hιdef]
  have hιβ : ∀ z, ι z β = z.im := fun z => by simp [hιdef, hαβ.symm]
  have hιv : ∀ z, ι z v = 1 - z.re - z.im := fun z => by simp [hιdef, hvα, hvβ]
  have hπι : ∀ z, π (ι z) = z := fun z =>
    Complex.ext (by rw [hπre, hια]) (by rw [hπim, hιβ])
  have hιπ : ∀ x : Fin 3 → ℝ, ∑ i, x i = 1 → ι (π x) = x := by
    intro x hx
    rw [hsum] at hx
    funext i
    rcases hall i with rfl | rfl | rfl
    · rw [hιv, hπre, hπim]
      linarith
    · rw [hια, hπre]
    · rw [hιβ, hπim]
  have hint := interior_cornerTriangle
  have hπT : ∀ x ∈ stdSimplex ℝ (Fin 3), π x ∈ cornerTriangle := by
    intro x hx
    refine ⟨by rw [hπre]; exact hx.1 α, by rw [hπim]; exact hx.1 β, ?_⟩
    have h := hx.2
    rw [hsum] at h
    rw [hπre, hπim]
    linarith [hx.1 v]
  -- the arc and the chord
  set p : ℂ := π (y 0) with hpdef
  set q : ℂ := π (y 1) with hqdef
  have hpre : p.re = 0 := by rw [hpdef, hπre, h0]
  have hpim : p.im = 1 - P := by rw [hpdef, hπim]; linarith
  have hqre : q.re = 1 - Q := by rw [hqdef, hπre]; linarith
  have hqim : q.im = 0 := by rw [hqdef, hπim, h1]
  have hpq : p ≠ q := fun h => by
    have h' := congrArg Complex.re h
    rw [hpre, hqre] at h'
    linarith [hQ.2]
  have hL : Jordan.IsArc ((fun u => π (y u)) '' Icc 0 1) p q := by
    refine ⟨fun u => π (y u), hπc.comp_continuousOn hc, fun u hu u' hu' h => hinj hu hu' ?_,
      rfl, rfl, rfl⟩
    have h' := congrArg ι h
    rwa [hιπ _ (hmem u hu).1.2, hιπ _ (hmem u' hu').1.2] at h'
  have hL' : Jordan.IsArc (segment ℝ p q) p q := Jordan.isArc_segment hpq
  have hpT : p ∈ frontier cornerTriangle :=
    ⟨subset_closure (hπT _ hy0.1), fun h => by
      have h' := h
      rw [hint] at h'
      exact absurd h'.1 (by rw [hpre]; exact lt_irrefl 0)⟩
  have hqT : q ∈ frontier cornerTriangle :=
    ⟨subset_closure (hπT _ hy1.1), fun h => by
      have h' := h
      rw [hint] at h'
      exact absurd h'.2.1 (by rw [hqim]; exact lt_irrefl 0)⟩
  have hLT : (fun u => π (y u)) '' Icc 0 1 ⊆ interior cornerTriangle ∪ {p, q} := by
    rintro _ ⟨u, hu, rfl⟩
    rcases eq_or_lt_of_le hu.1 with rfl | hu0
    · exact Or.inr (Or.inl rfl)
    rcases eq_or_lt_of_le hu.2 with rfl | hu1
    · exact Or.inr (Or.inr rfl)
    refine Or.inl ?_
    rw [hint]
    have h := (hmem u hu).1.2
    rw [hsum] at h
    refine ⟨by rw [hπre]; exact hpos u ⟨hu0, hu1⟩ α, by rw [hπim]; exact hpos u ⟨hu0, hu1⟩ β, ?_⟩
    rw [hπre, hπim]
    linarith [hpos u ⟨hu0, hu1⟩ v]
  have hL'T : segment ℝ p q ⊆ interior cornerTriangle ∪ {p, q} := by
    rintro z ⟨a, b, ha, hb, hab, rfl⟩
    rcases eq_or_lt_of_le ha with rfl | ha0
    · refine Or.inr (Or.inr ?_)
      rw [zero_add] at hab
      change _ = q
      rw [hab, zero_smul, one_smul, zero_add]
    rcases eq_or_lt_of_le hb with rfl | hb0
    · refine Or.inr (Or.inl ?_)
      rw [add_zero] at hab
      rw [hab, zero_smul, one_smul, add_zero]
    refine Or.inl ?_
    rw [hint]
    have hre : (a • p + b • q).re = b * (1 - Q) := by simp [hpre, hqre]
    have him : (a • p + b • q).im = a * (1 - P) := by simp [hpim, hqim]
    refine ⟨?_, ?_, ?_⟩
    · rw [hre]
      exact mul_pos hb0 (by linarith [hQ.2])
    · rw [him]
      exact mul_pos ha0 (by linarith [hP.2])
    · rw [hre, him]
      nlinarith [mul_pos hb0 hQ.1, mul_pos ha0 hP.1]
  obtain ⟨Φ, hΦ, hΦL⟩ := Jordan.exists_homeomorph_crosscut_of_convex convex_cornerTriangle
    isCompact_cornerTriangle hL hL' hpT hqT hLT hL'T
  have hΦint : ∀ z ∈ interior cornerTriangle, Φ z ∈ interior cornerTriangle := by
    intro z hz
    by_contra h
    exact (Φ.injective (hΦ _ h) ▸ h) hz
  have hΦsymm : ∀ z ∈ interior cornerTriangle, Φ.symm z ∈ interior cornerTriangle := by
    intro z hz
    by_contra h
    have h' := hΦ _ h
    rw [Φ.apply_symm_apply] at h'
    exact h (h' ▸ hz)
  have hΦT : ∀ z ∈ cornerTriangle, Φ z ∈ cornerTriangle := by
    intro z hz
    by_cases h : z ∈ interior cornerTriangle
    · exact interior_subset (hΦint z h)
    · rwa [hΦ z h]
  -- the affine form of the chord
  set ℓ : ℂ → ℝ := fun w => (1 - P) * w.re + (1 - Q) * w.im - (1 - P) * (1 - Q) with hℓdef
  have hℓc : Continuous ℓ :=
    ((continuous_const.mul Complex.continuous_re).add
      (continuous_const.mul Complex.continuous_im)).sub continuous_const
  have hℓseg : ∀ w ∈ segment ℝ p q, ℓ w = 0 := by
    rintro w ⟨a, b, -, -, hab, rfl⟩
    have hre : (a • p + b • q).re = b * (1 - Q) := by simp [hpre, hqre]
    have him : (a • p + b • q).im = a * (1 - P) := by simp [hpim, hqim]
    simp only [hℓdef, hre, him]
    have hb : b = 1 - a := by linarith
    rw [hb]
    ring
  have hℓzero : ∀ w ∈ cornerTriangle, ℓ w = 0 → w ∈ segment ℝ p q := by
    intro w hw h
    have hP' : (0 : ℝ) < 1 - P := by linarith [hP.2]
    have hQ' : (0 : ℝ) < 1 - Q := by linarith [hQ.2]
    simp only [hℓdef] at h
    refine ⟨w.im / (1 - P), w.re / (1 - Q), div_nonneg hw.2.1 hP'.le, div_nonneg hw.1 hQ'.le,
      ?_, ?_⟩
    · field_simp
      linarith
    · refine Complex.ext ?_ ?_
      · simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero, hpre, hqre, mul_zero, zero_add]
        field_simp
      · simp only [Complex.add_im, Complex.real_smul, Complex.mul_im, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, add_zero, hpim, hqim, mul_zero]
        field_simp
  set h : (Fin 3 → ℝ) → ℝ := fun x => ℓ (Φ (π x)) with hhdef
  have hhc : Continuous h := hℓc.comp (Φ.continuous.comp hπc)
  have harc : ∀ x ∈ y '' Icc 0 1, h x = 0 := by
    rintro _ ⟨u, hu, rfl⟩
    exact hℓseg _ (hΦL ▸ mem_image_of_mem Φ (mem_image_of_mem (fun u => π (y u)) hu))
  have hne : ∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, h x ≠ 0 := by
    intro x hx h0'
    have hseg := hℓzero _ (hΦT _ (hπT x hx.1)) h0'
    rw [← hΦL] at hseg
    obtain ⟨_, ⟨u, hu, rfl⟩, huΦ⟩ := hseg
    have h' := congrArg ι (Φ.injective huΦ)
    rw [hιπ _ (hmem u hu).1.2, hιπ _ hx.1.2] at h'
    exact hx.2 ⟨u, hu, h'⟩
  have hs1 : ∀ x, 0 < h x → h x / |h x| = 1 := fun x hx => by
    rw [abs_of_pos hx, div_self hx.ne']
  have hs2 : ∀ x, h x < 0 → h x / |h x| = -1 := fun x hx => by
    rw [abs_of_neg hx, div_neg, div_self hx.ne]
  have hs3 : ∀ x, h x ≠ 0 → (h x / |h x| = -1 ↔ h x < 0) := by
    intro x hx
    refine ⟨fun h' => ?_, hs2 x⟩
    by_contra hlt
    have hpos' : 0 < h x := lt_of_le_of_ne (not_lt.1 hlt) (Ne.symm hx)
    rw [hs1 x hpos'] at h'
    norm_num at h'
  -- points off the arc near a point of the arc, on the side of a given interior point
  have key : ∀ c : ℂ, 0 < c.re → 0 < c.im → c.re + c.im < 1 → ℓ c ≠ 0 → ∀ z ∈ y '' Icc 0 1,
      ∀ W ∈ 𝓝 z, ∃ x ∈ W ∩ (idealTriangle \ y '' Icc 0 1), ∃ ε : ℝ, 0 < ε ∧ h x = ε * ℓ c := by
    rintro c hc1 hc2 hc3 hc4 _ ⟨u, hu, rfl⟩ W hW
    set w : ℂ := Φ (π (y u)) with hwdef
    have hwseg : w ∈ segment ℝ p q :=
      hΦL ▸ mem_image_of_mem Φ (mem_image_of_mem (fun u => π (y u)) hu)
    have hwT : w ∈ cornerTriangle := hΦT _ (hπT _ (hmem u hu).1)
    have hw0 : ℓ w = 0 := hℓseg w hwseg
    have hΨ : Continuous fun ε : ℝ => ι (Φ.symm (w + (ε : ℂ) * (c - w))) :=
      hιc.comp (Φ.symm.continuous.comp
        (continuous_const.add (Complex.continuous_ofReal.mul continuous_const)))
    have hΨ0 : ι (Φ.symm (w + ((0 : ℝ) : ℂ) * (c - w))) = y u := by
      rw [Complex.ofReal_zero, zero_mul, add_zero, hwdef, Φ.symm_apply_apply,
        hιπ _ (hmem u hu).1.2]
    have hW' : (fun ε : ℝ => ι (Φ.symm (w + (ε : ℂ) * (c - w)))) ⁻¹' W ∈ 𝓝 (0 : ℝ) :=
      hΨ.continuousAt.preimage_mem_nhds (by rwa [hΨ0])
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hW'
    set ε : ℝ := min (δ / 2) 1 with hεdef
    have hε0 : 0 < ε := lt_min (by positivity) one_pos
    have hε1 : ε ≤ 1 := min_le_right _ _
    have hεW : ι (Φ.symm (w + (ε : ℂ) * (c - w))) ∈ W := by
      refine hball ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hε0]
      exact (min_le_left _ _).trans_lt (by linarith)
    set wε : ℂ := w + (ε : ℂ) * (c - w) with hwεdef
    have hre : wε.re = (1 - ε) * w.re + ε * c.re := by
      simp [hwεdef]
      ring
    have him : wε.im = (1 - ε) * w.im + ε * c.im := by
      simp [hwεdef]
      ring
    have hwεint : wε ∈ interior cornerTriangle := by
      rw [hint]
      have h1ε : 0 ≤ 1 - ε := by linarith
      refine ⟨?_, ?_, ?_⟩
      · rw [hre]
        have := mul_nonneg h1ε hwT.1
        have := mul_pos hε0 hc1
        linarith
      · rw [him]
        have := mul_nonneg h1ε hwT.2.1
        have := mul_pos hε0 hc2
        linarith
      · rw [hre, him]
        have := mul_le_mul_of_nonneg_left hwT.2.2 h1ε
        have := mul_lt_mul_of_pos_left hc3 hε0
        linarith
    have hx' := hΦsymm _ hwεint
    rw [hint] at hx'
    have hxsum : ∑ i, ι (Φ.symm wε) i = 1 := by
      rw [hsum, hιv, hια, hιβ]
      ring
    have hhx : h (ι (Φ.symm wε)) = ε * ℓ c := by
      simp only [hhdef]
      rw [hπι, Φ.apply_symm_apply]
      have hw0' := hw0
      simp only [hℓdef] at hw0' ⊢
      rw [hre, him]
      linear_combination (1 - ε) * hw0'
    refine ⟨ι (Φ.symm wε), ⟨hεW, ⟨⟨fun i => ?_, hxsum⟩, fun i => ?_⟩, fun hmem' => ?_⟩,
      ε, hε0, hhx⟩
    · rcases hall i with rfl | rfl | rfl
      · rw [hιv]
        linarith [hx'.2.2]
      · rw [hια]
        exact hx'.1.le
      · rw [hιβ]
        exact hx'.2.1.le
    · rcases hall i with rfl | rfl | rfl
      · rw [hιv]
        linarith [hx'.1, hx'.2.1]
      · rw [hια]
        linarith [hx'.2.1, hx'.2.2]
      · rw [hιβ]
        linarith [hx'.1, hx'.2.2]
    · exact mul_ne_zero hε0.ne' hc4 (hhx ▸ harc _ hmem')
  have hP' : (0 : ℝ) < 1 - P := by linarith [hP.2]
  have hQ' : (0 : ℝ) < 1 - Q := by linarith [hQ.2]
  have hτ : (0 : ℝ) < (P + Q) / 2 := by linarith [hP.1, hQ.1]
  have hPQ : (0 : ℝ) < (1 - P) * (1 - Q) := mul_pos hP' hQ'
  refine ⟨fun x => h x / |h x|, ?_, fun x hx => ?_, fun z hz W hW => ⟨?_, ?_⟩,
    fun x hx hi => ?_⟩
  · exact hhc.continuousOn.div hhc.abs.continuousOn fun x hx => abs_ne_zero.2 (hne x hx)
  · rcases lt_or_gt_of_ne (hne x hx) with hlt | hgt
    · exact Or.inr (hs2 x hlt)
    · exact Or.inl (hs1 x hgt)
  · -- an interior point beyond the chord
    have hℓp : ℓ ⟨(1 + (P + Q) / 2) * ((1 - Q) / 2), (1 + (P + Q) / 2) * ((1 - P) / 2)⟩ =
        (P + Q) / 2 * ((1 - P) * (1 - Q)) := by
      simp only [hℓdef]
      ring
    obtain ⟨x, hx, ε, hε, hxε⟩ := key
      ⟨(1 + (P + Q) / 2) * ((1 - Q) / 2), (1 + (P + Q) / 2) * ((1 - P) / 2)⟩
      (mul_pos (by linarith) (by linarith)) (mul_pos (by linarith) (by linarith))
      (by
        change (1 + (P + Q) / 2) * ((1 - Q) / 2) + (1 + (P + Q) / 2) * ((1 - P) / 2) < 1
        nlinarith [mul_pos hτ hτ])
      (by rw [hℓp]; exact (mul_pos hτ hPQ).ne') z hz W hW
    exact ⟨x, hx, hs1 x (by rw [hxε, hℓp]; exact mul_pos hε (mul_pos hτ hPQ))⟩
  · -- an interior point between the corner and the chord
    have hℓn : ℓ ⟨(1 - Q) / 4, (1 - P) / 4⟩ = -((1 - P) * (1 - Q) / 2) := by
      simp only [hℓdef]
      ring
    obtain ⟨x, hx, ε, hε, hxε⟩ := key ⟨(1 - Q) / 4, (1 - P) / 4⟩ (by positivity)
      (by positivity)
      (by
        change (1 - Q) / 4 + (1 - P) / 4 < 1
        linarith [hP.1, hQ.1])
      (by rw [hℓn]; exact (neg_neg_of_pos (by positivity)).ne) z hz W hW
    exact ⟨x, hx, hs2 x (by
      rw [hxε, hℓn]
      exact mul_neg_of_pos_of_neg hε (neg_neg_of_pos (by positivity)))⟩
  · obtain ⟨i, hi⟩ := hi
    have hxs := hx.1.2
    rw [hsum] at hxs
    have hfix : Φ (π x) = π x := by
      refine hΦ _ fun hmem' => ?_
      rw [hint] at hmem'
      have h1 := hmem'.1
      have h2 := hmem'.2.1
      have h3 := hmem'.2.2
      rw [hπre] at h1
      rw [hπim] at h2
      rw [hπre, hπim] at h3
      rcases hall i with rfl | rfl | rfl <;> linarith
    have hhx : h x = (1 - P) * x α + (1 - Q) * x β - (1 - P) * (1 - Q) := by
      simp only [hhdef, hℓdef]
      rw [hfix, hπre, hπim]
    rw [hs3 x (hne x hx), hhx]
    constructor
    · intro hlt
      rcases hall i with rfl | rfl | rfl
      · exfalso
        have hβ : x β = 1 - x α := by linarith
        have heq : (1 - P) * x α + (1 - Q) * x β - (1 - P) * (1 - Q) =
            (1 - P) * Q * x α + (1 - Q) * P * x β := by
          rw [hβ]
          ring
        rw [heq] at hlt
        have h1 := mul_nonneg (mul_nonneg hP'.le hQ.1.le) (hx.1.1 α)
        have h2 := mul_nonneg (mul_nonneg hQ'.le hP.1.le) (hx.1.1 β)
        linarith
      · refine Or.inl ⟨hi, ?_⟩
        rw [hi, mul_zero, zero_add] at hlt
        have hβ : x β < 1 - P := by nlinarith
        linarith
      · refine Or.inr ⟨hi, ?_⟩
        rw [hi, mul_zero, add_zero] at hlt
        have hα : x α < 1 - Q := by nlinarith
        linarith
    · rintro (⟨hα0, hlt⟩ | ⟨hβ0, hlt⟩)
      · have hβ : x β = 1 - x v := by linarith
        rw [hα0, hβ]
        nlinarith
      · have hα : x α = 1 - x v := by linarith
        rw [hβ0, hα]
        nlinarith

/-- **The sign of a crosscut of the triangle.**  Let `y` be an arc of the ideal triangle which
runs from the side `a` to a different side `b` through the open triangle, and `v` the vertex
common to the two sides.  There is a function on the complement of the arc in the closed
triangle, continuous, with the values `1` and `-1`, which takes both values in every
neighbourhood of every point of the arc, and whose value at a point of the boundary of the
triangle is `-1` exactly when the point lies on one of the two sides, between the vertex `v`
and the end of the arc on this side. -/
theorem exists_sign_of_crosscut {y : ℝ → Fin 3 → ℝ} {a b v : Fin 3} (hab : a ≠ b)
    (hva : v ≠ a + 2) (hvb : v ≠ b + 2) (hc : ContinuousOn y (Icc 0 1))
    (hinj : InjOn y (Icc 0 1)) (hmem : ∀ u ∈ Icc (0 : ℝ) 1, y u ∈ idealTriangle)
    (hpos : ∀ u ∈ Ioo (0 : ℝ) 1, ∀ i, 0 < y u i) (h0 : y 0 (a + 2) = 0)
    (h1 : y 1 (b + 2) = 0) :
    ∃ s : (Fin 3 → ℝ) → ℝ,
      ContinuousOn s (stdSimplex ℝ (Fin 3) \ y '' Icc 0 1) ∧
      (∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, s x = 1 ∨ s x = -1) ∧
      (∀ z ∈ y '' Icc 0 1, ∀ W ∈ 𝓝 z,
        (∃ x ∈ W ∩ (idealTriangle \ y '' Icc 0 1), s x = 1) ∧
          ∃ x ∈ W ∩ (idealTriangle \ y '' Icc 0 1), s x = -1) ∧
      ∀ x ∈ stdSimplex ℝ (Fin 3) \ y '' Icc 0 1, (∃ i, x i = 0) →
        (s x = -1 ↔ (x (a + 2) = 0 ∧ y 0 v < x v) ∨ (x (b + 2) = 0 ∧ y 1 v < x v)) :=
  exists_sign_of_crosscut_of_ne hva hvb (fun h => hab (add_right_cancel h)) hc hinj hmem hpos
    h0 h1

end Surface
