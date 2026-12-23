/-
Fronts of one size at the zeros of a field of the plug.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.HandlePlace
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCollar
import Canon.Lemmas.SeibergWitten.HeegaardPlug.TurnedCollar

/-!
# Fronts

The pages of a field of the plug can be ended inside small balls about the zeros, at the same time
before or behind each of them.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.time`: the time of a point of the handles.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_isFront`
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}
  (F : PlugField o ι a b c thin T L) {w δ R₀ : ℝ}

namespace PlugField

/-- The time of a point of the handles. -/
def time (x : M) : ℝ := 3 / 2 + T / (2 * π) * arg (F.winding x * exp ((-(3 * π / T) : ℝ) * I))

variable {F}

theorem time_eq (hT : 6 < T) {x : M} {t : ℝ} (ht : t ∈ Ioo (3 / 4 : ℝ) (9 / 4))
    (h : F.winding x = exp (2 * π / T * (t * I))) : F.time x = t ∧ ContinuousAt F.time x := by
  have hT0 : 0 < T := by linarith
  have h1 : F.winding x * exp ((-(3 * π / T) : ℝ) * I) =
      exp ((2 * π / T * (t - 3 / 2) : ℝ) * I) := by
    rw [h, ← exp_add]
    congr 1
    push_cast
    field_simp
    ring
  have h2 : |2 * π / T * (t - 3 / 2)| < π / 2 := by
    have h3 : |t - 3 / 2| < 3 / 4 := abs_lt.2 ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rw [abs_mul, abs_of_pos (by positivity), div_mul_eq_mul_div, div_lt_iff₀ hT0]
    nlinarith [Real.pi_pos]
  have h3 := abs_lt.1 h2
  constructor
  · rw [time, h1, arg_exp_mul_I, (toIocMod_eq_self _).2 ⟨by linarith [Real.pi_pos],
      by linarith [Real.pi_pos]⟩]
    field_simp
    ring
  · refine continuousAt_const.add (continuousAt_const.mul ((continuousAt_arg ?_).comp
      (F.contMDiff_winding.continuous.continuousAt.mul continuousAt_const)))
    rw [h1, mem_slitPlane_iff, exp_ofReal_mul_I_re]
    exact .inl (Real.cos_pos_of_mem_Ioo h3)

/-- The time of a point of the handles is that of its page. -/
theorem time_page (hT : 6 < T) {q : S × ℝ} (hq : q ∈ F.page.source) (h : F.page q ∈ F.handles) :
    F.time (F.page q) = q.2 := by
  obtain ⟨t, -, h1⟩ := F.winding_handles _ h
  have hT0 : 0 < T := by linarith
  have h2 : F.height q.1 = 0 := by
    have h3 := congrArg norm ((F.winding_page _ hq).symm.trans h1)
    have h4 (h s : ℝ) : (2 * π / T * (h + s * I) : ℂ).re = 2 * π / T * h := by
      have h5 : (2 * π / T * (h + s * I) : ℂ) =
          ((2 * π / T * h : ℝ) : ℂ) + (2 * π / T * s : ℝ) * I := by
        push_cast
        ring
      simp [h5]
    have h5 := h4 0 t
    rw [ofReal_zero, zero_add, mul_zero] at h5
    rw [norm_exp, norm_exp, h4, h5, Real.exp_zero, Real.exp_eq_one_iff] at h3
    exact (mul_eq_zero.1 h3).resolve_left (by positivity)
  have h3 := F.winding_page _ hq
  rw [h2, ofReal_zero, zero_add] at h3
  rw [F.page_source] at hq
  exact (time_eq hT hq.2.1 h3).1

/-- The balls about the zeros are handles. -/
theorem handles_mem_nhds (j : Fin g ⊕ Fin g) {x : M}
    (hx : x ∈ (Sum.elim F.lower F.upper j).target) : F.handles ∈ 𝓝 x :=
  mem_of_superset ((Sum.elim F.lower F.upper j).open_target.mem_nhds hx) (F.target_subset j)

/-- The time of a zero. -/
theorem time_zero (hD : IsPlugDiagram a b c T) (j : Fin g ⊕ Fin g) :
    F.time (Sum.elim F.lower F.upper j 0) = (3 - zeroSign j) / 2 ∧
      ContinuousAt F.time (Sum.elim F.lower F.upper j 0) := by
  refine time_eq hD.lt ?_ (F.winding_zero hD j)
  rcases j with i | i <;> norm_num [zeroSign]

/-- The time at which a line of a collar has the distance `R` from the axis of the flat ball. -/
theorem HasCollar.page_time (hD : IsPlugDiagram a b c T) {j : Fin g ⊕ Fin g} {C : Set S} {P : ℂ → S}
    (h : F.HasCollar (zeroSign j) w δ R₀ (Sum.elim F.lower F.upper j) C P) {z : ℂ} {R : ℝ}
    (hR : R ∈ Ioc 0 R₀) (hz : |z.im| < δ * R ^ 2) :
    let x := Sum.elim F.lower F.upper j (flatPoint (zeroSign j) F.scale w R z)
    (P z, F.time x) ∈ F.page.source ∧ F.page (P z, F.time x) = x ∧ ContinuousAt F.time x := by
  intro x
  obtain ⟨h1, t, h2, h3⟩ := h.exists_page_eq z R hR.1 hR.2 hz
  have h4 : F.handles ∈ 𝓝 x := F.handles_mem_nhds j ((Sum.elim F.lower F.upper j).map_source h1)
  have h5 : F.page (P z, t) ∈ F.handles := h3 ▸ mem_of_mem_nhds h4
  have h6 : F.time x = t := (congrArg F.time h3.symm).trans (time_page hD.lt h2 h5)
  obtain ⟨t', ht', h7⟩ := F.winding_handles x (mem_of_mem_nhds h4)
  exact ⟨h6 ▸ h2, h6 ▸ h3, (time_eq hD.lt ht' h7).2⟩

/-- The lines of a collar cross the pages near the zero. -/
theorem HasCollar.exists_forall_page_eq (hD : IsPlugDiagram a b c T) (hw : 0 < w) (hδ : 0 < δ)
    (hR₀ : 0 < R₀) {j : Fin g ⊕ Fin g} {P : ℂ → S}
    (h : F.HasCollar (zeroSign j) w δ R₀ (Sum.elim F.lower F.upper j) (range (Sum.elim a b j)) P) :
    ∃ m > 0, ∀ ε ∈ Ioo 0 m, ∀ᶠ δ₁ in 𝓝[>] (0 : ℝ), ∀ (z : ℂ) (t : ℝ), |z.im| < δ₁ →
      t ∈ Icc (-δ₁) δ₁ → ∃ R ∈ Ioc 0 R₀, 16 * δ₁ < δ * R ^ 2 ∧
        (P z, 3 / 2 - zeroSign j * (1 / 2 - ε) - zeroSign j * t) ∈ F.page.source ∧
          F.page (P z, 3 / 2 - zeroSign j * (1 / 2 - ε) - zeroSign j * t) =
            Sum.elim F.lower F.upper j (flatPoint (zeroSign j) F.scale w R z) := by
  have hσ : zeroSign j = 1 ∨ zeroSign j = -1 := by
    rcases j with i | i
    exacts [Or.inl rfl, Or.inr rfl]
  have hσσ : zeroSign j * zeroSign j = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
  let G (R : ℝ) (z : ℂ) : ℝ := zeroSign j * (F.time (Sum.elim F.lower F.upper j
    (flatPoint (zeroSign j) F.scale w R z)) - (3 - zeroSign j) / 2)
  have hG0 (x : ℝ) : 0 < G R₀ x := by
    have hx : |(x : ℂ).im| < δ * R₀ ^ 2 := by
      rw [ofReal_im, abs_zero]
      positivity
    have h1 := (h.page_time hD ⟨hR₀, le_rfl⟩ hx).1
    have h2 := (h.isCollar.mem_iff x (by simpa using hδ)).2 (ofReal_im x)
    rw [F.page_source] at h1
    rcases j with i | i
    · have h3 := not_le.1 fun h => h1.2.2.1 h i h2
      norm_num [G, zeroSign] at h3 ⊢
      exact h3
    · have h3 := not_le.1 fun h => h1.2.2.2 h i h2
      norm_num [G, zeroSign] at h3 ⊢
      exact h3
  have hGw (R : ℝ) (z : ℂ) (n : ℤ) : G R (z + n * w) = G R z := by
    simp only [G, flatPoint_add hw.ne']
  have hGc {R : ℝ} (hR : R ∈ Ioc 0 R₀) {z : ℂ} (hz : |z.im| < δ * R ^ 2) :
      ContinuousAt (fun q : ℝ × ℂ => G q.1 q.2) (R, z) := by
    have h1 : ContinuousAt (fun q : ℝ × ℂ => flatPoint (zeroSign j) F.scale w q.1 q.2) (R, z) := by
      have h2 : π * F.scale ^ 2 * R ^ 2 ≠ 0 := by
        have h3 := F.scale_pos
        have h4 : 0 < R := hR.1
        positivity
      unfold flatPoint
      refine ContinuousAt.prodMk (by fun_prop) (ContinuousAt.div (by fun_prop) (by fun_prop) h2)
    have h2 := (Sum.elim F.lower F.upper j).continuousAt (h.exists_page_eq z R hR.1 hR.2 hz).1
    have h3 := (h.page_time hD hR hz).2.2
    exact continuousAt_const.mul ((ContinuousAt.comp (x := (R, z)) (g := F.time) h3
      (ContinuousAt.comp (x := (R, z)) h2 h1)).sub continuousAt_const)
  -- all lines reach a time behind the zero
  obtain ⟨x₀, -, hx₀⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 hw.le)
    (f := fun x : ℝ => G R₀ x) fun x _ => by
      have hx : |(x : ℂ).im| < δ * R₀ ^ 2 := by
        rw [ofReal_im, abs_zero]
        positivity
      exact (ContinuousAt.comp (x := x) (f := fun x : ℝ => (R₀, (x : ℂ))) (hGc ⟨hR₀, le_rfl⟩ hx)
        (by fun_prop)).continuousWithinAt
  have hm (x : ℝ) : G R₀ x₀ ≤ G R₀ x := by
    have h1 : Function.Periodic (fun x : ℝ => G R₀ x) w := fun x => by
      simpa using hGw R₀ x 1
    obtain ⟨y, hy, hxy⟩ := h1.exists_mem_Ico₀ hw x
    rw [hxy]
    exact hx₀ ⟨hy.1, hy.2.le⟩
  obtain ⟨r, hr, h1⟩ := exists_strip hw (Q := fun z _ => G R₀ x₀ / 2 < G R₀ z)
    (fun m n z z' => by simp only [hGw, imp_self]) fun x x' => by
      have hx : |(x : ℂ).im| < δ * R₀ ^ 2 := by
        rw [ofReal_im, abs_zero]
        positivity
      have h1 : ContinuousAt (fun p : ℂ × ℂ => G R₀ p.1) (↑x, ↑x') :=
        ContinuousAt.comp (x := ((x : ℂ), (x' : ℂ))) (f := fun p : ℂ × ℂ => (R₀, p.1))
          (hGc ⟨hR₀, le_rfl⟩ hx) (by fun_prop)
      exact h1.eventually_const_lt (by linarith [hm x, hG0 x₀])
  refine ⟨G R₀ x₀ / 4, by linarith [hG0 x₀], fun ε hε => ?_⟩
  -- near the zero they have not yet reached it
  obtain ⟨h2, h3⟩ := F.time_zero hD j
  have h4 : {x | |F.time x - (3 - zeroSign j) / 2| < ε / 2} ∈ 𝓝 (Sum.elim F.lower F.upper j 0) := by
    refine (h3.sub continuousAt_const).abs.eventually_lt_const ?_
    change |F.time (Sum.elim F.lower F.upper j 0) - (3 - zeroSign j) / 2| < ε / 2
    rw [h2, sub_self, abs_zero]
    linarith [hε.1]
  obtain ⟨r', hr', h5⟩ := exists_forall_flatPoint_mem (F.zero_mem_source j) hσ hw F.scale_pos h4
  set R₁ := min r' R₀
  have hR₁ : 0 < R₁ := lt_min hr' hR₀
  have h6 {x : ℝ} (hx : 0 < x) : ∀ᶠ δ₁ in 𝓝[>] (0 : ℝ), δ₁ < x :=
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  filter_upwards [h6 hr, h6 (by positivity : 0 < δ * R₁ ^ 2 / 16), h6 (half_pos hε.1),
    h6 (by positivity : 0 < r' * R₁ ^ 2)] with δ₁ h7 h8 h9 h10 z t hz ht
  have h11 {R : ℝ} (hR : R₁ ≤ R) : 16 * δ₁ < δ * R ^ 2 := by
    have h12 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hR₁.le hR 2) hδ.le
    linarith
  have h12 {R : ℝ} (hR : R₁ ≤ R) : |z.im| < δ * R ^ 2 := by
    linarith [h11 hR, abs_nonneg z.im]
  have h13 : G R₁ z ≤ ε - t := by
    have h14 := h5 z R₁ ⟨hR₁, min_le_left _ _⟩ (hz.trans h10)
    have h15 : G R₁ z ≤ |F.time (Sum.elim F.lower F.upper j
        (flatPoint (zeroSign j) F.scale w R₁ z)) - (3 - zeroSign j) / 2| := by
      refine (le_abs_self _).trans_eq ?_
      have h16 : |zeroSign j| = 1 := by rcases hσ with h | h <;> rw [h] <;> norm_num
      rw [abs_mul, h16, one_mul]
    have h16 : |F.time (Sum.elim F.lower F.upper j
        (flatPoint (zeroSign j) F.scale w R₁ z)) - (3 - zeroSign j) / 2| < ε / 2 := h14
    linarith [ht.2]
  have h14 : ε - t ≤ G R₀ z := by
    linarith [h1 z z (hz.trans h7) (hz.trans h7), hε.2, ht.1, hG0 x₀]
  obtain ⟨R, hR, h15⟩ := intermediate_value_Icc (min_le_right r' R₀) (f := fun R => G R z)
    (fun R hR => (ContinuousAt.comp (x := R) (f := fun R => (R, z))
      (hGc ⟨hR₁.trans_le hR.1, hR.2⟩ (h12 hR.1)) (by fun_prop)).continuousWithinAt) ⟨h13, h14⟩
  have h16 : F.time (Sum.elim F.lower F.upper j (flatPoint (zeroSign j) F.scale w R z)) =
      3 / 2 - zeroSign j * (1 / 2 - ε) - zeroSign j * t := by
    simp only [G] at h15
    linear_combination zeroSign j * h15 - (F.time (Sum.elim F.lower F.upper j
      (flatPoint (zeroSign j) F.scale w R z)) - (3 - zeroSign j) / 2) * hσσ
  have h17 := h.page_time hD ⟨hR₁.trans_le hR.1, hR.2⟩ (h12 hR.1)
  simp only [h16] at h17
  exact ⟨R, ⟨hR₁.trans_le hR.1, hR.2⟩, h11 hR.1, h17.1, h17.2.1⟩

variable (F) in
/-- **Fronts of one size**: the pages can be ended inside small balls about the zeros. -/
theorem exists_isFront [T2Space M] [CompactSpace M] (hD : IsPlugDiagram a b c T)
    (hw : 0 < w) (hδ : 0 < δ) (hR₀ : 0 < R₀) {P : Fin g ⊕ Fin g → ℂ → S}
    (hP : ∀ j, F.HasCollar (zeroSign j) w δ R₀ (Sum.elim F.lower F.upper j)
      (range (Sum.elim a b j)) (P j)) {W : Set M} (hW : ∀ j, W ∈ 𝓝 (Sum.elim F.lower F.upper j 0))
    {ε₀ : ℝ} (hε₀ : 0 < ε₀) :
    ∃ ε ∈ Ioo 0 ε₀, ∃ δ₁ > 0, 8 * δ₁ ≤ ε ∧ ∃ δ' ∈ Ioc 0 δ, ∃ R' ∈ Ioc 0 R₀, ∃ A ⊆ W, IsClosed A ∧
      (∀ x ∈ A, ∃ t : ℝ, (|t - 1| < ε₀ ∨ |t - 2| < ε₀) ∧
        F.winding x = exp (2 * π / T * (t * I))) ∧
      (∀ q ∈ F.page.source, q.2 ∈ Ioo (1 + ε) (2 - ε) → F.page q ∉ A) ∧
      ∀ j, F.IsFront A (zeroSign j) w δ' R' δ₁ (3 / 2 - zeroSign j * (1 / 2 - ε))
        (Sum.elim F.lower F.upper j) (P j) := by
  have hσ (j : Fin g ⊕ Fin g) : zeroSign j = 1 ∨ zeroSign j = -1 := by
    rcases j with i | i
    exacts [Or.inl rfl, Or.inr rfl]
  have h0 : ∀ᶠ r in 𝓝[>] (0 : ℝ), 0 < r := self_mem_nhdsWithin
  have h1 {x : ℝ} (hx : 0 < x) : ∀ᶠ r in 𝓝[>] (0 : ℝ), r < x :=
    (eventually_lt_nhds hx).filter_mono nhdsWithin_le_nhds
  -- small neighbourhoods of the zeros
  have h2 (j : Fin g ⊕ Fin g) : W ∩ F.handles ∩ {x | |F.time x - (3 - zeroSign j) / 2| < ε₀} ∈
      𝓝 (Sum.elim F.lower F.upper j 0) := by
    refine inter_mem (inter_mem (hW j) (F.handles_mem_nhds j
      ((Sum.elim F.lower F.upper j).map_source (F.zero_mem_source j)))) ?_
    refine ((F.time_zero hD j).2.sub continuousAt_const).abs.eventually_lt_const ?_
    change |F.time (Sum.elim F.lower F.upper j 0) - (3 - zeroSign j) / 2| < ε₀
    rwa [(F.time_zero hD j).1, sub_self, abs_zero]
  choose V hV hVc hVW using fun j => exists_mem_nhds_isClosed_subset (h2 j)
  choose r hr hrV using fun j => exists_forall_flatPoint_mem (F.zero_mem_source j) (hσ j) hw
    F.scale_pos (interior_mem_nhds.2 (hV j))
  obtain ⟨s, hs, hsδ, hsR, hsr⟩ := (h0.and ((h1 hδ).and ((h1 hR₀).and
    (eventually_all.2 fun j => h1 (hr j))))).exists
  have h3 (j : Fin g ⊕ Fin g) := (hP j).mono hsδ.le hsR.le
  choose m hm h4 using fun j => (h3 j).exists_forall_page_eq hD hw hs hs
  obtain ⟨ε, hε, hεε, hεm⟩ := (h0.and ((h1 hε₀).and (eventually_all.2 fun j => h1 (hm j)))).exists
  obtain ⟨δ₁, hδ₁, hδε, h5⟩ := (h0.and ((h1 (by positivity : 0 < ε / 8)).and
    (eventually_all.2 fun j => h4 j ε ⟨hε, hεm j⟩))).exists
  have hcont (x : M) (hx : x ∈ F.handles) : ContinuousAt F.time x := by
    obtain ⟨t, ht, h6⟩ := F.winding_handles x hx
    exact (time_eq hD.lt ht h6).2
  refine ⟨ε, ⟨hε, hεε⟩, δ₁, hδ₁, by linarith, s, ⟨hs, hsδ.le⟩, s, ⟨hs, hsR.le⟩,
    ⋃ j, V j ∩ F.time ⁻¹' {t | zeroSign j * (t - (3 - zeroSign j) / 2) ≤ ε},
    iUnion_subset fun j x hx => (hVW j hx.1).1.1, ?_, fun x hx => ?_, fun q hq hqt h => ?_,
    fun j => ⟨h5 j, fun z R t hR hz ht h h6 => ?_⟩⟩
  · refine isClosed_iUnion_of_finite fun j => ContinuousOn.preimage_isClosed_of_isClosed
      (fun x hx => (hcont x (hVW j hx).1.2).continuousWithinAt) (hVc j)
        (isClosed_le (by fun_prop) continuous_const)
  · obtain ⟨j, hj, -⟩ := mem_iUnion.1 hx
    obtain ⟨⟨-, h6⟩, h7⟩ := hVW j hj
    obtain ⟨t, ht, h8⟩ := F.winding_handles x h6
    rw [mem_ofPred, (time_eq hD.lt ht h8).1] at h7
    refine ⟨t, ?_, h8⟩
    rcases j with i | i <;> norm_num [zeroSign] at h7
    exacts [.inl h7, .inr h7]
  · obtain ⟨j, hj, h6⟩ := mem_iUnion.1 h
    rw [mem_preimage, time_page hD.lt hq (hVW j hj).1.2] at h6
    rcases j with i | i <;> norm_num [zeroSign] at h6 <;> linarith [hqt.1, hqt.2]
  · have h7 := hrV j z R ⟨hR.1, hR.2.trans (hsr j).le⟩
      (hz.trans_le (mul_le_mul_of_nonneg_right (hsr j).le (sq_nonneg R)))
    rw [← h] at h7
    have h8 := (hVW j (interior_subset h7)).1.2
    have h9 : zeroSign j * (F.time (F.page (P j z, t)) - (3 - zeroSign j) / 2) < ε := by
      rw [time_page hD.lt ht h8]
      rcases hσ j with hj | hj <;> rw [hj] at h6 ⊢ <;> linarith
    refine mem_interior_iff_mem_nhds.2 (mem_of_superset (inter_mem (mem_interior_iff_mem_nhds.1 h7)
      ?_) (subset_iUnion (fun j => V j ∩ F.time ⁻¹'
        {t | zeroSign j * (t - (3 - zeroSign j) / 2) ≤ ε}) j))
    exact ((continuousAt_const.mul ((hcont _ h8).sub continuousAt_const)).eventually_lt_const
      h9).mono fun _ => le_of_lt

end PlugField

end SeibergWitten.HeegaardPlug
