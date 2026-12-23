/-
The lines behind the pages meet the handles in their planes.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.DistinctZeros
import Canon.Lemmas.SeibergWitten.HeegaardPlug.FineFields
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SmallHandles
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Thinning

/-!
# The lines of the curves in the handles

The lines that start in a curve of a Heegaard diagram run to the zero that belongs to it, in the
plane of its flat ball. So the lines of the curve that are in the ball of the handle are in its
plane, if the handle is small.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.HasCollar.eventually_snd_eq_zero`: lines in flat balls.
* `SeibergWitten.HeegaardPlug.IsAligning.holds_apply_two_eq_zero`: lines in handles.
* `SeibergWitten.HeegaardPlug.IsThinning.holds_handle_mem_target`: all other points of a handle are
  on lines as well.
-/

open Complex Filter HeegaardFloer Manifold Metric Set Topology
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L w : ℝ}

/-- The points of the flat ball about a zero are on the pages: at the distance `R` from the axis the
point with the angle `2 π x / w` and the height `y` is on the line with the coordinate `z` of the
collar. -/
theorem PlugField.HasCollar.exists_page_eq_angle {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {σ δ R₀ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    {C : Set S} {P : ℂ → S} (h : F.HasCollar σ w δ R₀ f C P) (hσ : |σ| = 1) (hw : 0 < w)
    (hδ : 0 < δ) {R y : ℝ} (hR : R ∈ Ioo 0 (min R₀ 1)) (hy : π * F.scale ^ 2 * |y| / w < δ)
    {z : ℂ} (hz : z.im = σ * (π * F.scale ^ 2 * R ^ 2 * y) / w) :
    |z.im| < δ ∧ ∃ t : ℝ, (P z, t) ∈ F.page.source ∧
      F.page (P z, t) = f (R * exp (2 * π * z.re / w * I), y) := by
  have hρ := F.scale_pos
  have hR0 := hR.1
  obtain ⟨hR1, hR2⟩ := lt_min_iff.1 hR.2
  have h3 : |z.im| = π * F.scale ^ 2 * |y| / w * R ^ 2 := by
    simp only [hz, abs_div, abs_mul, hσ, abs_pow, abs_of_pos hw, abs_of_pos hρ, abs_of_pos hR0,
      abs_of_pos Real.pi_pos]
    ring
  have h4 : |z.im| < δ * R ^ 2 := h3 ▸ mul_lt_mul_of_pos_right hy (pow_pos hR0 2)
  have h5 : flatPoint σ F.scale w R z = (R * exp (2 * π * z.re / w * I), y) := by
    have h6 : σ ^ 2 = 1 := by rw [← sq_abs, hσ, one_pow]
    refine Prod.ext rfl ?_
    simp only [flatPoint, hz]
    field_simp
    rw [h6, one_mul]
  obtain ⟨-, h6⟩ := h.exists_page_eq z R hR0 hR1.le h4
  exact ⟨h4.trans_le (mul_le_of_le_one_right hδ.le (pow_le_one₀ hR0.le hR2.le)), h5 ▸ h6⟩

/-- Near a zero the points of the flat ball are on the pages, except on its axis. -/
theorem PlugField.HasCollar.exists_page_eq_of_ne {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {σ δ R₀ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    {C : Set S} {P : ℂ → S} (h : F.HasCollar σ w δ R₀ f C P) (hσ : |σ| = 1) (hw : 0 < w)
    (hδ : 0 < δ) {q : ℂ × ℝ} (hq : q.1 ≠ 0) (hq1 : ‖q.1‖ < min R₀ 1)
    (hq2 : π * F.scale ^ 2 * |q.2| / w < δ) :
    ∃ (z : ℂ) (t : ℝ), |z.im| < δ ∧ z.im = σ * (π * F.scale ^ 2 * ‖q.1‖ ^ 2 * q.2) / w ∧
      (P z, t) ∈ F.page.source ∧ F.page (P z, t) = f q := by
  obtain ⟨h1, t, h2, h3⟩ := h.exists_page_eq_angle hσ hw hδ ⟨norm_pos_iff.2 hq, hq1⟩ hq2
    (z := ⟨w * arg q.1 / (2 * π), σ * (π * F.scale ^ 2 * ‖q.1‖ ^ 2 * q.2) / w⟩) rfl
  have h4 : (2 * π * (w * arg q.1 / (2 * π) : ℝ) / w : ℂ) = arg q.1 := by
    have hw' : (w : ℂ) ≠ 0 := ofReal_ne_zero.2 hw.ne'
    push_cast
    field_simp
  rw [h4, norm_mul_exp_arg_mul_I] at h3
  exact ⟨_, t, h1, rfl, h2, h3⟩

/-- The sizes of the points near a zero. -/
private theorem eventually_lt {w δ R₀ : ℝ} (hδ : 0 < δ) (hR₀ : 0 < R₀) (ρ : ℝ) :
    ∀ᶠ q : ℂ × ℝ in 𝓝 0, ‖q.1‖ < min R₀ 1 ∧ π * ρ ^ 2 * |q.2| / w < δ :=
  ((by fun_prop : ContinuousAt (fun q : ℂ × ℝ => ‖q.1‖) 0).eventually_lt_const
    (by simp [hR₀])).and
      ((by fun_prop : ContinuousAt (fun q : ℂ × ℝ => π * ρ ^ 2 * |q.2| / w) 0).eventually_lt_const
        (by simp [hδ]))

/-- The lines of the curve of a zero are in the plane of its flat ball. -/
theorem PlugField.HasCollar.eventually_snd_eq_zero [T2Space S] {thin : Set (S × ℝ)}
    {F : PlugField o ι a b c thin T L} {σ δ R₀ : ℝ} {f : OpenPartialHomeomorph (ℂ × ℝ) M}
    {C : Set S} {P : ℂ → S} (h : F.HasCollar σ w δ R₀ f C P) (hf : 0 ∈ f.source) (hσ : |σ| = 1)
    (hw : 0 < w) (hδ : 0 < δ) (hR₀ : 0 < R₀) :
    ∀ᶠ q in 𝓝 (0 : ℂ × ℝ), ∀ r t : ℝ, (P r, t) ∈ F.page.source → F.page (P r, t) = f q →
      q.2 = 0 := by
  filter_upwards [eventually_lt (w := w) hδ hR₀ F.scale, f.open_source.mem_nhds hf]
    with q ⟨h1, h2⟩ hq r t hr hrq
  have hδ' (x : ℝ) : |(x : ℂ).im| < δ := by simpa using hδ
  by_cases hq1 : q.1 = 0
  · -- Near a point of the axis there are points of all lines.
    set x : ℝ := r + w / 2
    let z (R : ℝ) : ℂ := ⟨x, σ * (π * F.scale ^ 2 * R ^ 2 * q.2) / w⟩
    set y : ℝ → ℂ × ℝ := fun R => (R * exp (2 * π * x / w * I), q.2)
    have h3 : Tendsto y (𝓝[>] 0) (𝓝 q) := by
      have h3 : Continuous y := by fun_prop
      exact (h3.tendsto' 0 q (Prod.ext (by simp [y, hq1]) rfl)).mono_left nhdsWithin_le_nhds
    have h4 : Tendsto (fun R => (F.page.symm (f (y R))).1) (𝓝[>] 0) (𝓝 (P r)) := by
      have h4 := (F.page.symm.continuousAt (F.page.map_source hr)).tendsto
      rw [F.page.left_inv hr, hrq] at h4
      exact ((continuous_fst.tendsto _).comp (h4.comp (f.continuousAt hq))).comp h3
    have h5 : Tendsto (fun R => P (z R)) (𝓝[>] 0) (𝓝 (P x)) := by
      have h5 : Continuous z := by
        simp only [z, mk_eq_add_mul_I]
        fun_prop
      have h6 : ContinuousAt P x := (h.isCollar.contMDiffOn.continuousOn).continuousAt
        ((isOpen_lt (by fun_prop) continuous_const).mem_nhds (hδ' x))
      exact (h6.tendsto.comp (h5.tendsto' 0 x (by simp [z, Complex.ext_iff]))).mono_left
        nhdsWithin_le_nhds
    have h6 : (fun R => (F.page.symm (f (y R))).1) =ᶠ[𝓝[>] 0] fun R => P (z R) := by
      filter_upwards [Ioo_mem_nhdsGT (lt_min hR₀ one_pos)] with R hR
      obtain ⟨-, t', h6, h7⟩ := h.exists_page_eq_angle hσ hw hδ hR h2 (z := z R) rfl
      rw [← h7, F.page.left_inv h6]
    obtain ⟨n, hn⟩ := (h.isCollar.eq_iff r x (hδ' r) (hδ' x)).1
      (tendsto_nhds_unique (h4.congr' h6) h5)
    have h7 : w / 2 = n * w := by
      have h7 := congrArg re hn
      simpa [x] using h7
    have h8 : (2 * n : ℝ) = 1 := by
      field_simp at h7
      linarith
    norm_cast at h8
    omega
  · obtain ⟨z, t', h3, h4, h5, h6⟩ := h.exists_page_eq_of_ne hσ hw hδ hq1 h1 h2
    obtain ⟨n, hn⟩ := (h.isCollar.eq_iff _ r h3 (hδ' r)).1
      (congrArg Prod.fst (F.page.injOn h5 hr (h6.trans hrq.symm)))
    have h7 : σ * (π * F.scale ^ 2 * ‖q.1‖ ^ 2 * q.2) / w = 0 := by
      simpa [h4] using (congrArg im hn).symm
    have h8 : σ ≠ 0 := fun h => by simp [h] at hσ
    simpa [h8, F.scale_pos.ne', hw.ne', hq1, Real.pi_ne_zero] using h7

variable {thin : ℕ → Set (S × ℝ)} {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M}
  {P : Fin g ⊕ Fin g → ℂ → S} {ν : Fin g ⊕ Fin g → ℂ × ℝ → ℂ} {ε δ : ℕ → ℝ} {δ' R₀ : ℝ}
  {C : Fin g ⊕ Fin g → Set S}

/-- **The lines of the curves in the handles** of fine fields are in the planes of the handles. -/
theorem IsAligning.holds_apply_two_eq_zero [T2Space S] {δ₀ : ℝ} (hA : IsAligning F w A P ν ε δ δ₀)
    (hF : IsThinning F) (hw : 0 < w) (hδ : 0 < δ') (hR₀ : 0 < R₀) (hP : ∀ j,
      (F 0).HasCollar (zeroSign j) w δ' R₀ (Sum.elim (F 0).lower (F 0).upper j) (C j) (P j)) :
    HoldsForFineFields F w A P ν ε δ fun {_ _ _ _ B} _ N => ∀ j, ∀ p ∈ ball 0 B, ∀ r : ℝ,
      ∀ t ∈ Ico 0 (N.delay j), N.line j (r, t) = N.handle j p → p 2 = 0 := by
  obtain ⟨r₀, hr₀, h1⟩ := Metric.eventually_nhds_iff_ball.1 <| eventually_all.2 fun j =>
    (hP j).eventually_snd_eq_zero ((F 0).zero_mem_source j) (by cases j <;> simp [zeroSign]) hw hδ
      hR₀
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ _ _ _ => .of_forall fun n =>
    .of_forall fun α H' _ _ => .of_forall fun B => .of_forall fun η => ?_⟩
  have hρ := (F 0).scale_pos
  filter_upwards [AlignedField.eventually_sq_mul_lt B
    (by positivity : 0 < (F 0).scale ^ 2 * r₀ ^ 3)] with μ hμ N hN j p hp r t ht h
  obtain ⟨q, rfl⟩ := exists_spacePoint p
  obtain ⟨l, α, hl, h2⟩ := hN.exists_apply_eq hr₀.le hμ j
  obtain ⟨h3, h4⟩ := h2 q hp
  obtain ⟨t', h5, h6⟩ := N.exists_page_eq_line j (r, t) ⟨⟨by linarith [hA.pos_right n, ht.1], ht.2⟩,
    by simpa using mul_pos (hA.pos_right n) (Real.exp_pos _)⟩
  rw [hF.page_eq n] at h5 h6
  exact (mul_eq_zero.1 (h1 _ h3 j r t' h5 (h6.trans (h.trans h4)))).resolve_left hl.ne'

/-- **The handles of fine fields** are on the pages, except for the points of the third axis. -/
theorem IsThinning.holds_handle_mem_target (hF : IsThinning F) (hw : 0 < w) (hδ : 0 < δ')
    (hR₀ : 0 < R₀) (hP : ∀ j,
      (F 0).HasCollar (zeroSign j) w δ' R₀ (Sum.elim (F 0).lower (F 0).upper j) (C j) (P j)) :
    HoldsForFineFields F w A P ν ε δ fun {n _ _ _ B} _ N => ∀ j, ∀ p : ℂ × ℝ, p.1 ≠ 0 →
      spacePoint p ∈ ball 0 B → N.handle j (spacePoint p) ∈ (F n).page.target := by
  obtain ⟨r₀, hr₀, h1⟩ := Metric.eventually_nhds_iff_ball.1 (eventually_lt (w := w) hδ hR₀
    (F 0).scale)
  refine .of_isFlat ⟨0, 0, 1, one_pos, fun l d H a₀ a₁ b₁ _ _ _ _ _ => .of_forall fun n =>
    .of_forall fun α H' _ _ => .of_forall fun B => .of_forall fun η => ?_⟩
  have hρ := (F 0).scale_pos
  filter_upwards [AlignedField.eventually_sq_mul_lt B
    (by positivity : 0 < (F 0).scale ^ 2 * r₀ ^ 3)] with μ hμ N hN j p hp0 hp
  obtain ⟨l, α, hl, h2⟩ := hN.exists_apply_eq hr₀.le hμ j
  obtain ⟨h3, h4⟩ := h2 p hp
  obtain ⟨z, t, -, -, h5, h6⟩ := (hP j).exists_page_eq_of_ne (by cases j <;> simp [zeroSign]) hw hδ
    (mul_ne_zero (mul_ne_zero (ofReal_ne_zero.2 hl.ne') (exp_ne_zero _)) hp0) (h1 _ h3).1
    (h1 _ h3).2
  rw [h4, hF.page_eq n, ← h6]
  exact (F 0).page.map_source h5

end SeibergWitten.HeegaardPlug
