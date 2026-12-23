/-
The lines of the field of a plug near the short orbit.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortOrbit
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Visible

/-!
# Lines near the short orbit

The lines of the field of a plug turn about the short orbit with constant speed. They do not meet
the lines through the Heegaard surface, except those near the basepoint.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.turn`: coordinates along the lines.

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.exists_winding_turn`: the complex time.
* `SeibergWitten.HeegaardPlug.PlugField.page_ne_short`: the lines through the surface.
* `SeibergWitten.HeegaardPlug.IsPlugSequence.mfderiv_turn`: the lines for a sequence of fields.
-/

open Complex Filter Manifold Metric Set Topology SeibergWitten.VortexLine
open scoped ContDiff Manifold Real

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {T L : ℝ}

namespace PlugField

variable {thin : Set (S × ℝ)} (F : PlugField o ι a b c thin T L) {q : ℂ × ℝ}

/-- Coordinates of the tube in which the lines are constant. -/
def turn (q : ℂ × ℝ) : ℝ × ℂ := (q.2, exp (q.2 * F.short.rotation 0 * I) * q.1)

theorem norm_turn (q : ℂ × ℝ) : ‖(F.turn q).2‖ = ‖q.1‖ := norm_exp_rotation _ _ _

/-- These coordinates as a diffeomorphism. -/
def turnDiffeomorph : (ℂ × ℝ) ≃ₘ⟮𝓘(ℝ, ℂ × ℝ), 𝓘(ℝ, ℝ × ℂ)⟯ (ℝ × ℂ) where
  toFun := F.turn
  invFun p := (exp (-(p.1 * F.short.rotation 0 * I)) * p.2, p.1)
  left_inv q := Prod.ext (by simp [turn, ← mul_assoc, ← exp_add]) rfl
  right_inv q := Prod.ext rfl (by simp [turn, ← mul_assoc, ← exp_add])
  contMDiff_toFun := by
    have h : ContDiff ℝ ∞ fun q : ℂ × ℝ => (q.2 : ℂ) := ofRealCLM.contDiff.comp contDiff_snd
    exact (contDiff_snd.prodMk (((h.mul contDiff_const).mul contDiff_const).cexp.mul
      contDiff_fst)).contMDiff
  contMDiff_invFun := by
    have h : ContDiff ℝ ∞ fun q : ℝ × ℂ => (q.1 : ℂ) := ofRealCLM.contDiff.comp contDiff_fst
    exact ((((h.mul contDiff_const).mul contDiff_const).neg.cexp.mul contDiff_snd).prodMk
      contDiff_fst).contMDiff

theorem isLocalDiffeomorphAt_turn (hq : ‖q.1‖ < F.short.radius) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ × ℝ) (𝓡 3) ∞ (fun q => F.short (F.turn q)) q :=
  (F.turnDiffeomorph.isLocalDiffeomorph q).comp (𝓡 3) M
    (LinearTube.isLocalDiffeomorphAt F.isFrame ((F.norm_turn q).trans_lt hq))

theorem mfderiv_turn (hq : ‖q.1‖ < F.short.radius) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => F.short (F.turn q)) q (0, 1) =
      F.vector (F.field (F.short (F.turn q))) (F.short (F.turn q)) := by
  have hq' : ‖(F.turn q).2‖ < F.short.radius := by rwa [norm_turn]
  obtain ⟨k, hk⟩ := F.short_rotation
  have h1 : fderiv ℝ F.turn q (0, 1) =
      (1, flow (F.short.rotation (F.turn q).1) (F.short.shear (F.turn q).1) (F.turn q).2) := by
    have h2 : HasFDerivAt (fun q : ℂ × ℝ => (q.2 : ℂ)) (ofRealCLM.comp (.snd ℝ ℂ ℝ)) q :=
      ofRealCLM.hasFDerivAt.comp q hasFDerivAt_snd
    have h3 : HasFDerivAt F.turn _ q := hasFDerivAt_snd.prodMk
      (((h2.mul_const (F.short.rotation 0 : ℂ)).mul_const I).cexp.mul hasFDerivAt_fst)
    rw [h3.fderiv, F.short_shear, (hk (F.turn q).1).trans (hk 0).symm]
    refine Prod.ext rfl ?_
    simp [flow, turn]
    ring
  have h2 := mfderiv_comp q
    ((F.short.isLocalDiffeomorphAt F.isFrame hq').contMDiffAt.mdifferentiableAt (by simp))
    (F.turnDiffeomorph.contMDiff.mdifferentiableAt (by simp))
  refine (congrArg (fun L => L (0, 1)) h2).trans ?_
  refine (congrArg (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) F.short (F.turn q))
    ((congrArg (fun L => L (0, 1)) mfderiv_eq_fderiv).trans h1)).trans ?_
  rw [F.field_short _ hq']
  refine (F.short.mfderiv_line _ hq').trans ?_
  simp [ExactField.vector, Fin.sum_univ_three]

theorem injOn_turn :
    InjOn (fun q => F.short (F.turn q)) {q | ‖q.1‖ < F.short.radius ∧ |q.2| < 1 / 2} := by
  intro q hq q' hq' h
  obtain ⟨h1, k, h2⟩ := (F.short.eq_iff (F.turn q) (F.turn q') ((F.norm_turn q).trans_lt hq.1)
    ((F.norm_turn q').trans_lt hq'.1)).1 h
  have h3 : q'.2 = q.2 + k := by simpa [turn, F.short_period] using h2
  have h4 : |(k : ℝ)| < 1 := by
    have h5 := abs_lt.1 hq.2
    have h6 := abs_lt.1 hq'.2
    rw [abs_lt]
    constructor <;> linarith
  have h5 : k = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast h4)
  refine F.turnDiffeomorph.injective (Prod.ext ?_ h1)
  change q.2 = q'.2
  rw [h3, h5]
  simp

/-- **The complex time** along the lines near the short orbit. -/
theorem exists_winding_turn (hT : 6 < T) (hTi : Irrational T) : ∃ k : ℂ, k ≠ 0 ∧ ∀ q : ℂ × ℝ,
    ‖q.1‖ < F.short.radius →
      F.winding (F.short (F.turn q)) = exp (2 * π / T * (q.2 * I)) * q.1 / k := by
  obtain ⟨k, hk, h⟩ := F.exists_winding_tubeMap hT hTi
  refine ⟨k, hk, fun q hq => ?_⟩
  have h1 := h (q.2 * I) q.1 hq
  rw [tubeMap_eq, show ((q.2 : ℂ) * I).re = 0 by simp, show ((q.2 : ℂ) * I).im = q.2 by simp] at h1
  simp only [ofReal_zero, mul_zero, zero_div, exp_zero, one_mul] at h1
  rw [turn, h1, div_mul_eq_mul_div]

variable {F}

theorem mem_page_source_of_mem_Ioo {q : S × ℝ} (h0 : q.1 ≠ c.symm 0) (ht : q.2 ∈ Ioo 1 2) :
    q ∈ F.page.source := by
  rw [F.page_source]
  exact ⟨h0, ⟨by linarith [ht.1], by linarith [ht.2]⟩, fun h => (ht.1.not_ge h).elim,
    fun h => (ht.2.not_ge h).elim⟩

/-- The complex time off the disc about the basepoint. -/
theorem norm_winding_page {q : S × ℝ} (hq : q ∈ F.page.source)
    (h0 : q.1 ∉ c.symm '' closedBall 0 1) : ‖F.winding (F.page q)‖ = 1 := by
  rw [F.winding_page q hq, F.height_eq_zero _ h0, norm_exp_time, mul_zero, Real.exp_zero]

/-- Off the tube about the short orbit the heights are bounded below. -/
theorem exists_le_height [CompactSpace M] (hT : 0 < T) {r : ℝ} (hr : 0 < r)
    (hrF : r ≤ F.short.radius) :
    ∃ C, ∀ q ∈ F.page.source, F.page q ∉ F.short.image r → C ≤ F.height q.1 := by
  obtain ⟨ε, hε, h⟩ := F.exists_forall_mem_short hr hrF
  refine ⟨Real.log ε / (2 * π / T), fun q hq hqr => (div_le_iff₀' (by positivity)).2 ?_⟩
  rw [Real.log_le_iff_le_exp hε, ← norm_exp_time, ← F.winding_page q hq]
  exact not_lt.1 fun h' => hqr (h _ h')

/-- In the tube about the short orbit the complex time grows with the distance from the orbit. -/
theorem not_eventually_norm_winding (hT : 6 < T) (hTi : Irrational T) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < F.short.radius) : ¬∀ᶠ x in 𝓝 (F.short p), ‖F.winding x‖ = 1 := by
  intro h1
  obtain ⟨k, hk, hw⟩ := F.exists_winding_turn hT hTi
  obtain ⟨q', rfl⟩ := F.turnDiffeomorph.surjective p
  change ∀ᶠ x in 𝓝 (F.short (F.turn q')), _ at h1
  change ‖(F.turn q').2‖ < _ at hp
  rw [F.norm_turn] at hp
  have h2 : ∀ᶠ q in 𝓝 q', ‖q.1‖ = ‖k‖ := by
    filter_upwards [(F.isLocalDiffeomorphAt_turn hp).contMDiffAt.continuousAt.eventually h1,
      continuousAt_fst.norm.eventually_lt_const hp] with q h2 h3
    have h4 := norm_exp_time (T := T) 0 q.2
    rw [ofReal_zero, zero_add, mul_zero, Real.exp_zero] at h4
    rwa [hw q h3, norm_div, norm_mul, h4, one_mul, div_eq_one_iff_eq (norm_ne_zero_iff.2 hk)] at h2
  have h3 : Tendsto (fun t : ℝ => (t • q'.1, q'.2)) (𝓝[>] 1) (𝓝 q') := by
    refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
    exact Continuous.tendsto' (by fun_prop) _ _ (by simp)
  obtain ⟨t, h4, h5⟩ := ((h3.eventually h2).and self_mem_nhdsWithin).exists
  rw [norm_smul, ← h2.self_of_nhds] at h4
  have h6 := h2.self_of_nhds ▸ norm_ne_zero_iff.2 hk
  rw [mul_eq_right₀ h6, Real.norm_of_nonneg (one_pos.trans h5).le] at h4
  exact h5.ne' h4

/-- **The lines of height zero** do not meet the tube about the short orbit. -/
theorem page_ne_short_of_height (hT : 6 < T) (hTi : Irrational T) {q : S × ℝ}
    (hq : q ∈ F.page.source) (h0 : ∀ᶠ p in 𝓝 q.1, F.height p = 0) {p : ℝ × ℂ}
    (hp : ‖p.2‖ < F.short.radius) : F.page q ≠ F.short p := by
  intro h
  refine not_eventually_norm_winding hT hTi hp ?_
  rw [← h, ← F.page.map_nhds_eq hq, eventually_map]
  filter_upwards [F.page.open_source.mem_nhds hq, continuousAt_fst.eventually h0] with q h1 h2
  rw [F.winding_page q h1, h2, norm_exp_time, mul_zero, Real.exp_zero]

/-- **The lines through the surface** do not meet the tube about the short orbit, except near the
basepoint. -/
theorem page_ne_short [T2Space S] (hT : 6 < T) (hTi : Irrational T)
    (hct : closedBall 0 1 ⊆ c.target) {q : S × ℝ} (hq : q.1 ∉ c.symm '' closedBall 0 1)
    (ht : q.2 ∈ Ioo 1 2) {p : ℝ × ℂ} (hp : ‖p.2‖ < F.short.radius) : F.page q ≠ F.short p := by
  have hc : IsClosed (c.symm '' closedBall 0 1) :=
    ((isCompact_closedBall (0 : ℂ) 1).image_of_continuousOn
      (c.continuousOn_symm.mono hct)).isClosed
  refine page_ne_short_of_height hT hTi (mem_page_source_of_mem_Ioo
    (fun h => hq (h ▸ mem_image_of_mem _ (mem_closedBall_self one_pos.le))) ht) ?_ hp
  filter_upwards [hc.isOpen_compl.mem_nhds hq] with p hp using F.height_eq_zero p hp

end PlugField

/-- **The lines near the short orbit** for the fields of a sequence. -/
theorem IsPlugSequence.mfderiv_turn [MeasurableSpace M] [BorelSpace M] {thin : ℕ → Set (S × ℝ)}
    {F : ∀ n, PlugField o ι a b c (thin n) T L} {A : ℕ → Set M} {D : ℝ} {P : PathSequence o}
    (h : IsPlugSequence F A D P) (n : ℕ) {q : ℂ × ℝ} (hq : ‖q.1‖ < (F 0).short.radius) :
    mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 3) (fun q => (F 0).short ((F 0).turn q)) q (0, 1) =
      (P.field n).vector ((P.field n).field ((F 0).short ((F 0).turn q)))
        ((F 0).short ((F 0).turn q)) := by
  have h1 : (F n).turn = (F 0).turn := funext fun q => by
    simp only [PlugField.turn, h.isThinning.rotation_eq n]
  have h2 := (F n).mfderiv_turn (q := q) ((h.isThinning.short_eq n).1 ▸ hq)
  have h3 : (F n).short.toFun = (F 0).short.toFun := funext (h.isThinning.short_eq n).2
  rw [h1, h3] at h2
  rwa [h.field_eq]

end SeibergWitten.HeegaardPlug
