/-
Discs across the lines of a generator.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ClosedPages
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LevelSequence
import Canon.Lemmas.SeibergWitten.HeegaardPlug.NearLabel
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ShortLines

/-!
# Discs across the lines of a generator

The zeros of a solution near a generator `[y, k]` of the Floer complex of a Heegaard diagram are
counted on one disc for each point of the tuple `y` and on a disc across the short orbit.

## Main definition

* `SeibergWitten.HeegaardPlug.PlugField.IsLabelDisc`

## Main results

* `SeibergWitten.HeegaardPlug.PlugField.IsFine.isLabelDisc_page`,
  `SeibergWitten.HeegaardPlug.PlugField.IsFine.isLabelDisc_short`: the discs of
  `SeibergWitten.HeegaardPlug.IsNearLabel`.
-/

open Complex Manifold Metric Set SymmetricProductSpace
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.HeegaardPlug.PlugField

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L ε : ℝ}
  {F : PlugField o ι a b c thin T L} {y : SymmetricProductSpace S g}

/-- The disc `E` lies in the screen. Off its centre it meets neither the short orbit nor the lines
of the points of the tuple `y`, and its boundary is not near them. -/
structure IsLabelDisc (F : PlugField o ι a b c thin T L) (ε : ℝ) (y : SymmetricProductSpace S g)
    (E : ℂ → M) : Prop where
  contMDiffOn : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 3) ∞ E (ball 0 (3 / 2))
  mem_screen (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) : E ζ ∈ F.screen
  winding_ne_zero (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (h0 : ζ ≠ 0) : F.winding (E ζ) ≠ 0
  ne_page (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (h0 : ζ ≠ 0) (p : S) (hp : p ∈ points y) (t : ℝ)
    (ht : t ∈ Ioo 1 2) : E ζ ≠ F.page (p, t)
  le_norm_winding (ζ : ℂ) (hζ : ‖ζ‖ = 1) : ε ≤ ‖F.winding (E ζ)‖
  ne_page_of_mem (ζ : ℂ) (hζ : ‖ζ‖ = 1) (p : S) (hp : p ∈ points y) (q : S)
    (hq : q ∈ chartDisc p ε) (t : ℝ) (ht : t ∈ Ioo 1 2) : E ζ ≠ F.page (q, t)

variable [RiemannSurface S] (hε : F.IsFine ε)
  (hy : ∀ p ∈ points y, p ∈ Manifold3.circleSet a ∩ Manifold3.circleSet b)

include hε hy

/-- **The disc across the line of a point** of the tuple, in the middle page. -/
theorem IsFine.isLabelDisc_page {p : S} (hp : p ∈ points y) : F.IsLabelDisc ε y fun ζ =>
    F.page ((chartAt ℂ p).symm (chartAt ℂ p p + 2 * ε * ζ), 3 / 2) := by
  have : IsManifold 𝓘(ℝ, ℂ) ∞ S := HeegaardFloer.SmoothEmbedding.isManifold_real S
  have hpX := hy p hp
  have hball (ζ : ℂ) (hζ : ‖ζ‖ < 3 / 2) :
      chartAt ℂ p p + 2 * ε * ζ ∈ ball (chartAt ℂ p p) (3 * ε) := by
    rw [mem_ball, dist_self_add_left, norm_mul, norm_mul, norm_real, norm_ofNat,
      Real.norm_of_nonneg hε.pos.le]
    nlinarith [hε.pos]
  have h32 : (3 / 2 : ℝ) ∈ Ioo 1 2 := by norm_num
  have hsource (p : S) (hp : p ∈ points y) (q : S) (hq : q ∈ chartDisc p (3 * ε)) (t : ℝ)
      (ht : t ∈ Ioo 1 2) : q ∉ c.symm '' closedBall 0 1 ∧ (q, t) ∈ F.page.source := by
    have h1 : q ∉ c.symm '' closedBall 0 1 := disjoint_left.1 (hε.disjoint_basepoint p (hy p hp)) hq
    exact ⟨h1, mem_page_source_of_mem_Ioo
      (fun h2 => h1 ⟨0, mem_closedBall_self one_pos.le, h2.symm⟩) ht⟩
  have hE (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) := hsource p hp _ ⟨_, hball ζ (by linarith), rfl⟩ _ h32
  -- the lines near the tuple
  have key (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (p' : S) (hp' : p' ∈ points y) (q : S) (hq : q ∈ chartDisc p' ε)
      (t : ℝ) (ht : t ∈ Ioo 1 2)
      (h : F.page ((chartAt ℂ p).symm (chartAt ℂ p p + 2 * ε * ζ), 3 / 2) = F.page (q, t)) :
      p' = p ∧ chartAt ℂ p q = chartAt ℂ p p + 2 * ε * ζ := by
    have hq' : q ∈ chartDisc p' (3 * ε) := image_mono (ball_subset_ball (by linarith [hε.pos])) hq
    have h1 : (chartAt ℂ p).symm (chartAt ℂ p p + 2 * ε * ζ) = q :=
      congrArg Prod.fst (F.page.injOn (hE ζ hζ).2 (hsource p' hp' q hq' t ht).2 h)
    refine ⟨by_contra fun hpp => disjoint_left.1 (hε.disjoint p' p (hy p' hp') hpX hpp) hq'
      (h1 ▸ ⟨_, hball ζ (by linarith), rfl⟩), ?_⟩
    rw [← h1, (chartAt ℂ p).right_inv (hε.ball_subset p hpX (hball ζ (by linarith)))]
  have hmem (q : S) (hq : q ∈ chartDisc p ε) : ‖chartAt ℂ p q - chartAt ℂ p p‖ < ε := by
    obtain ⟨w, hw, rfl⟩ := hq
    rwa [(chartAt ℂ p).right_inv (hε.ball_subset p hpX
      (ball_subset_ball (by linarith [hε.pos]) hw)), ← dist_eq_norm]
  refine ⟨?_, fun ζ hζ => .inl (.inl (F.mem_slab (by norm_num) (F.winding_page _ (hE ζ hζ).2))),
    fun ζ hζ _ => ?_, fun ζ hζ h0 p' hp' t ht h => h0 ?_, fun ζ hζ => ?_,
    fun ζ hζ p' hp' q hq t ht h => ?_⟩
  · refine F.isSmoothChart_page.contMDiffOn.comp (ContMDiffOn.prodMk (I' := 𝓘(ℝ, ℂ))
      ((contMDiffOn_chart_symm (I := 𝓘(ℝ, ℂ)) (n := ∞) (x := p)).comp
        (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun ζ hζ => ?_) contMDiffOn_const)
          fun ζ hζ => ?_
    · exact hε.ball_subset p hpX (hball ζ (mem_ball_zero_iff.1 hζ))
    · exact (hsource p hp _ ⟨_, hball ζ (mem_ball_zero_iff.1 hζ), rfl⟩ _ h32).2
  · exact norm_ne_zero_iff.1 (norm_winding_page (hE ζ hζ).2 (hE ζ hζ).1 ▸ one_ne_zero)
  · obtain ⟨rfl, h1⟩ := key ζ hζ p' hp' p' ⟨_, mem_ball_self hε.pos,
      (chartAt ℂ p').left_inv (mem_chart_source ℂ p')⟩ t ht h
    simpa [hε.pos.ne'] using h1
  · exact hε.lt_one.le.trans_eq (norm_winding_page (hE ζ hζ.le).2 (hE ζ hζ.le).1).symm
  · obtain ⟨rfl, h1⟩ := key ζ hζ.le p' hp' q hq t ht h
    have h2 := hmem q hq
    rw [h1, add_sub_cancel_left, norm_mul, norm_mul, norm_real, norm_ofNat, hζ,
      Real.norm_of_nonneg hε.pos.le] at h2
    linarith [hε.pos]

/-- **The disc across the short orbit.** -/
theorem IsFine.isLabelDisc_short (hD : IsPlugDiagram a b c T) :
    F.IsLabelDisc ε y fun ζ => F.short (0, F.short.radius / 2 * ζ) := by
  have hr := F.short.radius_pos
  have hnorm (ζ : ℂ) : ‖(F.short.radius / 2 * ζ : ℂ)‖ = F.short.radius / 2 * ‖ζ‖ := by
    rw [norm_mul, norm_div, norm_real, norm_ofNat, Real.norm_of_nonneg hr.le]
  have hpage (ζ : ℂ) (hζ : ‖ζ‖ ≤ 1) (p : S) (hp : p ∈ points y) (q : S) (hq : q ∈ chartDisc p ε)
      (t : ℝ) (ht : t ∈ Ioo 1 2) : F.short (0, F.short.radius / 2 * ζ) ≠ F.page (q, t) := by
    have h1 : q ∈ chartDisc p (3 * ε) := image_mono (ball_subset_ball (by linarith [hε.pos])) hq
    refine fun h => page_ne_short (q := (q, t)) hD.lt hD.irrational
      ((closedBall_subset_closedBall one_le_two).trans hD.closedBall_subset)
      (disjoint_left.1 (hε.disjoint_basepoint p (hy p hp)) h1) ht ?_ h.symm
    rw [hnorm]
    nlinarith
  refine ⟨?_, fun ζ hζ => .inr ⟨_, ?_, rfl⟩, fun ζ hζ h0 h => h0 ?_, fun ζ hζ _ p hp t ht =>
    hpage ζ hζ p hp p ⟨_, mem_ball_self hε.pos, (chartAt ℂ p).left_inv (mem_chart_source ℂ p)⟩ t ht,
    fun ζ hζ => le_of_not_gt fun h => ?_, fun ζ hζ => hpage ζ hζ.le⟩
  · refine F.short.contMDiffOn.comp (ContDiff.contMDiff (by fun_prop)).contMDiffOn fun ζ hζ => ?_
    show ‖_‖ < _
    rw [hnorm]
    nlinarith [mem_ball_zero_iff.1 hζ]
  · show ‖_‖ ≤ _
    rw [hnorm]
    nlinarith
  · obtain ⟨t, ht⟩ := (F.winding_eq_zero_iff _).1 h
    have h1 := ((F.short.eq_iff _ (t, 0) (by rw [hnorm]; nlinarith) (by simpa using hr)).1 ht).1
    simpa [hr.ne'] using h1
  · obtain ⟨p, hp1, hp2⟩ := hε.mem_short _ h.le
    have h1 : ‖(0, F.short.radius / 2 * ζ).2‖ = F.short.radius / 2 := by rw [hnorm, hζ, mul_one]
    have hp1' : ‖p.2‖ < F.short.radius / 4 := hp1
    rw [((F.short.eq_iff p _ (by linarith) (by linarith)).1 hp2).1, h1] at hp1'
    linarith

end SeibergWitten.HeegaardPlug.PlugField
