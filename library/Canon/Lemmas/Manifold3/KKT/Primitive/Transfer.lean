/-
Change between the polar maps of pairs of points near their common faces.
-/
import Canon.Lemmas.Manifold.Propagator.TwoPointQuotient
import Canon.Lemmas.Manifold.Propagator.EndField
import Canon.Lemmas.Manifold3.KKT.Primitive.Polar

/-!
# Transfer of flatness between polar maps

Near a point of the diagonal close to infinity the polar map of the diagonal factors through the
one where both points tend to infinity, and conversely where that one's first depth is positive.
In the same way the maps where the first point tends to infinity, or does so faster, factor
through each other.  So flatness passes from one map to the other, also after composition with a
map of pairs.

## Main results

* `Manifold3.KKT.isFlatAt_diagonal_of_infinity`, `Manifold3.KKT.isFlatAt_infinity_of_diagonal`.
* `Manifold3.KKT.isFlatAt_first_of_faster`, `Manifold3.KKT.isFlatAt_faster_of_first`.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold3.KKT

open Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- The model of pairs of points of three-manifolds. -/
private abbrev I₂ : ModelWithCorners ℝ (E₃ × E₃) (ModelProd E₃ E₃) := (𝓡 3).prod (𝓡 3)

/-- The increment of a smooth map with a differentiable inverse is the step times a smooth
function that does not vanish at step zero. -/
theorem exists_increment_quotient {g g' : E₃ → E₃} {z₀ u₀ : E₃}
    (hg : ∀ᶠ z in 𝓝 z₀, ContDiffAt ℝ ∞ g z) (hg' : DifferentiableAt ℝ g' (g z₀))
    (hinv : ∀ᶠ z in 𝓝 z₀, g' (g z) = z) (hu : u₀ ≠ 0) :
    ∃ K : E₃ × ℝ × E₃ → E₃, ContDiff ℝ ∞ K ∧ K (z₀, 0, u₀) ≠ 0 ∧
      ∀ᶠ q in 𝓝 (z₀, (0 : ℝ), u₀), g (q.1 + q.2.1 • q.2.2) = g q.1 + q.2.1 • K q := by
  obtain ⟨K, W, hK, hWo, hzW, hinc, hzero⟩ := Hadamard.exists_twoPointQuotient
    (g := fun p : E₃ × E₃ => g p.2) (a := z₀)
    ((continuousAt_snd (p := (z₀, z₀))).eventually hg |>.mono fun p hp => hp.comp p contDiffAt_snd)
  refine ⟨K, hK, ?_, ?_⟩
  · rw [hzero _ _ hzW]
    intro h0
    have hd : fderiv ℝ (g' ∘ g) z₀ u₀ = u₀ := by
      rw [(show g' ∘ g =ᶠ[𝓝 z₀] id from hinv).fderiv_eq, fderiv_id]
      rfl
    rw [fderiv_comp z₀ hg' (hg.self_of_nhds.differentiableAt (by simp))] at hd
    refine hu (hd.symm.trans ?_)
    show fderiv ℝ g' (g z₀) (fderiv ℝ g z₀ u₀) = 0
    rw [h0, map_zero]
  · have hc : ContinuousAt (fun q : E₃ × ℝ × E₃ => (q.1, q.1 + q.2.1 • q.2.2)) (z₀, 0, u₀) := by
      fun_prop
    have hc' : ContinuousAt (fun q : E₃ × ℝ × E₃ => (q.1, q.1)) (z₀, 0, u₀) := by fun_prop
    filter_upwards [hc.eventually (hWo.eventually_mem (by simpa using hzW)),
      hc'.eventually (hWo.eventually_mem hzW)] with q h1 h2
    rw [hinc q.1 q.2.1 q.2.2 h2 h1, add_sub_cancel]

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  [T2Space M] {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p} {n : ℕ}
  {α : (p : M × M) → TangentSpace I₂ p [⋀^Fin n]→L[ℝ] ℝ} {ς : M × M → M × M}
  (h : IsStandardAtInfinity o e r τ) (hς : ContMDiff I₂ I₂ ∞ ς)

include h

omit [T2Space M] in
/-- A point near the image of a vector below the radius is the image of its coordinate. -/
theorem eventually_endCoord {w : E₃} (hw : ‖w‖ < r) :
    ∀ᶠ y in 𝓝 (e w), e (endCoord e y) = y ∧ ContMDiffAt (𝓡 3) (𝓡 3) ∞ (endCoord e) y ∧
      ‖endCoord e y‖ < r := by
  filter_upwards [h.1.eventually_mem_image (h.mem_ball hw)
    (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))] with y hy
  obtain ⟨v, hv, rfl⟩ := hy.1
  have hv' := h.mem_ball (mem_ball_zero_iff.1 hv)
  rw [h.1.endCoord_apply hv']
  exact ⟨rfl, h.1.contMDiffAt_endCoord hv', mem_ball_zero_iff.1 hv⟩

include hς

omit h [T2Space M] [IsManifold (𝓡 3) ∞ M] in
/-- A polar map composed with a smooth map of pairs is differentiable where the map is smooth. -/
theorem mdifferentiableAt_comp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {Q : P → M × M}
    {x : P} (hQ : ContMDiffAt 𝓘(ℝ, P) I₂ ∞ Q x) : MDifferentiableAt 𝓘(ℝ, P) I₂ (ς ∘ Q) x :=
  ((hς (Q x)).comp x hQ).mdifferentiableAt (by simp)

/-- **From both at infinity to the diagonal near infinity.** -/
theorem isFlatAt_diagonal_of_infinity {x₀ : M} {z₀ u₀ w₀ : E₃}
    (hq : (z₀, 0, u₀) ∈ diagonalOpen e x₀) (hw : ‖w₀‖ < r)
    (hew : (extChartAt (𝓡 3) x₀).symm z₀ = e w₀)
    (hflat : ∀ q ∈ infinityDomain r,
      IsFlatAt I₂ α (ς ∘ infinityMap e) (infinityDomain r) (twoDepths _) q) :
    IsFlatAt I₂ α (ς ∘ diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth (z₀, 0, u₀) := by
  obtain ⟨⟨hz, hz0⟩, -, hu : u₀ ≠ 0⟩ := hq
  set φ := extChartAt (𝓡 3) x₀
  set a : E₃ → E₃ := fun z => endCoord e (φ.symm z)
  have hwb := h.mem_ball hw
  have haz : a z₀ = w₀ := by
    show endCoord e (φ.symm z₀) = w₀
    rw [hew, h.1.endCoord_apply hwb]
  have hw0 : w₀ ≠ 0 := fun h' => hz0 (hew.trans (congrArg e h'))
  have hloc : ∀ᶠ z in 𝓝 z₀, z ∈ φ.target ∧ e (a z) = φ.symm z ∧ ContDiffAt ℝ ∞ a z := by
    have hc := (contMDiffAt_chartInverse x₀ hz).continuousAt
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz,
      hc.eventually (hew ▸ eventually_endCoord h hw)] with z hzt hz'
    exact ⟨hzt, hz'.1,
      contMDiffAt_iff_contDiffAt.1 (hz'.2.1.comp z (contMDiffAt_chartInverse x₀ hzt))⟩
  have hsrc : e w₀ ∈ φ.source := hew ▸ φ.map_target hz
  obtain ⟨K, hK, hK0, hinc⟩ := exists_increment_quotient (g := a) (g' := fun w => φ (e w))
    (hloc.mono fun z hz => hz.2.2)
    (by
      rw [haz]
      exact ((contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
        (by rwa [← extChartAt_source (𝓡 3)])).comp w₀ (h.1.contMDiffAt hwb))).differentiableAt
          (by simp)))
    (hloc.mono fun z hz => by rw [hz.2.1, φ.right_inv hz.1]) hu
  set R : E₃ × ℝ × E₃ → ℝ × ℝ × E₃ × E₃ := fun q => (1, q.2.1, a q.1, K q)
  have hRc : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ), u₀), ContDiffAt ℝ ∞ R q :=
    (continuousAt_fst.eventually hloc).mono fun q hq =>
      contDiffAt_const.prodMk ((contDiffAt_fst.comp q contDiffAt_snd).prodMk
        ((hq.2.2.comp q contDiffAt_fst).prodMk hK.contDiffAt))
  have hmap := isPolarMap_infinity h
  have hR0 : R (z₀, 0, u₀) ∈ infinityOpen r :=
    ⟨⟨by simp [R, haz, hw0], hK0, by simp [R, haz, hw0]⟩,
      by simp [R, haz, hw], by simp [R, haz, hw]⟩
  have hc : Tendsto (fun q : E₃ × ℝ × E₃ => q.1 + q.2.1 • q.2.2) (𝓝 (z₀, 0, u₀)) (𝓝 z₀) := by
    have hc' : Continuous fun q : E₃ × ℝ × E₃ => q.1 + q.2.1 • q.2.2 := by fun_prop
    simpa using hc'.tendsto (z₀, 0, u₀)
  have hall : ∀ᶠ q in 𝓝 (z₀, (0 : ℝ), u₀), ContDiffAt ℝ ∞ R q ∧ R q ∈ infinityOpen r ∧
      infinityMap e (R q) = diagonalMap x₀ q := by
    filter_upwards [hRc, hRc.self_of_nhds.continuousAt.eventually
      (hmap.isOpen.eventually_mem hR0), hinc, continuousAt_fst.eventually hloc,
      hc.eventually hloc] with q h1 h2 h3 h4 h5
    refine ⟨h1, h2, ?_⟩
    show (e ((1 : ℝ) • a q.1), e ((1 : ℝ) • (a q.1 + q.2.1 • K q))) = _
    rw [one_smul, one_smul, ← h3, h4.2.1, h5.2.1]
    rfl
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1 hall
  have hd : R (z₀, 0, u₀) ∈ infinityDomain r := (hmap.mem_iff _).2
    ⟨hR0, fun j => by fin_cases j; exacts [show (0 : ℝ) ≤ 1 from zero_le_one, le_refl (0 : ℝ)]⟩
  refine (hflat _ hd).reparametrise hOo hqO (fun x hx => (hO x hx).1.contDiffWithinAt)
    (fun x hx hp => ?_) (fun x hx => ?_) fun x hx i hi => ?_
  · exact ⟨fun j => by fin_cases j; exacts [show (0 : ℝ) < 1 from one_pos, hp 0],
      mdifferentiableAt_comp hς (hmap.smooth _ (hO x hx.2).2.1),
      eventually_of_mem (hOo.mem_nhds hx.2) fun y hy => congrArg ς (hO y hy).2.2⟩
  · have h0 : 0 ≤ x.2.1 := (isPolarMap_diagonal e x₀).nonneg x hx.1 0
    exact (hmap.mem_iff _).2 ⟨(hO x hx.2).2.1,
      fun j => by fin_cases j; exacts [show (0 : ℝ) ≤ 1 from zero_le_one, h0]⟩
  · exact ⟨1, hi, fun v hv => depth_fderiv_eq_zero ((hO x hx.2).1.differentiableAt (by simp)) hi
      (Eventually.of_forall fun y hy => hy) hv⟩

/-- **From the diagonal to both at infinity**, where the common depth is positive. -/
theorem isFlatAt_infinity_of_diagonal {q : ℝ × ℝ × E₃ × E₃} (hq : q ∈ infinityDomain r)
    (hs : 0 < q.1) (ht : q.2.1 = 0)
    (hflat : ∀ x₀, ∀ p ∈ diagonalDomain e x₀, p.2.1 = 0 →
      IsFlatAt I₂ α (ς ∘ diagonalMap x₀) (diagonalDomain e x₀) diagonalDepth p) :
    IsFlatAt I₂ α (ς ∘ infinityMap e) (infinityDomain r) (twoDepths _) q := by
  obtain ⟨s₀, t₀, a₀, δ₀⟩ := q
  obtain rfl : t₀ = 0 := ht
  obtain ⟨-, -, ha : a₀ ≠ 0, hδ : δ₀ ≠ 0, -, hw : ‖s₀ • a₀‖ < r, -⟩ := hq
  set x₀ := e (s₀ • a₀)
  set φ := extChartAt (𝓡 3) x₀
  set g : E₃ → E₃ := fun w => φ (e w)
  have hsrc : x₀ ∈ φ.source := mem_extChartAt_source x₀
  have hwb := h.mem_ball hw
  have hloc : ∀ᶠ w in 𝓝 (s₀ • a₀), e w ∈ φ.source ∧ ContDiffAt ℝ ∞ g w ∧ ‖w‖ < r ∧ w ≠ 0 := by
    have hc := (h.1.contMDiffAt hwb).continuousAt
    filter_upwards [hc.eventually ((isOpen_extChartAt_source x₀).eventually_mem hsrc),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hw),
      continuousAt_id.eventually_ne (smul_ne_zero hs.ne' ha)] with w h1 h2 h3
    exact ⟨h1, contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
      (by rwa [← extChartAt_source (𝓡 3)])).comp w (h.1.contMDiffAt (h.mem_ball h2))), h2, h3⟩
  obtain ⟨K, hK, hK0, hinc⟩ := exists_increment_quotient (g := g)
    (g' := fun z => endCoord e (φ.symm z)) (z₀ := s₀ • a₀) (u₀ := s₀ • δ₀)
    (hloc.mono fun w hw => hw.2.1)
    (by
      have h1 : ContMDiffAt (𝓡 3) (𝓡 3) ∞ (endCoord e) (φ.symm (g (s₀ • a₀))) := by
        rw [φ.left_inv hsrc]
        exact h.1.contMDiffAt_endCoord hwb
      exact (contMDiffAt_iff_contDiffAt.1 (h1.comp (g (s₀ • a₀)) (contMDiffAt_chartInverse x₀
        (φ.map_source hsrc)))).differentiableAt (by simp))
    (hloc.mono fun w hw => by
      show endCoord e (φ.symm (φ (e w))) = w
      rw [φ.left_inv hw.1, h.1.endCoord_apply (h.mem_ball hw.2.2.1)])
    (smul_ne_zero hs.ne' hδ)
  set ℓ : ℝ × ℝ × E₃ × E₃ → E₃ × ℝ × E₃ := fun q => (q.1 • q.2.2.1, q.2.1, q.1 • q.2.2.2)
  have hℓ : ContDiff ℝ ∞ ℓ := by fun_prop
  set R : ℝ × ℝ × E₃ × E₃ → E₃ × ℝ × E₃ := fun q => (g (q.1 • q.2.2.1), q.2.1, K (ℓ q))
  have hc1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.1 := by fun_prop
  have hc2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.1 + q.2.1 • q.1 • q.2.2.2 := by
    fun_prop
  have hRc : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ), a₀, δ₀), ContDiffAt ℝ ∞ R q :=
    (hc1.continuous.continuousAt.eventually hloc).mono fun q hq =>
      (ContDiffAt.comp (g := g) q hq.2.1 hc1.contDiffAt).prodMk
        ((contDiffAt_fst.comp q contDiffAt_snd).prodMk (hK.comp hℓ).contDiffAt)
  have hmap := isPolarMap_diagonal e x₀
  have hR0 : R (s₀, 0, a₀, δ₀) ∈ diagonalOpen e x₀ := by
    have h1 : φ x₀ ∈ φ.target ∧ φ.symm (φ x₀) ≠ e 0 := ⟨φ.map_source hsrc,
      by rw [φ.left_inv hsrc]; exact apply_ne_infinity h hw (smul_ne_zero hs.ne' ha)⟩
    refine ⟨h1, ?_, hK0⟩
    show φ x₀ + (0 : ℝ) • _ ∈ φ.target ∧ φ.symm (φ x₀ + (0 : ℝ) • _) ≠ e 0
    rw [zero_smul, add_zero]
    exact h1
  have hc2' : Tendsto (fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.1 + q.2.1 • q.1 • q.2.2.2)
      (𝓝 (s₀, 0, a₀, δ₀)) (𝓝 (s₀ • a₀)) := by
    simpa using hc2.continuous.tendsto (s₀, 0, a₀, δ₀)
  have hall : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ), a₀, δ₀), ContDiffAt ℝ ∞ R q ∧ R q ∈ diagonalOpen e x₀ ∧
      0 < q.1 ∧ diagonalMap x₀ (R q) = infinityMap e q := by
    filter_upwards [hRc, hRc.self_of_nhds.continuousAt.eventually
      (hmap.isOpen.eventually_mem hR0), continuousAt_fst.eventually (lt_mem_nhds hs),
      hℓ.continuous.continuousAt.eventually hinc, hc1.continuous.continuousAt.eventually hloc,
      hc2'.eventually hloc] with q h1 h2 h3 h4 h5 h6
    refine ⟨h1, h2, h3, ?_⟩
    show (φ.symm (g (q.1 • q.2.2.1)), φ.symm (g (q.1 • q.2.2.1) + q.2.1 • K (ℓ q))) = _
    rw [← h4]
    show (φ.symm (φ (e (q.1 • q.2.2.1))),
      φ.symm (φ (e (q.1 • q.2.2.1 + q.2.1 • q.1 • q.2.2.2)))) = _
    rw [φ.left_inv h5.1, φ.left_inv h6.1, smul_comm q.2.1, ← smul_add]
    rfl
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1 hall
  refine (hflat x₀ _ ((hmap.mem_iff _).2 ⟨hR0, fun _ => le_refl (0 : ℝ)⟩) rfl).reparametrise hOo hqO
    (fun x hx => (hO x hx).1.contDiffWithinAt) (fun x hx hp => ?_) (fun x hx => ?_)
    fun x hx i hi => ?_
  · exact ⟨fun _ => hp 1, mdifferentiableAt_comp hς (hmap.smooth _ (hO x hx.2).2.1),
      eventually_of_mem (hOo.mem_nhds hx.2) fun y hy => congrArg ς (hO y hy).2.2.2⟩
  · exact (hmap.mem_iff _).2 ⟨(hO x hx.2).2.1, fun _ => (isPolarMap_infinity h).nonneg x hx.1 1⟩
  · fin_cases i
    · exact absurd hi (hO x hx.2).2.2.1.ne'
    · exact ⟨0, hi, fun v hv => depth_fderiv_eq_zero ((hO x hx.2).1.differentiableAt (by simp))
        hi (Eventually.of_forall fun y hy => hy) hv⟩

/-- **From faster to infinity to the first point at infinity**, the second one near it. -/
theorem isFlatAt_first_of_faster {x₀ : M} {α₀ z₀ w₀ : E₃}
    (hq : (0, α₀, z₀) ∈ firstOpen e r x₀) (hw : ‖w₀‖ < r)
    (hew : (extChartAt (𝓡 3) x₀).symm z₀ = e w₀)
    (hflat : ∀ q ∈ fasterDomain r,
      IsFlatAt I₂ α (ς ∘ fasterMap e) (fasterDomain r) (twoDepths _) q) :
    IsFlatAt I₂ α (ς ∘ firstMap e x₀) (firstDomain e r x₀) (firstDepth _) (0, α₀, z₀) := by
  obtain ⟨⟨hα : α₀ ≠ 0, -⟩, hz, hz0, -⟩ := hq
  set φ := extChartAt (𝓡 3) x₀
  set a : E₃ → E₃ := fun z => endCoord e (φ.symm z)
  have hwb := h.mem_ball hw
  have haz : a z₀ = w₀ := by
    show endCoord e (φ.symm z₀) = w₀
    rw [hew, h.1.endCoord_apply hwb]
  have hw0 : w₀ ≠ 0 := fun h' => hz0 (hew.trans (congrArg e h'))
  have hloc : ∀ᶠ z in 𝓝 z₀, e (a z) = φ.symm z ∧ ContDiffAt ℝ ∞ a z := by
    have hc := (contMDiffAt_chartInverse x₀ hz).continuousAt
    filter_upwards [(isOpen_extChartAt_target x₀).mem_nhds hz,
      hc.eventually (hew ▸ eventually_endCoord h hw)] with z hzt hz'
    exact ⟨hz'.1, contMDiffAt_iff_contDiffAt.1 (hz'.2.1.comp z (contMDiffAt_chartInverse x₀ hzt))⟩
  set R : ℝ × E₃ × E₃ → ℝ × ℝ × E₃ × E₃ := fun q => (1, q.1, q.2.1, a q.2.2)
  have hc3 : ContinuousAt (fun q : ℝ × E₃ × E₃ => q.2.2) (0, α₀, z₀) := by fun_prop
  have hRc : ∀ᶠ q in 𝓝 ((0 : ℝ), α₀, z₀), ContDiffAt ℝ ∞ R q :=
    (hc3.eventually hloc).mono fun q hq => contDiffAt_const.prodMk (contDiffAt_fst.prodMk
      ((contDiffAt_fst.comp q contDiffAt_snd).prodMk
        (ContDiffAt.comp (g := a) q hq.2 (contDiffAt_snd.comp q contDiffAt_snd))))
  have hmap := isPolarMap_faster h
  have hR0 : R (0, α₀, z₀) ∈ fasterOpen r :=
    ⟨⟨hα, by simp [R, haz, hw0], by simp [R, haz, hw0.symm]⟩, by simp [R, h.2.1],
      by simp [R, haz, hw]⟩
  have hall : ∀ᶠ q in 𝓝 ((0 : ℝ), α₀, z₀), ContDiffAt ℝ ∞ R q ∧ R q ∈ fasterOpen r ∧
      fasterMap e (R q) = firstMap e x₀ q := by
    filter_upwards [hRc, hRc.self_of_nhds.continuousAt.eventually
      (hmap.isOpen.eventually_mem hR0), hc3.eventually hloc] with q h1 h2 h3
    refine ⟨h1, h2, ?_⟩
    show (e ((1 * q.1) • q.2.1), e ((1 : ℝ) • a q.2.2)) = _
    rw [one_mul, one_smul, h3.1]
    rfl
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1 hall
  have hd : R (0, α₀, z₀) ∈ fasterDomain r := (hmap.mem_iff _).2
    ⟨hR0, fun j => by fin_cases j; exacts [show (0 : ℝ) ≤ 1 from zero_le_one, le_refl (0 : ℝ)]⟩
  refine (hflat _ hd).reparametrise hOo hqO (fun x hx => (hO x hx).1.contDiffWithinAt)
    (fun x hx hp => ?_) (fun x hx => ?_) fun x hx i hi => ?_
  · exact ⟨fun j => by fin_cases j; exacts [show (0 : ℝ) < 1 from one_pos, hp 0],
      mdifferentiableAt_comp hς (hmap.smooth _ (hO x hx.2).2.1),
      eventually_of_mem (hOo.mem_nhds hx.2) fun y hy => congrArg ς (hO y hy).2.2⟩
  · have h0 : 0 ≤ x.1 := (isPolarMap_first h x₀).nonneg x hx.1 0
    exact (hmap.mem_iff _).2 ⟨(hO x hx.2).2.1,
      fun j => by fin_cases j; exacts [show (0 : ℝ) ≤ 1 from zero_le_one, h0]⟩
  · exact ⟨1, hi, fun v hv => depth_fderiv_eq_zero ((hO x hx.2).1.differentiableAt (by simp)) hi
      (Eventually.of_forall fun y hy => hy) hv⟩

/-- **From the first point at infinity to faster to infinity**, where the common depth is
positive. -/
theorem isFlatAt_faster_of_first {q : ℝ × ℝ × E₃ × E₃} (hq : q ∈ fasterDomain r)
    (hs : 0 < q.1) (ht : q.2.1 = 0)
    (hflat : ∀ x₀, ∀ p ∈ firstDomain e r x₀, p.1 = 0 →
      IsFlatAt I₂ α (ς ∘ firstMap e x₀) (firstDomain e r x₀) (firstDepth _) p) :
    IsFlatAt I₂ α (ς ∘ fasterMap e) (fasterDomain r) (twoDepths _) q := by
  obtain ⟨s₀, t₀, α₀, b₀⟩ := q
  obtain rfl : t₀ = 0 := ht
  obtain ⟨-, -, hα : α₀ ≠ 0, hb : b₀ ≠ 0, -, -, hw : ‖s₀ • b₀‖ < r⟩ := hq
  set x₀ := e (s₀ • b₀)
  set φ := extChartAt (𝓡 3) x₀
  have hsrc : x₀ ∈ φ.source := mem_extChartAt_source x₀
  have hwb := h.mem_ball hw
  set R : ℝ × ℝ × E₃ × E₃ → ℝ × E₃ × E₃ := fun q =>
    (q.2.1, q.1 • q.2.2.1, φ (e (q.1 • q.2.2.2)))
  have hc1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.2 := by fun_prop
  have hc2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × E₃ × E₃ => q.1 • q.2.2.1 := by fun_prop
  have hloc : ∀ᶠ w in 𝓝 (s₀ • b₀), e w ∈ φ.source ∧ ContDiffAt ℝ ∞ (fun w => φ (e w)) w := by
    have hc := (h.1.contMDiffAt hwb).continuousAt
    filter_upwards [hc.eventually ((isOpen_extChartAt_source x₀).eventually_mem hsrc),
      continuous_norm.continuousAt.eventually (gt_mem_nhds hw)] with w h1 h2
    exact ⟨h1, contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt'
      (by rwa [← extChartAt_source (𝓡 3)])).comp w (h.1.contMDiffAt (h.mem_ball h2)))⟩
  have hRc : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ), α₀, b₀), ContDiffAt ℝ ∞ R q :=
    (hc1.continuous.continuousAt.eventually hloc).mono fun q hq =>
      (contDiffAt_fst.comp q contDiffAt_snd).prodMk
        (hc2.contDiffAt.prodMk
          (ContDiffAt.comp (g := fun w => φ (e w)) q hq.2 hc1.contDiffAt))
  have hmap := isPolarMap_first h x₀
  have hne := apply_ne_infinity h hw (smul_ne_zero hs.ne' hb)
  have hR0 : R (s₀, 0, α₀, b₀) ∈ firstOpen e r x₀ := by
    refine ⟨⟨smul_ne_zero hs.ne' hα, by simp [R, h.2.1]⟩, φ.map_source hsrc, ?_, ?_⟩
    · show φ.symm (φ x₀) ≠ e 0
      rw [φ.left_inv hsrc]
      exact hne
    · show φ.symm (φ x₀) ≠ e ((0 : ℝ) • s₀ • α₀)
      rw [φ.left_inv hsrc, zero_smul]
      exact hne
  have hall : ∀ᶠ q in 𝓝 (s₀, (0 : ℝ), α₀, b₀), ContDiffAt ℝ ∞ R q ∧ R q ∈ firstOpen e r x₀ ∧
      0 < q.1 ∧ firstMap e x₀ (R q) = fasterMap e q := by
    filter_upwards [hRc, hRc.self_of_nhds.continuousAt.eventually
      (hmap.isOpen.eventually_mem hR0), continuousAt_fst.eventually (lt_mem_nhds hs),
      hc1.continuous.continuousAt.eventually hloc] with q h1 h2 h3 h4
    refine ⟨h1, h2, h3, ?_⟩
    show (e (q.2.1 • q.1 • q.2.2.1), φ.symm (φ (e (q.1 • q.2.2.2)))) = _
    rw [φ.left_inv h4.1, smul_smul, mul_comm]
    rfl
  obtain ⟨O, hO, hOo, hqO⟩ := _root_.eventually_nhds_iff.1 hall
  refine (hflat x₀ _ ((hmap.mem_iff _).2 ⟨hR0, fun _ => le_refl (0 : ℝ)⟩) rfl).reparametrise hOo hqO
    (fun x hx => (hO x hx).1.contDiffWithinAt) (fun x hx hp => ?_) (fun x hx => ?_)
    fun x hx i hi => ?_
  · exact ⟨fun _ => hp 1, mdifferentiableAt_comp hς (hmap.smooth _ (hO x hx.2).2.1),
      eventually_of_mem (hOo.mem_nhds hx.2) fun y hy => congrArg ς (hO y hy).2.2.2⟩
  · exact (hmap.mem_iff _).2 ⟨(hO x hx.2).2.1, fun _ => (isPolarMap_faster h).nonneg x hx.1 1⟩
  · fin_cases i
    · exact absurd hi (hO x hx.2).2.2.1.ne'
    · exact ⟨0, hi, fun v hv => depth_fderiv_eq_zero ((hO x hx.2).1.differentiableAt (by simp))
        hi (Eventually.of_forall fun y hy => hy) hv⟩

end Manifold3.KKT

end
