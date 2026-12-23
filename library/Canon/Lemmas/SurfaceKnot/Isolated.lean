/-
Triple points of a projection in general position are isolated.
-/
import Canon.Lemmas.SurfaceKnot.DoubleLine
import Canon.Lemmas.SurfaceKnot.Colouring
import Canon.Lemmas.Analysis.SecondOrder

/-!
# Isolated triple points

In general position the triple points of a time are isolated among themselves: where the three
sheets are not transverse, this is the condition that the curve of triple points turns
nondegenerately.  Near a nondegenerate branch point no three points of a nearby time lie over one
point.

## Main results

* `SurfaceKnot.Family.IsGenericAt.eventually_triples_eq`: triple points are isolated.
* `SurfaceKnot.Family.HasNondegenerateBranches.eventually_not_isMultiple`: no three points near a
  branch point.
-/

noncomputable section

open scoped ContDiff RealInnerProductSpace
open Set Filter Topology

namespace SurfaceKnot

/-- The second derivative along a vector is the derivative of the first along the line. -/
theorem hasDerivAt_fderiv_line {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {x w : E} (hf : ContDiffAt ℝ 2 f x) :
    HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • w) w) (fderiv ℝ (fderiv ℝ f) x w w) 0 := by
  have h1 : HasDerivAt (fun r : ℝ => x + r • w) w 0 := by
    have := ((hasDerivAt_id' (0 : ℝ)).smul_const w).const_add x
    rwa [one_smul] at this
  have h2 : HasFDerivAt (fderiv ℝ f) (fderiv ℝ (fderiv ℝ f) x) x :=
    ((hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have h3 : HasDerivAt (fun r : ℝ => fderiv ℝ f (x + r • w)) (fderiv ℝ (fderiv ℝ f) x w) 0 :=
    h2.comp_hasDerivAt_of_eq 0 h1 (by rw [zero_smul, add_zero])
  have h4 := h3.clm_apply (hasDerivAt_const (0 : ℝ) w)
  rwa [map_zero, add_zero] at h4

variable {M : Type*} [TopologicalSpace M] {A : Atlas M}

namespace Family

variable {e : Family A} {t : ℝ}

/-- The second derivative of the projection as a bilinear map on one vector. -/
theorem shadowSecond_eq (a : M) (w : E2) : e.shadowSecond t a w =
    fderiv ℝ (fderiv ℝ (e.shadow t ∘ (A.chart a).symm)) (A.chart a a) w w := by
  simp [shadowSecond, iteratedFDeriv_two_apply]

/-- The projection at a time is smooth in the chart around a point. -/
theorem contDiffAt_shadow_chart (t : ℝ) (a : M) {x : E2} (hx : x ∈ (A.chart a).target) :
    ContDiffAt ℝ ∞ (e.shadow t ∘ (A.chart a).symm) x :=
  (e.contDiffAt_chartShadow (p := (t, x)) hx).comp x (contDiffAt_const.prodMk contDiffAt_id)

namespace IsGenericAt

/-- Three points over one point are immersed. -/
theorem isImmersedAt (h : e.IsGenericAt t) {n : ℕ} {p : Fin (n + 3) → M} (hp : e.IsMultiple t p)
    (i : Fin (n + 3)) : e.IsImmersedAt t (p i) := by
  obtain ⟨j, l, hji, hli, hjl⟩ : ∃ j l, j ≠ i ∧ l ≠ i ∧ j ≠ l := by
    have h2 : 2 ≤ ({i}ᶜ : Finset (Fin (n + 3))).card := by simp [Finset.card_compl]
    obtain ⟨j, hj, l, hl, hjl⟩ := Finset.one_lt_card.1 h2
    exact ⟨j, l, by simpa using hj, by simpa using hl, hjl⟩
  by_contra hi
  exact hp.1.ne hjl (h.branch_two _ _ _ hi (hp.2 j i) (hp.2 l i) (hp.1.ne hji) (hp.1.ne hli))

/-- **Triple points are isolated.** -/
theorem eventually_triples_eq (h : e.IsGenericAt t) {s : Fin 3 → M} (hs : s ∈ e.triples t) :
    ∀ᶠ p in 𝓝 s, p ∈ e.triples t → p = s := by
  let Λ : (Fin 3 → E3) →L[ℝ] E3 × E3 :=
    (ContinuousLinearMap.proj (φ := fun _ => E3) (R := ℝ) (0 : Fin 3) -
      ContinuousLinearMap.proj 1).prod
      (ContinuousLinearMap.proj (φ := fun _ => E3) (R := ℝ) (1 : Fin 3) -
        ContinuousLinearMap.proj 2)
  have hΛ : ∀ v : Fin 3 → E3, Λ v = 0 → ∀ i j, v i = v j := fun v hv => by
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hv
    change v 0 - v 1 = 0 at h1
    change v 1 - v 2 = 0 at h2
    rw [sub_eq_zero] at h1 h2
    intro i j
    fin_cases i <;> fin_cases j <;> simp [h1, h2]
  set x₀ : Fin 3 → E2 := fun i => A.chart (s i) (s i) with hx₀
  have hx : ∀ i, x₀ i ∈ (A.chart (s i)).target := fun i =>
    (A.chart (s i)).map_source (A.mem_source _)
  let f : ℝ × (Fin 3 → E2) → E3 × E3 := fun q => Λ fun i => e.chartShadow (s i) (q.1, q.2 i)
  have hf : ContDiffAt ℝ 2 f (t, x₀) := by
    refine Λ.contDiff.contDiffAt.comp _ (contDiffAt_pi.2 fun i => ?_)
    refine ContDiffAt.comp (g := e.chartShadow (s i))
      (f := fun q : ℝ × (Fin 3 → E2) => (q.1, q.2 i)) _ ?_
      (contDiffAt_fst.prodMk ((contDiffAt_apply ℝ E2 i _).comp _ contDiffAt_snd))
    exact (e.contDiffAt_chartShadow (a := s i) (p := (t, x₀ i)) (hx i)).of_le
      (WithTop.coe_le_coe.2 le_top)
  set φ : Fin 3 → E2 → E3 := fun i => e.shadow t ∘ (A.chart (s i)).symm with hφ
  set ψ : (Fin 3 → E2) → E3 × E3 := fun y => f (t, y) with hψ
  have hψd : ∀ y, (∀ i, y i ∈ (A.chart (s i)).target) → ∀ w,
      fderiv ℝ ψ y w = Λ fun i => fderiv ℝ (φ i) (y i) (w i) := fun y hy w => by
    have h1 : ∀ i, HasFDerivAt (fun y : Fin 3 → E2 => φ i (y i))
        ((fderiv ℝ (φ i) (y i)).comp (ContinuousLinearMap.proj i)) y := fun i =>
      HasFDerivAt.comp (g := φ i) (f := fun y : Fin 3 → E2 => y i) y
        ((contDiffAt_shadow_chart t (s i) (hy i)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_apply i y)
    have h2 : HasFDerivAt ψ (Λ.comp (ContinuousLinearMap.pi fun i =>
        (fderiv ℝ (φ i) (y i)).comp (ContinuousLinearMap.proj i))) y :=
      Λ.hasFDerivAt.comp y (hasFDerivAt_pi.2 h1)
    rw [h2.fderiv]
    rfl
  have hG : ∀ w, derivSnd f (t, x₀) w = Λ fun i => e.shadowDeriv t (s i) (w i) := fun w => by
    rw [← ((eventually_hasFDerivAt_slice hf).self_of_nhds).fderiv]
    exact hψd x₀ hx w
  have hH : ∀ w, derivSndSnd f (t, x₀) w w = Λ fun i => e.shadowSecond t (s i) (w i) := by
    intro w
    rw [derivSndSnd_eq hf]
    refine (hasDerivAt_fderiv_line (hf.comp x₀ (contDiffAt_const.prodMk contDiffAt_id))).unique ?_
    have hline : HasDerivAt (fun r : ℝ => Λ fun i => fderiv ℝ (φ i) (x₀ i + r • w i) (w i))
        (Λ fun i => e.shadowSecond t (s i) (w i)) 0 :=
      Λ.hasFDerivAt.comp_hasDerivAt 0 (hasDerivAt_pi.2 fun i => by
        rw [shadowSecond_eq]
        exact hasDerivAt_fderiv_line
          ((contDiffAt_shadow_chart t (s i) (hx i)).of_le (WithTop.coe_le_coe.2 le_top)))
    refine hline.congr_of_eventuallyEq ?_
    have hev : ∀ᶠ r : ℝ in 𝓝 0, ∀ i, x₀ i + r • w i ∈ (A.chart (s i)).target :=
      eventually_all.2 fun i => ((continuous_const.add (continuous_id.smul continuous_const)
        ).tendsto' 0 (x₀ i) (by simp [hx₀])).eventually ((A.chart (s i)).open_target.mem_nhds (hx i))
    exact hev.mono fun r hr => hψd (x₀ + r • w) hr w
  have himm := fun i => h.isImmersedAt (n := 0) hs.1 i
  have hsecond : ∀ w, w ≠ 0 → derivSnd f (t, x₀) w = 0 →
      ∀ z, derivSnd f (t, x₀) z + derivSndSnd f (t, x₀) w w ≠ 0 := by
    intro w hw hw0 z hz
    rw [hG] at hw0
    rw [hG, hH, ← map_add] at hz
    exact h.turn_nondegenerate s hs.1 w hw (hΛ _ hw0) z (hΛ _ hz)
  have hiso := eventually_eq_of_secondOrder hf hsecond
  have hc : ContinuousAt (fun p : Fin 3 → M => fun i => A.chart (s i) (p i)) s :=
    continuousAt_pi.2 fun i => ContinuousAt.comp (g := A.chart (s i))
      ((A.chart (s i)).continuousAt (A.mem_source _)) (continuousAt_apply i s)
  have hsrc : ∀ᶠ p in 𝓝 s, ∀ i, p i ∈ (A.chart (s i)).source := eventually_all.2 fun i =>
    ((continuous_apply i).tendsto s).eventually
      ((A.chart (s i)).open_source.mem_nhds (A.mem_source _))
  filter_upwards [hc.eventually hiso, hsrc] with p hp hps htr
  have hval : ∀ (q : Fin 3 → M), q ∈ e.triples t → (∀ i, q i ∈ (A.chart (s i)).source) →
      f (t, fun i => A.chart (s i) (q i)) = 0 := fun q hq hqs => by
    have : (fun i => e.chartShadow (s i) (t, A.chart (s i) (q i))) = fun _ => e.shadow t (q 0) := by
      funext i
      rw [← hq.1.2 i 0]
      show e.shadow t ((A.chart (s i)).symm (A.chart (s i) (q i))) = _
      rw [(A.chart (s i)).left_inv (hqs i)]
    show Λ (fun i => e.chartShadow (s i) (t, A.chart (s i) (q i))) = 0
    rw [this]
    simp [Λ]
  have := hp (by rw [hval p htr hps, hval s hs fun i => A.mem_source _])
  exact funext fun i => (A.chart (s i)).injOn (hps i) (A.mem_source _) (congr_fun this i)

end IsGenericAt

/-- No three points of a nearby time near a nondegenerate branch point lie over one point. -/
theorem HasNondegenerateBranches.eventually_not_isMultiple (h : e.HasNondegenerateBranches t)
    {b : M} (hb : ¬ e.IsImmersedAt t b) :
    ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, fun _ => b), ¬ e.IsMultiple z.1 z.2 := by
  have hx : A.chart b b ∈ (A.chart b).target := (A.chart b).map_source (A.mem_source b)
  have hf : ContDiffAt ℝ 2 (e.chartShadow b) (t, A.chart b b) :=
    (e.contDiffAt_chartShadow (p := (t, A.chart b b)) hx).of_le (WithTop.coe_le_coe.2 le_top)
  have hG : derivSnd (e.chartShadow b) (t, A.chart b b) = e.shadowDeriv t b :=
    (e.shadowDeriv_eq t b).symm
  obtain ⟨hne, hsec⟩ := h b hb
  have h3 := eventually_not_three_of_secondOrder hf (by rwa [hG]) (by rwa [hG]) fun v hv hv0 z => by
    rw [hG] at hv0 ⊢
    rw [derivSndSnd_eq hf]
    have := hsec v hv hv0 z
    rwa [shadowSecond_eq] at this
  have hc : ContinuousAt (fun z : ℝ × (Fin 3 → M) => (z.1, fun i => A.chart b (z.2 i)))
      (t, fun _ => b) :=
    continuousAt_fst.prodMk (continuousAt_pi.2 fun i => ContinuousAt.comp (g := A.chart b)
      ((A.chart b).continuousAt (A.mem_source b))
      ((continuous_apply i).comp continuous_snd).continuousAt)
  have hsrc : ∀ᶠ z : ℝ × (Fin 3 → M) in 𝓝 (t, fun _ => b), ∀ i, z.2 i ∈ (A.chart b).source :=
    eventually_all.2 fun i => (((continuous_apply i).comp continuous_snd).tendsto _).eventually
      ((A.chart b).open_source.mem_nhds (A.mem_source b))
  filter_upwards [hc.eventually h3, hsrc] with z hz hzs hm
  refine hz (fun i j => ?_) fun i j hij => hm.1 ((A.chart b).injOn (hzs i) (hzs j) hij)
  show e.shadow z.1 ((A.chart b).symm (A.chart b (z.2 i))) =
    e.shadow z.1 ((A.chart b).symm (A.chart b (z.2 j)))
  rw [(A.chart b).left_inv (hzs i), (A.chart b).left_inv (hzs j)]
  exact hm.2 i j

end Family

end SurfaceKnot
