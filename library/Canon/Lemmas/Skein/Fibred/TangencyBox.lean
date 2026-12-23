/-
The local picture of a tangency of the shadows of a family of band germs: two strands over a
box of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.ShadowEvents
import Canon.Lemmas.Skein.Fibred.TwoStrandBox
import Canon.Lemmas.Skein.Fibred.ClosedPictureFamily
import Canon.Lemmas.Skein.Fibred.TurnedChart
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Canon.Lemmas.Skein.Fibred.GeneralPosition
import Canon.Lemmas.Diagram.TangencyWindow

/-!
# The local picture of a tangency of shadows

Let the shadows of the cores of a smooth family of band germs, which moves in one fibre chart of
a fibred manifold, have a nondegenerate tangency at one time `c`.  In a small box of a suitable
fibre chart the shadows of the cores of a nearby time are two strands, one above the other,
which are disjoint before `c` and cross exactly twice after `c`, or the other way round; the
same holds for the hybrid systems which are read at a time before `c` away from the point of
tangency and at a time after `c` near it.  This is the local half of the invariance of the
diagram value under a tangency: the two pictures differ by a second Reidemeister move.

## Main results

* `Skein.Fibred.isTwoStrandBox_of_isStrandWindow`,
  `Skein.Fibred.strandsDisjoint_of_isStrandWindow`,
  `Skein.Fibred.strandsCrossTwice_of_strandsMeetTwice`: from a window of a closed picture of
  the shadows to a box of the fibre chart.
* `Skein.Fibred.IsTangencyEvent.exists_closedPicture`: the closed picture of a family with a
  tangency event is a family of closed plane curves with a nondegenerate tangency.
* `Skein.Fibred.IsTangencyEvent.exists_isTwoStrandBox`: the local picture of a tangency.
-/

open scoped Manifold ContDiff Topology

open Set

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-! ## From a window of a closed picture to a box of the fibre chart -/

section Transfer

variable {p : M → F} {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M} {n : ℕ} {c : Fin n → ℝ → M}
  {Z : Fin n → ℝ → EuclideanSpace ℝ (Fin 2)} {R r : ℝ} {i j : Fin n}
  {s₁ s₂ w ℓ h ε₁ ε₂ ζ : ℝ}

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- The parameters of a window, rescaled by `2π`. -/
theorem two_pi_mul_mem_Icc {s s₀ w : ℝ} (hs : s ∈ Icc (s₀ - w) (s₀ + w)) :
    2 * Real.pi * s ∈ Icc (2 * Real.pi * s₀ - 2 * Real.pi * w)
      (2 * Real.pi * s₀ + 2 * Real.pi * w) := by
  have hpi := Real.pi_pos
  constructor <;> nlinarith [hs.1, hs.2]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H] [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I ∞ M] [TopologicalSpace F]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- A parameter of an open arc of a circle of length `2π`, rescaled, lies in the corresponding
open window of the parameters of period `1`. -/
theorem inWindow_of_inArc {n : ℕ} {k l : Fin n} {s₀ w s : ℝ}
    (h : PlaneDiagram.InArc k (2 * Real.pi * s₀ - 2 * Real.pi * w)
      (2 * Real.pi * s₀ + 2 * Real.pi * w) l (2 * Real.pi * s)) : InWindow k s₀ w l s := by
  have hpi := Real.pi_pos
  obtain ⟨hl, m, hm⟩ := h
  refine ⟨hl, -m, ?_⟩
  push_cast
  rw [abs_lt]
  constructor <;> nlinarith [hm.1, hm.2]

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **From a window of a closed picture to a box of the chart.**  Let the plane curves `Z l`, of
period `2π`, show the shadows of the curves `c l`, read in the chart `e` of the base and with
the parameter rescaled, wherever one of the two lies in the closed disc of radius `R`.  If `Z`
meets a window about the origin in two strands, the shadows of `c` meet the corresponding box of
the chart in two strands only. -/
theorem isTwoStrandBox_of_isStrandWindow (hZd : ∀ l, Differentiable ℝ (Z l))
    (hin : ∀ l s, ‖Z l (2 * Real.pi * s)‖ ≤ R →
      p (c l s) ∈ e.source ∧ e (p (c l s)) = Z l (2 * Real.pi * s))
    (hout : ∀ l s, p (c l s) ∈ e.source → ‖e (p (c l s))‖ ≤ R →
      e (p (c l s)) = Z l (2 * Real.pi * s))
    (hw : 0 < w) (hw' : w < 1 / 2) (hℓ : 0 < ℓ) (hh : 0 < h) (hℓh : ℓ + h ≤ R)
    (hε₁ : ε₁ = 1 ∨ ε₁ = -1) (hε₂ : ε₂ = 1 ∨ ε₂ = -1) (hζ : ζ = 1 ∨ ζ = -1)
    (hdisj : ¬ (i = j ∧ ∃ m : ℤ, |s₂ + m - s₁| ≤ 2 * w)) (hr : r ≤ R)
    (hwin : IsStrandWindow Z 0 i j (2 * Real.pi * s₁) (2 * Real.pi * s₂) (2 * Real.pi * w) ℓ h
      ε₁ ε₂ r)
    (hheight : ∀ s ∈ Icc (s₁ - w) (s₁ + w), ∀ s' ∈ Icc (s₂ - w) (s₂ + w),
      0 < ζ * (chartHeight ψ (c i s) - chartHeight ψ (c j s'))) :
    IsTwoStrandBox p e ψ c i j s₁ s₂ w ℓ h ε₁ ε₂ ζ := by
  have hpi := Real.pi_pos
  have hZc : ∀ l, Continuous fun s : ℝ => Z l (2 * Real.pi * s) := fun l =>
    (hZd l).continuous.comp (continuous_const.mul continuous_id)
  -- on the windows the closed picture shows the shadows
  have hwin₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), ‖Z i (2 * Real.pi * s)‖ < R := fun s hs =>
    hwin.norm_lt₁ hr (two_pi_mul_mem_Icc hs)
  have hwin₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w), ‖Z j (2 * Real.pi * s)‖ < R := fun s hs =>
    hwin.norm_lt₂ hr (two_pi_mul_mem_Icc hs)
  have heq₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w), e (p (c i s)) = Z i (2 * Real.pi * s) := fun s hs =>
    (hin i s (hwin₁ s hs).le).2
  have heq₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w), e (p (c j s)) = Z j (2 * Real.pi * s) := fun s hs =>
    (hin j s (hwin₂ s hs).le).2
  have hc₁ : s₁ - w ∈ Icc (s₁ - w) (s₁ + w) := ⟨le_rfl, by linarith⟩
  have hc₁' : s₁ + w ∈ Icc (s₁ - w) (s₁ + w) := ⟨by linarith, le_rfl⟩
  have hc₂ : s₂ - w ∈ Icc (s₂ - w) (s₂ + w) := ⟨le_rfl, by linarith⟩
  have hc₂' : s₂ + w ∈ Icc (s₂ - w) (s₂ + w) := ⟨by linarith, le_rfl⟩
  -- the velocity of the first coordinate
  have hderiv : ∀ (l : Fin n) (s : ℝ), ‖Z l (2 * Real.pi * s)‖ < R →
      deriv (fun s => e (p (c l s)) 0) s = deriv (Z l) (2 * Real.pi * s) 0 * (2 * Real.pi) := by
    intro l s hs
    have heq : (fun s' => e (p (c l s')) 0) =ᶠ[𝓝 s] fun s' => Z l (2 * Real.pi * s') 0 := by
      filter_upwards [((hZc l).norm.continuousAt (x := s)).preimage_mem_nhds (Iio_mem_nhds hs)]
        with s' hs'
      rw [(hin l s' (le_of_lt hs')).2]
    rw [heq.deriv_eq]
    have h3 : HasDerivAt (fun s' : ℝ => 2 * Real.pi * s') (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    exact ((hasDerivAt_apply (hZd l (2 * Real.pi * s)) 0).comp s h3).deriv
  have hmul : ∀ {a b : ℝ}, 0 < a * b → 0 < a * (b * (2 * Real.pi)) := fun {a b} hab => by
    have := mul_pos hab (by positivity : (0 : ℝ) < 2 * Real.pi)
    linarith [mul_assoc a b (2 * Real.pi)]
  refine ⟨hw, hw', hℓ, hh, hε₁, hε₂, hζ, hdisj, fun s hs => (hin i s (hwin₁ s hs).le).1,
    fun s hs => (hin j s (hwin₂ s hs).le).1, fun s hs => ?_, fun s hs => ?_, ?_, ?_, ?_, ?_,
    fun s hs h0 => ?_, fun s hs h0 => ?_, fun l s hsrc h0 h1 => ?_, hheight⟩
  · rw [hderiv i s (hwin₁ s hs)]
    exact hmul (hwin.deriv_pos₁ _ (two_pi_mul_mem_Icc hs))
  · rw [hderiv j s (hwin₂ s hs)]
    exact hmul (hwin.deriv_pos₂ _ (two_pi_mul_mem_Icc hs))
  · have h3 := hwin.left₁
    rw [heq₁ _ hc₁, mul_sub]
    simpa using h3
  · have h3 := hwin.right₁
    rw [heq₁ _ hc₁', mul_add]
    simpa using h3
  · have h3 := hwin.left₂
    rw [heq₂ _ hc₂, mul_sub]
    simpa using h3
  · have h3 := hwin.right₂
    rw [heq₂ _ hc₂', mul_add]
    simpa using h3
  · rw [heq₁ s hs] at h0 ⊢
    simpa using hwin.abs_lt₁ _ (two_pi_mul_mem_Icc hs) (by simpa using h0)
  · rw [heq₂ s hs] at h0 ⊢
    simpa using hwin.abs_lt₂ _ (two_pi_mul_mem_Icc hs) (by simpa using h0)
  · have h3 : ‖e (p (c l s))‖ ≤ R :=
      (norm_le_abs_add_abs _).trans ((add_le_add h0 h1).trans hℓh)
    rw [hout l s hsrc h3] at h0 h1
    rcases hwin.only l (2 * Real.pi * s) (by simpa using h0) (by simpa using h1) with h4 | h4
    · exact Or.inl (inWindow_of_inArc h4)
    · exact Or.inr (inWindow_of_inArc h4)

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Disjoint strands of a closed picture show disjoint strands of the shadows. -/
theorem strandsDisjoint_of_isStrandWindow
    (hin : ∀ l s, ‖Z l (2 * Real.pi * s)‖ ≤ R →
      p (c l s) ∈ e.source ∧ e (p (c l s)) = Z l (2 * Real.pi * s))
    (hr : r ≤ R)
    (hwin : IsStrandWindow Z 0 i j (2 * Real.pi * s₁) (2 * Real.pi * s₂) (2 * Real.pi * w) ℓ h
      ε₁ ε₂ r)
    (hne : ∀ t ∈ Icc (2 * Real.pi * s₁ - 2 * Real.pi * w) (2 * Real.pi * s₁ + 2 * Real.pi * w),
      ∀ t' ∈ Icc (2 * Real.pi * s₂ - 2 * Real.pi * w) (2 * Real.pi * s₂ + 2 * Real.pi * w),
        Z i t ≠ Z j t') :
    StrandsDisjoint p c i j s₁ s₂ w := by
  intro s hs s' hs' hss'
  have h1 := hin i s (hwin.norm_lt₁ hr (two_pi_mul_mem_Icc hs)).le
  have h2 := hin j s' (hwin.norm_lt₂ hr (two_pi_mul_mem_Icc hs')).le
  exact hne _ (two_pi_mul_mem_Icc hs) _ (two_pi_mul_mem_Icc hs') (by rw [← h1.2, ← h2.2, hss'])

omit [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- Strands of a closed picture which meet exactly twice show strands of the shadows which cross
exactly twice. -/
theorem strandsCrossTwice_of_strandsMeetTwice
    (hin : ∀ l s, ‖Z l (2 * Real.pi * s)‖ ≤ R →
      p (c l s) ∈ e.source ∧ e (p (c l s)) = Z l (2 * Real.pi * s))
    (hr : r ≤ R)
    (hwin : IsStrandWindow Z 0 i j (2 * Real.pi * s₁) (2 * Real.pi * s₂) (2 * Real.pi * w) ℓ h
      ε₁ ε₂ r) {d : ℝ}
    (hmeet : StrandsMeetTwice Z 0 i j (2 * Real.pi * s₁) (2 * Real.pi * s₂) (2 * Real.pi * w) d) :
    StrandsCrossTwice p e c i j s₁ s₂ w d := by
  have hpi := Real.pi_pos
  obtain ⟨a, a', b, b', ha, ha', hb, hb', hne, hab, hab', hda, hda', huniq⟩ := hmeet
  have hmul : ∀ t : ℝ, 2 * Real.pi * (t / (2 * Real.pi)) = t := fun t => by field_simp
  have hdiv : ∀ {t s₀ : ℝ}, t ∈ Icc (2 * Real.pi * s₀ - 2 * Real.pi * w)
      (2 * Real.pi * s₀ + 2 * Real.pi * w) → t / (2 * Real.pi) ∈ Icc (s₀ - w) (s₀ + w) := by
    intro t s₀ ht
    constructor
    · rw [le_div_iff₀ (by positivity)]
      nlinarith [ht.1]
    · rw [div_le_iff₀ (by positivity)]
      nlinarith [ht.2]
  have hin₁ : ∀ s ∈ Icc (s₁ - w) (s₁ + w),
      p (c i s) ∈ e.source ∧ e (p (c i s)) = Z i (2 * Real.pi * s) := fun s hs =>
    hin i s (hwin.norm_lt₁ hr (two_pi_mul_mem_Icc hs)).le
  have hin₂ : ∀ s ∈ Icc (s₂ - w) (s₂ + w),
      p (c j s) ∈ e.source ∧ e (p (c j s)) = Z j (2 * Real.pi * s) := fun s hs =>
    hin j s (hwin.norm_lt₂ hr (two_pi_mul_mem_Icc hs)).le
  have h1 := hin₁ _ (hdiv ha)
  have h1' := hin₁ _ (hdiv ha')
  have h2 := hin₂ _ (hdiv hb)
  have h2' := hin₂ _ (hdiv hb')
  rw [hmul] at h1 h1' h2 h2'
  refine ⟨a / (2 * Real.pi), a' / (2 * Real.pi), b / (2 * Real.pi), b' / (2 * Real.pi), hdiv ha,
    hdiv ha', hdiv hb, hdiv hb', fun h3 => hne ?_, e.injOn h1.1 h2.1 (by rw [h1.2, h2.2, hab]),
    e.injOn h1'.1 h2'.1 (by rw [h1'.2, h2'.2, hab']), ?_, ?_, fun s hs s' hs' hss' => ?_⟩
  · rw [← hmul a, ← hmul a', h3]
  · rw [h1.2]
    simpa using hda
  · rw [h1'.2]
    simpa using hda'
  · have h3 : Z i (2 * Real.pi * s) = Z j (2 * Real.pi * s') := by
      rw [← (hin₁ s hs).2, ← (hin₂ s' hs').2, hss']
    have hs2 : ∀ {x y : ℝ}, 2 * Real.pi * x = y → x = y / (2 * Real.pi) := fun {x y} hxy => by
      rw [← hxy]
      field_simp
    rcases huniq _ (two_pi_mul_mem_Icc hs) _ (two_pi_mul_mem_Icc hs') h3 with ⟨h4, h5⟩ | ⟨h4, h5⟩
    · exact Or.inl ⟨hs2 h4, hs2 h5⟩
    · exact Or.inr ⟨hs2 h4, hs2 h5⟩

end Transfer

/-! ## The closed picture of a tangency event -/

omit [ChartedSpace (EuclideanHalfSpace 2) F] [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The closed picture of a tangency event.**  Let the shadows of the cores of a smooth family
of band germs which moves in one fibre chart have a nondegenerate tangency at the time `c`, and
let `e'` be the base chart `e` followed by a direct isometry of the plane which moves the point
of tangency to the origin and makes the common tangent there not vertical.  Then there is a
jointly smooth family `K` of systems of closed plane curves of period `2π` which shows the
shadows of the cores, read in the chart `e'` and with the parameter rescaled, wherever one of
the two lies in the closed disc of radius `R`, and which has a nondegenerate tangency at the
origin at the time `c`, with nonvertical tangent and no third branch through the origin. -/
theorem IsTangencyEvent.exists_closedPicture [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsFibred o p) {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) (hloc : IsLocalFamily p e r G)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) {i j : Fin n} {s₁ s₂ : ℝ}
    (hev : IsTangencyEvent o p e (fun u i s => G u i (s, 0)) c i j s₁ s₂)
    {e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {L : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)} (hsrc : e'.source = e.source)
    (he' : ∀ y ∈ e.source, e' y = L (e y - e (p (G c i (s₁, 0)))))
    (hLdet : ∀ a b, planeDet (L a) (L b) = planeDet a b)
    (hLv : L (deriv (fun s => e (p (G c i (s, 0)))) s₁) 0 ≠ 0) (R : ℝ) :
    ∃ K : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2),
      (∀ l, ContDiff ℝ ∞ fun q : ℝ × ℝ => K q.1 l q.2) ∧
      (∀ u l, Function.Periodic (K u l) (2 * Real.pi)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ l s, ‖K u l (2 * Real.pi * s)‖ ≤ R →
        p (G u l (s, 0)) ∈ e'.source ∧ e' (p (G u l (s, 0))) = K u l (2 * Real.pi * s)) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ l s, p (G u l (s, 0)) ∈ e'.source →
        ‖e' (p (G u l (s, 0)))‖ ≤ R → e' (p (G u l (s, 0))) = K u l (2 * Real.pi * s)) ∧
      ¬ SameParam i j (2 * Real.pi * s₁) (2 * Real.pi * s₂) ∧
      K c i (2 * Real.pi * s₁) = 0 ∧ K c j (2 * Real.pi * s₂) = 0 ∧
      (∀ l t, K c l t = 0 →
        SameParam i l (2 * Real.pi * s₁) t ∨ SameParam j l (2 * Real.pi * s₂) t) ∧
      deriv (K c i) (2 * Real.pi * s₁) 0 ≠ 0 ∧ deriv (K c j) (2 * Real.pi * s₂) 0 ≠ 0 ∧
      planeDet (deriv (K c i) (2 * Real.pi * s₁)) (deriv (K c j) (2 * Real.pi * s₂)) = 0 ∧
      Function.Injective (fderiv ℝ (fun z : ℝ × ℝ × ℝ =>
        (K z.1 i z.2.1 - K z.1 j z.2.2,
          planeDet (deriv (K z.1 i) z.2.1) (deriv (K z.1 j) z.2.2)))
          (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂)) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  set x₀ : EuclideanSpace ℝ (Fin 2) := e (p (G c i (s₁, 0))) with hx₀
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  have hC : IsCoreFamily I fun u i s => G u i (s, 0) := hG.isCoreFamily
  -- the closed picture in the chart `e`
  set r' : ℝ := max r ‖x₀‖ with hr'
  have hloc' : IsLocalCoreFamily p e r' fun u i s => G u i (s, 0) :=
    (hloc.mono (le_max_left r ‖x₀‖)).isLocalCoreFamily
  have hy₀ : p (G c i (s₁, 0)) ∈ e.symm '' Metric.closedBall 0 r' :=
    ⟨x₀, mem_closedBall_zero_iff.2 (le_max_right _ _), e.left_inv hev.mem_source⟩
  have hregc : IsRegularOver o p (fun i s => G c i (s, 0))
      (e.symm '' Metric.closedBall 0 r')ᶜ :=
    hev.isRegularOver.mono fun y hy hy' => hy (by rw [mem_singleton_iff.1 hy']; exact hy₀)
  set ρK : ℝ := r' + |R| + 1 with hρK
  have hr'ρ : r' < ρK := by linarith [abs_nonneg R]
  obtain ⟨K, hKs, hKp, hKin, hKout, -, -⟩ :=
    hloc'.exists_closedPicture hp hψ hC hc01 hregc hr'ρ
  have hx₀ρ : ‖x₀‖ + R < ρK := by linarith [le_max_right r ‖x₀‖, le_abs_self R]
  have hx₀ρ' : ‖x₀‖ < ρK := by linarith [le_max_right r ‖x₀‖, abs_nonneg R]
  -- where the closed picture is in the disc it shows the shadows
  have hKmem : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l s, ‖K u l (2 * Real.pi * s)‖ ≤ ρK →
      p (G u l (s, 0)) ∈ e.source ∧ K u l (2 * Real.pi * s) = e (p (G u l (s, 0))) := by
    intro u hu l s hs
    have h1 : p (G u l (s, 0)) ∈ e.symm '' Metric.closedBall 0 ρK := by
      by_contra hcon
      exact absurd (hKout u hu l s hcon) (not_lt.2 hs)
    exact ⟨(hψ.mem_symm_image_iff.1 h1).1, hKin u hu l s h1⟩
  have hKmem' : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l s, p (G u l (s, 0)) ∈ e.source →
      ‖e (p (G u l (s, 0)))‖ ≤ ρK → K u l (2 * Real.pi * s) = e (p (G u l (s, 0))) := by
    intro u hu l s hs hn
    exact hKin u hu l s (hψ.mem_symm_image_iff.2 ⟨hs, mem_closedBall_zero_iff.2 hn⟩)
  have hKc : ∀ l, Continuous fun q : ℝ × ℝ => K q.1 l q.2 := fun l => (hKs l).continuous
  have hKu : ∀ u l, ContDiff ℝ ∞ (K u l) := fun u l =>
    (hKs l).comp (contDiff_const.prodMk contDiff_id)
  -- the velocity of the shadow and of the closed picture
  have hvel : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l s, ‖K u l (2 * Real.pi * s)‖ < ρK →
      deriv (fun s => e (p (G u l (s, 0)))) s =
        (2 * Real.pi) • deriv (K u l) (2 * Real.pi * s) := by
    intro u hu l s hs
    have hcont : Continuous fun s' : ℝ => K u l (2 * Real.pi * s') :=
      (hKu u l).continuous.comp (continuous_const.mul continuous_id)
    have heq : (fun s' => e (p (G u l (s', 0)))) =ᶠ[𝓝 s] fun s' => K u l (2 * Real.pi * s') := by
      filter_upwards [(hcont.norm.continuousAt (x := s)).preimage_mem_nhds (Iio_mem_nhds hs)]
        with s' hs'
      exact ((hKmem u hu l s' (le_of_lt hs')).2).symm
    rw [heq.deriv_eq]
    have h3 : HasDerivAt (fun s' : ℝ => 2 * Real.pi * s') (2 * Real.pi) s := by
      simpa using (hasDerivAt_id s).const_mul (2 * Real.pi)
    have h4 : HasDerivAt (K u l) (deriv (K u l) (2 * Real.pi * s)) (2 * Real.pi * s) :=
      ((hKu u l).differentiable (by simp) _).hasDerivAt
    exact (h4.scomp s h3).deriv
  -- the picture at the point of tangency
  have hK₁ : K c i (2 * Real.pi * s₁) = x₀ :=
    hKin c hc01 i s₁ (image_mono (Metric.closedBall_subset_closedBall hr'ρ.le) hy₀)
  have hproj : p (G c j (s₂, 0)) = p (G c i (s₁, 0)) := hev.proj_eq.symm
  have hK₂ : K c j (2 * Real.pi * s₂) = x₀ := by
    have h1 := hKin c hc01 j s₂ (by
      rw [hproj]
      exact image_mono (Metric.closedBall_subset_closedBall hr'ρ.le) hy₀)
    rw [h1, hproj]
  have hsrc₂ : p (G c j (s₂, 0)) ∈ e.source := by
    rw [hproj]
    exact hev.mem_source
  set v₁ := deriv (fun s => e (p (G c i (s, 0)))) s₁ with hv₁def
  set v₂ := deriv (fun s => e (p (G c j (s, 0)))) s₂ with hv₂def
  set d₁ := deriv (K c i) (2 * Real.pi * s₁) with hd₁def
  set d₂ := deriv (K c j) (2 * Real.pi * s₂) with hd₂def
  have hvd₁ : v₁ = (2 * Real.pi) • d₁ := hvel c hc01 i s₁ (by rw [hK₁]; exact hx₀ρ')
  have hvd₂ : v₂ = (2 * Real.pi) • d₂ := hvel c hc01 j s₂ (by rw [hK₂]; exact hx₀ρ')
  have hv₂ne : v₂ ≠ 0 := hev.immersed e ψ hψ j s₂ hsrc₂
  have hpar : planeDet d₁ d₂ = 0 := by
    have h1 : planeDet v₁ v₂ = 0 := hev.planeDet_eq_zero
    rw [hvd₁, hvd₂, Reidemeister.planeDet_smul_left, Reidemeister.planeDet_smul_right] at h1
    have h2 := (mul_eq_zero.1 h1).resolve_left hpi.ne'
    exact (mul_eq_zero.1 h2).resolve_left hpi.ne'
  have hLd₁ : L d₁ 0 ≠ 0 := by
    intro h0
    apply hLv
    rw [hvd₁, map_smul, PiLp.smul_apply, h0, smul_zero]
  have hLd₂ : L d₂ 0 ≠ 0 := by
    intro h0
    have h1 : planeDet (L d₁) (L d₂) = 0 := by rw [hLdet, hpar]
    rw [planeDet, h0, mul_zero, sub_zero] at h1
    have h2 : L d₂ 1 = 0 := (mul_eq_zero.1 h1).resolve_left hLd₁
    have h3 : L d₂ = 0 := by
      ext k
      fin_cases k
      · exact h0
      · exact h2
    have h4 : d₂ = 0 := L.injective (h3.trans (map_zero L).symm)
    apply hv₂ne
    rw [hvd₂, h4, smul_zero]
  -- the picture in the chart `e'`
  set K' : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2) := fun u l t => L (K u l t - x₀) with hK'
  have hK'deriv : ∀ u l t, deriv (K' u l) t = L (deriv (K u l) t) := by
    intro u l t
    have h4 : HasDerivAt (K u l) (deriv (K u l) t) t :=
      ((hKu u l).differentiable (by simp) t).hasDerivAt
    exact ((L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ]
      EuclideanSpace ℝ (Fin 2)).hasFDerivAt.comp_hasDerivAt t (h4.sub_const x₀)).deriv
  refine ⟨K', fun l => L.contDiff.comp ((hKs l).sub contDiff_const), fun u l t => ?_,
    fun u hu l s hn => ?_, fun u hu l s hs hn => ?_, ?_, ?_, ?_, fun l t hlt => ?_, ?_, ?_, ?_, ?_⟩
  · simp only [hK']
    rw [hKp u l t]
  · simp only [hK'] at hn ⊢
    rw [LinearIsometryEquiv.norm_map] at hn
    have h2 : ‖K u l (2 * Real.pi * s)‖ ≤ ρK :=
      (norm_le_norm_add_norm_sub' _ x₀).trans (by linarith)
    obtain ⟨h3, h4⟩ := hKmem u hu l s h2
    exact ⟨hsrc ▸ h3, by rw [he' _ h3, ← h4]⟩
  · have hs' : p (G u l (s, 0)) ∈ e.source := hsrc ▸ hs
    rw [he' _ hs', LinearIsometryEquiv.norm_map] at hn
    have h2 : ‖e (p (G u l (s, 0)))‖ ≤ ρK :=
      (norm_le_norm_add_norm_sub' _ x₀).trans (by linarith)
    simp only [hK']
    rw [he' _ hs', hKmem' u hu l s hs' h2]
  · rintro ⟨hij, k, hk⟩
    refine hev.ne ⟨hij, -k, ?_⟩
    have h3 : (2 * Real.pi) * (s₁ - s₂ - k) = 0 := by linarith
    have h4 := (mul_eq_zero.1 h3).resolve_left hpi.ne'
    push_cast
    linarith
  · simp only [hK']
    rw [hK₁, sub_self, map_zero]
  · simp only [hK']
    rw [hK₂, sub_self, map_zero]
  · have h3 : K c l t = x₀ := sub_eq_zero.1 (L.injective (hlt.trans (map_zero L).symm))
    obtain ⟨s, rfl⟩ : ∃ s, t = 2 * Real.pi * s := ⟨t / (2 * Real.pi), by field_simp⟩
    obtain ⟨hsrc', hKe⟩ := hKmem c hc01 l s (by rw [h3]; exact hx₀ρ'.le)
    have h5 : p (G c l (s, 0)) = p (G c i (s₁, 0)) :=
      e.injOn hsrc' hev.mem_source (by rw [← hKe, h3])
    rcases hev.eq_of_proj_eq l s h5 with ⟨hl, m, hm⟩ | ⟨hl, m, hm⟩
    · refine Or.inl ⟨hl.symm, -m, ?_⟩
      rw [hm]
      push_cast
      ring
    · refine Or.inr ⟨hl.symm, -m, ?_⟩
      rw [hm]
      push_cast
      ring
  · rw [hK'deriv]
    exact hLd₁
  · rw [hK'deriv]
    exact hLd₂
  · rw [hK'deriv, hK'deriv, hLdet]
    exact hpar
  · -- the system of the closed picture is the system of the event after linear changes
    set Φ : ℝ × ℝ × ℝ → EuclideanSpace ℝ (Fin 2) × ℝ := fun x =>
      (e (p (G x.1 i (x.2.1, 0))) - e (p (G x.1 j (x.2.2, 0))),
        planeDet (deriv (fun s => e (p (G x.1 i (s, 0)))) x.2.1)
          (deriv (fun s => e (p (G x.1 j (s, 0)))) x.2.2)) with hΦ
    have hΦinj : Function.Injective (fderiv ℝ Φ (c, s₁, s₂)) := hev.injective_fderiv
    have hΦd : DifferentiableAt ℝ Φ (c, s₁, s₂) := by
      by_contra hnd
      rw [fderiv_zero_of_not_differentiableAt hnd] at hΦinj
      have h1 : ((1 : ℝ), ((0 : ℝ), (0 : ℝ))) = 0 := hΦinj (by simp)
      simp at h1
    set Sd : ℝ × ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
      (ContinuousLinearMap.fst ℝ ℝ (ℝ × ℝ)).prod
        (((2 * Real.pi)⁻¹ : ℝ) • ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)) with hSd
    set A : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ :=
      ((L.toContinuousLinearEquiv : EuclideanSpace ℝ (Fin 2) →L[ℝ]
        EuclideanSpace ℝ (Fin 2)).comp
          (ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)).prod
        (((2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ : ℝ) •
          ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) ℝ) with hA
    have hA1 : ∀ y : EuclideanSpace ℝ (Fin 2) × ℝ,
        A y = (L y.1, (2 * Real.pi)⁻¹ * (2 * Real.pi)⁻¹ * y.2) := fun y => rfl
    have hSd1 : ∀ z : ℝ × ℝ × ℝ,
        Sd z = (z.1, (2 * Real.pi)⁻¹ * z.2.1, (2 * Real.pi)⁻¹ * z.2.2) := fun z => rfl
    have hSdP : Sd (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂) = (c, s₁, s₂) := by
      rw [hSd1]
      simp only
      rw [inv_mul_cancel_left₀ hpi.ne', inv_mul_cancel_left₀ hpi.ne']
    have hev' : (fun z : ℝ × ℝ × ℝ => (K' z.1 i z.2.1 - K' z.1 j z.2.2,
        planeDet (deriv (K' z.1 i) z.2.1) (deriv (K' z.1 j) z.2.2)))
        =ᶠ[𝓝 (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂)] fun z => A (Φ (Sd z)) := by
      have hopen₀ : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂),
          z.1 ∈ Ioo (0 : ℝ) 1 :=
        (continuous_fst.continuousAt
          (x := (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂))).preimage_mem_nhds
            (isOpen_Ioo.mem_nhds hc)
      have hopen₁ : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂),
          ‖K z.1 i z.2.1‖ < ρK := by
        have hcont : Continuous fun z : ℝ × ℝ × ℝ => ‖K z.1 i z.2.1‖ :=
          ((hKc i).comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).norm
        exact (hcont.continuousAt (x := (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂))).preimage_mem_nhds
          (Iio_mem_nhds (by simp only; rw [hK₁]; exact hx₀ρ'))
      have hopen₂ : ∀ᶠ z : ℝ × ℝ × ℝ in 𝓝 (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂),
          ‖K z.1 j z.2.2‖ < ρK := by
        have hcont : Continuous fun z : ℝ × ℝ × ℝ => ‖K z.1 j z.2.2‖ :=
          ((hKc j).comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd))).norm
        exact (hcont.continuousAt (x := (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂))).preimage_mem_nhds
          (Iio_mem_nhds (by simp only; rw [hK₂]; exact hx₀ρ'))
      filter_upwards [hopen₀, hopen₁, hopen₂] with z hz₀ hz₁ hz₂
      obtain ⟨u, t, t'⟩ := z
      dsimp only at hz₀ hz₁ hz₂
      have hu : u ∈ Icc (0 : ℝ) 1 := ⟨hz₀.1.le, hz₀.2.le⟩
      have ht : 2 * Real.pi * ((2 * Real.pi)⁻¹ * t) = t := by field_simp
      have ht' : 2 * Real.pi * ((2 * Real.pi)⁻¹ * t') = t' := by field_simp
      have e1 := (hKmem u hu i ((2 * Real.pi)⁻¹ * t) (by rw [ht]; exact hz₁.le)).2
      have e2 := (hKmem u hu j ((2 * Real.pi)⁻¹ * t') (by rw [ht']; exact hz₂.le)).2
      have w1 := hvel u hu i ((2 * Real.pi)⁻¹ * t) (by rw [ht]; exact hz₁)
      have w2 := hvel u hu j ((2 * Real.pi)⁻¹ * t') (by rw [ht']; exact hz₂)
      rw [ht] at e1 w1
      rw [ht'] at e2 w2
      rw [hSd1, hA1]
      simp only [hΦ]
      rw [← e1, ← e2, w1, w2, hK'deriv, hK'deriv, hLdet, Reidemeister.planeDet_smul_left,
        Reidemeister.planeDet_smul_right]
      simp only [hK']
      refine Prod.ext ?_ ?_
      · simp only [map_sub]
        abel
      · simp only
        field_simp
    have hder : HasFDerivAt (fun z => A (Φ (Sd z)))
        (A.comp ((fderiv ℝ Φ (c, s₁, s₂)).comp Sd)) (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂) := by
      have h1 : HasFDerivAt Φ (fderiv ℝ Φ (c, s₁, s₂))
          (Sd (c, 2 * Real.pi * s₁, 2 * Real.pi * s₂)) := by
        rw [hSdP]
        exact hΦd.hasFDerivAt
      exact A.hasFDerivAt.comp _ (h1.comp _ Sd.hasFDerivAt)
    rw [(hder.congr_of_eventuallyEq hev').fderiv]
    have hAinj : Function.Injective A := by
      intro y y' hyy'
      rw [hA1, hA1] at hyy'
      have h1 := L.injective (Prod.mk.inj hyy').1
      have h3 : y.2 = y'.2 := mul_left_cancel₀ (by positivity) (Prod.mk.inj hyy').2
      exact Prod.ext h1 h3
    have hSinj : Function.Injective Sd := by
      intro z z' hzz'
      rw [hSd1, hSd1] at hzz'
      have h1 := (Prod.mk.inj hzz').1
      have h2 := (Prod.mk.inj (Prod.mk.inj hzz').2).1
      have h3 := (Prod.mk.inj (Prod.mk.inj hzz').2).2
      exact Prod.ext h1 (Prod.ext (mul_left_cancel₀ (by positivity) h2)
        (mul_left_cancel₀ (by positivity) h3))
    intro z z' hzz'
    exact hSinj (hΦinj (hAinj hzz'))

/-! ## The local picture of a tangency -/

omit [IsManifold (𝓡∂ 2) ∞ F] in
/-- **The local picture of a nondegenerate tangency.**  Let the shadows of the cores of a
smooth family of band germs which moves in one fibre chart have a nondegenerate tangency at the
time `c`.  Then there are a fibre chart with the same domain of the base chart, a box of it and
a radius `ρ` such that for every slope
function `σ` which is `1` where the time-`c` shadow lies within `ρ / 2` of the point of tangency
(in the chart `e`) and `0` where it does not lie within `ρ`, and all times `a' < c < b'` close
enough to `c`: the cores of the time `a'` and the cores of the hybrid `G (a' + (b' - a') σ)` are
two strands over the box, with the same data; the slope function vanishes outside the two
windows and, on the windows, where the first coordinate is at least `ℓ / 2` in absolute value;
and on one of the two systems the strands are disjoint while on the other they cross exactly
twice, near the middle of the box. -/
theorem IsTangencyEvent.exists_isTwoStrandBox [T2Space M] [T2Space F]
    {o : Manifold.Orientation I M} {p : M → F} (hp : IsSmoothlyFibred o p)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {G : ℝ → Fin n → ℝ × ℝ → M} (hG : IsGermFamily I G) {r : ℝ} (hloc : IsLocalFamily p e r G)
    {c : ℝ} (hc : c ∈ Set.Ioo (0 : ℝ) 1) {i j : Fin n} {s₁ s₂ : ℝ}
    (hev : IsTangencyEvent o p e (fun u i s => G u i (s, 0)) c i j s₁ s₂) :
    ∃ (e' : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ' : EuclideanSpace ℝ (Fin 3) → M) (w ℓ h ε₁ ε₂ ζ ρ : ℝ), IsFibreChart o p e' ψ' ∧
      e'.source = e.source ∧ 0 < ρ ∧
      ∀ σ : Fin n → ℝ → ℝ, (∀ l, ContDiff ℝ ∞ (σ l)) → (∀ l s, σ l (s + 1) = σ l s) →
        (∀ l s, σ l s ∈ Set.Icc (0 : ℝ) 1) →
        (∀ l s, p (G c l (s, 0)) ∈
          e.symm '' Metric.closedBall (e (p (G c i (s₁, 0)))) (ρ / 2) → σ l s = 1) →
        (∀ l s, p (G c l (s, 0)) ∉ e.symm '' Metric.ball (e (p (G c i (s₁, 0)))) ρ → σ l s = 0) →
        ∃ δ : ℝ, 0 < δ ∧ ∀ a' b' : ℝ, c - δ < a' → a' < c → c < b' → b' < c + δ →
          IsTwoStrandBox p e' ψ' (fun l s => G a' l (s, 0)) i j s₁ s₂ w ℓ h ε₁ ε₂ ζ ∧
          IsTwoStrandBox p e' ψ' (fun l s => G (a' + (b' - a') * σ l s) l (s, 0))
            i j s₁ s₂ w ℓ h ε₁ ε₂ ζ ∧
          (∀ l s, ¬ InWindow i s₁ w l s → ¬ InWindow j s₂ w l s → σ l s = 0) ∧
          (∀ s ∈ Set.Icc (s₁ - w) (s₁ + w), ℓ / 2 ≤ |e' (p (G a' i (s, 0))) 0| → σ i s = 0) ∧
          (∀ s ∈ Set.Icc (s₂ - w) (s₂ + w), ℓ / 2 ≤ |e' (p (G a' j (s, 0))) 0| → σ j s = 0) ∧
          (∀ s ∈ Set.Icc (s₁ - w) (s₁ + w),
            ℓ / 2 ≤ |e' (p (G (a' + (b' - a') * σ i s) i (s, 0))) 0| → σ i s = 0) ∧
          (∀ s ∈ Set.Icc (s₂ - w) (s₂ + w),
            ℓ / 2 ≤ |e' (p (G (a' + (b' - a') * σ j s) j (s, 0))) 0| → σ j s = 0) ∧
          ((StrandsDisjoint p (fun l s => G a' l (s, 0)) i j s₁ s₂ w ∧
              StrandsCrossTwice p e' (fun l s => G (a' + (b' - a') * σ l s) l (s, 0))
                i j s₁ s₂ w (ℓ / 20)) ∨
            (StrandsCrossTwice p e' (fun l s => G a' l (s, 0)) i j s₁ s₂ w (ℓ / 20) ∧
              StrandsDisjoint p (fun l s => G (a' + (b' - a') * σ l s) l (s, 0))
                i j s₁ s₂ w)) := by
  classical
  have hpi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hpi3 := Real.pi_gt_three
  have hc01 : c ∈ Icc (0 : ℝ) 1 := ⟨hc.1.le, hc.2.le⟩
  -- the chart
  have hv : deriv (fun s => e (p (G c i (s, 0)))) s₁ ≠ 0 :=
    hev.immersed e ψ hψ i s₁ hev.mem_source
  obtain ⟨e', ψ', L, hψ', hsrc, he', hLdet, hLv⟩ := hψ.exists_turned (e (p (G c i (s₁, 0)))) hv
  -- the closed picture
  obtain ⟨K, hKs, hKp, hKin, hKout, hne, hK₁, hK₂, hKx, hKv₁, hKv₂, hKpar, hKnd⟩ :=
    hev.exists_closedPicture hp.1 hψ hG hloc hc hsrc he' hLdet hLv 3
  have hKu : ∀ u l, ContDiff ℝ ∞ (K u l) := fun u l =>
    (hKs l).comp (contDiff_const.prodMk contDiff_id)
  -- the heights of the two branches
  have hint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ l s, I.IsInteriorPoint (G u l (s, 0)) := fun u hu l s =>
    (hG.2 u hu).2.2.2.2 l s
  have hX₁ : G c i (s₁, 0) ∈ range ψ' :=
    hψ'.mem_range _ (hint c hc01 i s₁) (hsrc ▸ hev.mem_source)
  have hX₂ : G c j (s₂, 0) ∈ range ψ' :=
    hψ'.mem_range _ (hint c hc01 j s₂) (by
      rw [hsrc]
      have h1 : p (G c j (s₂, 0)) = p (G c i (s₁, 0)) := hev.proj_eq.symm
      rw [h1]
      exact hev.mem_source)
  have hXne : G c i (s₁, 0) ≠ G c j (s₂, 0) := fun h1 =>
    hev.ne ((hG.2 c hc01).2.2.2.1 i j s₁ s₂ h1)
  have hhne : chartHeight ψ' (G c i (s₁, 0)) ≠ chartHeight ψ' (G c j (s₂, 0)) :=
    hψ'.chartHeight_ne hX₁ hX₂ hev.proj_eq hXne
  obtain ⟨ζ, hζ, hζpos⟩ : ∃ ζ : ℝ, (ζ = 1 ∨ ζ = -1) ∧
      0 < ζ * (chartHeight ψ' (G c i (s₁, 0)) - chartHeight ψ' (G c j (s₂, 0))) := by
    rcases lt_or_gt_of_ne hhne with h1 | h1
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hcontH : ∀ (l : Fin n) (s : ℝ), G c l (s, 0) ∈ range ψ' →
      ContinuousAt (fun q : ℝ × ℝ => chartHeight ψ' (G q.1 l (q.2, 0))) (c, s) := by
    intro l s hX
    have h1 : ContinuousAt (fun x => EuclideanSpace.proj (2 : Fin 3) (fibreInv ψ' x))
        (G c l (s, 0)) :=
      (EuclideanSpace.proj (2 : Fin 3)).continuous.continuousAt.comp
        (hψ'.contMDiffAt_fibreInv hX).continuousAt
    have h2 : ContinuousAt (chartHeight ψ') (G c l (s, 0)) := by
      refine h1.congr ?_
      filter_upwards [hψ'.isOpen_range.mem_nhds hX] with x hx
      exact (hψ'.chartHeight_eq hx).symm
    have h3 : Continuous fun q : ℝ × ℝ => G q.1 l (q.2, 0) :=
      (hG.1 l).continuous.comp (continuous_fst.prodMk (continuous_snd.prodMk continuous_const))
    exact ContinuousAt.comp (f := fun q : ℝ × ℝ => G q.1 l (q.2, 0)) (g := chartHeight ψ')
      h2 h3.continuousAt
  obtain ⟨ηh, hηh, hheight⟩ : ∃ ηh > 0, ∀ u s u' s', |u - c| < ηh → |s - s₁| < ηh →
      |u' - c| < ηh → |s' - s₂| < ηh →
      0 < ζ * (chartHeight ψ' (G u i (s, 0)) - chartHeight ψ' (G u' j (s', 0))) := by
    have hcont : ContinuousAt (fun z : (ℝ × ℝ) × (ℝ × ℝ) =>
        ζ * (chartHeight ψ' (G z.1.1 i (z.1.2, 0)) - chartHeight ψ' (G z.2.1 j (z.2.2, 0))))
        ((c, s₁), (c, s₂)) :=
      continuousAt_const.mul
        ((ContinuousAt.comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.1)
            (g := fun q : ℝ × ℝ => chartHeight ψ' (G q.1 i (q.2, 0))) (hcontH i s₁ hX₁)
            continuousAt_fst).sub
          (ContinuousAt.comp (f := fun z : (ℝ × ℝ) × (ℝ × ℝ) => z.2)
            (g := fun q : ℝ × ℝ => chartHeight ψ' (G q.1 j (q.2, 0))) (hcontH j s₂ hX₂)
            continuousAt_snd))
    obtain ⟨η, hη, hball⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hζpos))
    refine ⟨η, hη, fun u s u' s' hu hs hu' hs' => hball (y := ((u, s), (u', s'))) ?_⟩
    rw [Prod.dist_eq, Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq, Real.dist_eq,
      Real.dist_eq]
    exact max_lt (max_lt hu hs) (max_lt hu' hs')
  -- the window of the closed picture
  obtain ⟨w, ℓ, h, ε₁, ε₂, ρ, hw, hww₀, hℓ, hℓ1, hh, hh1, hε₁, hε₂, hρ, hρ1, hdisj, hmain⟩ :=
    exists_tangency_window hKs hKp hne hK₁ hK₂ hKx hKv₁ hKv₂ hKpar hKnd
      (w₀ := min 1 (Real.pi * ηh)) (r₀ := 1) (lt_min one_pos (by positivity)) one_pos
  obtain ⟨ws, rfl⟩ : ∃ ws, w = 2 * Real.pi * ws := ⟨w / (2 * Real.pi), by field_simp⟩
  have hws0 : 0 < ws := (pos_iff_pos_of_mul_pos hw).1 hpi
  have hws1 : ws < 1 / 2 := by
    have h1 : 2 * Real.pi * ws ≤ 1 := hww₀.trans (min_le_left _ _)
    nlinarith
  have hwsη : ws < ηh := by
    have h1 : 2 * Real.pi * ws ≤ Real.pi * ηh := hww₀.trans (min_le_right _ _)
    nlinarith
  have habsws : ∀ {s s₀ : ℝ}, s ∈ Icc (s₀ - ws) (s₀ + ws) → |s - s₀| < ηh := fun {s s₀} hs => by
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]
  have hdisj' : ¬ (i = j ∧ ∃ m : ℤ, |s₂ + m - s₁| ≤ 2 * ws) := by
    rintro ⟨hij, m, hm⟩
    refine hdisj ⟨hij, m, ?_⟩
    have h1 : 2 * Real.pi * s₂ + m * (2 * Real.pi) - 2 * Real.pi * s₁ =
        2 * Real.pi * (s₂ + m - s₁) := by ring
    rw [h1, abs_mul, abs_of_pos hpi]
    nlinarith
  refine ⟨e', ψ', ws, ℓ, h, ε₁, ε₂, ζ, ρ, hψ', hsrc, hρ, fun σ hσ hσper hσ01 hσ1 hσ0 => ?_⟩
  -- the slope function on the circles of length `2π`
  set σ' : Fin n → ℝ → ℝ := fun l t => σ l (t / (2 * Real.pi)) with hσ'
  have hσ's : ∀ l, ContDiff ℝ ∞ (σ' l) := fun l => (hσ l).comp (contDiff_id.div_const _)
  have hσ'per : ∀ l, Function.Periodic (σ' l) (2 * Real.pi) := fun l t => by
    simp only [hσ']
    rw [add_div, div_self hpi.ne', hσper]
  have hσ'mul : ∀ l s, σ' l (2 * Real.pi * s) = σ l s := fun l s => by
    simp only [hσ']
    rw [mul_div_cancel_left₀ s hpi.ne']
  have hσ'1 : ∀ l t, dist (K c l t) 0 ≤ ρ / 2 → σ' l t = 1 := by
    intro l t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = 2 * Real.pi * s := ⟨t / (2 * Real.pi), by field_simp⟩
    rw [hσ'mul]
    rw [dist_zero_right] at ht
    obtain ⟨h1, h2⟩ := hKin c hc01 l s (by linarith)
    have h3 : p (G c l (s, 0)) ∈ e.source := hsrc ▸ h1
    refine hσ1 l s (hψ.mem_symm_image_iff.2 ⟨h3, ?_⟩)
    rw [Metric.mem_closedBall, dist_eq_norm, ← L.norm_map, ← he' _ h3, h2]
    exact ht
  have hσ'0 : ∀ l t, ρ ≤ dist (K c l t) 0 → σ' l t = 0 := by
    intro l t ht
    obtain ⟨s, rfl⟩ : ∃ s, t = 2 * Real.pi * s := ⟨t / (2 * Real.pi), by field_simp⟩
    rw [hσ'mul]
    refine hσ0 l s fun hmem => ?_
    obtain ⟨h3, h4⟩ := hψ.mem_symm_image_iff.1 hmem
    rw [Metric.mem_ball, dist_eq_norm, ← L.norm_map, ← he' _ h3] at h4
    have h5 := hKout c hc01 l s (hsrc ▸ h3) (by linarith)
    rw [dist_zero_right, ← h5] at ht
    linarith
  obtain ⟨δ, hδ, hδ'⟩ := hmain σ' hσ's hσ'per hσ'1 hσ'0
  refine ⟨min δ (min ηh (min c (1 - c))),
    lt_min hδ (lt_min hηh (lt_min hc.1 (by linarith [hc.2]))), fun a' b' ha' ha'c hcb' hb' => ?_⟩
  have hδ₁ : min δ (min ηh (min c (1 - c))) ≤ δ := min_le_left _ _
  have hδ₂ : min δ (min ηh (min c (1 - c))) ≤ ηh := (min_le_right _ _).trans (min_le_left _ _)
  have hδ₃ : min δ (min ηh (min c (1 - c))) ≤ c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ₄ : min δ (min ηh (min c (1 - c))) ≤ 1 - c :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨hoff, hZ, hcross⟩ := hδ' a' b' (by linarith) ha'c hcb' (by linarith)
  -- the times of the two systems
  have ha'01 : a' ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith [hc.2]⟩
  have hb'01 : b' ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hc.1], by linarith⟩
  have hU : ∀ l s, a' + (b' - a') * σ l s ∈ Icc a' b' := fun l s => by
    have h1 := hσ01 l s
    constructor <;> nlinarith [h1.1, h1.2]
  have hU01 : ∀ l s, a' + (b' - a') * σ l s ∈ Icc (0 : ℝ) 1 := fun l s =>
    ⟨ha'01.1.trans (hU l s).1, (hU l s).2.trans hb'01.2⟩
  have hUη : ∀ l s, |a' + (b' - a') * σ l s - c| < ηh := fun l s => by
    rw [abs_lt]
    constructor <;> linarith [(hU l s).1, (hU l s).2]
  have ha'η : |a' - c| < ηh := by
    rw [abs_lt]
    constructor <;> linarith
  -- the two systems of the closed picture
  obtain ⟨hWP, hendP₁, hendP₂⟩ := hZ (K a') (Or.inl rfl)
  obtain ⟨hWH, hendH₁, hendH₂⟩ := hZ (fun l t => K (a' + (b' - a') * σ' l t) l t) (Or.inr rfl)
  have hHd : ∀ l, Differentiable ℝ fun t => K (a' + (b' - a') * σ' l t) l t := by
    intro l
    have h3 : ContDiff ℝ ∞ fun t : ℝ => (a' + (b' - a') * σ' l t, t) :=
      (contDiff_const.add (contDiff_const.mul (hσ's l))).prodMk contDiff_id
    exact ((hKs l).comp h3).differentiable (by simp)
  have hinP : ∀ l s, ‖K a' l (2 * Real.pi * s)‖ ≤ 3 →
      p (G a' l (s, 0)) ∈ e'.source ∧ e' (p (G a' l (s, 0))) = K a' l (2 * Real.pi * s) :=
    hKin a' ha'01
  have houtP : ∀ l s, p (G a' l (s, 0)) ∈ e'.source → ‖e' (p (G a' l (s, 0)))‖ ≤ 3 →
      e' (p (G a' l (s, 0))) = K a' l (2 * Real.pi * s) := hKout a' ha'01
  have hinH : ∀ l s, ‖K (a' + (b' - a') * σ' l (2 * Real.pi * s)) l (2 * Real.pi * s)‖ ≤ 3 →
      p (G (a' + (b' - a') * σ l s) l (s, 0)) ∈ e'.source ∧
        e' (p (G (a' + (b' - a') * σ l s) l (s, 0))) =
          K (a' + (b' - a') * σ' l (2 * Real.pi * s)) l (2 * Real.pi * s) := by
    intro l s hn
    rw [hσ'mul] at hn ⊢
    exact hKin _ (hU01 l s) l s hn
  have houtH : ∀ l s, p (G (a' + (b' - a') * σ l s) l (s, 0)) ∈ e'.source →
      ‖e' (p (G (a' + (b' - a') * σ l s) l (s, 0)))‖ ≤ 3 →
      e' (p (G (a' + (b' - a') * σ l s) l (s, 0))) =
        K (a' + (b' - a') * σ' l (2 * Real.pi * s)) l (2 * Real.pi * s) := by
    intro l s hs hn
    rw [hσ'mul]
    exact hKout _ (hU01 l s) l s hs hn
  have hboxP : IsTwoStrandBox p e' ψ' (fun l s => G a' l (s, 0)) i j s₁ s₂ ws ℓ h ε₁ ε₂ ζ :=
    isTwoStrandBox_of_isStrandWindow (Z := K a') (c := fun l s => G a' l (s, 0)) (R := 3)
      (fun l => (hKu a' l).differentiable (by simp)) hinP houtP hws0 hws1 hℓ hh (by linarith)
      hε₁ hε₂ hζ hdisj' (by norm_num) hWP
      (fun s hs s' hs' => hheight a' s a' s' ha'η (habsws hs) ha'η (habsws hs'))
  have hboxH : IsTwoStrandBox p e' ψ' (fun l s => G (a' + (b' - a') * σ l s) l (s, 0)) i j s₁ s₂
      ws ℓ h ε₁ ε₂ ζ :=
    isTwoStrandBox_of_isStrandWindow (Z := fun l t => K (a' + (b' - a') * σ' l t) l t)
      (c := fun l s => G (a' + (b' - a') * σ l s) l (s, 0)) (R := 3)
      hHd hinH houtH hws0 hws1 hℓ hh (by linarith) hε₁ hε₂ hζ hdisj' (by norm_num) hWH
      (fun s hs s' hs' => hheight _ s _ s' (hUη i s) (habsws hs) (hUη j s') (habsws hs'))
  have h13 : (1 : ℝ) ≤ 3 := by norm_num
  refine ⟨hboxP, hboxH, fun l s h1 h2 => ?_, fun s hs h1 => ?_, fun s hs h1 => ?_,
    fun s hs h1 => ?_, fun s hs h1 => ?_, ?_⟩
  · rw [← hσ'mul]
    exact hoff l (2 * Real.pi * s) (fun h3 => h1 (inWindow_of_inArc h3))
      (fun h3 => h2 (inWindow_of_inArc h3))
  · rw [← hσ'mul]
    refine hendP₁ _ (two_pi_mul_mem_Icc hs) ?_
    rw [← (hinP i s (hWP.norm_lt₁ h13 (two_pi_mul_mem_Icc hs)).le).2]
    simpa using h1
  · rw [← hσ'mul]
    refine hendP₂ _ (two_pi_mul_mem_Icc hs) ?_
    rw [← (hinP j s (hWP.norm_lt₂ h13 (two_pi_mul_mem_Icc hs)).le).2]
    simpa using h1
  · rw [← hσ'mul]
    refine hendH₁ _ (two_pi_mul_mem_Icc hs) ?_
    have h3 := (hinH i s (hWH.norm_lt₁ h13 (two_pi_mul_mem_Icc hs)).le).2
    simp only
    rw [← h3]
    simpa using h1
  · rw [← hσ'mul]
    refine hendH₂ _ (two_pi_mul_mem_Icc hs) ?_
    have h3 := (hinH j s (hWH.norm_lt₂ h13 (two_pi_mul_mem_Icc hs)).le).2
    simp only
    rw [← h3]
    simpa using h1
  · rcases hcross with ⟨hdP, hmH⟩ | ⟨hmP, hdH⟩
    · exact Or.inl ⟨strandsDisjoint_of_isStrandWindow (Z := K a')
          (c := fun l s => G a' l (s, 0)) hinP h13 hWP hdP,
        strandsCrossTwice_of_strandsMeetTwice (Z := fun l t => K (a' + (b' - a') * σ' l t) l t)
          (c := fun l s => G (a' + (b' - a') * σ l s) l (s, 0)) hinH h13 hWH hmH⟩
    · exact Or.inr ⟨strandsCrossTwice_of_strandsMeetTwice (Z := K a')
          (c := fun l s => G a' l (s, 0)) hinP h13 hWP hmP,
        strandsDisjoint_of_isStrandWindow (Z := fun l t => K (a' + (b' - a') * σ' l t) l t)
          (c := fun l s => G (a' + (b' - a') * σ l s) l (s, 0)) hinH h13 hWH hdH⟩

end Skein.Fibred
