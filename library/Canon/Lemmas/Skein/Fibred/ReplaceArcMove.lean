/-
Moving a replaced arc of a core system through a family of regular arcs keeps the class of the
shadow diagram.
-/
import Canon.Lemmas.Skein.Fibred.ShadowIsotopy
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps
import Canon.Lemmas.Skein.Fibred.ReplaceArcRegular

/-!
# Families of replaced arcs with regular shadows

Let `C u` be a smooth family of core systems in a three-manifold fibred over a surface, and let
an arc of one core be replaced, over a fibre chart, by plane curves `w u`
(`Skein.Fibred.replaceArc`).  If the shadows of the new systems are regular at all times of an
interval, the shadow diagrams at the two ends of the interval are locally equal in the domain
of the base chart, with factor `1` (`Skein.Fibred.localEq_replaceArc_of_family`); in particular
a replaced arc may be moved along a segment of regular arcs
(`Skein.Fibred.localEq_replaceArc_of_segment`).

The times of `[a, b]` are run through by a smooth step, so that the family with the arc replaced
is a smooth family of core systems for all real times, moving only over a disc of the base
chart, with regular shadows throughout; the statement is then
`Skein.Fibred.localEq_of_forall_isRegularOver`.
-/

open scoped Manifold ContDiff Topology

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

variable {R : Type*} [CommRing R] {A : Rˣ} {T : Set F → Prop}

/-- **A family of replaced arcs with regular shadows keeps the class of the shadow
diagram.**  Let a smooth family `C u` of core systems move only over a disc of the base chart
of a fibre chart, and for the times `u` of `[a, b]` let: the arc of the `i`-th core at the
parameters within `ρ < 1/2` of `s₀` lie over the domain of the chart with nowhere vanishing
vertical velocity; the shadows of `C u` be regular away from the part of the surface over a set
`B` of the plane, over which the cores have no other point than those of the window; and `w u`
be plane curves, jointly smooth on the window, equal to the shadow of the arc near the two ends
of the window, with inner part in `B`, bounded by `r'`, and regular on the window.  Then shadow
diagrams of the core systems with the arc replaced by `w a` at the time `a` and by `w b` at the
time `b` are locally equal in the domain of the chart, with factor `1`, for the diagrams of every
marked surface `(F, B₀)`. -/
theorem localEq_replaceArc_of_family [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) {B₀ : Set F} (hB₀ : B₀ ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {r : ℝ} {n : ℕ}
    {C : ℝ → Fin n → ℝ → M} (hC : IsCoreFamily I C) (hloc : IsLocalCoreFamily p e r C)
    {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (i : Fin n) {s₀ ρ' ρ : ℝ} (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    (hsrc : ∀ u ∈ Set.Icc a b, ∀ s, |s - s₀| < ρ → p (C u i s) ∈ e.source)
    (hz : ∀ u ∈ Set.Icc a b, ∀ s, |s - s₀| < ρ →
      deriv (fun s => chartHeight ψ (C u i s)) s ≠ 0)
    {w : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Metric.ball s₀ ρ))
    (hwe : ∀ u ∈ Set.Icc a b, ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w u s = e (p (C u i s)))
    {B : Set (EuclideanSpace ℝ (Fin 2))}
    (hB : ∀ u ∈ Set.Icc a b, ∀ j s, p (C u j s) ∈ e.symm '' B →
      j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)
    (hwB : ∀ u ∈ Set.Icc a b, ∀ s, |s - s₀| ≤ ρ' → w u s ∈ B) {r' : ℝ}
    (hwr : ∀ u ∈ Set.Icc a b, ∀ s, |s - s₀| < ρ → ‖w u s‖ ≤ r')
    (hreg : ∀ u ∈ Set.Icc a b, IsRegularOver o p (C u) (e.symm '' B)ᶜ)
    (hwreg : ∀ u ∈ Set.Icc a b, IsRegularArc (w u) (Metric.ball s₀ ρ))
    {Da Db : SurfaceDiagram (∅ : Set F)}
    (hDa : IsShadowDiagram o p (replaceArc ψ (C a) i s₀ ρ (w a)) Da)
    (hDb : IsShadowDiagram o p (replaceArc ψ (C b) i s₀ ρ (w b)) Db) :
    LocalEq T R A B₀ e.source 0 Da Db := by
  -- run through the times of `[a, b]` by a smooth step
  set φ : ℝ → ℝ := fun v => a + (b - a) * step v with hφdef
  have hφ : ∀ v, φ v ∈ Set.Icc a b := by
    intro v
    have h0 := (step_mem_Icc v).1
    have h1 := (step_mem_Icc v).2
    have h2 := mul_nonneg (sub_nonneg.mpr hab) h0
    have h3 := mul_nonneg (sub_nonneg.mpr hab) (sub_nonneg.mpr h1)
    constructor <;> simp only [hφdef] <;> nlinarith
  have hφ01 : ∀ v, φ v ∈ Set.Icc (0 : ℝ) 1 := fun v => ⟨ha.trans (hφ v).1, (hφ v).2.trans hb⟩
  have hφ0 : φ 0 = a := by simp [hφdef, step_eq_zero (t := 0) (by norm_num)]
  have hφ1 : φ 1 = b := by simp [hφdef, step_eq_one (t := 1) (by norm_num)]
  have hφsm : ContDiff ℝ ∞ φ := contDiff_const.add (contDiff_const.mul contDiff_step)
  have hmap : ContDiff ℝ ∞ fun q : ℝ × ℝ => (φ q.1, q.2) :=
    (hφsm.comp contDiff_fst).prodMk contDiff_snd
  -- the reparametrised data
  have hC' : ∀ j, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => C (φ q.1) j q.2 := fun j =>
    (hC.1 j).comp hmap.contMDiff
  have hCs' : ∀ v, IsCoreSystem I (C (φ v)) := fun v => hC.2 _ (hφ01 v)
  have hw' : ContDiffOn ℝ ∞ (Function.uncurry fun v => w (φ v))
      (Set.univ ×ˢ Metric.ball s₀ ρ) :=
    hw.comp hmap.contDiffOn fun q hq => ⟨Set.mem_univ _, hq.2⟩
  have hw1 : ∀ v, ContDiffOn ℝ ∞ (w (φ v)) (Metric.ball s₀ ρ) := fun v =>
    hw.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨Set.mem_univ _, hs⟩
  -- the family with the arc replaced
  obtain ⟨hFsm, hFcore⟩ := isCoreFamily_replaceArc hp.1 hψ hC' hCs' i hρ' hρ hρ2
    (fun v => hsrc _ (hφ v)) (fun v => hz _ (hφ v)) hw' (fun v => hwe _ (hφ v))
    (fun v => hB _ (hφ v)) (fun v => hwB _ (hφ v))
  have hF : IsCoreFamily I fun v => replaceArc ψ (C (φ v)) i s₀ ρ (w (φ v)) :=
    ⟨hFsm, fun v _ => hFcore v⟩
  have hFreg : ∀ v ∈ Set.Icc (0 : ℝ) 1,
      IsRegularOver o p (replaceArc ψ (C (φ v)) i s₀ ρ (w (φ v))) Set.univ := fun v _ =>
    isRegularOver_replaceArc hp.1 hψ (hCs' v) i hρ' hρ hρ2 (hsrc _ (hφ v)) (hw1 v)
      (hwe _ (hφ v)) (hB _ (hφ v)) (hwB _ (hφ v)) (hreg _ (hφ v)) (hwreg _ (hφ v))
  -- it moves only over a disc of the chart
  have hFloc : IsLocalCoreFamily p e (max r r')
      fun v => replaceArc ψ (C (φ v)) i s₀ ρ (w (φ v)) := by
    intro j s
    by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ
    · -- a parameter of the window: its shadow is a point of the new arc
      obtain ⟨rfl, k, hk⟩ := hwin
      refine Or.inr fun v _ => ⟨w (φ v) (s + k), ?_, (hψ.proj_replaceArc hρ2.le hk).symm⟩
      rw [Metric.mem_closedBall, dist_zero_right]
      exact (hwr _ (hφ v) _ hk).trans (le_max_right _ _)
    · -- a parameter outside the window: the old family
      rcases hloc j s with h1 | h2
      · refine Or.inl fun v _ => ?_
        change replaceArc ψ (C (φ v)) i s₀ ρ (w (φ v)) j s =
          replaceArc ψ (C (φ 0)) i s₀ ρ (w (φ 0)) j s
        rw [replaceArc_of_not hwin, replaceArc_of_not hwin, h1 _ (hφ01 v), h1 _ (hφ01 0)]
      · refine Or.inr fun v _ => ?_
        change p (replaceArc ψ (C (φ v)) i s₀ ρ (w (φ v)) j s) ∈ _
        rw [replaceArc_of_not hwin]
        obtain ⟨x, hx, hxe⟩ := h2 _ (hφ01 v)
        exact ⟨x, Metric.closedBall_subset_closedBall (le_max_left _ _) hx, hxe⟩
  -- the ends
  rw [← hφ0] at hDa
  rw [← hφ1] at hDb
  exact localEq_of_forall_isRegularOver hp hB₀ hψ hF hFloc le_rfl zero_le_one le_rfl hFreg hDa
    hDb

/-- **Moving a replaced arc through regular arcs keeps the class.**
Let the core system `c` have regular shadows away from the part of the surface over a convex set
`B` of the plane of a fibre chart, over which the cores have no other point than those of the
window of radius `ρ < 1/2` about the parameter `s₀` of the `i`-th core; let this arc lie over the
domain of the chart with nowhere vanishing vertical velocity.  Let `w₀` and `w₁` be plane
curves, smooth on the window, equal to the shadow of the arc near its two ends, with inner parts
in `B`, such that all the curves `(1 - t) w₀ + t w₁`, `0 ≤ t ≤ 1`, are regular on the window.
Then shadow diagrams of `c` with the arc replaced by `w₀` and by `w₁` are locally equal in the
domain of the chart, with factor `1`, for the diagrams of every marked surface `(F, B₀)`. -/
theorem localEq_replaceArc_of_segment [T2Space M] [T2Space F] {o : Manifold.Orientation I M}
    {p : M → F} (hp : IsSmoothlyFibred o p) {B₀ : Set F} (hB₀ : B₀ ⊆ (𝓡∂ 2).boundary F)
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : IsFibreChart o p e ψ) {n : ℕ}
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n) {s₀ ρ' ρ : ℝ} (hρ' : 0 < ρ')
    (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2) (hsrc : ∀ s, |s - s₀| < ρ → p (c i s) ∈ e.source)
    (hz : ∀ s, |s - s₀| < ρ → deriv (fun s => chartHeight ψ (c i s)) s ≠ 0)
    {w₀ w₁ : ℝ → EuclideanSpace ℝ (Fin 2)} (hw₀ : ContDiffOn ℝ ∞ w₀ (Metric.ball s₀ ρ))
    (hw₁ : ContDiffOn ℝ ∞ w₁ (Metric.ball s₀ ρ))
    (hwe₀ : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w₀ s = e (p (c i s)))
    (hwe₁ : ∀ s, ρ' ≤ |s - s₀| → |s - s₀| < ρ → w₁ s = e (p (c i s)))
    {B : Set (EuclideanSpace ℝ (Fin 2))} (hBc : Convex ℝ B)
    (hB : ∀ j s, p (c j s) ∈ e.symm '' B → j = i ∧ ∃ k : ℤ, |s + k - s₀| < ρ)
    (hwB₀ : ∀ s, |s - s₀| ≤ ρ' → w₀ s ∈ B) (hwB₁ : ∀ s, |s - s₀| ≤ ρ' → w₁ s ∈ B)
    {r' : ℝ} (hwr₀ : ∀ s, |s - s₀| < ρ → ‖w₀ s‖ ≤ r') (hwr₁ : ∀ s, |s - s₀| < ρ → ‖w₁ s‖ ≤ r')
    (hreg : IsRegularOver o p c (e.symm '' B)ᶜ)
    (hwreg : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      IsRegularArc (fun s => (1 - t) • w₀ s + t • w₁ s) (Metric.ball s₀ ρ))
    {D₀ D₁ : SurfaceDiagram (∅ : Set F)}
    (hD₀ : IsShadowDiagram o p (replaceArc ψ c i s₀ ρ w₀) D₀)
    (hD₁ : IsShadowDiagram o p (replaceArc ψ c i s₀ ρ w₁) D₁) :
    LocalEq T R A B₀ e.source 0 D₀ D₁ := by
  -- the segment of plane curves from `w₀` to `w₁`
  set w : ℝ → ℝ → EuclideanSpace ℝ (Fin 2) := fun u s => (1 - u) • w₀ s + u • w₁ s with hwdef
  have hw0 : w 0 = w₀ := by
    funext s
    simp [hwdef]
  have hw1 : w 1 = w₁ := by
    funext s
    simp [hwdef]
  have hmaps : Set.MapsTo (Prod.snd : ℝ × ℝ → ℝ) (Set.univ ×ˢ Metric.ball s₀ ρ)
      (Metric.ball s₀ ρ) := fun q hq => hq.2
  have hw : ContDiffOn ℝ ∞ (Function.uncurry w) (Set.univ ×ˢ Metric.ball s₀ ρ) :=
    ((contDiff_const.sub contDiff_fst).contDiffOn.smul
      (hw₀.comp contDiff_snd.contDiffOn hmaps)).add
      (contDiff_fst.contDiffOn.smul (hw₁.comp contDiff_snd.contDiffOn hmaps))
  have hloc : IsLocalCoreFamily p e 0 fun _ : ℝ => c := fun j s => Or.inl fun u _ => rfl
  rw [← hw0] at hD₀
  rw [← hw1] at hD₁
  refine localEq_replaceArc_of_family hp hB₀ hψ hc.isCoreFamily_const hloc le_rfl zero_le_one
    le_rfl
    i hρ' hρ hρ2 (fun _ _ => hsrc) (fun _ _ => hz) hw (fun u _ s h1 h2 => ?_) (fun _ _ => hB)
    (fun u hu s hs => ?_) (r' := r') (fun u hu s hs => ?_) (fun _ _ => hreg) hwreg hD₀ hD₁
  · -- near the ends both curves are the shadow of the arc
    change (1 - u) • w₀ s + u • w₁ s = _
    rw [hwe₀ s h1 h2, hwe₁ s h1 h2, ← add_smul, sub_add_cancel, one_smul]
  · -- the inner part stays in the convex set
    exact hBc (hwB₀ s hs) (hwB₁ s hs) (sub_nonneg.2 hu.2) hu.1 (sub_add_cancel 1 u)
  · -- the bound
    change ‖(1 - u) • w₀ s + u • w₁ s‖ ≤ r'
    have h0 := sub_nonneg.2 hu.2
    calc ‖(1 - u) • w₀ s + u • w₁ s‖ ≤ ‖(1 - u) • w₀ s‖ + ‖u • w₁ s‖ := norm_add_le _ _
      _ = (1 - u) * ‖w₀ s‖ + u * ‖w₁ s‖ := by
        rw [norm_smul, norm_smul, Real.norm_of_nonneg h0, Real.norm_of_nonneg hu.1]
      _ ≤ (1 - u) * r' + u * r' :=
        add_le_add (mul_le_mul_of_nonneg_left (hwr₀ s hs) h0)
          (mul_le_mul_of_nonneg_left (hwr₁ s hs) hu.1)
      _ = r' := by ring

end Skein.Fibred
