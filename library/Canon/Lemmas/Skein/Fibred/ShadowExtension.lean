/-
Extension to the plane of a chart of a family of maps of regular shadows.
-/
import Canon.Lemmas.Skein.Fibred.ShadowTrack
import Canon.Lemmas.Skein.Fibred.ShadowUnique
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Extension of maps of regular shadows to the plane of a chart

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface, `e` the base chart
of a fibre chart and `c` a core system of `M` with regular shadows.  A smooth family of maps of
the parameters of the cores to the plane which take the same value at two parameter points with
the same shadow is, over a closed disc of the chart, the restriction to the shadows of a smooth
map of the time and the plane (`Skein.Fibred.exists_contDiff_extension_shadow`).

Near a point of the plane the shadows read in the chart are one branch, or two branches
crossing transversally, and the inverse of the corner map of the branches gives smooth
parameters of the branches; this yields local extensions, which a partition of unity glues.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F} {n : ℕ}

variable {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))}
  {ψ : EuclideanSpace ℝ (Fin 3) → M}

/-! ### Extension of maps of regular shadows to the plane of a chart -/

/-- **Local parameters along two crossing plane curves.**  Let two plane curves, smooth near the
parameters `s₁`, `s₂`, pass through the same point there with linearly independent velocities.
Then there is a map `τ` of the plane to itself, smooth on an open neighbourhood `W` of the
crossing, whose two coordinates are parameters along the two curves: `τ (γ₁ (s₁ + a)) = (a, 0)`
and `τ (γ₂ (s₂ + b)) = (0, b)` for `|a|, |b| < ε`. -/
theorem exists_branch_parameters {γ₁ γ₂ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ s₂ : ℝ}
    (h₁ : ∀ᶠ t in 𝓝 s₁, ContDiffAt ℝ ∞ γ₁ t) (h₂ : ∀ᶠ t in 𝓝 s₂, ContDiffAt ℝ ∞ γ₂ t)
    (heq : γ₁ s₁ = γ₂ s₂) (hdet : planeDet (deriv γ₁ s₁) (deriv γ₂ s₂) ≠ 0) :
    ∃ (τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (W : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ), 0 < ε ∧ IsOpen W ∧ γ₁ s₁ ∈ W ∧
      ContDiffOn ℝ ∞ τ W ∧ τ (γ₁ s₁) = 0 ∧
      (∀ a : ℝ, |a| < ε → τ (γ₁ (s₁ + a)) = EuclideanSpace.single 0 a) ∧
      ∀ b : ℝ, |b| < ε → τ (γ₂ (s₂ + b)) = EuclideanSpace.single 1 b := by
  obtain ⟨Ψ, h0, hΨ, -, hsm⟩ := exists_openPartialHomeomorph_cornerMap h₁ h₂ hdet
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 Ψ.open_source 0 h0
  have hΨ0 : Ψ 0 = γ₁ s₁ := by rw [hΨ 0 h0, cornerMap_zero, heq]
  refine ⟨Ψ.symm, Ψ.target, ε, hε, Ψ.open_target, hΨ0 ▸ Ψ.map_source h0,
    contMDiffOn_iff_contDiffOn.1 hsm, ?_, fun a ha => ?_, fun b hb => ?_⟩
  · rw [← hΨ0]
    exact Ψ.left_inv h0
  · have hmem : EuclideanSpace.single (0 : Fin 2) a ∈ Ψ.source := hball (by simpa using ha)
    have h3 : Ψ (EuclideanSpace.single 0 a) = γ₁ (s₁ + a) := by
      rw [hΨ _ hmem, cornerMap_of_apply_one_eq_zero heq (by simp)]
      simp
    rw [← h3]
    exact Ψ.left_inv hmem
  · have hmem : EuclideanSpace.single (1 : Fin 2) b ∈ Ψ.source := hball (by simpa using hb)
    have h3 : Ψ (EuclideanSpace.single 1 b) = γ₂ (s₂ + b) := by
      rw [hΨ _ hmem, cornerMap_of_apply_zero_eq_zero (by simp)]
      simp
    rw [← h3]
    exact Ψ.left_inv hmem

/-- **A local parameter along an immersed plane curve.**  Let a plane curve be smooth near the
parameter `s₁`, with nonzero velocity there.  Then there is a map `τ` of the plane to itself,
smooth on an open neighbourhood `W` of the point `γ s₁`, whose first coordinate is a parameter
along the curve: `τ (γ (s₁ + a)) = (a, 0)` for `|a| < ε`. -/
theorem exists_branch_parameter {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {s₁ : ℝ}
    (h₁ : ∀ᶠ t in 𝓝 s₁, ContDiffAt ℝ ∞ γ t) (hd : deriv γ s₁ ≠ 0) :
    ∃ (τ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (W : Set (EuclideanSpace ℝ (Fin 2))) (ε : ℝ), 0 < ε ∧ IsOpen W ∧ γ s₁ ∈ W ∧
      ContDiffOn ℝ ∞ τ W ∧ τ (γ s₁) = 0 ∧
      ∀ a : ℝ, |a| < ε → τ (γ (s₁ + a)) = EuclideanSpace.single 0 a := by
  -- a line across the curve
  set N : EuclideanSpace ℝ (Fin 2) := !₂[-(deriv γ s₁ 1), deriv γ s₁ 0] with hN
  set γ₂ : ℝ → EuclideanSpace ℝ (Fin 2) := fun t => γ s₁ + (t - s₁) • N with hγ₂
  have hγ : γ s₁ = γ₂ s₁ := by simp [hγ₂]
  have hγ₂sm : ContDiff ℝ ∞ γ₂ :=
    contDiff_const.add ((contDiff_id.sub contDiff_const).smul contDiff_const)
  have hγ₂d : deriv γ₂ s₁ = N := by
    have h1 : HasDerivAt (fun t : ℝ => (t - s₁) • N) ((1 : ℝ) • N) s₁ :=
      ((hasDerivAt_id s₁).sub_const s₁).smul_const N
    have h2 := h1.const_add (γ s₁)
    rw [one_smul] at h2
    exact h2.deriv
  have hdet : planeDet (deriv γ s₁) (deriv γ₂ s₁) ≠ 0 := by
    rw [hγ₂d]
    intro h0
    apply hd
    have h1 : deriv γ s₁ 0 * deriv γ s₁ 0 + deriv γ s₁ 1 * deriv γ s₁ 1 = 0 := by
      simpa [planeDet, hN] using h0
    ext k
    fin_cases k
    · show deriv γ s₁ 0 = 0
      nlinarith [mul_self_nonneg (deriv γ s₁ 0), mul_self_nonneg (deriv γ s₁ 1)]
    · show deriv γ s₁ 1 = 0
      nlinarith [mul_self_nonneg (deriv γ s₁ 0), mul_self_nonneg (deriv γ s₁ 1)]
  obtain ⟨τ, W, ε, hε, hW, hmem, hτ, hτ0, hτ1, -⟩ := exists_branch_parameters h₁
    (Eventually.of_forall fun t => hγ₂sm.contDiffAt) hγ hdet
  exact ⟨τ, W, ε, hε, hW, hmem, hτ, hτ0, hτ1⟩

/-- **One term of a local extension.**  Let the parameter point `(i, s)` have its shadow at the
point `x₀` of the closed disc of radius `ρ` of the base chart, and let `τ` be a function on the
plane, smooth near `x₀` and vanishing there.  If the maps `(u, s) ↦ Φ u i s` are smooth at the
times within `δ` of `u₀` and the parameters with shadow over the closed disc of radius `ρ + 1`,
then `(u, x) ↦ Φ u i (s + τ x)` is smooth for these times and `x` in a neighbourhood of `x₀`. -/
theorem exists_isOpen_contDiffOn_comp_parameter (hp : IsFibred o p) (hψ : IsFibreChart o p e ψ)
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) {ρ u₀ δ : ℝ}
    {Φ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΦ : ∀ i u s, |u - u₀| < δ → p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 i q.2) (u, s))
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ ≤ ρ) {i : Fin n} {s : ℝ}
    (hs : p (c i s) = e.symm x₀) {τ : EuclideanSpace ℝ (Fin 2) → ℝ}
    {W : Set (EuclideanSpace ℝ (Fin 2))} (hW : IsOpen W) (hxW : x₀ ∈ W)
    (hτ : ContDiffOn ℝ ∞ τ W) (hτ0 : τ x₀ = 0) :
    ∃ W' : Set (EuclideanSpace ℝ (Fin 2)), IsOpen W' ∧ x₀ ∈ W' ∧ W' ⊆ W ∧
      ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin 2) => Φ z.1 i (s + τ z.2))
        (Metric.ball u₀ δ ×ˢ W') := by
  have hsrc : p (c i s) ∈ e.source := hs ▸ e.map_target (hψ.target_eq ▸ mem_univ x₀)
  have hex : e (p (c i s)) = x₀ := by
    rw [hs]
    exact e.right_inv (hψ.target_eq ▸ mem_univ x₀)
  -- parameters near `s` have their shadow over the disc of radius `ρ + 1`
  have hV : IsOpen (e.source ∩ e ⁻¹' Metric.ball 0 (ρ + 1)) :=
    e.isOpen_inter_preimage Metric.isOpen_ball
  have hmemV : p (c i s) ∈ e.source ∩ e ⁻¹' Metric.ball 0 (ρ + 1) :=
    ⟨hsrc, by rw [mem_preimage, hex, mem_ball_zero_iff]; linarith⟩
  obtain ⟨η, hη, hball⟩ := Metric.mem_nhds_iff.1
    ((hp.continuous_comp_core hc i).continuousAt.preimage_mem_nhds (hV.mem_nhds hmemV))
  refine ⟨W ∩ τ ⁻¹' Metric.ball 0 η, hτ.continuousOn.isOpen_inter_preimage hW Metric.isOpen_ball,
    ⟨hxW, by rw [mem_preimage, hτ0]; exact Metric.mem_ball_self hη⟩, inter_subset_left, ?_⟩
  rintro z ⟨hz1, hz2, hz3⟩
  have hmem : p (c i (s + τ z.2)) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) := by
    have h1 : s + τ z.2 ∈ Metric.ball s η := by
      rw [mem_preimage, mem_ball_zero_iff, Real.norm_eq_abs] at hz3
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left]
      exact hz3
    have h2 := hball h1
    exact ⟨e (p (c i (s + τ z.2))), Metric.ball_subset_closedBall h2.2, e.left_inv h2.1⟩
  have hu : |z.1 - u₀| < δ := by
    rw [← Real.dist_eq]
    exact hz1
  exact ((hΦ i z.1 (s + τ z.2) hu hmem).comp z (contDiffAt_fst.prodMk (contDiffAt_const.add
    ((hτ.contDiffAt (hW.mem_nhds hz2)).comp z contDiffAt_snd)))).contDiffWithinAt

/-- **Local extension of a family of maps of regular shadows.**  In the situation of
`Skein.Fibred.exists_contDiff_extension_shadow`, every point `x₀` of the closed disc of radius
`ρ` of the plane of the chart has an open neighbourhood `W` on which the maps `Φ u i`, for the
times `u` within `δ` of `u₀`, are the restrictions to the shadows of one smooth map:
`g (u, e (p (c i s))) = Φ u i s` whenever the shadow of `(i, s)`, read in the chart, lies in
`W`. -/
theorem exists_local_extension_shadow [T2Space F] (hp : IsFibred o p) (hψ : IsFibreChart o p e ψ)
    {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hreg : IsRegularOver o p c univ) {ρ u₀ δ : ℝ}
    {Φ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΦ : ∀ i u s, |u - u₀| < δ → p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 i q.2) (u, s))
    (hper : ∀ u i s, Φ u i (s + 1) = Φ u i s)
    (hcompat : ∀ u, |u - u₀| < δ → ∀ i j s t, p (c i s) = p (c j t) → Φ u i s = Φ u j t)
    {x₀ : EuclideanSpace ℝ (Fin 2)} (hx₀ : ‖x₀‖ ≤ ρ) :
    ∃ W : Set (EuclideanSpace ℝ (Fin 2)), IsOpen W ∧ x₀ ∈ W ∧
      ∃ g : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
        ContDiffOn ℝ ∞ g (Metric.ball u₀ δ ×ˢ W) ∧
        ∀ u, |u - u₀| < δ → ∀ i s, p (c i s) ∈ e.source → e (p (c i s)) ∈ W →
          g (u, e (p (c i s))) = Φ u i s := by
  have htarget : ∀ x, x ∈ e.target := fun x => hψ.target_eq ▸ mem_univ x
  have hsymm : Continuous e.symm := continuousOn_univ.1 (hψ.target_eq ▸ e.continuousOn_symm)
  have hPer : ∀ u i s (k : ℤ), Φ u i (s + k) = Φ u i s := fun u i s k => by
    have h : Function.Periodic (Φ u i) 1 := hper u i
    simpa using h.int_mul k s
  by_cases hon : ∃ i s, p (c i s) = e.symm x₀
  swap
  · -- off the shadows there is no condition
    refine ⟨e.symm ⁻¹' {y | ∃ i s, p (c i s) = y}ᶜ,
      (hp.isCompact_shadow hc).isClosed.isOpen_compl.preimage hsymm, hon, fun _ => 0,
      contDiffOn_const, fun u _ i s hs hW => ?_⟩
    exact absurd ⟨i, s, (e.left_inv hs).symm⟩ hW
  obtain ⟨i₀, s₀, h₀⟩ := hon
  have hsrc₀ : p (c i₀ s₀) ∈ e.source := h₀ ▸ e.map_target (htarget x₀)
  have hex₀ : e (p (c i₀ s₀)) = x₀ := by
    rw [h₀]
    exact e.right_inv (htarget x₀)
  have hsm₀ := hψ.eventually_contDiffAt_comp_core hp hc hsrc₀
  by_cases hdouble : ∃ j₀ t₀, p (c i₀ s₀) = p (c j₀ t₀) ∧ ¬ (i₀ = j₀ ∧ ∃ k : ℤ, t₀ = s₀ + k)
  · -- a double point: two local parameters
    obtain ⟨j₀, t₀, h₁, hne⟩ := hdouble
    have hsrc₁ : p (c j₀ t₀) ∈ e.source := h₁ ▸ hsrc₀
    obtain ⟨τ, W₀, ε, hε, hW₀, hmem, hτ, hτ0, hτ1, hτ2⟩ := exists_branch_parameters hsm₀
      (hψ.eventually_contDiffAt_comp_core hp hc hsrc₁) (congrArg e h₁)
      (planeDet_ne_zero_of_linearIndependent
        (hreg.2.1 e ψ hψ i₀ j₀ s₀ t₀ (mem_univ _) hsrc₀ h₁ hne))
    simp only [hex₀] at hmem hτ0 hτ1 hτ2
    have hτc := contDiffOn_euclidean.1 hτ
    obtain ⟨W₁, hW₁, hx₁, -, hg₁⟩ := exists_isOpen_contDiffOn_comp_parameter hp hψ hc hΦ hx₀
      h₀ hW₀ hmem (hτc 0) (by simp [hτ0])
    obtain ⟨W₂, hW₂, hx₂, -, hg₂⟩ := exists_isOpen_contDiffOn_comp_parameter hp hψ hc hΦ hx₀
      (h₁ ▸ h₀) hW₀ hmem (hτc 1) (by simp [hτ0])
    obtain ⟨W₃, hW₃, hx₃, -, hg₃⟩ := exists_isOpen_contDiffOn_comp_parameter hp hψ hc hΦ hx₀
      h₀ isOpen_univ (mem_univ _) (contDiffOn_const (c := (0 : ℝ))) rfl
    simp only [add_zero] at hg₃
    obtain ⟨W', hW'o, hyW', hnear⟩ := hp.exists_isOpen_forall_near hc (p (c i₀ s₀)) hε
    refine ⟨e.symm ⁻¹' W' ∩ (W₁ ∩ W₂ ∩ W₃),
      (hW'o.preimage hsymm).inter ((hW₁.inter hW₂).inter hW₃),
      ⟨by rw [mem_preimage, ← h₀]; exact hyW', ⟨hx₁, hx₂⟩, hx₃⟩,
      fun z => Φ z.1 i₀ (s₀ + τ z.2 0) + Φ z.1 j₀ (t₀ + τ z.2 1) - Φ z.1 i₀ s₀, ?_, ?_⟩
    · exact ((hg₁.mono (prod_mono_right fun x hx => hx.2.1.1)).add
        (hg₂.mono (prod_mono_right fun x hx => hx.2.1.2))).sub
        (hg₃.mono (prod_mono_right fun x hx => hx.2.2))
    · rintro u hu i s hs ⟨hW1, -⟩
      rw [mem_preimage, e.left_inv hs] at hW1
      obtain ⟨t', ht', hd⟩ := hnear i s hW1
      have hcomp : Φ u i₀ s₀ = Φ u j₀ t₀ := hcompat u hu i₀ j₀ s₀ t₀ h₁
      change Φ u i₀ (s₀ + τ (e (p (c i s))) 0) + Φ u j₀ (t₀ + τ (e (p (c i s))) 1) -
        Φ u i₀ s₀ = Φ u i s
      rcases hreg.2.2 i i₀ j₀ t' s₀ t₀ (mem_univ _) ht' h₁ with ⟨rfl, m, hm⟩ | h | ⟨rfl, m, hm⟩
      · -- the point lies on the first branch
        have h2 : s₀ + (s - t') = s + m := by
          rw [hm]
          ring
        have key : τ (e (p (c i s))) = EuclideanSpace.single 0 (s - t') := by
          rw [← hτ1 _ hd, h2, hc.apply_add_intCast]
        rw [key]
        simp only [PiLp.single_apply, if_true, one_ne_zero, if_false, add_zero]
        rw [h2, hPer, hcomp, add_sub_cancel_right]
      · exact absurd h hne
      · -- the point lies on the second branch
        have h2 : t₀ + (s - t') = s + m := by
          rw [hm]
          ring
        have key : τ (e (p (c i s))) = EuclideanSpace.single 1 (s - t') := by
          rw [← hτ2 _ hd, h2, hc.apply_add_intCast]
        rw [key]
        simp only [PiLp.single_apply, if_true, zero_ne_one, if_false, add_zero]
        rw [h2, hPer, add_sub_cancel_left]
  · -- a simple point: one local parameter
    push Not at hdouble
    obtain ⟨τ, W₀, ε, hε, hW₀, hmem, hτ, hτ0, hτ1⟩ := exists_branch_parameter hsm₀
      (hreg.1 e ψ hψ i₀ s₀ (mem_univ _) hsrc₀)
    simp only [hex₀] at hmem hτ0 hτ1
    obtain ⟨W₁, hW₁, hx₁, -, hg₁⟩ := exists_isOpen_contDiffOn_comp_parameter hp hψ hc hΦ hx₀
      h₀ hW₀ hmem (contDiffOn_euclidean.1 hτ 0) (by simp [hτ0])
    obtain ⟨W', hW'o, hyW', hnear⟩ := hp.exists_isOpen_forall_near hc (p (c i₀ s₀)) hε
    refine ⟨e.symm ⁻¹' W' ∩ W₁, (hW'o.preimage hsymm).inter hW₁,
      ⟨by rw [mem_preimage, ← h₀]; exact hyW', hx₁⟩,
      fun z => Φ z.1 i₀ (s₀ + τ z.2 0), hg₁.mono (prod_mono_right fun x hx => hx.2), ?_⟩
    rintro u hu i s hs ⟨hW1, -⟩
    rw [mem_preimage, e.left_inv hs] at hW1
    obtain ⟨t', ht', hd⟩ := hnear i s hW1
    obtain ⟨rfl, k, hk⟩ := hdouble i t' ht'.symm
    have h2 : s₀ + (s - t') + k = s := by
      rw [hk]
      ring
    have key : τ (e (p (c i₀ s))) = EuclideanSpace.single 0 (s - t') := by
      rw [← hτ1 _ hd, ← hc.apply_add_intCast i₀ (s₀ + (s - t')) k, h2]
    change Φ u i₀ (s₀ + τ (e (p (c i₀ s))) 0) = Φ u i₀ s
    rw [key]
    simp only [PiLp.single_apply, if_true]
    rw [← hPer u i₀ (s₀ + (s - t')) k, h2]

/-- **Extension of a family of maps of regular shadows to the plane of a chart.**  Let the
shadows of a core system `c` be regular and let `Φ u i` be a family of periodic maps of the
parameters to the plane which, for the times `u` within `δ` of `u₀`, are smooth in the time and
the parameter at the parameters whose shadow lies over the closed disc of radius `ρ + 1` of the
base chart `e` of a fibre chart, and take the same value at two parameter points with the same
shadow.  Then there is a smooth map `G` of the time and the plane with
`G (u, e (p (c i s))) = Φ u i s` for all times `u` with `|u - u₀| ≤ δ / 2` and all parameters
whose shadow lies over the closed disc of radius `ρ`. -/
theorem exists_contDiff_extension_shadow [T2Space F] (hp : IsFibred o p)
    (hψ : IsFibreChart o p e ψ) {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (hreg : IsRegularOver o p c univ) {ρ u₀ δ : ℝ} (hδ : 0 < δ)
    {Φ : ℝ → Fin n → ℝ → EuclideanSpace ℝ (Fin 2)}
    (hΦ : ∀ i u s, |u - u₀| < δ → p (c i s) ∈ e.symm '' Metric.closedBall 0 (ρ + 1) →
      ContDiffAt ℝ ∞ (fun q : ℝ × ℝ => Φ q.1 i q.2) (u, s))
    (hper : ∀ u i s, Φ u i (s + 1) = Φ u i s)
    (hcompat : ∀ u, |u - u₀| < δ → ∀ i j s t, p (c i s) = p (c j t) → Φ u i s = Φ u j t) :
    ∃ G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2), ContDiff ℝ ∞ G ∧
      ∀ u, |u - u₀| ≤ δ / 2 → ∀ i s, p (c i s) ∈ e.symm '' Metric.closedBall 0 ρ →
        G (u, e (p (c i s))) = Φ u i s := by
  have htarget : ∀ x, x ∈ e.target := fun x => hψ.target_eq ▸ mem_univ x
  -- the values allowed at a point: prescribed on the shadows over the disc, arbitrary elsewhere
  let t : ℝ × EuclideanSpace ℝ (Fin 2) → Set (EuclideanSpace ℝ (Fin 2)) := fun y =>
    {v | |y.1 - u₀| ≤ δ / 2 → ∀ i s, p (c i s) ∈ e.symm '' Metric.closedBall 0 ρ →
      e (p (c i s)) = y.2 → v = Φ y.1 i s}
  have ht : ∀ y, Convex ℝ (t y) := by
    intro y v hv w hw a b _ _ hab hy i s hs hsy
    rw [hv hy i s hs hsy, hw hy i s hs hsy, ← add_smul, hab, one_smul]
  obtain ⟨g, hg⟩ := exists_contMDiffMap_forall_mem_convex_of_local
    (I := 𝓘(ℝ, ℝ × EuclideanSpace ℝ (Fin 2))) (n := (⊤ : ℕ∞)) ht (by
    intro y
    by_cases hu : |y.1 - u₀| ≤ δ / 2
    · by_cases hx : ‖y.2‖ ≤ ρ
      · obtain ⟨W, hWo, hW, g, hg, hgW⟩ :=
          exists_local_extension_shadow hp hψ hc hreg hΦ hper hcompat hx
        refine ⟨Metric.ball u₀ δ ×ˢ W, ?_, g, contMDiffOn_iff_contDiffOn.2 hg, ?_⟩
        · rw [← Prod.mk.eta (p := y)]
          refine prod_mem_nhds (Metric.isOpen_ball.mem_nhds ?_) (hWo.mem_nhds hW)
          rw [Metric.mem_ball, Real.dist_eq]
          linarith
        · rintro ⟨u, x⟩ ⟨hz1, hz2⟩ - i s ⟨x', -, hxs⟩ hsz
          have hsrc : p (c i s) ∈ e.source := hxs ▸ e.map_target (htarget x')
          change e (p (c i s)) = x at hsz
          subst hsz
          exact hgW u (by rw [← Real.dist_eq]; exact hz1) i s hsrc hz2
      · -- outside the disc there is no condition
        refine ⟨univ ×ˢ {x | ρ < ‖x‖}, ?_, fun _ => 0, contMDiffOn_const, ?_⟩
        · rw [← Prod.mk.eta (p := y)]
          exact prod_mem_nhds univ_mem
            ((isOpen_lt continuous_const continuous_norm).mem_nhds (not_le.1 hx))
        · rintro z ⟨-, hz⟩ - i s ⟨x, hx, hxs⟩ hsz
          rw [← hxs, e.right_inv (htarget x)] at hsz
          rw [mem_closedBall_zero_iff, hsz] at hx
          exact absurd hx (not_le.2 hz)
    · -- at the other times there is no condition
      refine ⟨{u | δ / 2 < |u - u₀|} ×ˢ univ, ?_, fun _ => 0, contMDiffOn_const, ?_⟩
      · rw [← Prod.mk.eta (p := y)]
        exact prod_mem_nhds ((isOpen_lt continuous_const (by fun_prop)).mem_nhds (not_le.1 hu))
          univ_mem
      · rintro z ⟨hz, -⟩ hz'
        exact absurd hz' (not_le.2 hz))
  exact ⟨g, contMDiff_iff_contDiff.mp g.contMDiff,
    fun u hu i s hs => hg (u, e (p (c i s))) hu i s hs rfl⟩

end Skein.Fibred
