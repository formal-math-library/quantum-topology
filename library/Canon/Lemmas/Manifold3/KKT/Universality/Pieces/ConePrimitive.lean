/-
A primitive of the one-form of a propagator along a curve from a cone over the curve.
-/
import Canon.Lemmas.Manifold.Propagator.Faces
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.CoreForm
import Canon.Lemmas.Manifold3.KKT.Universality.Pieces.ExtendAcross
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

/-!
# The integral of a propagator over a cone

If a closed curve is the end `r = 1` of a family of closed curves which starts at a point and
stays in a closed set `C` without the point at infinity, then off `C` and infinity the one-form of
a propagator along the curve is the differential of the integral of the propagator over the
family.  This integral vanishes at a point over which the propagator has no part in the first
point alone, and it tends to zero at infinity along the rays, as the propagator restricts there
to a form in the direction alone.

## Main results

* `Manifold.IsPropagator.exists_primitive_cone`.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter Function
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- The model space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

namespace IsPropagator

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]

/-- The integrand of the cone at a point. -/
def coneIntegrand (η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ)
    (Γ : ℝ × ℝ → M) (x : M) (q : ℝ × ℝ) : ℝ :=
  η (Γ q, x) ![(mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ q (0, 1), 0),
    (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ q (1, 0), 0)]

variable {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}
  {η : (p : M × M) → TangentSpace ((𝓡 3).prod (𝓡 3)) p [⋀^Fin 2]→L[ℝ] ℝ} {Γ : ℝ × ℝ → M}
  {C : Set M}

/-- **The integrand extends continuously by zero to infinity along a ray.** -/
theorem continuousWithinAt_coneIntegrand (hη : IsPropagator o e r τ η)
    (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Γ) (hΓC : ∀ q, Γ q ∈ C) {α : E₃} (hα : α ≠ 0) {r' : ℝ}
    (hr : r' ≤ r) (hfar : ∀ w : E₃, ‖w‖ < r' → e w ∉ C) (q₀ : ℝ × ℝ) {s₀ : ℝ}
    (hs₀ : 0 ≤ s₀) (hs₀r : ‖s₀ • α‖ < r') :
    ContinuousWithinAt
      (fun p : (ℝ × ℝ) × ℝ => if 0 < p.2 then coneIntegrand η Γ (e (p.2 • α)) p.1 else 0)
      {p | 0 ≤ p.2 ∧ ‖p.2 • α‖ < r'} (q₀, s₀) := by
  obtain ⟨F, hF, hFeq, hF0⟩ := (hη.2.2.2.2.1 (Γ q₀)).2
  set φ := extChartAt (𝓡 3) (Γ q₀)
  set J : Set (ℝ × ℝ) := Γ ⁻¹' φ.source with hJdef
  have hJ : IsOpen J := (isOpen_extChartAt_source (Γ q₀)).preimage hΓ.continuous
  set z : ℝ × ℝ → E₃ := fun q => φ (Γ q) with hzdef
  have hz : ContDiffOn ℝ ∞ z J := fun q hq =>
    (contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt' (by
      simpa [hJdef, φ, extChartAt_source] using hq)).comp q (hΓ q))).contDiffWithinAt
  set par : (ℝ × ℝ) × ℝ → ℝ × E₃ × E₃ := fun p => (p.2, α, z p.1) with hpar
  set dom : Set ((ℝ × ℝ) × ℝ) := {p | 0 ≤ p.2 ∧ ‖p.2 • α‖ < r' ∧ p.1 ∈ J} with hdom
  have hfar' : ∀ (w : E₃) q, ‖w‖ < r' → e w ≠ Γ q := fun w q hw h => hfar w hw (h ▸ hΓC q)
  have hne0 : ∀ q, Γ q ≠ e 0 := fun q h => hfar' 0 q
    (by rw [norm_zero]; exact (norm_nonneg (s₀ • α)).trans_lt hs₀r) h.symm
  have hmaps : MapsTo par dom {q | 0 ≤ q.1 ∧ q.2.1 ≠ 0 ∧ ‖q.1 • q.2.1‖ < r ∧
      q.2.2 ∈ φ.target ∧ φ.symm q.2.2 ≠ e 0 ∧ φ.symm q.2.2 ≠ e (q.1 • q.2.1)} := by
    rintro ⟨q, s⟩ ⟨h0, h1, hq⟩
    simp only [hpar, hzdef, mem_ofPred_eq]
    rw [φ.left_inv hq]
    exact ⟨h0, hα, lt_of_lt_of_le h1 hr, φ.map_source hq, hne0 q, fun h => hfar' _ q h1 h.symm⟩
  set ψ : (ℝ × ℝ) × ℝ → ℝ := fun p =>
    -F (par p) ![(0, 0, fderiv ℝ z p.1 (0, 1)), (0, 0, fderiv ℝ z p.1 (1, 0))] with hψ
  have hψc : ContinuousOn ψ dom := by
    have hp : ContinuousOn par dom := continuous_snd.continuousOn.prodMk
      (continuousOn_const.prodMk (hz.continuousOn.comp continuous_fst.continuousOn fun p hp =>
        hp.2.2))
    have hd : ContinuousOn (fun p : (ℝ × ℝ) × ℝ => fderiv ℝ z p.1) dom :=
      ((hz.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)).continuousOn_fderiv_of_isOpen hJ le_rfl).comp
        continuous_fst.continuousOn fun p hp => hp.2.2
    refine ContinuousOn.neg ?_
    refine (ContinuousLinearMap.cpolynomialOn_uncurry_of_multilinear
      (f := (ContinuousAlternatingMap.toContinuousMultilinearMapCLM ℝ :
        ((ℝ × E₃ × E₃) [⋀^Fin 2]→L[ℝ] ℝ) →L[ℝ]
          ContinuousMultilinearMap ℝ (fun _ : Fin 2 => ℝ × E₃ × E₃) ℝ))
      (s := univ)).contDiffOn (n := ∞) |>.continuousOn.comp ((hF.continuousOn.comp hp hmaps).prodMk
        (continuousOn_pi.2 fun i => ?_)) fun _ _ => mem_univ _
    fin_cases i
    · exact continuousOn_const.prodMk
        (continuousOn_const.prodMk (hd.clm_apply continuousOn_const))
    · exact continuousOn_const.prodMk
        (continuousOn_const.prodMk (hd.clm_apply continuousOn_const))
  have heq : ∀ p ∈ dom,
      (if 0 < p.2 then coneIntegrand η Γ (e (p.2 • α)) p.1 else 0) = ψ p := by
    rintro ⟨q, s⟩ hp
    have hd' := hmaps hp
    split_ifs with hs
    · show _ = -F (par (q, s)) _
      rw [hFeq _ hd' fun _ => hs]
      set m₁ : ℝ × E₃ × E₃ → E₃ := fun p => p.1 • p.2.1 with hm₁
      set m₂ : ℝ × E₃ × E₃ → E₃ := fun p => p.2.2 with hm₂
      have hw : ‖s • α‖ < 1 := lt_of_lt_of_le hp.2.1 (hr.trans hη.1.2.2.1)
      have hed : MDifferentiableAt 𝓘(ℝ, E₃) (𝓡 3) e (s • α) :=
        ((hη.1.1.1 ⟨_, mem_ball_zero_iff.2 hw⟩).contMDiffAt).mdifferentiableAt (by simp)
      have hsd : MDifferentiableAt 𝓘(ℝ, E₃) (𝓡 3) φ.symm (z q) :=
        ((contMDiffOn_extChartAt_symm (n := ∞) (Γ q₀)).contMDiffAt
          ((isOpen_extChartAt_target (Γ q₀)).mem_nhds hd'.2.2.2.1)).mdifferentiableAt (by simp)
      have hzd : DifferentiableAt ℝ z q :=
        ((hz q hp.2.2).contDiffAt (hJ.mem_nhds hp.2.2)).differentiableAt (by simp)
      have hzq : φ.symm (z q) = Γ q := φ.left_inv hp.2.2
      have hΓd : ∀ u : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ q u =
          mfderiv 𝓘(ℝ, E₃) (𝓡 3) φ.symm (z q) (fderiv ℝ z q u) := by
        intro u
        have hev : Γ =ᶠ[𝓝 q] φ.symm ∘ z :=
          eventually_of_mem (hJ.mem_nhds hp.2.2) fun q' hq' => (φ.left_inv hq').symm
        rw [hev.mfderiv_eq, mfderiv_comp q hsd hzd.mdifferentiableAt, mfderiv_eq_fderiv]
        rfl
      have hm₁d : HasFDerivAt m₁ _ (par (q, s)) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := par (q, s))).fun_smul
          (hasFDerivAt_snd (𝕜 := ℝ) (p := par (q, s))).fst
      have hpair : ∀ u : ℝ × E₃ × E₃, mfderiv 𝓘(ℝ, ℝ × E₃ × E₃) ((𝓡 3).prod (𝓡 3))
          (fun p => (e (m₁ p), φ.symm (m₂ p))) (par (q, s)) u =
          ((show E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) e (s • α) (s • u.2.1 + u.1 • α)),
            (show E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) φ.symm (z q) u.2.2)) := by
        intro u
        rw [mfderiv_pair_apply (m₁ := m₁) (m₂ := m₂) hed hsd hm₁d.differentiableAt
          differentiableAt_snd.snd, hm₁d.fderiv,
          (hasFDerivAt_snd (𝕜 := ℝ) (p := par (q, s))).snd.fderiv]
        rfl
      have he0 : e (s • α) ≠ e 0 := fun h => smul_ne_zero hs.ne' hα
        (hη.1.1.2.1 (mem_ball_zero_iff.2 hw) (Metric.mem_ball_self one_pos) h)
      rw [coneIntegrand, hΓd, hΓd]
      show η (Γ q, e (s • α)) _ = -η (e (s • α), φ.symm (z q))
        (fun i => mfderiv 𝓘(ℝ, ℝ × E₃ × E₃) ((𝓡 3).prod (𝓡 3))
          (fun p => (e (m₁ p), φ.symm (m₂ p))) (par (q, s))
            ((![(0, 0, fderiv ℝ z q (0, 1)), (0, 0, fderiv ℝ z q (1, 0))] :
              Fin 2 → ℝ × E₃ × E₃) i))
      simp only [hpair]
      rw [hzq]
      set A : E₃ := mfderiv 𝓘(ℝ, E₃) (𝓡 3) φ.symm (z q) (fderiv ℝ z q (0, 1))
      set B : E₃ := mfderiv 𝓘(ℝ, E₃) (𝓡 3) φ.symm (z q) (fderiv ℝ z q (1, 0))
      refine (hη.2.2.2.1 (e (s • α)) (Γ q) (hfar' _ q hp.2.1) he0 (hne0 q) 0 A 0 B).trans ?_
      refine congrArg Neg.neg (congrArg (η (e (s • α), Γ q)) ?_)
      funext i
      fin_cases i <;>
      · refine Prod.ext ?_ rfl
        show (0 : E₃) = (show E₃ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, E₃) (𝓡 3) e (s • α))
          (s • (0 : E₃) + (0 : ℝ) • α)
        rw [smul_zero, zero_smul, add_zero]
        exact (map_zero _).symm
    · show 0 = -F (par (q, s)) _
      have hs0 : s = 0 := le_antisymm (not_lt.1 hs) hp.1
      rw [hF0 0 _ hd' hs0 _ _ rfl rfl, eq_comm, neg_eq_zero]
      refine ContinuousAlternatingMap.map_coord_zero _ 1 ?_
      show fderiv ℝ (fun p : ℝ × E₃ × E₃ => -p.2.1) _ _ = 0
      rw [((hasFDerivAt_snd (𝕜 := ℝ) (p := par (q, s))).fst.fun_neg).fderiv]
      simp
  have hq₀ : q₀ ∈ J := mem_extChartAt_source (I := 𝓡 3) (Γ q₀)
  refine ((hψc.congr heq) (q₀, s₀) ⟨hs₀, hs₀r, hq₀⟩).mono_of_mem_nhdsWithin ?_
  refine mem_nhdsWithin.2 ⟨J ×ˢ univ, hJ.prod isOpen_univ, ⟨hq₀, mem_univ _⟩, ?_⟩
  rintro p ⟨hp, h0, h1⟩
  exact ⟨h0, h1, hp.1⟩

variable [T2Space M]

/-- **A primitive from a cone.**  Off `C` and infinity the one-form along the end `r = 1` of a
family of closed curves in `C` starting at a point is the differential of a function which
vanishes where the propagator has no part in the first point alone and tends to zero at infinity
along the rays. -/
theorem exists_primitive_cone (hη : IsPropagator o e r τ η)
    (hΓ : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ Γ) (hp : ∀ u θ, Γ (u, θ + 2 * Real.pi) = Γ (u, θ))
    (h0 : ∀ θ, Γ (0, θ) = Γ (0, 0)) (hC : IsClosed C) (hΓC : ∀ q, Γ q ∈ C) (he : e 0 ∉ C) :
    ∃ G : M → ℝ,
      (∀ x ∈ (C ∪ {e 0})ᶜ, ContMDiffAt (𝓡 3) 𝓘(ℝ) ∞ G x ∧
        extDeriv (𝓡 3) (zeroForm (𝓡 3) G) x = coreForm η (fun θ => Γ (1, θ)) x) ∧
      (∀ x ∈ (C ∪ {e 0})ᶜ,
        (∀ q (a b : E₃), η (Γ q, x) ![(a, 0), (b, 0)] = 0) → G x = 0) ∧
      ∀ α : E₃, α ≠ 0 → Tendsto (fun s : ℝ => G (e (s • α))) (𝓝[>] 0) (𝓝 0) := by
  set U : Set M := (C ∪ {e 0})ᶜ with hUdef
  have hU : IsOpen U := (hC.union isClosed_singleton).isOpen_compl
  have hne0 : ∀ q, Γ q ≠ e 0 := fun q h => he (h ▸ hΓC q)
  set Q : (M × ℝ) × ℝ → M × M := fun z => (Γ (z.1.2, z.2), z.1.1) with hQ
  have hQs : ContMDiff (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) ∞ Q :=
    (hΓ.comp ((contMDiff_snd.comp contMDiff_fst).prodMk_space contMDiff_snd)).prodMk
      (contMDiff_fst.comp contMDiff_fst)
  have hQm : MapsTo Q ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ))
      {p : M × M | p.1 ≠ p.2 ∧ p.1 ≠ e 0 ∧ p.2 ≠ e 0} := by
    rintro ⟨⟨x, u⟩, θ⟩ ⟨⟨hx, -⟩, -⟩
    simp only [hUdef, mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hx
    refine ⟨fun h => hx.1 ?_, hne0 _, hx.2⟩
    rw [← show Γ (u, θ) = x from h]
    exact hΓC _
  set σ := pullback (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) Q η with hσ
  have hU' : IsOpen (U ×ˢ (univ : Set ℝ)) := hU.prod isOpen_univ
  have hσs : IsSmoothFormOn (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ))
      ((U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ)) σ :=
    hη.isSmoothFormOn.pullback (hU'.prod isOpen_univ) (fun p _ => hQs p) hQm
  have hσd : ∀ p ∈ (U ×ˢ (univ : Set ℝ)) ×ˢ (univ : Set ℝ),
      extDeriv (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ)) σ p = 0 := fun p hp' => by
    rw [hη.isSmoothFormOn.extDeriv_pullback (hU'.prod isOpen_univ) (fun p _ => hQs p) hQm hp']
    ext v
    obtain ⟨h1, h2, h3⟩ := hQm hp'
    rw [pullback_apply, hη.2.2.1 _ h1 h2 h3]
    rfl
  have hQd : ∀ x u θ, ∀ a : E₃, ∀ b c : ℝ,
      mfderiv (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) Q ((x, u), θ) ((a, b), c) =
        ((show E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, θ) (b, c)), a) := by
    intro x u θ a b c
    have hm : HasMFDerivAt (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ)
        (fun z : (M × ℝ) × ℝ => (z.1.2, z.2)) ((x, u), θ)
        (show (E₃ × ℝ) × ℝ →L[ℝ] ℝ × ℝ from ((ContinuousLinearMap.snd ℝ E₃ ℝ).comp
          (ContinuousLinearMap.fst ℝ (E₃ × ℝ) ℝ)).prod
            (ContinuousLinearMap.snd ℝ (E₃ × ℝ) ℝ)) := by
      rw [modelWithCornersSelf_prod, ← chartedSpaceSelf_prod]
      exact ((hasMFDerivAt_snd (x, u)).comp ((x, u), θ) (hasMFDerivAt_fst ((x, u), θ))).prodMk
        (hasMFDerivAt_snd ((x, u), θ))
    have hΓd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, θ)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, θ)) :=
      ((hΓ (u, θ)).mdifferentiableAt (by simp)).hasMFDerivAt
    have hd : HasMFDerivAt (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) Q ((x, u), θ) _ :=
      (hΓd.comp ((x, u), θ) hm).prodMk ((hasMFDerivAt_fst (x, u)).comp ((x, u), θ)
        (hasMFDerivAt_fst ((x, u), θ)))
    rw [hd.mfderiv]
    rfl
  set μ := timeIntegral (q := 1) σ 0 (2 * Real.pi) with hμ
  have hμs : IsSmoothFormOn ((𝓡 3).prod 𝓘(ℝ)) (U ×ˢ (univ : Set ℝ)) μ :=
    hσs.timeIntegral hU' _ _
  have hμd : ∀ p ∈ U ×ˢ (univ : Set ℝ), extDeriv ((𝓡 3).prod 𝓘(ℝ)) μ p = 0 := by
    intro p hp'
    rw [hμ, extDeriv_timeIntegral hU' hσs hσd hp']
    refine sub_eq_zero.2 (ContinuousAlternatingMap.ext fun v => ?_)
    have hs : ∀ (t : ℝ) i, mfderiv ((𝓡 3).prod 𝓘(ℝ)) (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        (fun y : M × ℝ => (y, t)) p (v i) = ((v i, 0) : (E₃ × ℝ) × ℝ) := fun t i => by
      have hd : HasMFDerivAt ((𝓡 3).prod 𝓘(ℝ)) (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ))
          (fun y : M × ℝ => (y, t)) p _ :=
        (hasMFDerivAt_id (I := (𝓡 3).prod 𝓘(ℝ)) p).prodMk (hasMFDerivAt_const t p)
      rw [hd.mfderiv]
      rfl
    rw [pullback_apply, pullback_apply, hσ, pullback_apply, pullback_apply]
    simp only [hs]
    obtain ⟨x, u⟩ := p
    show η (Q ((x, u), 2 * Real.pi)) _ = η (Q ((x, u), 0)) _
    have hper : Γ (u, 2 * Real.pi) = Γ (u, 0) := by simpa using hp u 0
    have hd : ∀ w : ℝ × ℝ, mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, 2 * Real.pi) w =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, 0) w := by
      intro w
      have hev : Γ = Γ ∘ fun q : ℝ × ℝ => q + (0, 2 * Real.pi) :=
        funext fun q => by
          show Γ q = Γ (q.1 + 0, q.2 + 2 * Real.pi)
          rw [add_zero, hp]
      have hsh : HasFDerivAt (fun q : ℝ × ℝ => q + (0, 2 * Real.pi))
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (u, 0) :=
        (hasFDerivAt_id (u, (0 : ℝ))).add_const _
      conv_rhs => rw [hev]
      rw [mfderiv_comp (u, (0 : ℝ))
        ((hΓ ((fun q : ℝ × ℝ => q + (0, 2 * Real.pi)) (u, 0))).mdifferentiableAt (by simp))
        hsh.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hsh.fderiv,
        show ((u, (0 : ℝ)) + (0, 2 * Real.pi) : ℝ × ℝ) = (u, 2 * Real.pi) by simp]
      rfl
    have hQp : Q ((x, u), 2 * Real.pi) = Q ((x, u), 0) := Prod.ext hper rfl
    rw [show (fun i => mfderiv (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) Q
        ((x, u), 2 * Real.pi) (v i, 0)) = fun i => mfderiv (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ))
        ((𝓡 3).prod (𝓡 3)) Q ((x, u), 0) (v i, 0) from
      funext fun i => ((hQd x u (2 * Real.pi) (v i).1 (v i).2 0).trans
        (congrArg (fun A : E₃ => (A, (v i).1)) (hd ((v i).2, 0)))).trans
          (hQd x u 0 (v i).1 (v i).2 0).symm, hQp]
  have hμv : ∀ x ∈ U, ∀ (u : ℝ) (a : E₃) (b : ℝ), μ (x, u) ![(a, b)] =
      ∫ θ in (0 : ℝ)..2 * Real.pi, η (Γ (u, θ), x)
        ![((show E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, θ) (0, 1)), 0),
          ((show E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, θ) (b, 0)), a)] := by
    intro x hx u a b
    refine (timeIntegral_apply hσs (x := (x, u)) ⟨hx, mem_univ u⟩ ![(a, b)]).trans ?_
    refine intervalIntegral.integral_congr fun θ _ => ?_
    show η (Γ (u, θ), x) (fun i => mfderiv (((𝓡 3).prod 𝓘(ℝ)).prod 𝓘(ℝ)) ((𝓡 3).prod (𝓡 3)) Q
      ((x, u), θ) ((Fin.cons ((0 : E₃ × ℝ), (1 : ℝ)) fun i => (![(a, b)] i, 0) :
        Fin 2 → (E₃ × ℝ) × ℝ) i)) = _
    congr 1
    funext i
    fin_cases i
    · exact hQd x u θ 0 0 1
    · exact hQd x u θ a b 0
  set G : M → ℝ := fun x => timeIntegral (q := 0) μ 0 1 x ![] with hG
  have hGz : zeroForm (𝓡 3) G = timeIntegral (q := 0) μ 0 1 := by
    funext x
    refine ContinuousAlternatingMap.ext fun v => ?_
    show G x = _
    rw [hG, Subsingleton.elim v ![]]
  have hGv : ∀ x ∈ U, G x = ∫ u in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * Real.pi,
      coneIntegrand η Γ x (u, θ) := by
    intro x hx
    refine (timeIntegral_apply hμs hx ![]).trans (intervalIntegral.integral_congr fun u _ => ?_)
    refine Eq.trans (congrArg (μ (x, u)) (?_ : _ = ![((0 : E₃), (1 : ℝ))])) (hμv x hx u 0 1)
    funext i
    fin_cases i
    rfl
  refine ⟨G, fun x hx => ⟨((hμs.timeIntegral hU 0 1).contMDiffAt_apply hU hx).congr_of_eventuallyEq
    (Eventually.of_forall fun y => rfl), ?_⟩, fun x hx hzero => ?_, fun α hα => ?_⟩
  · rw [hGz, extDeriv_timeIntegral hU hμs hμd hx]
    refine ContinuousAlternatingMap.ext fun v => ?_
    rw [show v = ![v 0] from funext fun i => by fin_cases i; rfl]
    set a : E₃ := v 0 with ha
    have hsl : ∀ t : ℝ, pullback (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, t)) μ x ![a] =
        μ (x, t) ![(a, 0)] := fun t => by
      rw [pullback_apply]
      congr 1
      funext i
      have hd : HasMFDerivAt (𝓡 3) ((𝓡 3).prod 𝓘(ℝ)) (fun y : M => (y, t)) x _ :=
        (hasMFDerivAt_id (I := 𝓡 3) x).prodMk (hasMFDerivAt_const t x)
      rw [hd.mfderiv]
      fin_cases i
      rfl
    rw [ContinuousAlternatingMap.sub_apply, hsl, hsl, hμv x hx, hμv x hx]
    have hγ : ContMDiff 𝓘(ℝ) (𝓡 3) ∞ fun θ : ℝ => Γ (1, θ) :=
      hΓ.comp (contDiff_const.prodMk contDiff_id).contMDiff
    have hxγ : x ∈ (range (fun θ : ℝ => Γ (1, θ)) ∪ {e 0})ᶜ := by
      simp only [hUdef, mem_compl_iff, mem_union, mem_singleton_iff, not_or] at hx ⊢
      exact ⟨fun ⟨θ, h⟩ => hx.1 (h ▸ hΓC _), hx.2⟩
    rw [hη.coreForm_apply hγ (fun θ => hp 1 θ) (fun θ => hne0 _) hxγ a]
    have hlast : ∀ (u θ : ℝ), ((show E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, θ) (0, 0)), a) =
        ((0 : E₃), a) := fun u θ => Prod.ext
      (map_zero (show ℝ × ℝ →L[ℝ] E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, θ))) rfl
    simp only [hlast]
    have hline : ∀ u θ : ℝ, mfderiv 𝓘(ℝ) (𝓡 3) (fun θ : ℝ => Γ (u, θ)) θ (1 : ℝ) =
        mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (u, θ) (0, 1) := by
      intro u θ
      have hc : HasFDerivAt (fun θ : ℝ => (u, θ))
          ((0 : ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.id ℝ ℝ)) θ :=
        (hasFDerivAt_const u θ).prodMk (hasFDerivAt_id θ)
      rw [show (fun θ : ℝ => Γ (u, θ)) = Γ ∘ fun θ : ℝ => (u, θ) from rfl,
        mfderiv_comp θ ((hΓ (u, θ)).mdifferentiableAt (by simp))
          hc.differentiableAt.mdifferentiableAt, mfderiv_eq_fderiv, hc.fderiv]
      rfl
    have hz : ∀ θ : ℝ, (show E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (0, θ) (0, 1)) = 0 := by
      intro θ
      show mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (0, θ) (0, 1) = (0 : E₃)
      rw [← hline, show (fun θ : ℝ => Γ (0, θ)) = fun _ => Γ (0, 0) from funext h0, mfderiv_const]
      rfl
    have hzero : (∫ θ in (0 : ℝ)..2 * Real.pi, η (Γ (0, θ), x)
        ![((show E₃ from mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 3) Γ (0, θ) (0, 1)), 0), ((0 : E₃), a)]) = 0 := by
      refine (intervalIntegral.integral_congr fun θ _ => ?_).trans intervalIntegral.integral_zero
      refine ContinuousAlternatingMap.map_coord_zero _ 0 ?_
      exact Prod.ext (hz θ) rfl
    rw [hzero, sub_zero]
    refine intervalIntegral.integral_congr fun θ _ => ?_
    rw [hline]
  · rw [hGv x hx]
    refine (intervalIntegral.integral_congr fun u _ => ?_).trans intervalIntegral.integral_zero
    exact (intervalIntegral.integral_congr fun θ _ => hzero _ _ _).trans
      intervalIntegral.integral_zero
  · have hec : ContinuousAt e 0 :=
      ((hη.1.1.1 ⟨0, Metric.mem_ball_self one_pos⟩).contMDiffAt).continuousAt
    obtain ⟨δ, hδ, hball⟩ :=
      Metric.mem_nhds_iff.1 (hec.preimage_mem_nhds (hC.isOpen_compl.mem_nhds he))
    set r' := min δ r
    have hr' : 0 < r' := lt_min hδ hη.1.2.1
    have hfar : ∀ w : E₃, ‖w‖ < r' → e w ∉ C := fun w hw =>
      hball (mem_ball_zero_iff.2 (hw.trans_le (min_le_left _ _)))
    set ε := r' / (2 * ‖α‖)
    have hαn : 0 < ‖α‖ := norm_pos_iff.2 hα
    have hε : 0 < ε := by positivity
    have hεr : ∀ s ∈ Icc (0 : ℝ) ε, ‖s • α‖ < r' := fun s hs => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hs.1]
      have : ε * ‖α‖ = r' / 2 := by simp only [ε]; field_simp
      nlinarith [mul_le_mul_of_nonneg_right hs.2 hαn.le]
    set Φ : (ℝ × ℝ) × ℝ → ℝ :=
      fun p => if 0 < p.2 then coneIntegrand η Γ (e (p.2 • α)) p.1 else 0
    set K : ℝ → ℝ := fun s => (projIcc (0 : ℝ) ε hε.le s : ℝ)
    have hKc : Continuous K := continuous_subtype_val.comp continuous_projIcc
    have hΦc : Continuous fun p : (ℝ × ℝ) × ℝ => Φ (p.1, K p.2) :=
      continuous_iff_continuousAt.2 fun p => by
        have hs := (projIcc (0 : ℝ) ε hε.le p.2).2
        exact ((hη.continuousWithinAt_coneIntegrand hΓ hΓC hα (min_le_right δ r) hfar p.1 hs.1
          (hεr _ hs)).tendsto.comp (tendsto_nhdsWithin_iff.2
            ⟨(continuous_fst.prodMk (hKc.comp continuous_snd)).tendsto p,
              Eventually.of_forall fun q => ⟨(projIcc (0 : ℝ) ε hε.le q.2).2.1,
                hεr _ (projIcc (0 : ℝ) ε hε.le q.2).2⟩⟩))
    have hI : Continuous fun s : ℝ => ∫ u in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * Real.pi,
        Φ ((u, θ), K s) := by
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous' ?_ 0 1
      refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
        (f := fun (su : ℝ × ℝ) θ => Φ ((su.2, θ), K su.1)) ?_ 0 (2 * Real.pi)
      exact hΦc.comp (f := fun q : (ℝ × ℝ) × ℝ => ((q.1.2, q.2), q.1.1)) (by fun_prop)
    have hI0 : (∫ u in (0 : ℝ)..1, ∫ θ in (0 : ℝ)..2 * Real.pi, Φ ((u, θ), K 0)) = 0 := by
      simp [Φ, K]
    refine ((hI0 ▸ hI.tendsto 0).mono_left nhdsWithin_le_nhds).congr' ?_
    filter_upwards [Ioc_mem_nhdsGT hε] with s hs
    have hK : K s = s := by
      simp only [K, projIcc_of_mem hε.le ⟨hs.1.le, hs.2⟩]
    have hw : ‖s • α‖ < r' := hεr s ⟨hs.1.le, hs.2⟩
    have hxU : e (s • α) ∈ U := by
      simp only [hUdef, mem_compl_iff, mem_union, mem_singleton_iff, not_or]
      exact ⟨hfar _ hw, fun h => smul_ne_zero hs.1.ne' hα (hη.1.1.2.1
        (mem_ball_zero_iff.2 (hw.trans_le ((min_le_right _ _).trans hη.1.2.2.1)))
        (Metric.mem_ball_self one_pos) h)⟩
    rw [hGv _ hxU, hK]
    simp only [Φ, if_pos hs.1]

end IsPropagator

end Manifold

end
