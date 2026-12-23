/-
Almost every small motion moves knot and band off the critical set of a height.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Basic
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Family
import Canon.Lemmas.Manifold3.SeifertIsotopy.Thin.GeneralPosition.Parameters
import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Knot and band against curves and points

A family which moves every point in every direction makes two maps into space meet regularly for
almost every small parameter.  Hence it moves a knot off finitely many curves and points, and a
band off the points and transverse to the curves.

## Main results

* `Manifold3.SeifertIsotopy.Thin.IsGenericFamily.eventually_regular_meeting`
* `Manifold3.SeifertIsotopy.Thin.IsGenericFamily.eventually_avoidsCritical`
-/

open Set Function Filter Topology MeasureTheory Module
open scoped Manifold ContDiff

noncomputable section

namespace Manifold3.SeifertIsotopy.Thin

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The chain rule for maps of normed spaces into space. -/
theorem modelDeriv_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : F → M} {g : E → F} {g' : E →L[ℝ] F} {z : E}
    (hf : MDifferentiableAt 𝓘(ℝ, F) (𝓡 3) f (g z)) (hg : HasFDerivAt g g' z) :
    modelDeriv (f ∘ g) z = (modelDeriv f (g z)).comp g' :=
  (hf.hasMFDerivAt.comp z hg.hasMFDerivAt).mfderiv

/-- A constant map has no differential. -/
theorem modelDeriv_const {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (x : M) (z : E) :
    modelDeriv (fun _ : E => x) z = 0 :=
  mfderiv_const

variable [IsManifold (𝓡 3) ∞ M] {P W : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P] [NormedAddCommGroup W]
  [NormedSpace ℝ W] [FiniteDimensional ℝ W] (μ : Measure P) [μ.IsAddHaarMeasure]

/-- **Regular meetings.**  If, for the parameter `0`, two families differ to first order in every
direction at their meetings on a compact set, almost every small member meets regularly. -/
theorem eventually_regular_meeting_of_surjective [T2Space M] {A B : P × W → M}
    (hA : ContMDiff 𝓘(ℝ, P × W) (𝓡 3) ∞ A) (hB : ContMDiff 𝓘(ℝ, P × W) (𝓡 3) ∞ B) {K : Set W}
    (hK : IsCompact K)
    (h : ∀ w ∈ K, A (0, w) = B (0, w) →
      Surjective (modelDeriv A (0, w) - modelDeriv B (0, w))) :
    ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ w ∈ K, A (v, w) = B (v, w) →
      Surjective ((modelDeriv A (v, w) - modelDeriv B (v, w)).comp
        (ContinuousLinearMap.inr ℝ P W)) := by
  have : ProperSpace W := FiniteDimensional.proper_real W
  refine eventually_forall_of_locally hK fun w₀ hw₀ => ?_
  by_cases hne : A (0, w₀) = B (0, w₀)
  swap
  · have hd : IsOpen {q | A q ≠ B q} := isOpen_ne_fun hA.continuous hB.continuous
    obtain ⟨U, hU, V, hV, hUV⟩ := mem_nhds_prod_iff.1 (hd.mem_nhds hne)
    refine ⟨V, hV, ?_⟩
    filter_upwards [mem_inf_of_right hU] with v hv w hw heq
    exact absurd heq (hUV (mk_mem_prod hv hw.1))
  set x₀ := A (0, w₀) with hx₀
  set φ := extChartAt (𝓡 3) x₀
  set U : Set (P × W) := A ⁻¹' φ.source ∩ B ⁻¹' φ.source
  have hU : IsOpen U := ((isOpen_extChartAt_source x₀).preimage hA.continuous).inter
    ((isOpen_extChartAt_source x₀).preimage hB.continuous)
  have hφ : ContMDiffOn (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) ∞ φ φ.source := by
    have h' := contMDiffOn_extChartAt (I := 𝓡 3) (n := ∞) (x := x₀)
    rwa [← extChartAt_source (I := 𝓡 3)] at h'
  set F : P × W → EuclideanSpace ℝ (Fin 3) := fun q => φ (A q) - φ (B q)
  have hF : ContDiffOn ℝ ∞ F U :=
    ((hφ.comp hA.contMDiffOn fun q hq => hq.1).contDiffOn).sub
      ((hφ.comp hB.contMDiffOn fun q hq => hq.2).contDiffOn)
  have hderiv : ∀ q ∈ U, A q = B q →
      ∃ D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3), Bijective D ∧
        fderiv ℝ F q = D.comp (modelDeriv A q - modelDeriv B q) := by
    intro q hq heq
    have hx : A q ∈ (chartAt (EuclideanSpace ℝ (Fin 3)) x₀).source := by
      rw [← extChartAt_source (I := 𝓡 3)]
      exact hq.1
    let D : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
      mfderiv (𝓡 3) (𝓡 3) (chartAt (EuclideanSpace ℝ (Fin 3)) x₀) (A q)
    refine ⟨D, (mdifferentiable_chart x₀).mfderiv_bijective hx, ?_⟩
    have h1 : HasFDerivAt (fun q => φ (A q)) (D.comp (modelDeriv A q)) q :=
      hasMFDerivAt_iff_hasFDerivAt.1 ((hasMFDerivAt_extChartAt hx).comp q
        (hA.mdifferentiableAt (by simp)).hasMFDerivAt)
    have h2 : HasFDerivAt (fun q => φ (B q)) (D.comp (modelDeriv B q)) q := by
      have hx' : HasMFDerivAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) φ (B q) D := by
        rw [← heq]
        exact hasMFDerivAt_extChartAt hx
      exact hasMFDerivAt_iff_hasFDerivAt.1
        (hx'.comp q (hB.mdifferentiableAt (by simp)).hasMFDerivAt)
    rw [(h1.fun_sub h2).fderiv, ContinuousLinearMap.comp_sub]
  obtain ⟨r, hr, hrU⟩ : ∃ r > 0, ∀ w ∈ Metric.closedBall w₀ r, ((0 : P), w) ∈ U := by
    have hmem : ((0 : P), w₀) ∈ U :=
      ⟨mem_extChartAt_source x₀, by rw [mem_preimage, ← hne]; exact mem_extChartAt_source x₀⟩
    obtain ⟨r, hr, hsub⟩ := Metric.nhds_basis_closedBall.mem_iff.1
      ((hU.preimage (f := fun w => ((0 : P), w)) (by fun_prop)).mem_nhds hmem)
    exact ⟨r, hr, fun w hw => hsub hw⟩
  have hev := eventually_surjective_of_zero μ hU hF
    (hK.inter_right (Metric.isClosed_closedBall (x := w₀) (ε := r)))
    (fun w hw => hrU w hw.2) fun w hw hzero => by
      have hq := hrU w hw.2
      have heq : A (0, w) = B (0, w) := φ.injOn hq.1 hq.2 (sub_eq_zero.1 hzero)
      obtain ⟨D, hD, hFD⟩ := hderiv _ hq heq
      rw [hFD, ContinuousLinearMap.coe_comp]
      exact hD.surjective.comp (h w hw.1 heq)
  have hmem : ∀ᶠ q in 𝓝 ((0 : P), w₀), q ∈ U ∧ q.2 ∈ Metric.closedBall w₀ r :=
    (hU.eventually_mem (hrU w₀ (Metric.mem_closedBall_self hr.le))).and
      ((continuous_snd.tendsto _).eventually (Metric.closedBall_mem_nhds w₀ hr))
  obtain ⟨U', hU', V, hV, hUV⟩ := mem_nhds_prod_iff.1 hmem
  refine ⟨V, hV, ?_⟩
  filter_upwards [hev, mem_inf_of_right hU'] with v hv hvU w hw heq
  have hw' : (v, w) ∈ U ∧ w ∈ Metric.closedBall w₀ r := hUV (mk_mem_prod hvU hw.1)
  have hs := hv w ⟨hw.2, hw'.2⟩ (sub_eq_zero.2 (congrArg φ heq))
  obtain ⟨D, hD, hFD⟩ := hderiv _ hw'.1 heq
  rw [hFD, ContinuousLinearMap.comp_assoc, ContinuousLinearMap.coe_comp] at hs
  exact Surjective.of_comp_left hs hD.injective

variable [T2Space M] {h : M → ℝ} {Φ : P → M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M}

omit [IsManifold (𝓡 3) ∞ M] [FiniteDimensional ℝ P] [MeasurableSpace P] [BorelSpace P]
  [FiniteDimensional ℝ W] [T2Space M] in
/-- A moved map depends smoothly on the parameter and the point. -/
theorem IsGenericFamily.contMDiff_moved (hΦ : IsGenericFamily h Φ) {ψ : W → M}
    (hψ : ContMDiff 𝓘(ℝ, W) (𝓡 3) ∞ ψ) :
    ContMDiff 𝓘(ℝ, P × W) (𝓡 3) ∞ fun q : P × W => Φ q.1 (ψ q.2) :=
  hΦ.smooth.comp (contDiff_fst.contMDiff.prodMk (hψ.comp contDiff_snd.contMDiff))

/-- **A generic family makes two maps meet regularly.** -/
theorem IsGenericFamily.eventually_regular_meeting (hΦ : IsGenericFamily h Φ) {ψ σ : W → M}
    (hψ : ContMDiff 𝓘(ℝ, W) (𝓡 3) ∞ ψ) (hσ : ContMDiff 𝓘(ℝ, W) (𝓡 3) ∞ σ) {K : Set W}
    (hK : IsCompact K) :
    ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ w ∈ K, Φ v (ψ w) = σ w →
      Surjective (modelDeriv (fun u => Φ v (ψ u)) w - modelDeriv σ w) := by
  have hA := hΦ.contMDiff_moved hψ
  have hB : ContMDiff 𝓘(ℝ, P × W) (𝓡 3) ∞ fun q : P × W => σ q.2 :=
    hσ.comp contDiff_snd.contMDiff
  have hev := eventually_regular_meeting_of_surjective μ hA hB hK fun w _ _ x => by
    obtain ⟨e, he⟩ := hΦ.moves (ψ w) x
    refine ⟨(e, 0), ?_⟩
    have hAe := DFunLike.congr_fun (modelDeriv_comp (z := (0 : P)) (hA.mdifferentiableAt (by simp))
      (hasFDerivAt_prodMk_left (0 : P) w)) e
    have hBe := DFunLike.congr_fun (modelDeriv_comp (z := (0 : P)) (hB.mdifferentiableAt (by simp))
      (hasFDerivAt_prodMk_left (0 : P) w)) e
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inl_apply] at hAe hBe
    rw [sub_apply, ← hAe, ← hBe]
    show modelDeriv (fun v => Φ v (ψ w)) 0 e - modelDeriv (fun _ : P => σ w) 0 e = x
    rw [modelDeriv_const, he]
    exact sub_zero x
  filter_upwards [hev] with v hv w hw heq
  have hs := hv w hw heq
  rw [ContinuousLinearMap.sub_comp, ← modelDeriv_comp (hA.mdifferentiableAt (by simp))
      (hasFDerivAt_prodMk_right v w),
    ← modelDeriv_comp (hB.mdifferentiableAt (by simp)) (hasFDerivAt_prodMk_right v w)] at hs
  exact hs

/-- Maps of a space of dimension less than three are moved off each other. -/
theorem IsGenericFamily.eventually_ne (hΦ : IsGenericFamily h Φ) (hW : finrank ℝ W < 3)
    {ψ σ : W → M} (hψ : ContMDiff 𝓘(ℝ, W) (𝓡 3) ∞ ψ) (hσ : ContMDiff 𝓘(ℝ, W) (𝓡 3) ∞ σ)
    {K : Set W} (hK : IsCompact K) :
    ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ w ∈ K, Φ v (ψ w) ≠ σ w :=
  (hΦ.eventually_regular_meeting μ hψ hσ hK).mono fun v hv w hw heq =>
    not_surjective_of_finrank_lt (A := (modelDeriv (fun u => Φ v (ψ u)) w - modelDeriv σ w :
      W →L[ℝ] EuclideanSpace ℝ (Fin 3)).toLinearMap) (by simpa using hW) (hv w hw heq)

variable {γ : ℝ → M} {α : ℕ} {a : ℝ × ℝ → M}

/-- **Off the critical set.** -/
theorem IsGenericFamily.eventually_avoidsCritical (hΦ : IsGenericFamily h Φ)
    (B : IsBandMap γ α a) {ι : Type*} [Finite ι] {c : ι → ℝ → M}
    (hc : ∀ i, ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ (c i)) {S : Finset M}
    (hcrit : ∀ x, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h x = 0 → x ∈ S ∨ ∃ i, ∃ t ∈ Icc (0 : ℝ) 1, c i t = x) :
    ∀ᶠ v in ae μ ⊓ 𝓝 0, AvoidsCritical h c S (Φ v ∘ γ) (Φ v ∘ a) := by
  have hI : IsCompact (Icc (0 : ℝ) 1) := isCompact_Icc
  have hR : IsCompact (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) := isCompact_Icc.prod hI
  have e1 : ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ i, ∀ q ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1,
      Φ v (γ q.1) ≠ c i q.2 := eventually_all.2 fun i =>
    hΦ.eventually_ne μ (by simp) (B.knot_smooth.comp contDiff_fst.contMDiff)
      ((hc i).comp contDiff_snd.contMDiff) (hI.prod hI)
  have e2 : ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ p ∈ S, ∀ s ∈ Icc (0 : ℝ) 1, Φ v (γ s) ≠ p :=
    (eventually_all_finset S).2 fun p _ =>
      hΦ.eventually_ne μ (by simp) B.knot_smooth contMDiff_const hI
  have e3 : ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ p ∈ S, ∀ z ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1, Φ v (a z) ≠ p :=
    (eventually_all_finset S).2 fun p _ =>
      hΦ.eventually_ne μ (by simp) B.smooth contMDiff_const hR
  have e4 : ∀ᶠ v in ae μ ⊓ 𝓝 0, ∀ i, ∀ q ∈ (Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1) ×ˢ Icc (0 : ℝ) 1,
      Φ v (a q.1) = c i q.2 → Surjective (modelDeriv (fun u : (ℝ × ℝ) × ℝ => Φ v (a u.1)) q -
        modelDeriv (fun u : (ℝ × ℝ) × ℝ => c i u.2) q) := eventually_all.2 fun i =>
    hΦ.eventually_regular_meeting μ (B.smooth.comp contDiff_fst.contMDiff)
      ((hc i).comp contDiff_snd.contMDiff) (hR.prod hI)
  filter_upwards [e1, e2, e3, e4] with v h1 h2 h3 h4
  have hknot : ∀ s, mfderiv (𝓡 3) 𝓘(ℝ, ℝ) h (Φ v (γ s)) ≠ 0 := fun s h0 => by
    obtain ⟨k, hk, hs⟩ : ∃ k : ℤ, γ s = γ (s - k) ∧ s - (k : ℝ) ∈ Icc (0 : ℝ) 1 :=
      ⟨⌊s⌋, (B.knot_period.sub_int_mul_eq ⌊s⌋ (x := s)).symm.trans (by rw [mul_one]),
        by constructor <;> linarith [Int.floor_le s, Int.lt_floor_add_one s]⟩
    rw [hk] at h0
    rcases hcrit _ h0 with hp | ⟨i, t, ht, hti⟩
    · exact h2 _ hp _ hs rfl
    · exact h1 i (_, t) ⟨hs, ht⟩ hti.symm
  refine ⟨hknot, fun z hz h0 => ?_⟩
  have hz1 : |z.1| < 1 := lt_of_le_of_ne hz fun h1' => by
    obtain ⟨θ, hθ⟩ : ∃ θ, a z = γ θ := by
      rcases (abs_eq zero_le_one).1 h1' with h | h
      · obtain ⟨c', hc'⟩ := B.right_edge
        exact ⟨_, (congrArg a (Prod.ext h rfl : z = (1, z.2))).trans (hc' z.2)⟩
      · exact ⟨_, (congrArg a (Prod.ext h rfl : z = (-1, z.2))).trans (B.left_edge z.2)⟩
    rw [comp_apply, hθ] at h0
    exact hknot θ h0
  obtain ⟨k, hk, hzI⟩ := exists_translate_mem z
  set z' : ℝ × ℝ := (z.1, z.2 - (k : ℝ))
  have hz' : z' ∈ Icc (-1 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := ⟨abs_le.1 hz, hzI⟩
  have hper : Periodic a ((0, (k : ℝ)) : ℝ × ℝ) := by
    have h := B.period.int_mul k
    intro w
    have e : ((k : ℤ) : ℝ × ℝ) * (0, 1) = (0, (k : ℝ)) := by ext <;> simp
    rw [← e]
    exact h w
  have haz : a z' = a z := by rw [← hk]; exact (hper z').symm
  rw [comp_apply, ← haz] at h0
  refine ⟨hz1, fun hp => h3 _ hp z' hz' (congrArg (Φ v) haz), ?_⟩
  rcases hcrit _ h0 with hp | ⟨i, t, ht, hti⟩
  · exact absurd rfl (h3 _ hp z' hz')
  refine ⟨i, t, hti.trans (congrArg (Φ v) haz), fun x => ?_⟩
  obtain ⟨u, hu⟩ := h4 i (z', t) ⟨hz', ht⟩ hti.symm x
  refine ⟨u, ?_⟩
  have hg : ContMDiff 𝓘(ℝ, ℝ × ℝ) (𝓡 3) ∞ (Φ v ∘ a) := (Φ v).contMDiff.comp B.smooth
  have hp : Periodic (Φ v ∘ a) ((0, (k : ℝ)) : ℝ × ℝ) := fun w => congrArg (Φ v) (hper w)
  have hd : planeDeriv (Φ v ∘ a) z = planeDeriv (Φ v ∘ a) z' := by
    rw [← hk]
    exact (mfderiv_add_period hp (hg.mdifferentiableAt (by simp))).symm
  have h5 := DFunLike.congr_fun (modelDeriv_comp (z := (z', t)) (f := Φ v ∘ a)
    (hg.mdifferentiableAt (by simp)) hasFDerivAt_fst) u
  have h6 := DFunLike.congr_fun (modelDeriv_comp (z := (z', t)) (f := c i)
    ((hc i).mdifferentiableAt (by simp)) hasFDerivAt_snd) u
  rw [sub_apply] at hu
  refine Eq.trans ?_ hu
  show planeDeriv (Φ v ∘ a) z u.1 - u.2 • curveVelocity (c i) t = _
  rw [hd]
  refine congrArg₂ (· - ·) h5.symm (Eq.trans ?_ h6.symm)
  show u.2 • modelDeriv (c i) t 1 = modelDeriv (c i) t u.2
  rw [← map_smul, smul_eq_mul, mul_one]

end Manifold3.SeifertIsotopy.Thin
