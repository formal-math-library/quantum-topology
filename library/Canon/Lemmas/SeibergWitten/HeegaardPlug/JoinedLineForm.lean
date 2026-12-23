/-
Functions that fall along the lines through the pages, joined to each other.
-/
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.ExactField
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PageGradient
import Canon.Lemmas.SeibergWitten.MovingPath.LineFormMix

/-!
# Joined one-forms in the pages

Along the lines through the pages we join two functions that fall along the lines. The first one is
used before a layer of pages and the second one after it.

## Main result

* `SeibergWitten.HeegaardPlug.PlugField.exists_isLineForm_join`: the function and its one-form.
-/

open Complex HeegaardFloer Manifold Set Topology
open SeibergWitten.MovingPath SeibergWitten.VortexSurface
open scoped ContDiff Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [TopologicalSpace S] [ChartedSpace ℂ S] {g : ℕ}
  {o : Manifold.Orientation (𝓡 3) M} {ι : S → M} {a b : Fin g → Circle → S}
  {c : OpenPartialHomeomorph S ℂ} {thin : Set (S × ℝ)} {T L : ℝ}

/-- **Line forms over a part `U` of the pages are joined**: one before the time `t₁` and the other
after `t₂`, if the difference of the primitives is the differential of a small function on `U`. -/
theorem PlugField.exists_isLineForm_join (F : PlugField o ι a b c thin T L) {G : ExactField o}
    {t₀ t₁ t₂ t₃ : ℝ} (ht₁ : t₀ < t₁) (ht : t₁ < t₂) (ht₂ : t₂ < t₃) {U : Set S} (hU : IsOpen U)
    (hUF : ∀ p ∈ U, F.height p = 0) {V : Set M}
    (hV : V = F.page '' (F.page.source ∩ U ×ˢ Ioo t₀ t₃))
    (hG : ∀ q ∈ F.page.source, q.1 ∈ U → q.2 ∈ Ioo t₀ t₃ →
      F.toExactField.IsProductAt F.height F.page q ∧
        (∀ k, G.frame k (F.page q) = F.frame k (F.page q)) ∧
        G.field (F.page q) = F.field (F.page q) ∧ F.field (F.page q) ⬝ᵥ F.field (F.page q) = 1)
    {X : Set M} {C : ℝ} (hC : 0 < C) {f₁ f₂ : M → ℝ}
    {α₁ α₂ : (x : M) → TangentSpace (𝓡 3) x [⋀^Fin 1]→L[ℝ] ℝ}
    (h₁ : IsLineForm G.frame V X C f₁ α₁) (h₂ : IsLineForm G.frame V X C f₂ α₂)
    (hα₁ : IsSmoothFormOn (𝓡 3) V α₁)
    (hd : ∀ y ∈ V, extDeriv (𝓡 3) α₁ y = extDeriv (𝓡 3) G.form y ∧
      extDeriv (𝓡 3) α₂ y = extDeriv (𝓡 3) G.form y)
    {k : S → ℝ} (hk : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) ∞ k U)
    (hkf : ∀ q ∈ F.page.source, q.1 ∈ U → q.2 ∈ Ioo t₀ t₃ →
      |k q.1| ≤ f₁ (F.page q) - f₂ (F.page q) ∧ ∀ (v : ℂ) (s : ℝ),
        let u : EuclideanSpace ℝ (Fin 3) :=
          mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) F.page q (v, s)
        α₂ (F.page q) (fun _ => u) - α₁ (F.page q) (fun _ => u) =
          (show ℝ from mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℝ) k q.1 v)) :
    ∃ C' > 0, ∃ f α, IsLineForm G.frame V X C' f α ∧
      (∀ y ∈ V, extDeriv (𝓡 3) α y = extDeriv (𝓡 3) G.form y) ∧
      ∀ q ∈ F.page.source, q.1 ∈ U → q.2 ∈ Ioo t₀ t₃ →
        (q.2 < t₁ → f (F.page q) = f₁ (F.page q) ∧ α (F.page q) = α₁ (F.page q)) ∧
        (t₂ < q.2 → f (F.page q) = f₂ (F.page q) ∧ α (F.page q) = α₂ (F.page q)) := by
  -- the function of the time
  let Φ (t : ℝ) : ℝ := Real.smoothTransition ((t₂ - t) / (t₂ - t₁))
  have htt : 0 < t₂ - t₁ := sub_pos.2 ht
  have hΦ : ContDiff ℝ ∞ Φ := Real.smoothTransition.contDiff.comp (by fun_prop)
  have hΦ1 {t : ℝ} (h : t ≤ t₁) : Φ t = 1 :=
    Real.smoothTransition.one_of_one_le ((one_le_div htt).2 (by linarith))
  have hΦ0 {t : ℝ} (h : t₂ ≤ t) : Φ t = 0 :=
    Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) htt.le)
  have hΦa : Antitone Φ := fun s t hst => Real.smoothTransition.monotone (by gcongr)
  obtain ⟨P, hP⟩ := isCompact_Icc.exists_bound_of_continuousOn (s := Icc t₀ t₃)
    (hΦ.continuous_deriv (by simp)).continuousOn
  have hP0 : 0 ≤ P := (norm_nonneg _).trans (hP t₁ ⟨ht₁.le, by linarith⟩)
  -- the functions on the manifold
  let ψ (y : M) : ℝ := Φ (F.page.symm y).2
  let k' (y : M) : ℝ := k (F.page.symm y).1
  have hVo := h₁.isOpen
  have hVx {y : M} (hy : y ∈ V) : ∃ x ∈ F.page.source, x.1 ∈ U ∧ x.2 ∈ Ioo t₀ t₃ ∧
      F.page x = y := by
    rw [hV] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    exact ⟨x, hx.1, hx.2.1, hx.2.2, rfl⟩
  have hxV {x : S × ℝ} (hx : x ∈ F.page.source) (hxU : x.1 ∈ U) (hxt : x.2 ∈ Ioo t₀ t₃) :
      F.page x ∈ V := hV ▸ ⟨x, ⟨hx, hxU, hxt⟩, rfl⟩
  have hq : ContMDiffOn (𝓡 3) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) ∞ F.page.symm V := by
    refine F.isSmoothChart_page.contMDiffOn_symm.mono fun y hy => ?_
    obtain ⟨x, hx, -, -, rfl⟩ := hVx hy
    exact F.page.map_source hx
  have hψ : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ ψ V :=
    hΦ.contMDiff.comp_contMDiffOn (contMDiff_snd.comp_contMDiffOn hq)
  have hk' : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℝ) ∞ k' V := by
    refine hk.comp (contMDiff_fst.comp_contMDiffOn hq) fun y hy => ?_
    obtain ⟨x, hx, hxU, -, rfl⟩ := hVx hy
    change (F.page.symm (F.page x)).1 ∈ U
    rwa [F.page.left_inv hx]
  have hkα {y : M} (hy : y ∈ V) (u : EuclideanSpace ℝ (Fin 3)) :
      (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) k' y u) = α₂ y (fun _ => u) - α₁ y (fun _ => u) := by
    obtain ⟨x, hx, hxU, hxt, rfl⟩ := hVx hy
    have h3 := F.isSmoothChart_page.isLocalDiffeomorphAt hx
    obtain ⟨⟨v, s⟩, rfl⟩ := (h3.mfderivToContinuousLinearEquiv (by simp)).surjective u
    have h4 := ((hk'.contMDiffAt (hVo.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (h3.mdifferentiableAt (by simp)).hasMFDerivAt
    have h5 := ((hk.contMDiffAt (hU.mem_nhds hxU)).mdifferentiableAt (by simp)).hasMFDerivAt.comp x
      (hasMFDerivAt_fst (I := 𝓘(ℝ, ℂ)) (I' := 𝓘(ℝ, ℝ)) x)
    have h6 : k' ∘ F.page =ᶠ[𝓝 x] k ∘ Prod.fst := (F.page.open_source.eventually_mem hx).mono
      fun z hz => congrArg (fun z : S × ℝ => k z.1) (F.page.left_inv hz)
    exact (congrArg (fun L : ℂ × ℝ →L[ℝ] ℝ => L (v, s)) (h4.mfderiv.symm.trans
      (h6.mfderiv_eq.trans h5.mfderiv))).trans ((hkf x hx hxU hxt).2 v s).symm
  have hcurl {y : M} (hy : y ∈ V) : curlField G.frame α₁ y = G.field y := by
    funext i
    rw [G.field_apply, curlField, (hd y hy).1]
  have hψP {y : M} (hy : y ∈ V) : ∃ p ∈ Icc 0 P, ∀ i,
      frameDeriv G.frame i ψ y = -(p * curlField G.frame α₁ y i) := by
    obtain ⟨x, hx, hxU, hxt, rfl⟩ := hVx hy
    refine ⟨-deriv Φ x.2, ⟨neg_nonneg.2 hΦa.deriv_nonpos, ?_⟩, fun i => ?_⟩
    · exact (neg_le_abs _).trans (hP x.2 ⟨hxt.1.le, hxt.2.le⟩)
    · obtain ⟨h3, h4, h5, h6⟩ := hG x hx hxU hxt
      have h7 := F.field_eq_frameDeriv hx h3 h6 ((hU.eventually_mem hxU).mono hUF) i
      have h8 := (hΦ.differentiable (by simp) (F.page.symm (F.page x)).2).hasDerivAt.hasFDerivAt
      have h9 := h8.hasMFDerivAt.comp (F.page x) (((contMDiff_snd.comp_contMDiffOn hq).contMDiffAt
        (hVo.mem_nhds hy)).mdifferentiableAt (by simp)).hasMFDerivAt
      rw [F.page.left_inv hx] at h9
      rw [hcurl hy, neg_mul, neg_neg, h5, h7, frameDeriv, frameDeriv, h4]
      refine (congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (F.frame i (F.page x)))
        h9.mfderiv).trans ?_
      exact (smul_eq_mul _ _).trans (mul_comm _ _)
  obtain ⟨h5, C', hC', h6⟩ := h₁.exists_mix G.isFrame h₂ hC hα₁
    (fun y hy => (hd y hy).2.trans (hd y hy).1.symm) (fun y hy => by
      obtain ⟨x, hx, hxU, hxt, rfl⟩ := hVx hy
      rw [hcurl hy, (hG x hx hxU hxt).2.2.1, (hG x hx hxU hxt).2.2.2]) hψ
    (fun y hy => ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩) hP0
    (fun y hy => hψP hy) hk' (fun y hy => by
      obtain ⟨x, hx, hxU, hxt, rfl⟩ := hVx hy
      change |k (F.page.symm (F.page x)).1| ≤ _
      rw [F.page.left_inv hx]
      exact (hkf x hx hxU hxt).1) fun y hy i => hkα hy _
  have h7 {y : M} (hy : y ∈ V) {φ : M → ℝ} (h : (fun y => (1 - ψ y) * k' y) =ᶠ[𝓝 y] φ)
      (u : Fin 1 → EuclideanSpace ℝ (Fin 3)) : differential (𝓡 3) (fun y => (1 - ψ y) * k' y) y u =
        (show ℝ from mfderiv (𝓡 3) 𝓘(ℝ, ℝ) φ y (u 0)) := by
    have h7 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => (1 - ψ y) * k' y) y :=
      (((contMDiffOn_const.sub hψ).mul hk').contMDiffAt (hVo.mem_nhds hy)).mdifferentiableAt
        (by simp)
    refine Eq.trans ?_ ((differential_apply h7 (u 0)).trans ?_)
    · exact congrArg _ (funext fun j => by rw [Subsingleton.elim j 0]; rfl)
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (u 0)) h.mfderiv_eq
  refine ⟨C', hC', _, _, h6, fun y hy => (h5 y hy).trans (hd y hy).1, fun x hx hxU hxt => ?_⟩
  have h8 : ψ (F.page x) = Φ x.2 := congrArg (fun z : S × ℝ => Φ z.2) (F.page.left_inv hx)
  have h9 : Filter.Tendsto (fun y => (F.page.symm y).2) (𝓝 (F.page x)) (𝓝 x.2) := by
    have h9 := (F.page.continuousAt_symm (F.page.map_source hx)).snd
    rwa [ContinuousAt, F.page.left_inv hx] at h9
  refine ⟨fun hlt => ⟨?_, ?_⟩, fun hlt => ⟨?_, ?_⟩⟩
  · rw [h8, hΦ1 hlt.le, one_mul, sub_self, zero_mul, add_zero]
  · refine (add_eq_left (a := α₁ (F.page x))).2 (ContinuousAlternatingMap.ext fun u => ?_)
    refine (h7 (hxV hx hxU hxt) (φ := fun _ => 0)
      ((h9.eventually_lt_const hlt).mono fun y hy => ?_) u).trans ?_
    · change (1 - Φ _) * _ = (0 : ℝ)
      rw [hΦ1 (le_of_lt hy), sub_self, zero_mul]
    · exact congrArg (fun L : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ => L (u 0)) mfderiv_const
  · rw [h8, hΦ0 hlt.le, zero_mul, sub_zero, one_mul, zero_add]
  · refine ContinuousAlternatingMap.ext fun u => ?_
    have h10 := (h7 (hxV hx hxU hxt) (φ := k') ((h9.eventually_const_lt hlt).mono fun y hy => by
      change (1 - Φ _) * _ = k' y
      rw [hΦ0 (le_of_lt hy), sub_zero, one_mul]) u).trans (hkα (hxV hx hxU hxt) (u 0))
    have h11 : (fun _ => u 0) = u := funext fun j => by rw [Subsingleton.elim j 0]
    rw [h11] at h10
    exact (congrArg (α₁ (F.page x) u + ·) h10).trans (add_sub_cancel _ _)

end SeibergWitten.HeegaardPlug
