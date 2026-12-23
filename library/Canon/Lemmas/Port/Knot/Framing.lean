import Canon.Lemmas.Port.Notions.Knot.Framed.Framing
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Operations on framings

Deformation of framings is an equivalence; diffeomorphisms and changes of parameter carry framings
to framings.
-/

noncomputable section

open scoped ContDiff

namespace Port

variable {γ u v w : ℝ → EuclideanSpace ℝ (Fin 3)}

lemma IsFraming.homotopic_refl (h : IsFraming γ v) : AreFramingsHomotopic γ v v :=
  ⟨fun _ => v, h.smooth.comp contDiff_snd, fun _ => h, rfl, rfl⟩

lemma AreFramingsHomotopic.symm (h : AreFramingsHomotopic γ v w) :
    AreFramingsHomotopic γ w v := by
  obtain ⟨F, hF, hfr, h0, h1⟩ := h
  exact ⟨fun t => F (1 - t), hF.comp ((contDiff_const (c := (1 : ℝ)).sub contDiff_fst).prodMk contDiff_snd),
    fun t => hfr _, by simpa using h1, by simpa using h0⟩

lemma AreFramingsHomotopic.trans (h₁ : AreFramingsHomotopic γ u v)
    (h₂ : AreFramingsHomotopic γ v w) : AreFramingsHomotopic γ u w := by
  obtain ⟨F, hF, hfr, hF0, hF1⟩ := h₁
  obtain ⟨G, hG, hgr, hG0, hG1⟩ := h₂
  set σ := Real.smoothTransition
  have hσ : ContDiff ℝ ∞ σ := Real.smoothTransition.contDiff
  refine ⟨fun a t => F (σ (2 * a)) t + G (σ (2 * a - 1)) t - v t, ?_, fun a => ?_, ?_, ?_⟩
  · refine ((hF.comp ((hσ.comp (contDiff_fst.const_smul (2 : ℝ))).prodMk contDiff_snd)).add
      (hG.comp ((hσ.comp ((contDiff_fst.const_smul (2 : ℝ)).sub contDiff_const)).prodMk
        contDiff_snd))).sub ?_
    exact ((hF1 ▸ hfr 1).smooth).comp contDiff_snd
  · rcases le_total (2 * a) 1 with ha | ha
    · have : (fun t => F (σ (2 * a)) t + G (σ (2 * a - 1)) t - v t) = F (σ (2 * a)) := by
        funext t
        rw [show σ (2 * a - 1) = 0 from Real.smoothTransition.zero_of_nonpos (by linarith), hG0]
        simp
      simp only [this]; exact hfr _
    · have : (fun t => F (σ (2 * a)) t + G (σ (2 * a - 1)) t - v t) = G (σ (2 * a - 1)) := by
        funext t
        rw [show σ (2 * a) = 1 from Real.smoothTransition.one_of_one_le ha, hF1]
        simp
      simp only [this]; exact hgr _
  · funext t
    simp [σ, Real.smoothTransition.zero_of_nonpos, hG0, hF0]
  · funext t
    simp [σ, show (2 : ℝ) - 1 = 1 by norm_num, Real.smoothTransition.one_of_one_le, hF1, hG1]

/-- Diffeomorphisms of space carry framings to framings. -/
lemma IsFraming.map {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgf : ∀ x, g (f x) = x)
    (hγ : ContDiff ℝ ∞ γ) (hγp : Function.Periodic γ 1) (h : IsFraming γ v) :
    IsFraming (fun t => f (γ t)) (fun t => fderiv ℝ f (γ t) (v t)) where
  smooth := ((hf.fderiv_right (by norm_num)).comp hγ).clm_apply h.smooth
  periodic t := by simp [hγp t, h.periodic t]
  ne_smul_deriv t c hc := by
    have hd : deriv (fun t => f (γ t)) t = fderiv ℝ f (γ t) (deriv γ t) :=
      ((hf.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt t
        (hγ.differentiable (by simp) t).hasDerivAt).deriv
    have hid : ∀ x, fderiv ℝ g (f (γ t)) (fderiv ℝ f (γ t) x) = x := fun x => by
      have h1 := (hg.differentiable (by simp) (f (γ t))).hasFDerivAt.comp (γ t)
        (hf.differentiable (by simp) (γ t)).hasFDerivAt
      rw [show g ∘ f = id from funext hgf] at h1
      exact DFunLike.congr_fun (h1.unique (hasFDerivAt_id _)) x
    refine h.ne_smul_deriv t c ?_
    rw [← hid (v t), show fderiv ℝ f (γ t) (v t) = c • deriv (fun t => f (γ t)) t from hc, hd,
      ← map_smul, hid]

/-- Diffeomorphisms of space carry deformations of framings to deformations. -/
lemma AreFramingsHomotopic.map {f g : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    (hf : ContDiff ℝ ∞ f) (hg : ContDiff ℝ ∞ g) (hgf : ∀ x, g (f x) = x)
    (hγ : ContDiff ℝ ∞ γ) (hγp : Function.Periodic γ 1) (h : AreFramingsHomotopic γ v w) :
    AreFramingsHomotopic (fun t => f (γ t)) (fun t => fderiv ℝ f (γ t) (v t))
      (fun t => fderiv ℝ f (γ t) (w t)) := by
  obtain ⟨F, hF, hfr, h0, h1⟩ := h
  exact ⟨fun a t => fderiv ℝ f (γ t) (F a t),
    (((hf.fderiv_right (by norm_num)).comp hγ).comp contDiff_snd).clm_apply hF,
    fun a => (hfr a).map hf hg hgf hγ hγp, by simp [h0], by simp [h1]⟩

/-- A change of parameter of the circle, in either direction, carries framings to framings. -/
lemma IsFraming.comp {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hp : ∀ t, ∃ k : ℤ, h (t + 1) = h t + k) (hγ : ContDiff ℝ ∞ γ) (hv : IsFraming γ v) :
    IsFraming (fun t => γ (h t)) (fun t => v (h t)) where
  smooth := hv.smooth.comp hh
  periodic t := by
    obtain ⟨k, hk⟩ := hp t
    show v (h (t + 1)) = v (h t)
    rw [hk]
    simpa using hv.periodic.int_mul k (h t)
  ne_smul_deriv t c hc := hv.ne_smul_deriv (h t) (c * deriv h t) <| by
    rw [show v (h t) = c • deriv (fun t => γ (h t)) t from hc, mul_smul]
    exact congrArg _ ((hγ.differentiable (by simp) _).hasDerivAt.scomp t
      (hh.differentiable (by simp) t).hasDerivAt).deriv

/-- A change of parameter carries deformations of framings to deformations. -/
lemma AreFramingsHomotopic.comp {h : ℝ → ℝ} (hh : ContDiff ℝ ∞ h)
    (hp : ∀ t, ∃ k : ℤ, h (t + 1) = h t + k) (hγ : ContDiff ℝ ∞ γ)
    (hv : AreFramingsHomotopic γ v w) :
    AreFramingsHomotopic (fun t => γ (h t)) (fun t => v (h t)) (fun t => w (h t)) := by
  obtain ⟨F, hF, hfr, h0, h1⟩ := hv
  exact ⟨fun a t => F a (h t), hF.comp (contDiff_fst.prodMk (hh.comp contDiff_snd)),
    fun a => (hfr a).comp hh hp hγ, by simp [h0], by simp [h1]⟩

end Port
