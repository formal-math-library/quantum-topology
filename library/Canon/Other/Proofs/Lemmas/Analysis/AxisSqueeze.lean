import Canon.Other.Proofs.Lemmas.Analysis.EmbeddingFamily
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Squeezes of the plane along an axis

An increasing function applied along one axis of the plane, as far as a weight of the other
coordinate allows, gives a family of embeddings of the plane.

## Main results

* `Canon.isEmbeddingFamily_squeezeFst`, `Canon.isEmbeddingFamily_squeezeSnd`
-/

noncomputable section

open Set Real Function
open scoped ContDiff

namespace Canon

/-- The first coordinate moved towards `g`, by the weight `θ` of the second and the time. -/
def squeezeFst (g θ : ℝ → ℝ) (s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (q.1 + smoothTransition s * θ q.2 * (g q.1 - q.1), q.2)

/-- The second coordinate moved towards `g`, by the weight `θ` of the first and the time. -/
def squeezeSnd (g θ : ℝ → ℝ) (s : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (squeezeFst g θ s q.swap).swap

/-- At the final time the first coordinate is moved by the weight alone. -/
lemma squeezeFst_one (g θ : ℝ → ℝ) (q : ℝ × ℝ) :
    squeezeFst g θ 1 q = (q.1 + θ q.2 * (g q.1 - q.1), q.2) := by
  simp [squeezeFst, smoothTransition.one_of_one_le]

/-- At the final time the second coordinate is moved by the weight alone. -/
lemma squeezeSnd_one (g θ : ℝ → ℝ) (q : ℝ × ℝ) :
    squeezeSnd g θ 1 q = (q.1, q.2 + θ q.1 * (g q.2 - q.2)) := by
  simp [squeezeSnd, squeezeFst_one]

variable {g θ : ℝ → ℝ}

/-- Convex combinations of the identity and an increasing function along the first axis form an
embedding family. -/
theorem isEmbeddingFamily_squeezeFst (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ t, θ t ∈ Icc (0 : ℝ) 1) :
    IsEmbeddingFamily (squeezeFst g θ) := by
  have hw : ∀ s t, smoothTransition s * θ t ∈ Icc (0 : ℝ) 1 := fun s t =>
    ⟨mul_nonneg (smoothTransition.nonneg s) (hθ0 t).1,
      mul_le_one₀ (smoothTransition.le_one s) (hθ0 t).1 (hθ0 t).2⟩
  have hder : ∀ w ∈ Icc (0 : ℝ) 1, ∀ x, HasDerivAt (fun u => u + w * (g u - u))
      (1 + w * (deriv g x - 1)) x ∧ 0 < 1 + w * (deriv g x - 1) := fun w hw x => by
    refine ⟨(hasDerivAt_id' x).add (((hg.differentiable (by simp) x).hasDerivAt.sub
      (hasDerivAt_id' x)).const_mul w), ?_⟩
    rcases hw.2.lt_or_eq with h | rfl
    · nlinarith [hd x, hw.1]
    · linarith [hd x]
  have hmono : ∀ w ∈ Icc (0 : ℝ) 1, StrictMono fun u => u + w * (g u - u) := fun w hw =>
    strictMono_of_hasDerivAt_pos (fun x => (hder w hw x).1) fun x => (hder w hw x).2
  refine ⟨?_, fun s p q h => ?_, fun s z => ?_, funext fun q => ?_⟩
  · exact ((contDiff_fst.comp contDiff_snd).add (((smoothTransition.contDiff.comp contDiff_fst).mul
      (hθ.comp (contDiff_snd.comp contDiff_snd))).mul ((hg.comp
        (contDiff_fst.comp contDiff_snd)).sub
        (contDiff_fst.comp contDiff_snd)))).prodMk (contDiff_snd.comp contDiff_snd)
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    simp only [squeezeFst] at h1 h2
    rw [h2] at h1
    exact Prod.ext ((hmono _ (hw s q.2)).injective h1) h2
  · have hsm : ContDiff ℝ ∞ (squeezeFst g θ s) :=
      (contDiff_fst.add (((contDiff_const (c := smoothTransition s)).mul (hθ.comp contDiff_snd)).mul
        ((hg.comp contDiff_fst).sub contDiff_fst))).prodMk contDiff_snd
    set D := fderiv ℝ (squeezeFst g θ s) z
    have hD : HasFDerivAt (squeezeFst g θ s) D z := (hsm.differentiable (by simp) z).hasFDerivAt
    have h2 : ∀ v, (D v).2 = v.2 := fun v => by
      have h := hD.snd
      have h' : HasFDerivAt (fun q : ℝ × ℝ => (squeezeFst g θ s q).2)
          (ContinuousLinearMap.snd ℝ ℝ ℝ) z := hasFDerivAt_snd
      exact congrArg (fun T : ℝ × ℝ →L[ℝ] ℝ => T v) (h.unique h')
    have h1 : (D (1, 0)).1 = 1 + smoothTransition s * θ z.2 * (deriv g z.1 - 1) := by
      have h := hD.fst.comp_hasDerivAt z.1 (f := fun u => (u, z.2))
        ((hasDerivAt_id' z.1).prodMk (hasDerivAt_const z.1 z.2))
      exact h.unique (hder _ (hw s z.2) z.1).1
    refine (injective_iff_map_eq_zero D).2 fun v hv => ?_
    have hv2 : v.2 = 0 := by rw [← h2 v, hv]; rfl
    have hv1 : v = v.1 • ((1, 0) : ℝ × ℝ) := by ext <;> simp [hv2]
    have := congrArg Prod.fst hv
    rw [hv1, map_smul, Prod.smul_fst, h1, smul_eq_mul, Prod.fst_zero, mul_eq_zero] at this
    rw [hv1, this.resolve_right (hder _ (hw s z.2) z.1).2.ne', zero_smul]
  · simp [squeezeFst, smoothTransition.zero_of_nonpos]

/-- Convex combinations of the identity and an increasing function along the second axis form an
embedding family. -/
theorem isEmbeddingFamily_squeezeSnd (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ t, θ t ∈ Icc (0 : ℝ) 1) :
    IsEmbeddingFamily (squeezeSnd g θ) := by
  have h := isEmbeddingFamily_squeezeFst hg hd hθ hθ0
  let e : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) := ContinuousLinearEquiv.prodComm ℝ ℝ ℝ
  refine ⟨e.contDiff.comp (h.smooth.comp (contDiff_fst.prodMk (e.contDiff.comp contDiff_snd))),
    fun s p q hpq => Prod.swap_injective ((h.injective s) (Prod.swap_injective hpq)),
    fun s z => ?_, funext fun q => ?_⟩
  · rw [show squeezeSnd g θ s = e ∘ squeezeFst g θ s ∘ e from rfl,
      fderiv_comp z e.differentiableAt (((h.contDiff_member s).differentiable (by simp) _).comp z
        e.differentiableAt),
      fderiv_comp z ((h.contDiff_member s).differentiable (by simp) _) e.differentiableAt,
      e.fderiv, e.fderiv]
    exact e.injective.comp ((h.injective_fderiv s _).comp e.injective)
  · simp [squeezeSnd, h.zero]

/-- A squeeze along the first axis fixes the points with zero weight and those that `g` fixes. -/
lemma squeezeFst_fix (s : ℝ) {q : ℝ × ℝ} (h : θ q.2 = 0 ∨ g q.1 = q.1) :
    squeezeFst g θ s q = q := by
  rcases h with h | h <;> simp [squeezeFst, h]

/-- A squeeze along the second axis fixes the points with zero weight and those that `g` fixes. -/
lemma squeezeSnd_fix (s : ℝ) {q : ℝ × ℝ} (h : θ q.1 = 0 ∨ g q.2 = q.2) :
    squeezeSnd g θ s q = q := by
  rw [squeezeSnd, squeezeFst_fix s (q := q.swap) h, Prod.swap_swap]

/-- A squeeze along the second axis whose function fixes zero keeps the first axis. -/
lemma squeezeSnd_snd_eq_zero (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hθ : ContDiff ℝ ∞ θ) (hθ0 : ∀ t, θ t ∈ Icc (0 : ℝ) 1) (h0 : g 0 = 0) (s : ℝ) (q : ℝ × ℝ) :
    (squeezeSnd g θ s q).2 = 0 ↔ q.2 = 0 := by
  refine ⟨fun h => ?_, fun h => by rw [squeezeSnd_fix s (Or.inr (by rw [h, h0]))]; exact h⟩
  have e : squeezeSnd g θ s q = squeezeSnd g θ s (q.1, 0) := by
    rw [squeezeSnd_fix s (q := (q.1, 0)) (Or.inr h0)]
    exact Prod.ext rfl h
  rw [(isEmbeddingFamily_squeezeSnd hg hd hθ hθ0).injective s e]

end Canon

end
