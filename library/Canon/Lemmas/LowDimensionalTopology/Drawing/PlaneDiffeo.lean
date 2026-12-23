/-
Orientation preserving diffeomorphisms of the plane are isotopic to the identity.
-/
import Canon.Knot.SmoothAmbient
import Canon.Lemmas.Analysis.Hadamard
import Canon.Lemmas.Diagram.SphereMotion
import Canon.Lemmas.Diagram.PlaneIsotopyInvariants
import Canon.Lemmas.Knot.SmoothAmbientIsotopic
import Mathlib.Analysis.SpecialFunctions.Complex.Log

/-!
# Orientation preserving diffeomorphisms of the plane

A diffeomorphism of the plane whose differential at the origin preserves the orientation is
smoothly isotopic to the identity: shrinking towards the origin joins it, after a translation, to
its differential there, and a linear map `w ↦ a w + b conj w` with `|b| < |a|` is joined to the
identity inside these maps.

## Main results

* `LowDimensionalTopology.smoothAmbientIsotopic_affineMap`: the linear step.
* `LowDimensionalTopology.smoothAmbientIsotopic_comp_of_planeDet_pos`: the isotopy.
-/

open scoped Manifold ContDiff ComplexConjugate
open Diagram Complex

noncomputable section

namespace LowDimensionalTopology

/-- The family `exp (s log a) w + s b (exp (s log a) / a) conj w`, a linear path from the identity
to `w ↦ a w + b conj w`, has its coefficient of `conj w` smaller than that of `w`. -/
private theorem normSq_path_lt {a b : ℂ} (hab : normSq b < normSq a) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    normSq ((s : ℂ) * b * cexp (s * Complex.log a) / a) < normSq (cexp (s * Complex.log a)) := by
  have ha : 0 < normSq a := lt_of_le_of_lt (normSq_nonneg b) hab
  have he : 0 < normSq (cexp (s * Complex.log a)) := normSq_pos.2 (Complex.exp_ne_zero _)
  have h1 : normSq (s : ℂ) * normSq b < normSq a := by
    rw [normSq_ofReal]
    have hb := normSq_nonneg b
    have hss : s * s ≤ 1 := by nlinarith
    nlinarith
  rw [normSq_div, normSq_mul, normSq_mul, div_lt_iff₀ ha]
  nlinarith

/-- **Linear maps of positive determinant are isotopic to the identity.**  A map of the plane
given in the complex coordinate by `w ↦ a w + b conj w` with `|b| < |a|` carries every map to a
smoothly ambient isotopic one. -/
theorem smoothAmbientIsotopic_affineMap {X : Type*} (f : X → EuclideanSpace ℝ (Fin 2)) {a b : ℂ}
    (hab : normSq b < normSq a) :
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f fun x =>
      complexPlane (a * complexPlane.symm (f x) + b * conj (complexPlane.symm (f x))) := by
  have ha : a ≠ 0 := fun h => absurd hab (by simp [h, normSq_nonneg])
  let σ : ℝ → ℝ := Real.smoothTransition
  let A : ℝ → ℂ := fun s => cexp ((σ s : ℂ) * Complex.log a)
  let B : ℝ → ℂ := fun s => (σ s : ℂ) * b * cexp ((σ s : ℂ) * Complex.log a) / a
  have hA : ContDiff ℝ ∞ A :=
    ((ofRealCLM.contDiff.comp Real.smoothTransition.contDiff).mul contDiff_const).cexp
  have hB : ContDiff ℝ ∞ B :=
    (((ofRealCLM.contDiff.comp Real.smoothTransition.contDiff).mul contDiff_const).mul
      hA).div_const _
  have hlt : ∀ s, normSq (B s) < normSq (A s) := fun s =>
    normSq_path_lt hab (Real.smoothTransition.nonneg s) (Real.smoothTransition.le_one s)
  have hne : ∀ s, ((normSq (A s) - normSq (B s) : ℝ) : ℂ) ≠ 0 := fun s =>
    Complex.ofReal_ne_zero.2 (sub_pos.2 (hlt s)).ne'
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s v =>
    complexPlane (A s * complexPlane.symm v + B s * conj (complexPlane.symm v))
  let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun s v =>
    complexPlane ((conj (A s) * complexPlane.symm v - B s * conj (complexPlane.symm v)) /
      ((normSq (A s) - normSq (B s) : ℝ) : ℂ))
  have hGF : ∀ s v, G s (F s v) = v := fun s v => by
    simp only [F, G, LinearIsometryEquiv.symm_apply_apply]
    conv_rhs => rw [← complexPlane.apply_symm_apply v]
    congr 1
    rw [div_eq_iff (hne s)]
    push_cast
    rw [← mul_conj (A s), ← mul_conj (B s)]
    simp only [map_add, map_mul, conj_conj]
    ring
  have hFG : ∀ s v, F s (G s v) = v := fun s v => by
    simp only [F, G, LinearIsometryEquiv.symm_apply_apply]
    conv_rhs => rw [← complexPlane.apply_symm_apply v]
    congr 1
    simp only [map_div₀, map_sub, map_mul, conj_conj, conj_ofReal]
    rw [← mul_div_assoc, ← mul_div_assoc, ← add_div, div_eq_iff (hne s)]
    push_cast
    rw [← mul_conj (A s), ← mul_conj (B s)]
    ring
  have hc : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => complexPlane.symm v :=
    complexPlane.symm.contDiff
  have hcc : ContDiff ℝ ∞ fun v : EuclideanSpace ℝ (Fin 2) => conj (complexPlane.symm v) :=
    conjCLE.contDiff.comp hc
  have hF : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => F p.1 p.2 :=
    complexPlane.contDiff.comp (((hA.comp contDiff_fst).mul (hc.comp contDiff_snd)).add
      ((hB.comp contDiff_fst).mul (hcc.comp contDiff_snd)))
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) := fun s =>
    { toEquiv := ⟨F s, G s, hGF s, hFG s⟩
      contMDiff_toFun := (hF.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := by
        refine (complexPlane.contDiff.comp (ContDiff.div_const ?_ _)).contMDiff
        exact ((conjCLE.contDiff.comp contDiff_const).mul hc).sub (contDiff_const.mul hcc) }
  have h0 : ∀ v, F 0 v = v := fun v => by
    simp [F, A, B, σ, Real.smoothTransition.zero]
  refine Knot.SmoothAmbientIsotopic.of_family Ψ
    (contMDiff_line_prod_of_contDiff hF) (Diffeomorph.ext h0) (funext fun x => ?_)
  show F 1 (f x) = _
  simp only [F, A, B, σ, Real.smoothTransition.one, ofReal_one, one_mul, Complex.exp_log ha,
    mul_div_cancel_right₀ _ ha]

/-- The rescaled maps `x ↦ t⁻¹ g (t x)` of two inverse maps fixing the origin, with the
differentials at the origin at `t = 0`, are inverse to each other. -/
private theorem meanFDeriv_smul_leftInverse {g h : EuclideanSpace ℝ (Fin 2) →
    EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g) (hh : ContDiff ℝ ∞ h) (hg0 : g 0 = 0)
    (hh0 : h 0 = 0) (hhg : ∀ x, h (g x) = x) (t : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Hadamard.meanFDeriv h (t • Hadamard.meanFDeriv g (t • x) x)
      (Hadamard.meanFDeriv g (t • x) x) = x := by
  by_cases ht : t = 0
  · subst ht
    simp only [zero_smul, Hadamard.meanFDeriv_zero]
    have hcomp : fderiv ℝ (h ∘ g) 0 = (fderiv ℝ h (g 0)).comp (fderiv ℝ g 0) :=
      fderiv_comp 0 ((hh.differentiable (by simp)) _) ((hg.differentiable (by simp)) _)
    rw [show h ∘ g = id from funext hhg, fderiv_id, hg0] at hcomp
    exact (congrArg (fun T : _ →L[ℝ] _ => T x) hcomp).symm
  · rw [Hadamard.meanFDeriv_smul_apply hg hg0 ht, Hadamard.meanFDeriv_smul_apply hh hh0 ht,
      smul_smul, mul_inv_cancel₀ ht, one_smul, hhg, smul_smul, inv_mul_cancel₀ ht, one_smul]

/-- A diffeomorphism of the plane fixing the origin carries every map to one that is isotopic to
the image under its differential at the origin. -/
private theorem smoothAmbientIsotopic_shrink {X : Type*} (f : X → EuclideanSpace ℝ (Fin 2))
    {g h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hg0 : g 0 = 0) (hgh : ∀ x, g (h x) = x) (hhg : ∀ x, h (g x) = x) :
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (fun x => fderiv ℝ g 0 (f x))
      fun x => g (f x) := by
  have hh0 : h 0 = 0 := by rw [← hg0, hhg]; exact hg0.symm
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x =>
    Hadamard.meanFDeriv g (t • x) x
  let G : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun t x =>
    Hadamard.meanFDeriv h (t • x) x
  have hF := Hadamard.contDiff_meanFDeriv_smul_apply hg
  have hG := Hadamard.contDiff_meanFDeriv_smul_apply hh
  let Φ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) := fun t =>
    { toEquiv := ⟨F t, G t, meanFDeriv_smul_leftInverse hg hh hg0 hh0 hhg t,
        meanFDeriv_smul_leftInverse hh hg hh0 hg0 hgh t⟩
      contMDiff_toFun := (hF.comp (contDiff_const.prodMk contDiff_id)).contMDiff
      contMDiff_invFun := (hG.comp (contDiff_const.prodMk contDiff_id)).contMDiff }
  let Ψ : ℝ → EuclideanSpace ℝ (Fin 2) ≃ₘ⟮𝓘(ℝ, EuclideanSpace ℝ (Fin 2)),
      𝓘(ℝ, EuclideanSpace ℝ (Fin 2))⟯ EuclideanSpace ℝ (Fin 2) := fun t => (Φ 0).symm.trans (Φ t)
  refine Knot.SmoothAmbientIsotopic.of_family Ψ (contMDiff_line_prod_of_contDiff ?_) ?_
    (funext fun x => ?_)
  · have hG0 : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => G 0 p.2 :=
      hG.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => ((0 : ℝ), p.2))
        (contDiff_const.prodMk contDiff_snd)
    have hΨ : ContDiff ℝ ∞ fun p : ℝ × EuclideanSpace ℝ (Fin 2) => F p.1 (G 0 p.2) :=
      hF.comp (f := fun p : ℝ × EuclideanSpace ℝ (Fin 2) => (p.1, G 0 p.2))
        (contDiff_fst.prodMk hG0)
    exact hΨ
  · ext x
    simp [Ψ]
  · show F 1 (G 0 (fderiv ℝ g 0 (f x))) = g (f x)
    have e1 : F 0 (f x) = fderiv ℝ g 0 (f x) := by
      simp [F, Hadamard.meanFDeriv_zero]
    have e2 : G 0 (fderiv ℝ g 0 (f x)) = f x := by
      rw [← e1]
      exact meanFDeriv_smul_leftInverse hg hh hg0 hh0 hhg 0 (f x)
    rw [e2]
    simp [F, Hadamard.meanFDeriv_apply hg, hg0]

/-- **An orientation preserving diffeomorphism of the plane is isotopic to the identity.**  If
`g` and `h` are smooth and inverse to each other and the differential of `g` at the origin has
positive determinant, then every map into the plane is smoothly ambient isotopic to its composite
with `g`. -/
theorem smoothAmbientIsotopic_comp_of_planeDet_pos {X : Type*}
    (f : X → EuclideanSpace ℝ (Fin 2))
    {g h : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} (hg : ContDiff ℝ ∞ g)
    (hh : ContDiff ℝ ∞ h) (hgh : ∀ x, g (h x) = x) (hhg : ∀ x, h (g x) = x)
    (hpos : 0 < planeDet (fderiv ℝ g 0 (EuclideanSpace.single 0 1))
      (fderiv ℝ g 0 (EuclideanSpace.single 1 1))) :
    Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f fun x => g (f x) := by
  let g₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => g x - g 0
  let h₀ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := fun x => h (x + g 0)
  have hd : fderiv ℝ g₀ 0 = fderiv ℝ g 0 := fderiv_sub_const _
  set u : ℂ := complexPlane.symm (fderiv ℝ g 0 (EuclideanSpace.single 0 1)) with hu
  set v : ℂ := complexPlane.symm (fderiv ℝ g 0 (EuclideanSpace.single 1 1)) with hv
  have hlin : ∀ x, complexPlane ((u - I * v) / 2 * complexPlane.symm x +
      (u + I * v) / 2 * conj (complexPlane.symm x)) = fderiv ℝ g 0 x := by
    intro x
    have hx : x = x 0 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        x 1 • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
      ext i
      fin_cases i <;> simp
    obtain ⟨h0, h1⟩ := complexPlane_symm_apply x
    have e : (u - I * v) / 2 * complexPlane.symm x +
        (u + I * v) / 2 * conj (complexPlane.symm x) = x 0 • u + x 1 • v := by
      apply Complex.ext <;> simp [h0, h1] <;> ring
    rw [e, map_add, map_smul, map_smul, hu, hv, LinearIsometryEquiv.apply_symm_apply,
      LinearIsometryEquiv.apply_symm_apply, ← map_smul, ← map_smul, ← map_add, ← hx]
  have hlt : normSq ((u + I * v) / 2) < normSq ((u - I * v) / 2) := by
    obtain ⟨u0, u1⟩ := complexPlane_symm_apply (fderiv ℝ g 0 (EuclideanSpace.single 0 1))
    obtain ⟨v0, v1⟩ := complexPlane_symm_apply (fderiv ℝ g 0 (EuclideanSpace.single 1 1))
    rw [← hu] at u0 u1
    rw [← hv] at v0 v1
    simp only [planeDet, ← u0, ← u1, ← v0, ← v1] at hpos
    simp [normSq_apply]
    nlinarith
  have h1 : Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) f
      fun x => fderiv ℝ g 0 (f x) := by
    have := smoothAmbientIsotopic_affineMap f hlt
    simpa only [hlin] using this
  have h2 : Knot.SmoothAmbientIsotopic 𝓘(ℝ, EuclideanSpace ℝ (Fin 2))
      (fun x => fderiv ℝ g 0 (f x)) fun x => g₀ (f x) := by
    rw [← hd]
    exact smoothAmbientIsotopic_shrink f (hg.sub contDiff_const)
      (hh.comp (contDiff_id.add contDiff_const) : ContDiff ℝ ∞ h₀) (sub_self _)
      (fun x => by simp [g₀, hgh]) (fun x => by simp [g₀, hhg])
  have h3 := smoothAmbientIsotopic_add_const (fun x => g₀ (f x)) (g 0)
  simp only [g₀, sub_add_cancel] at h3
  exact (h1.trans h2).trans h3

end LowDimensionalTopology
