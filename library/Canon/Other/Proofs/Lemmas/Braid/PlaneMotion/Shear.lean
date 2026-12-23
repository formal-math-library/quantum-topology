import Canon.Other.Proofs.Lemmas.Braid.PlaneMotion.Basic
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.Displacement
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

/-!
# Shears and products of motions of the line

The plane is sheared along either axis, by any smooth function of the other coordinate, and moved
to a product of two increasing bijections of the line by interpolating linearly in each
coordinate.

## Main definitions

* `Canon.PlaneMotion.shearIm`, `Canon.PlaneMotion.shearRe`

## Main results

* `Canon.PlaneMotion.exists_product`
-/

noncomputable section

open Set Function
open scoped ContDiff
open Real (smoothTransition)

namespace Canon.PlaneMotion

/-- The motion that shears the plane along the second axis. -/
def shearIm (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : PlaneMotion where
  toFun z v := v + ((smoothTransition z * φ v.re : ℝ) : ℂ) * Complex.I
  invFun z v := v - ((smoothTransition z * φ v.re : ℝ) : ℂ) * Complex.I
  contDiff_toFun := contDiff_snd.add ((Complex.ofRealCLM.contDiff.comp
    ((smoothTransition.contDiff.comp contDiff_fst).mul
      (hφ.comp (Complex.reCLM.contDiff.comp contDiff_snd)))).mul contDiff_const)
  contDiff_invFun := contDiff_snd.sub ((Complex.ofRealCLM.contDiff.comp
    ((smoothTransition.contDiff.comp contDiff_fst).mul
      (hφ.comp (Complex.reCLM.contDiff.comp contDiff_snd)))).mul contDiff_const)
  left_inv z v := by simp
  right_inv z v := by simp
  before z hz v := by simp [smoothTransition.zero_of_nonpos hz]
  after z hz v := by rw [smoothTransition.one_of_one_le hz, smoothTransition.one]

/-- The motion that shears the plane along the first axis. -/
def shearRe (φ : ℝ → ℝ) (hφ : ContDiff ℝ ∞ φ) : PlaneMotion where
  toFun z v := v + ((smoothTransition z * φ v.im : ℝ) : ℂ)
  invFun z v := v - ((smoothTransition z * φ v.im : ℝ) : ℂ)
  contDiff_toFun := contDiff_snd.add (Complex.ofRealCLM.contDiff.comp
    ((smoothTransition.contDiff.comp contDiff_fst).mul
      (hφ.comp (Complex.imCLM.contDiff.comp contDiff_snd))))
  contDiff_invFun := contDiff_snd.sub (Complex.ofRealCLM.contDiff.comp
    ((smoothTransition.contDiff.comp contDiff_fst).mul
      (hφ.comp (Complex.imCLM.contDiff.comp contDiff_snd))))
  left_inv z v := by simp
  right_inv z v := by simp
  before z hz v := by simp [smoothTransition.zero_of_nonpos hz]
  after z hz v := by rw [smoothTransition.one_of_one_le hz, smoothTransition.one]

variable {φ : ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (z : ℝ) {v : ℂ}

lemma shearIm_toFun_mk (t x y : ℝ) :
    (shearIm φ hφ).toFun t ⟨x, y⟩ = ⟨x, y + smoothTransition t * φ x⟩ := by
  apply Complex.ext <;> simp [shearIm]

lemma shearRe_toFun_mk (t x y : ℝ) :
    (shearRe φ hφ).toFun t ⟨x, y⟩ = ⟨x + smoothTransition t * φ y, y⟩ := by
  apply Complex.ext <;> simp [shearRe]

lemma shearIm_toFun_one (v : ℂ) : (shearIm φ hφ).toFun 1 v = ⟨v.re, v.im + φ v.re⟩ := by
  apply Complex.ext <;> simp [shearIm]

lemma shearRe_toFun_one (v : ℂ) : (shearRe φ hφ).toFun 1 v = ⟨v.re + φ v.im, v.im⟩ := by
  apply Complex.ext <;> simp [shearRe]

lemma shearIm_toFun_of_eq_zero (h : φ v.re = 0) : (shearIm φ hφ).toFun z v = v := by
  simp [shearIm, h]

lemma shearRe_toFun_of_eq_zero (h : φ v.im = 0) : (shearRe φ hφ).toFun z v = v := by
  simp [shearRe, h]

/-- An increasing bijection of the line, reached linearly from the identity, with the inverses. -/
private theorem exists_line {g : ℝ → ℝ} (hg : ContDiff ℝ ∞ g) (hd : ∀ t, 0 < deriv g t)
    (hs : Surjective g) :
    ∃ ψ : ℝ → ℝ → ℝ, ContDiff ℝ ∞ (fun p : ℝ × ℝ => ψ p.1 p.2) ∧
      (∀ z t, ψ z ((1 - smoothTransition z) * t + smoothTransition z * g t) = t) ∧
      ∀ z y, (1 - smoothTransition z) * ψ z y + smoothTransition z * g (ψ z y) = y := by
  set φ : ℝ → ℝ → ℝ := fun z t => (1 - smoothTransition z) * t + smoothTransition z * g t with hφ
  have hσ := fun z => (smoothTransition.nonneg z : 0 ≤ smoothTransition z)
  have hσ' := fun z => (smoothTransition.le_one z : smoothTransition z ≤ 1)
  have hder : ∀ z t, HasDerivAt (φ z)
      ((1 - smoothTransition z) * 1 + smoothTransition z * deriv g t) t := fun z t =>
    ((hasDerivAt_id t).const_mul _).add (((hg.differentiable (by simp)) t).hasDerivAt.const_mul _)
  have hpos : ∀ z t, 0 < (1 - smoothTransition z) * 1 + smoothTransition z * deriv g t :=
    fun z t => by
      rcases (hσ z).lt_or_eq with h | h
      · nlinarith [hd t, hσ' z]
      · rw [← h]; simp
  have hmono : ∀ z, StrictMono (φ z) := fun z =>
    strictMono_of_hasDerivAt_pos (hder z) (hpos z)
  have hgm : StrictMono g := strictMono_of_deriv_pos hd
  have hsurj : ∀ z, Surjective (φ z) := fun z y => by
    obtain ⟨a, rfl⟩ := hs y
    have hm : φ z (min a (g a)) ≤ g a ∧ g a ≤ φ z (max a (g a)) := by
      constructor
      · have h1 := hgm.monotone (min_le_left a (g a))
        have h2 := min_le_right a (g a)
        nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (hσ' z)),
          mul_le_mul_of_nonneg_left h1 (hσ z)]
      · have h1 := hgm.monotone (le_max_left a (g a))
        have h2 := le_max_right a (g a)
        nlinarith [mul_le_mul_of_nonneg_left h2 (sub_nonneg.2 (hσ' z)),
          mul_le_mul_of_nonneg_left h1 (hσ z)]
    obtain ⟨t, -, ht⟩ := intermediate_value_Icc min_le_max
      (continuous_iff_continuousAt.2 fun t => (hder z t).continuousAt).continuousOn hm
    exact ⟨t, ht⟩
  have hsm : ContDiff ℝ ∞ fun p : ℝ × ℝ => φ p.1 p.2 :=
    ((contDiff_const.sub (smoothTransition.contDiff.comp contDiff_fst)).mul contDiff_snd).add
      ((smoothTransition.contDiff.comp contDiff_fst).mul (hg.comp contDiff_snd))
  obtain ⟨ψ, hψ, hl, hr⟩ := exists_inverse_family hsm
    (fun z => ⟨(hmono z).injective, hsurj z⟩) fun z t => by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      rw [(hder z t).hasFDerivAt.fderiv] at hv
      have := hpos z t
      rcases mul_eq_zero.1 (by simpa using hv : v * _ = 0) with h | h
      · exact h
      · linarith
  exact ⟨ψ, hψ, hl, hr⟩

/-- A motion to the product of two increasing bijections of the line: in each coordinate the
points that the bijection fixes stay put. -/
theorem exists_product {g₀ g₁ : ℝ → ℝ} (h₀ : ContDiff ℝ ∞ g₀) (h₁ : ContDiff ℝ ∞ g₁)
    (d₀ : ∀ t, 0 < deriv g₀ t) (d₁ : ∀ t, 0 < deriv g₁ t) (s₀ : Surjective g₀)
    (s₁ : Surjective g₁) :
    ∃ G : PlaneMotion, (∀ v, G.toFun 1 v = ⟨g₀ v.re, g₁ v.im⟩) ∧
      ∀ z v, g₀ v.re = v.re → g₁ v.im = v.im → G.toFun z v = v := by
  obtain ⟨ψ₀, c₀, l₀, r₀⟩ := exists_line h₀ d₀ s₀
  obtain ⟨ψ₁, c₁, l₁, r₁⟩ := exists_line h₁ d₁ s₁
  have mk : ∀ {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] {a b : X → ℝ},
      ContDiff ℝ ∞ a → ContDiff ℝ ∞ b → ContDiff ℝ ∞ fun x => (⟨a x, b x⟩ : ℂ) :=
    fun ha hb => Complex.equivRealProdCLM.symm.contDiff.comp (ha.prodMk hb)
  have hσ : ContDiff ℝ ∞ fun p : ℝ × ℂ => smoothTransition p.1 :=
    smoothTransition.contDiff.comp contDiff_fst
  have hre : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.re := Complex.reCLM.contDiff.comp contDiff_snd
  have him : ContDiff ℝ ∞ fun p : ℝ × ℂ => p.2.im := Complex.imCLM.contDiff.comp contDiff_snd
  refine ⟨⟨fun z v => ⟨(1 - smoothTransition z) * v.re + smoothTransition z * g₀ v.re,
      (1 - smoothTransition z) * v.im + smoothTransition z * g₁ v.im⟩,
    fun z v => ⟨ψ₀ z v.re, ψ₁ z v.im⟩,
    mk (((contDiff_const.sub hσ).mul hre).add (hσ.mul (h₀.comp hre)))
      (((contDiff_const.sub hσ).mul him).add (hσ.mul (h₁.comp him))),
    mk (c₀.comp (contDiff_fst.prodMk hre)) (c₁.comp (contDiff_fst.prodMk him)),
    fun z v => by simp [l₀, l₁], fun z v => by simp [r₀, r₁],
    fun z hz v => by simp [smoothTransition.zero_of_nonpos hz],
    fun z hz v => by simp [smoothTransition.one_of_one_le hz]⟩, fun v => by simp,
    fun z v e₀ e₁ => ?_⟩
  apply Complex.ext <;> simp [e₀, e₁] <;> ring

end Canon.PlaneMotion
