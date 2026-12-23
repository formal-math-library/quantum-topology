import Canon.Other.Proofs.Lemmas.Knot.Move
import Canon.Other.Proofs.FiniteType.Kontsevich.MorseKnot
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Every knot has a Morse position

For almost all numbers `a` and `b` the height `z + a x + b y` on a knot has only non-degenerate
critical points, by the one-variable case of Sard's theorem; a vertical shear makes this function
the height.
-/

noncomputable section

open scoped ContDiff
open MeasureTheory Set

namespace Canon

namespace MorsePosition

/-- The critical values of a function on a set form a null set. -/
lemma null_image_of_hasDerivAt_zero {g : ℝ → ℝ} {s : Set ℝ} (h : ∀ t ∈ s, HasDerivAt g 0 t) :
    volume (g '' s) = 0 := by
  refine addHaar_image_eq_zero_of_det_fderivWithin_eq_zero volume
    (f' := fun _ => (0 : ℝ →L[ℝ] ℝ)) (fun t ht => ?_) (fun t _ => ?_)
  · have := (h t ht).hasFDerivAt
    simpa using this.hasFDerivWithinAt
  · simp [ContinuousLinearMap.det]

/-- Two generic numbers make `d₂ + a d₀ + b d₁` have only simple zeros, if the three functions
have no common zero. -/
lemma exists_forall_deriv_ne_zero {d₀ d₁ d₂ : ℝ → ℝ} (h₀ : Differentiable ℝ d₀)
    (h₁ : Differentiable ℝ d₁) (h₂ : Differentiable ℝ d₂)
    (hne : ∀ t, d₀ t = 0 → d₁ t = 0 → d₂ t ≠ 0) :
    ∃ a b : ℝ, ∀ t, d₂ t + a * d₀ t + b * d₁ t = 0 →
      deriv d₂ t + a * deriv d₀ t + b * deriv d₁ t ≠ 0 := by
  classical
  -- choose `b`, avoiding the critical values of `-d₂/d₁`
  set g₁ : ℝ → ℝ := fun t => -d₂ t / d₁ t
  set s₁ : Set ℝ := {t | d₁ t ≠ 0 ∧ HasDerivAt g₁ 0 t}
  have hs₁ : volume (g₁ '' s₁) = 0 := null_image_of_hasDerivAt_zero fun t ht => ht.2
  obtain ⟨b, hb⟩ : ∃ b, b ∉ g₁ '' s₁ := by
    by_contra hall
    push_neg at hall
    simp [eq_univ_of_forall hall] at hs₁
  set h : ℝ → ℝ := fun t => d₂ t + b * d₁ t
  have hh : ∀ t, HasDerivAt h (deriv d₂ t + b * deriv d₁ t) t := fun t =>
    (h₂ t).hasDerivAt.add ((h₁ t).hasDerivAt.const_mul b)
  have hb' : ∀ t, d₁ t ≠ 0 → h t = 0 → deriv d₂ t + b * deriv d₁ t ≠ 0 := by
    intro t ht h0 he
    refine hb ⟨t, ⟨ht, ?_⟩, ?_⟩
    · refine (((h₂ t).hasDerivAt.neg).div (h₁ t).hasDerivAt ht).congr_deriv ?_
      have hd : d₂ t = -(b * d₁ t) := by simp only [h] at h0; linarith
      have he' : deriv d₂ t = -(b * deriv d₁ t) := by linarith
      simp only [Pi.neg_apply, hd, he']
      field_simp
      ring
    · have hd : d₂ t = -(b * d₁ t) := by simp only [h] at h0; linarith
      simp only [g₁, hd, neg_neg]
      field_simp
  -- choose `a`
  set g₀ : ℝ → ℝ := fun t => -h t / d₀ t
  set s₀ : Set ℝ := {t | d₀ t ≠ 0 ∧ HasDerivAt g₀ 0 t}
  set Z : Set ℝ := {t | d₀ t = 0 ∧ h t = 0}
  have hZ : Z.Countable := by
    have : DiscreteTopology Z := by
      rw [discreteTopology_subtype_iff]
      intro t ht
      rw [Filter.inf_principal_eq_bot]
      have h1 : d₁ t ≠ 0 := fun h1 => hne t ht.1 h1 (by simpa [h, h1] using ht.2)
      filter_upwards [(hh t).eventually_ne (c := 0) (hb' t h1 ht.2)] with y hy hy'
      exact hy hy'.2
    have : LindelofSpace Z := isLindelof_iff_lindelofSpace.1 (HereditarilyLindelofSpace.isLindelof Z)
    exact countable_coe_iff.1 countable_of_Lindelof_of_discrete
  set T : Set ℝ := g₀ '' s₀ ∪ (fun t => -(deriv d₂ t + b * deriv d₁ t) / deriv d₀ t) '' Z
  have hT : volume T = 0 := measure_union_null
    (null_image_of_hasDerivAt_zero fun t ht => ht.2) ((hZ.image _).measure_zero _)
  obtain ⟨a, ha⟩ : ∃ a, a ∉ T := by
    by_contra hall
    push_neg at hall
    simp [eq_univ_of_forall hall] at hT
  refine ⟨a, b, fun t h0 he => ?_⟩
  by_cases hd0 : d₀ t = 0
  · have ht : t ∈ Z := ⟨hd0, by simp [h, hd0] at h0 ⊢; linarith⟩
    have h1 : d₁ t ≠ 0 := fun h1 => hne t hd0 h1 (by simpa [h, h1] using ht.2)
    rcases eq_or_ne (deriv d₀ t) 0 with he0 | he0
    · exact hb' t h1 ht.2 (by simp [he0] at he; linarith)
    · refine ha (Or.inr ⟨t, ht, ?_⟩)
      field_simp
      linarith
  · refine ha (Or.inl ⟨t, ⟨hd0, ?_⟩, ?_⟩)
    · refine (((hh t).neg).div (h₀ t).hasDerivAt hd0).congr_deriv ?_
      have hd : h t = -(a * d₀ t) := by simp only [h]; linarith
      have he' : deriv d₂ t + b * deriv d₁ t = -(a * deriv d₀ t) := by linarith
      simp only [Pi.neg_apply, hd, he']
      field_simp
      ring
    · have hd : h t = -(a * d₀ t) := by simp only [h]; linarith
      simp only [g₀, hd, neg_neg]
      field_simp

/-- The vertical shear `(x, y, z) ↦ (x, y, z + u (a x + b y))` at time `u`. -/
def shearMap (a b u : ℝ) (p : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, p 2 + u * (a * p 0 + b * p 1)]

/-- The vertical shears as an ambient isotopy. -/
def shear (a b : ℝ) : AmbientIsotopy :=
  AmbientIsotopy.ofFlow (shearMap a b)
    (contDiff_euclidean.2 fun j => by
      fin_cases j <;> simp [Function.uncurry, shearMap] <;> fun_prop)
    (fun x => by ext j; fin_cases j <;> simp [shearMap])
    (fun s t x => by ext j; fin_cases j <;> simp [shearMap]; ring)

end MorsePosition

/-- Every knot is isotopic to a Morse knot. -/
theorem Knot.exists_isMorse (K : Knot) : ∃ L : Knot, K.1.IsIsotopic L.1 ∧ L.1.IsMorse := by
  have : Subsingleton (Fin K.1.numComponents) := by
    rw [show K.1.numComponents = 1 from K.2]; infer_instance
  have hc : ∀ j, ContDiff ℝ ∞ fun s => K.curve s j := fun j =>
    contDiff_euclidean.1 (K.1.smooth _) j
  have hd : ∀ j, Differentiable ℝ (deriv fun s => K.curve s j) := fun j =>
    (contDiff_infty_iff_deriv.1 (hc j)).2.differentiable (by simp)
  have hne : ∀ t, deriv (fun s => K.curve s 0) t = 0 → deriv (fun s => K.curve s 1) t = 0 →
      deriv (fun s => K.curve s 2) t ≠ 0 := by
    intro t e0 e1 e2
    have hK : HasDerivAt K.curve (deriv K.curve t) t :=
      ((K.1.smooth _).differentiable (by simp) t).hasDerivAt
    have hj : ∀ j : Fin 3, (deriv K.curve t) j = deriv (fun s => K.curve s j) t := fun j =>
      ((EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp_hasDerivAt t hK).deriv.symm
    refine K.1.deriv_ne_zero ⟨0, by rw [show K.1.numComponents = 1 from K.2]; exact one_pos⟩ t ?_
    ext j
    fin_cases j
    · simpa [Knot.curve] using (hj 0).trans e0
    · simpa [Knot.curve] using (hj 1).trans e1
    · simpa [Knot.curve] using (hj 2).trans e2
  obtain ⟨a, b, hab⟩ := MorsePosition.exists_forall_deriv_ne_zero (hd 0) (hd 1) (hd 2) hne
  refine ⟨K.move (MorsePosition.shear a b), K.isIsotopic_move _, ?_⟩
  intro i s hs hs'
  have hi : ∀ j : Fin K.1.numComponents, j = ⟨0, by rw [show K.1.numComponents = 1 from K.2]; exact one_pos⟩ :=
    fun j => Subsingleton.elim _ _
  have he : (Kontsevich.height ∘ (K.1.move (MorsePosition.shear a b)).curve i) =
      fun u => K.curve u 2 + a * K.curve u 0 + b * K.curve u 1 := by
    funext u
    change (MorsePosition.shearMap a b 1 (K.1.curve i u)) 2 = _
    rw [hi i]
    simp [MorsePosition.shearMap, Knot.curve, add_assoc]
  have hder : deriv (fun u => K.curve u 2 + a * K.curve u 0 + b * K.curve u 1) =
      fun t => deriv (fun u => K.curve u 2) t + a * deriv (fun u => K.curve u 0) t +
        b * deriv (fun u => K.curve u 1) t := by
    funext t
    exact ((((hc 2).differentiable (by simp) t).hasDerivAt.add
      (((hc 0).differentiable (by simp) t).hasDerivAt.const_mul a)).add
      (((hc 1).differentiable (by simp) t).hasDerivAt.const_mul b)).deriv
  change deriv (Kontsevich.height ∘ (K.1.move (MorsePosition.shear a b)).curve i) s = 0 at hs
  change deriv (deriv (Kontsevich.height ∘ (K.1.move (MorsePosition.shear a b)).curve i)) s = 0 at hs'
  rw [he, hder] at hs hs'
  refine hab s hs ?_
  rw [← hs']
  exact ((((hd 2) s).hasDerivAt.add (((hd 0) s).hasDerivAt.const_mul a)).add
    (((hd 1) s).hasDerivAt.const_mul b)).deriv.symm

end Canon
