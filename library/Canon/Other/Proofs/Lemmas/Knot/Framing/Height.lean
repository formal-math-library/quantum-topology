import Canon.Other.Proofs.Lemmas.Knot.Isotopy.FramedExtension
import Canon.Other.Proofs.Lemmas.Knot.FramingHomotopy
import Canon.Other.Proofs.Lemmas.Knot.Framing.Shadow
import Canon.Other.Proofs.Lemmas.Knot.SkeinRealisation.HeightIsotopy

/-!
# Framed links under changes of height

A link in general position framed by a turned blackboard field may have its heights moved, keeping
the order at each crossing, with the same turned field.

## Main results

* `SpatialFramedLink.isIsotopic_withHeight_turned`.
-/

noncomputable section

open scoped ContDiff
open Set Function

namespace Canon

/-- The turned blackboard field depends on the shadow of the velocity only. -/
theorem turnedField_congr {γ δ : ℝ → EuclideanSpace ℝ (Fin 3)} (θ : ℝ → ℝ)
    (h : ∀ t, deriv γ t 0 = deriv δ t 0 ∧ deriv γ t 1 = deriv δ t 1) :
    turnedField γ θ = turnedField δ θ := by
  funext t
  simp [turnedField, normalField, blackboardField, (h t).1, (h t).2]

/-- Links with the same shadow have velocities with the same shadow. -/
theorem deriv_curve_withHeight {L : Link} {hg : L.IsGeneric} {f : Fin L.numComponents → ℝ → ℝ}
    {hf : ∀ i, ContDiff ℝ ∞ (f i)} {hp : ∀ i, Periodic (f i) 1}
    {hsep : L.SeparatesDoublePoints f} (i : Fin L.numComponents) (t : ℝ) :
    deriv ((L.withHeight hg f hf hp hsep).curve i) t 0 = deriv (L.curve i) t 0 ∧
      deriv ((L.withHeight hg f hf hp hsep).curve i) t 1 = deriv (L.curve i) t 1 := by
  have h1 := (L.withHeight hg f hf hp hsep).deriv_shadow i t
  rw [Link.shadow_withHeight] at h1
  have h := h1.symm.trans (L.deriv_shadow i t)
  exact ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩

namespace SpatialFramedLink

/-- New heights keeping the order at the crossings give an isotopic framed link with the same
turned blackboard framing. -/
theorem isIsotopic_withHeight_turned (G : SpatialFramedLink) (hg : G.toLink.IsGeneric)
    {f : Fin G.numComponents → ℝ → ℝ} (hf : ∀ i, ContDiff ℝ ∞ (f i))
    (hp : ∀ i, Periodic (f i) 1)
    (hord : ∀ i k s t, G.toLink.shadow i s = G.toLink.shadow k t →
      G.curve i s 2 < G.curve k t 2 → f i s < f k t)
    {θ : Fin G.numComponents → ℝ → ℝ} (hθ : ∀ i, ContDiff ℝ ∞ (θ i)) {n : Fin G.numComponents → ℤ}
    (hθn : ∀ i t, θ i (t + 1) = θ i t + n i * (2 * Real.pi))
    (hfr : ∀ i, AreFramingsHomotopic (G.curve i) (G.framing i) (turnedField (G.curve i) (θ i)))
    (G' : SpatialFramedLink) (e : Fin G.numComponents ≃ Fin G'.numComponents)
    (hc : ∀ i t, G'.curve (e i) t = !₂[G.curve i t 0, G.curve i t 1, f i t])
    (hw : ∀ i, G'.framing (e i) = turnedField (G'.curve (e i)) (θ i)) : G.IsIsotopic G' := by
  have hsh : ∀ i, IsShadowImmersed (G.curve i) := Link.isShadowImmersed hg.immersed
  let G₀ : SpatialFramedLink :=
    { toLink := G.toLink
      framing := fun i => turnedField (G.toLink.curve i) (θ i)
      isFraming := fun i => (hsh i).isFraming_turnedField (hθ i) (hθn i) }
  have h₀ : G.IsIsotopic G₀ :=
    ⟨Equiv.refl _, .refl, fun _ => .id, fun _ _ => rfl, fun i => by
      simpa [AmbientIsotopy.refl, CircleReparam.id] using hfr i⟩
  set σ := Real.smoothTransition
  set F : ℝ → Fin G.toLink.numComponents → ℝ → ℝ := fun u i t =>
    (1 - σ u) * G.toLink.curve i t 2 + σ u * f i t with hF
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  have hsep : ∀ u, G.toLink.SeparatesDoublePoints (F u) := fun u =>
    Link.separatesDoublePoints_of_lt fun p q _ _ hs h => by
      have := hord p.1 q.1 p.2 q.2 hs h
      rcases (hσ u).1.eq_or_lt with h0 | h0
      · simpa [hF, ← h0] using h
      · simp only [hF]
        nlinarith [mul_le_mul_of_nonneg_left h.le (sub_nonneg.2 (hσ u).2)]
  have hFs : ∀ u i, ContDiff ℝ ∞ (F u i) := fun u i =>
    (contDiff_const.mul (contDiff_euclidean.1 (G.toLink.smooth i) 2)).add (contDiff_const.mul (hf i))
  have hFp : ∀ u i, Periodic (F u i) 1 := fun u i t => by simp [hF, G.toLink.periodic i t, hp i t]
  let M : ℝ → Link := fun u => G.toLink.withHeight hg (F u) (hFs u) (hFp u) (hsep u)
  have hM : ∀ u i, turnedField ((M u).curve i) (θ i) = turnedField (G.toLink.curve i) (θ i) :=
    fun u i => turnedField_congr _ fun t => deriv_curve_withHeight (L := G.toLink) i t
  refine h₀.trans (isIsotopic_of_family e (H := fun i u => (M u).curve i)
    (W := fun i _ => turnedField (G.toLink.curve i) (θ i)) (fun i => ?_) (fun i => ?_)
    (fun i u => (M u).periodic i) (fun i u => (M u).deriv_ne_zero i)
    (fun u => (M u).eq_imp) (fun i u => ?_) (fun i => ?_) (fun i => rfl) (fun i => ?_)
    fun i => ?_)
  · refine contDiff_euclidean.2 fun j => ?_
    have hx := fun j => (contDiff_euclidean.1 (G.toLink.smooth i) j).comp
      (contDiff_snd : ContDiff ℝ ∞ (Prod.snd : ℝ × ℝ → ℝ))
    fin_cases j <;> simp [uncurry, M, Link.withHeight]
    · exact hx 0
    · exact hx 1
    · exact ((contDiff_const.sub (Real.smoothTransition.contDiff.comp contDiff_fst)).mul (hx 2)).add
        ((Real.smoothTransition.contDiff.comp contDiff_fst).mul ((hf i).comp contDiff_snd))
  · exact (G₀.isFraming i).smooth.comp contDiff_snd
  · rw [← hM u i]
    exact (Link.isShadowImmersed (L := M u) Link.isGeneric_withHeight.immersed i).isFraming_turnedField
      (hθ i) (hθn i)
  · funext t
    ext j
    fin_cases j <;> simp [M, Link.withHeight, hF, σ, G₀]
  · funext t
    rw [hc i t]
    ext j
    fin_cases j <;> simp [M, Link.withHeight, hF, σ]
  · show turnedField (G.toLink.curve i) (θ i) = G'.framing (e i)
    rw [hw i, ← hM 1 i]
    congr 1
    funext t
    rw [hc i t]
    ext j
    fin_cases j <;> simp [M, Link.withHeight, hF, σ]

end SpatialFramedLink

end Canon
