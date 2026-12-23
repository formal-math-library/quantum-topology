/-
The total self-linking number modulo 4 of the three links of a skein triple of Euclidean 3-space.
-/
import Canon.Lemmas.Skein.SmoothingLinking
import Canon.Lemmas.Skein.CrossingStrips
import Canon.Lemmas.Skein.CrossingFlip
import Canon.Lemmas.Skein.SameSideManifold
import Canon.Lemmas.Skein.Mirror
import Canon.Lemmas.Skein.BallSign
import Canon.Lemmas.Skein.Framing
import Canon.Lemmas.Skein.ComponentCount

/-!
# Self-linking numbers in a skein triple

For a skein triple `(L₊, L₀, L∞)` of framed links of Euclidean 3-space, the numbers of components
and the total self-linking numbers modulo `4` (`Skein.FramedLink.selfLinking`) of the three links
are related in one of three ways, according to whether the two strands of the crossing lie on
different components of `L₊`, or on the same component with the `0`-smoothing respecting a
direction of the component, or on the same component with the `∞`-smoothing respecting it.

## Main results

* `Skein.exists_int_totalLinkingIntegral_zeroSmoothing_of_ne`: smoothing a crossing of two
  different bands lowers the total linking integral by `4π` times the sign of the chart.
* `Skein.exists_int_totalLinkingIntegral_smoothings_of_eq`: the two smoothings of a crossing of a
  band with itself, both strands running in the same direction.
* `Skein.IsSkeinTriple.selfLinking_cases`: the table of the three cases, for an orientation whose
  oriented coordinate balls have Jacobian determinants of the sign `e`.
* `Skein.IsSkeinTriple.selfLinking_cases_euclidean`: the table for the standard orientation.

The smoothing `L∞` is treated through the reflection `(x, y, z) ↦ (-x, y, z)` of the standard
ball, which preserves the standard crossing and exchanges its two smoothings.
-/

open Set

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open Knot (coords3 coords3_injective coords3_apply)

open GaussLinking

variable {n : ℕ} {b : Fin n → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
  {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}

/-! ### The mirror image of a chart -/

/-- The Jacobian determinant of a chart composed with the reflection `(x, y, z) ↦ (-x, y, z)` is
the opposite of the Jacobian determinant of the chart at the reflected point. -/
theorem det3_fderiv_cubeMap_comp_crossingMirror (hφ : ContDiff ℝ ∞ φ) (p : ℝ × ℝ × ℝ) :
    det3 (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (1, 0, 0))
        (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (0, 1, 0))
        (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (0, 0, 1)) =
      -det3 (fderiv ℝ (cubeMap φ) (coords3 (crossingMirror (ofCoords3 p))) (1, 0, 0))
        (fderiv ℝ (cubeMap φ) (coords3 (crossingMirror (ofCoords3 p))) (0, 1, 0))
        (fderiv ℝ (cubeMap φ) (coords3 (crossingMirror (ofCoords3 p))) (0, 0, 1)) := by
  rw [det3_fderiv_cubeMap (hφ.comp crossingMirror.contDiff), det3_fderiv_cubeMap hφ,
    ofCoords3_coords3]
  have hd : DifferentiableAt ℝ φ (crossingMirror (ofCoords3 p)) :=
    (hφ.differentiable (by simp)).differentiableAt
  have h := hd.hasFDerivAt.comp (ofCoords3 p) crossingMirror.hasFDerivAt
  rw [h.fderiv]
  have e : (((fderiv ℝ φ (crossingMirror (ofCoords3 p))).comp
      (crossingMirror : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) =
      (fderiv ℝ φ (crossingMirror (ofCoords3 p)) :
        EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] EuclideanSpace ℝ (Fin 3)) ∘ₗ crossingMirrorLin := by
    ext x : 1
    rfl
  rw [e, LinearMap.det_comp, det_crossingMirrorLin]
  ring

/-! ### Smoothing a crossing of a band family -/

/-- **Smoothing a crossing of two different bands.**  Let `b` be a band family of Euclidean
3-space which meets the cube `φ '' standardBall` in the image of the standard crossing, the upper
band and the lower band of the crossing being lengthwise pieces of two different bands of `b`,
where `φ` is smooth, injective on the standard ball, with Jacobian determinant of the sign of
`ε`.  If a band family `b₀` sweeps out the set which agrees with `bandSet b` outside the cube and
is the image of the standard `0`-smoothing inside, then `b₀` has one band less than `b`, and its
total linking integral is the one of `b` minus `4π` times the sign of `ε`, up to an integer
multiple of `16π`. -/
theorem exists_int_totalLinkingIntegral_zeroSmoothing_of_ne
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    {io iu : Fin n} (hne : io ≠ iu) {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b io (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b iu (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {n₀ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (h0 : bandSet b₀ ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hout : bandSet b \ φ '' standardBall = bandSet b₀ \ φ '' standardBall) :
    n₀ + 1 = n ∧ ∃ z : ℤ, totalLinkingIntegral b₀ =
      totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z := by
  obtain ⟨b', t₁', c₁', t₂', c₂', hb', hset, hc₁', hc₂', hover', hunder'⟩ :=
    exists_bandFamily_crossing_of_ne hb hne hc₁ hc₂ he₁ he₂ hover hunder
  have hσ : (-1 : ℝ) = 1 ∨ (-1 : ℝ) = -1 := Or.inr rfl
  obtain ⟨m, bZ, S, hS, hSout⟩ := exists_isStripSystem_of_ne hb' hφ.contMDiff hinj hc₁' hc₂' hσ
    hover' hunder' (by rw [hset]; exact hP) hne
  have ha : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![fun t => overStrip (3, t), fun t => underStrip (3, -1 * t)] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t ∈
        (crossingTangle ∩ standardBall) ∩ (zeroSmoothing ∩ standardBall) := by
    intro i t ht
    fin_cases i
    · exact ⟨(overStrip_end_mem ht (Or.inl rfl)).1, (overStrip_end_mem ht (Or.inl rfl)).2.1⟩
    · exact ⟨(underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).1,
        (underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).2.1⟩
  have hc : ∀ i, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![fun t => overStrip (-3, t), fun t => underStrip (-3, -1 * t)] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) i t ∈
        (crossingTangle ∩ standardBall) ∩ (zeroSmoothing ∩ standardBall) := by
    intro i t ht
    fin_cases i
    · exact ⟨(overStrip_end_mem ht (Or.inr rfl)).1, (overStrip_end_mem ht (Or.inr rfl)).2.1⟩
    · exact ⟨(underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).1,
        (underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).2.1⟩
  have hU := hS.eq_union (X := bandSet b') (by rw [hset]; exact hP) hSout
    (fun i t ht => (ha i t ht).1) (fun i t ht => (hc i t ht).1)
  have hU₀ := hS.eq_union (X := bandSet b₀) h0 (by rw [← hout, ← hset]; exact hSout)
    (fun i t ht => (ha i t ht).2) (fun i t ht => (hc i t ht).2)
  obtain ⟨hn, hn₀, z, hz⟩ := hS.exists_int_totalLinkingIntegral_zeroSmoothing_of_split hε
    (fun t _ => rfl)
    (fun t _ => by
      show underStrip (-3, -1 * t) = underStrip (-3, -t)
      rw [neg_one_mul])
    (fun t _ => rfl)
    (fun t _ => by
      show underStrip (3, -1 * t) = underStrip (3, -t)
      rw [neg_one_mul])
    hb' hb₀ hU hU₀
  obtain ⟨w, hw⟩ := hb.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb' hset
  refine ⟨by omega, z + w, ?_⟩
  rw [hz, hw]
  push_cast
  ring

/-- **Smoothing a crossing of a band with itself.**  Let `b` be a band family of Euclidean
3-space which meets the cube `φ '' standardBall` in the image of the standard crossing, the upper
band and the lower band of the crossing being lengthwise pieces of the same band of `b`, run
through in the same direction, where `φ` is smooth, injective on the standard ball, with Jacobian
determinant of the sign of `ε`.  If band families `b₀` and `b₁` sweep out the sets which agree
with `bandSet b` outside the cube and are the images of the standard `0`-smoothing, respectively
`∞`-smoothing, inside, then `b₀` has one band more than `b`, `b₁` has as many bands as `b`, the
total linking integral of `b₀` is the one of `b` minus `4π` times the sign of `ε`, and the one of
`b₁` equals the one of `b₀`, both up to integer multiples of `16π`. -/
theorem exists_int_totalLinkingIntegral_smoothings_of_eq
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b) (hφ : ContDiff ℝ ∞ φ)
    (hinj : InjOn φ standardBall) {ε : ℝ}
    (hε : ∀ p, 0 < ε * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0)) (fderiv ℝ (cubeMap φ) p (0, 1, 0))
      (fderiv ℝ (cubeMap φ) p (0, 0, 1)))
    {i : Fin n} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hcc : 0 < c₁ * c₂) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      b i (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hP : bandSet b ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {n₀ n₁ : ℕ} {b₀ : Fin n₀ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {b₁ : Fin n₁ → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb₀ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₀)
    (hb₁ : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b₁)
    (h0 : bandSet b₀ ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (h1 : bandSet b₁ ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hout0 : bandSet b \ φ '' standardBall = bandSet b₀ \ φ '' standardBall)
    (hout1 : bandSet b \ φ '' standardBall = bandSet b₁ \ φ '' standardBall) :
    n₀ = n + 1 ∧ n₁ = n ∧
      (∃ z : ℤ, totalLinkingIntegral b₀ =
        totalLinkingIntegral b - 4 * Real.pi * Real.sign ε + 16 * Real.pi * z) ∧
      ∃ z : ℤ, totalLinkingIntegral b₁ = totalLinkingIntegral b₀ + 16 * Real.pi * z := by
  have hσ' : e₁ * e₂ = -1 :=
    mul_eq_neg_one_of_crossing_of_eq hb hφ.contMDiff hinj hcc he₁ he₂ hover hunder hP hb₀ h0 hout0
  have hσ : e₁ * e₂ = 1 ∨ e₁ * e₂ = -1 := Or.inr hσ'
  obtain ⟨b', t₁', c₁', t₂', c₂', hb', hset, hc₁', hc₂', hover', hunder'⟩ :=
    exists_bandFamily_crossing_of_eq hb hcc he₁ he₂ hover hunder
  obtain ⟨m, bZ, S, hS, hSout⟩ := exists_isStripSystem_of_eq hb' hφ.contMDiff hinj hc₁' hc₂' hσ
    hover' hunder' (by rw [hset]; exact hP)
  have ha : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![fun t => underStrip (3, e₁ * e₂ * t), fun t => overStrip (3, t)] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t ∈
        (crossingTangle ∩ standardBall) ∩
          ((zeroSmoothing ∩ standardBall) ∩ (inftySmoothing ∩ standardBall)) := by
    intro j t ht
    fin_cases j
    · exact ⟨(underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).1,
        (underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inl rfl)).2⟩
    · exact ⟨(overStrip_end_mem ht (Or.inl rfl)).1, (overStrip_end_mem ht (Or.inl rfl)).2⟩
  have hc : ∀ j, ∀ t ∈ Icc (-1 : ℝ) 1,
      (![fun t => overStrip (-3, t), fun t => underStrip (-3, e₁ * e₂ * t)] :
        Fin 2 → ℝ → EuclideanSpace ℝ (Fin 3)) j t ∈
        (crossingTangle ∩ standardBall) ∩
          ((zeroSmoothing ∩ standardBall) ∩ (inftySmoothing ∩ standardBall)) := by
    intro j t ht
    fin_cases j
    · exact ⟨(overStrip_end_mem ht (Or.inr rfl)).1, (overStrip_end_mem ht (Or.inr rfl)).2⟩
    · exact ⟨(underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).1,
        (underStrip_end_mem (sign_mul_mem_Icc hσ ht) (Or.inr rfl)).2⟩
  have hU := hS.eq_union (X := bandSet b') (by rw [hset]; exact hP) hSout
    (fun j t ht => (ha j t ht).1) (fun j t ht => (hc j t ht).1)
  have hU₀ := hS.eq_union (X := bandSet b₀) h0 (by rw [← hout0, ← hset]; exact hSout)
    (fun j t ht => (ha j t ht).2.1) (fun j t ht => (hc j t ht).2.1)
  have hU₁ := hS.eq_union (X := bandSet b₁) h1 (by rw [← hout1, ← hset]; exact hSout)
    (fun j t ht => (ha j t ht).2.2) (fun j t ht => (hc j t ht).2.2)
  obtain ⟨hn, hn₀, z, hz⟩ := hS.exists_int_totalLinkingIntegral_zeroSmoothing_of_join hε
    (fun t _ => rfl)
    (fun t _ => by
      show underStrip (-3, e₁ * e₂ * t) = underStrip (-3, -t)
      rw [hσ', neg_one_mul])
    (fun t _ => by
      show underStrip (3, e₁ * e₂ * t) = underStrip (3, -t)
      rw [hσ', neg_one_mul])
    (fun t _ => rfl) hb' hb₀ hU hU₀
  obtain ⟨-, hn₁, z', hz'⟩ := hS.rot.exists_int_totalLinkingIntegral_inftySmoothing
    (fun t _ => rfl) (fun t _ => rfl)
    (fun t _ => by
      show underStrip (3, e₁ * e₂ * t) = underStrip (3, -t)
      rw [hσ', neg_one_mul])
    (fun t _ => by
      show underStrip (-3, e₁ * e₂ * -t) = underStrip (-3, t)
      rw [hσ', neg_one_mul, neg_neg])
    hb₀ hb₁
    (by
      show bandSet b₀ = bandSet bZ ∪ (S 0 '' _ ∪ (fun p : ℝ × ℝ => S 1 (1 - p.1, -p.2)) '' _) ∪ _
      rw [IsStripSystem.image_rot]
      exact hU₀)
    (by
      show bandSet b₁ = bandSet bZ ∪ (S 0 '' _ ∪ (fun p : ℝ × ℝ => S 1 (1 - p.1, -p.2)) '' _) ∪ _
      rw [IsStripSystem.image_rot]
      exact hU₁)
  obtain ⟨w, hw⟩ := hb.exists_int_totalLinkingIntegral_eq_of_bandSet_eq hb' hset
  refine ⟨by omega, by omega, ⟨z + w, ?_⟩, z', hz'⟩
  rw [hz, hw]
  push_cast
  ring

/-! ### From total linking integrals to self-linking numbers -/

/-- If the total linking integrals of band families sweeping out two framed links differ by
`-4π e` up to a multiple of `16π`, for a sign `e`, the total self-linking numbers modulo `4` of
the links differ by `-e`. -/
theorem FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {n' : ℕ}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b') {e : ℤ} (he : e = 1 ∨ e = -1)
    (h : ∃ z : ℤ, totalLinkingIntegral b' =
      totalLinkingIntegral b - 4 * Real.pi * Real.sign (e : ℝ) + 16 * Real.pi * z) :
    L'.selfLinking = L.selfLinking - e := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := hb.exists_int_totalLinkingIntegral
  obtain ⟨w', hw'⟩ := hb'.exists_int_totalLinkingIntegral
  rw [L.selfLinking_eq hb hL hw, L'.selfLinking_eq hb' hL' hw']
  have hs : Real.sign (e : ℝ) = e := by
    rcases he with rfl | rfl
    · simp
    · rw [Int.cast_neg, Int.cast_one, Real.sign_neg, Real.sign_one]
  rw [hw, hw', hs] at hz
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h1 : (4 * Real.pi) * (w' : ℝ) = (4 * Real.pi) * ((w - e + 4 * z : ℤ) : ℝ) := by
    push_cast
    linarith
  have h2 : w' = w - e + 4 * z := by exact_mod_cast mul_left_cancel₀ hpi h1
  rw [h2]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, add_zero]

/-- If the total linking integrals of band families sweeping out two framed links agree up to a
multiple of `16π`, the links have the same total self-linking number modulo `4`. -/
theorem FramedLink.selfLinking_eq_of_totalLinkingIntegral
    {L L' : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))} {n' : ℕ}
    {b' : Fin n' → ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hb : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b)
    (hL : (L : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b)
    (hb' : IsBandFamily 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) b')
    (hL' : (L' : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b')
    (h : ∃ z : ℤ, totalLinkingIntegral b' = totalLinkingIntegral b + 16 * Real.pi * z) :
    L'.selfLinking = L.selfLinking := by
  obtain ⟨z, hz⟩ := h
  obtain ⟨w, hw⟩ := hb.exists_int_totalLinkingIntegral
  obtain ⟨w', hw'⟩ := hb'.exists_int_totalLinkingIntegral
  rw [L.selfLinking_eq hb hL hw, L'.selfLinking_eq hb' hL' hw']
  rw [hw, hw'] at hz
  have hpi : (4 * Real.pi) ≠ 0 := by positivity
  have h1 : (4 * Real.pi) * (w' : ℝ) = (4 * Real.pi) * ((w + 4 * z : ℤ) : ℝ) := by
    push_cast
    linarith
  have h2 : w' = w + 4 * z := by exact_mod_cast mul_left_cancel₀ hpi h1
  rw [h2]
  push_cast
  have h4 : (4 : ZMod 4) = 0 := by decide
  rw [h4, zero_mul, add_zero]

/-! ### The table -/

/-- **The self-linking numbers of a skein triple.**  Let `(L₊, L₀, L∞)` be a skein triple of
framed links of Euclidean 3-space for an orientation `o`, and let `e = ±1` be the sign of the
Jacobian determinants of the oriented coordinate balls of `o` (`e = 1` for the standard
orientation).  Write `c` for the number of components and `σ` for the total self-linking number
modulo `4`.  Then one of the following holds:

* the crossing is between two components of `L₊`: `c(L₀) = c(L∞) = c(L₊) - 1`,
  `σ(L₀) = σ(L₊) - e` and `σ(L∞) = σ(L₊) + e`;
* the crossing is a self-crossing and `L₀` has one component more:
  `c(L₀) = c(L₊) + 1`, `c(L∞) = c(L₊)`, `σ(L₀) = σ(L∞) = σ(L₊) - e`;
* the crossing is a self-crossing and `L∞` has one component more:
  `c(L₀) = c(L₊)`, `c(L∞) = c(L₊) + 1`, `σ(L₀) = σ(L∞) = σ(L₊) + e`. -/
theorem IsSkeinTriple.selfLinking_cases
    {o : Manifold.Orientation 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    {Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple o Lp L0 Li) {e : ℤ} (he : e = 1 ∨ e = -1)
    (hsign : ∀ φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3), IsOrientedBall o φ →
      ∀ p : ℝ × ℝ × ℝ, 0 < (e : ℝ) * det3 (fderiv ℝ (cubeMap φ) p (1, 0, 0))
        (fderiv ℝ (cubeMap φ) p (0, 1, 0)) (fderiv ℝ (cubeMap φ) p (0, 0, 1))) :
    (L0.numComponentsB + 1 = Lp.numComponentsB ∧ Li.numComponentsB + 1 = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking + e) ∨
      (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - e ∧ Li.selfLinking = Lp.selfLinking - e) ∨
      (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1 ∧
        L0.selfLinking = Lp.selfLinking + e ∧ Li.selfLinking = Lp.selfLinking + e) := by
  obtain ⟨φ, hφo, ⟨n, b, hb, hLp, ⟨io, t₁, c₁, e₁, hc₁, he₁, hover⟩,
    ⟨iu, t₂, c₂, e₂, hc₂, he₂, hunder⟩⟩, hP, h0, hi, hout0, houti⟩ := h
  obtain ⟨n₀, b₀, hb₀, hL0⟩ := L0.exists_bands
  obtain ⟨n₁, b₁, hb₁, hLi⟩ := Li.exists_bands
  have hL0' : (L0 : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₀ := hL0
  have hLi' : (Li : Set (EuclideanSpace ℝ (Fin 3))) = bandSet b₁ := hLi
  rw [hLp] at hP hout0 houti
  rw [hL0'] at h0 hout0
  rw [hLi'] at hi houti
  have hφ : ContDiff ℝ ∞ φ := hφo.contDiff
  have hinj : InjOn φ standardBall := hφo.2.2
  have hε := hsign φ hφo
  -- the mirrored chart: the crossing with the two smoothings exchanged, and the opposite sign
  have hψc : ContDiff ℝ ∞ (φ ∘ crossingMirror) := hφ.comp crossingMirror.contDiff
  have hψi := injOn_comp_crossingMirror hinj
  have hψε : ∀ p, 0 < ((-e : ℤ) : ℝ) *
      det3 (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (1, 0, 0))
        (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (0, 1, 0))
        (fderiv ℝ (cubeMap (φ ∘ crossingMirror)) p (0, 0, 1)) := by
    intro p
    rw [det3_fderiv_cubeMap_comp_crossingMirror hφ p]
    have := hε (coords3 (crossingMirror (ofCoords3 p)))
    push_cast
    linarith
  obtain ⟨hψover, hψunder⟩ := crossing_comp_crossingMirror hover hunder
  have hψP := inter_image_comp_crossingMirror image_crossingMirror_crossingTangle hP
  have hψ0 := inter_image_comp_crossingMirror image_crossingMirror_zeroSmoothing hi
  have hψ1 := inter_image_comp_crossingMirror image_crossingMirror_inftySmoothing h0
  have hψout0 : bandSet b \ (φ ∘ crossingMirror) '' standardBall =
      bandSet b₁ \ (φ ∘ crossingMirror) '' standardBall := by
    rw [image_comp_crossingMirror_standardBall]
    exact houti
  have hψout1 : bandSet b \ (φ ∘ crossingMirror) '' standardBall =
      bandSet b₀ \ (φ ∘ crossingMirror) '' standardBall := by
    rw [image_comp_crossingMirror_standardBall]
    exact hout0
  have he' : -e = 1 ∨ -e = -1 := by
    rcases he with rfl | rfl
    · exact Or.inr rfl
    · exact Or.inl rfl
  rw [FramedLink.numComponents_eq hb hLp, FramedLink.numComponents_eq hb₀ hL0',
    FramedLink.numComponents_eq hb₁ hLi']
  by_cases hio : io = iu
  · subst hio
    by_cases hcc : 0 < c₁ * c₂
    · obtain ⟨k0, k1, r0, r1⟩ := exists_int_totalLinkingIntegral_smoothings_of_eq hb hφ hinj hε
        hcc he₁ he₂ hover hunder hP hb₀ hb₁ h0 hi hout0 houti
      have s0 := FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral hb hLp hb₀ hL0' he r0
      have s1 := FramedLink.selfLinking_eq_of_totalLinkingIntegral hb₀ hL0' hb₁ hLi' r1
      exact Or.inr (Or.inl ⟨k0, k1, s0, s1.trans s0⟩)
    · have hcc' : 0 < -c₁ * c₂ := by
        have h1 := lt_of_le_of_ne (not_lt.1 hcc) (mul_ne_zero hc₁ hc₂)
        linarith
      obtain ⟨k1, k0, r1, r0⟩ := exists_int_totalLinkingIntegral_smoothings_of_eq hb hψc hψi hψε
        hcc' he₁ (by rwa [abs_neg]) hψover hψunder hψP hb₁ hb₀ hψ0 hψ1 hψout0 hψout1
      have s1 := FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral hb hLp hb₁ hLi' he' r1
      have s0 := FramedLink.selfLinking_eq_of_totalLinkingIntegral hb₁ hLi' hb₀ hL0' r0
      have s1' : Li.selfLinking = Lp.selfLinking + e := by
        rw [s1]
        push_cast
        ring
      exact Or.inr (Or.inr ⟨k0, k1, s0.trans s1', s1'⟩)
  · obtain ⟨k0, r0⟩ := exists_int_totalLinkingIntegral_zeroSmoothing_of_ne hb hφ hinj hε hio
      hc₁ hc₂ he₁ he₂ hover hunder hP hb₀ h0 hout0
    obtain ⟨k1, r1⟩ := exists_int_totalLinkingIntegral_zeroSmoothing_of_ne hb hψc hψi hψε hio
      (neg_ne_zero.2 hc₁) hc₂ he₁ (by rwa [abs_neg]) hψover hψunder hψP hb₁ hψ0 hψout0
    have s0 := FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral hb hLp hb₀ hL0' he r0
    have s1 := FramedLink.selfLinking_eq_sub_of_totalLinkingIntegral hb hLp hb₁ hLi' he' r1
    refine Or.inl ⟨k0, k1, s0, ?_⟩
    rw [s1]
    push_cast
    ring

/-- **The self-linking numbers of a skein triple, for the standard orientation.**  For a skein
triple `(L₊, L₀, L∞)` of framed links of Euclidean 3-space with its standard orientation, with
`c` the number of components and `σ` the total self-linking number modulo `4`, one of the
following holds: `c(L₀) = c(L∞) = c(L₊) - 1`, `σ(L₀) = σ(L₊) - 1` and `σ(L∞) = σ(L₊) + 1`; or
`c(L₀) = c(L₊) + 1`, `c(L∞) = c(L₊)` and `σ(L₀) = σ(L∞) = σ(L₊) - 1`; or `c(L₀) = c(L₊)`,
`c(L∞) = c(L₊) + 1` and `σ(L₀) = σ(L∞) = σ(L₊) + 1`. -/
theorem IsSkeinTriple.selfLinking_cases_euclidean
    {Lp L0 Li : FramedLink 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) (EuclideanSpace ℝ (Fin 3))}
    (h : IsSkeinTriple (Manifold.Orientation.euclidean 3) Lp L0 Li) :
    (L0.numComponentsB + 1 = Lp.numComponentsB ∧ Li.numComponentsB + 1 = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - 1 ∧ Li.selfLinking = Lp.selfLinking + 1) ∨
      (L0.numComponentsB = Lp.numComponentsB + 1 ∧ Li.numComponentsB = Lp.numComponentsB ∧
        L0.selfLinking = Lp.selfLinking - 1 ∧ Li.selfLinking = Lp.selfLinking - 1) ∨
      (L0.numComponentsB = Lp.numComponentsB ∧ Li.numComponentsB = Lp.numComponentsB + 1 ∧
        L0.selfLinking = Lp.selfLinking + 1 ∧ Li.selfLinking = Lp.selfLinking + 1) := by
  have key := h.selfLinking_cases (e := 1) (Or.inl rfl) fun φ hφ p => by
    have h1 := hφ.det3_pos p
    rw [Int.cast_one, one_mul]
    exact h1
  rw [Int.cast_one] at key
  exact key

end Skein
