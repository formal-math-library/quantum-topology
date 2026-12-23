import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.RationalPlat
import Canon.Other.Proofs.Lemmas.Knot.TwoBridge.SkeinFinite
import Canon.Other.Proofs.Lemmas.Skein.FourPuncturedSphere.WordCurve

/-!
# The skein module of a two-bridge knot over the polynomials in the meridian

A two-bridge knot `b(p, m)` is a plat of a twist word, whose curve has height `p` over the base
triangle of the four-punctured sphere and bounds a disc in the complement of the plat up to a
slide. So `p` skeins generate the skein module of its exterior over the polynomials in the
meridian.

## Main results

* `Canon.PlatModel.finite_aeval_meridian_twistWord`
* `Canon.Link.IsTwoBridgeOfType.exists_finite_aeval_meridian`
-/

noncomputable section

open scoped Manifold ContDiff
open Canon.Skein.FourPuncturedSphere

namespace Canon.PlatModel

/-- The skein module of the complement of a knot on the plat of a twist word with a finite value is
finitely generated over the polynomials in the meridian. -/
theorem finite_aeval_meridian_twistWord {K : Knot} {l : List ℤ}
    (hK : K.1.image = platSet (twistWord true l)) (hd : (continuedFractionPair l).2 ≠ 0)
    (R : Type) [CommRing R] (A : Rˣ)
    (X : SkeinModule K.complementOrientation R A →ₗ[R] SkeinModule K.complementOrientation R A)
    (hX : ∀ L U, K.IsMeridianExtension L U →
      X (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U) :
    Module.Finite (Polynomial R) (Module.AEval' X) := by
  obtain ⟨T, hT, he, hform⟩ := exists_reaches_bandWord (R := R) (A := A) true l
  obtain ⟨δ, hδ, hδT⟩ := exists_wordCurve R A true l
  obtain ⟨g, hg⟩ : ∃ g : SimpleClosedCurve 𝓘(ℝ, ℝ × ℝ) fourPuncturedPlane,
      ∀ t, (g t : ℝ × ℝ) = (diagonalLoop t : ℝ × ℝ) := by
    have hd := isPlaneLoop_coe diagonalLoop
    exact ⟨(⟨hd.smooth, fun t => markedPlane_le (hd.mem t), hd.periodic, hd.injective,
      hd.immersion⟩ : IsPlaneLoop fourPuncturedPlane
        fun t => (diagonalLoop t : ℝ × ℝ)).curve, fun t => rfl⟩
  refine finite_aeval_meridian (twistWord_image true l) hK X hX
    (fun q => det_fderiv_twistWord_pos true l q) isTriangle_baseTriangle rfl rfl
    (g := g) (fun t => ?_) ?_ rfl rfl rfl rfl rfl rfl hT
    (b := (continuedFractionPair l).2.natAbs) (Int.natAbs_pos.2 hd) ?_ δ hδ
    (by rw [he]; exact hδT)
  · rw [hg]
    simp [diagonalLoop, planeCurve, ellipsePoint, Skein.Closure.sn, Skein.Closure.cn, mul_comm]
  · exact inclusionHom_skein (R := R) (A := A) _ g (congrArg Set.range (funext fun t =>
      (hg t).symm))
  · rw [hform, Int.natAbs_pow_two]
    rfl

end Canon.PlatModel

namespace Canon.Link

variable {K : Knot} {p : ℕ} {m : ℤ}

/-- Up to isotopy, the skein module of the complement of a two-bridge knot is finitely generated
over the polynomials in the meridian. -/
theorem IsTwoBridgeOfType.exists_finite_aeval_meridian (h : K.1.IsTwoBridgeOfType p m)
    (hp : 1 < p) :
    ∃ K' : Knot, K.1.IsIsotopic K'.1 ∧
      ∀ (R : Type) [CommRing R] (A : Rˣ)
        (X : SkeinModule K'.complementOrientation R A →ₗ[R]
          SkeinModule K'.complementOrientation R A),
        (∀ L U, K'.IsMeridianExtension L U →
          X (SkeinModule.mk _ R A L) = SkeinModule.mk _ R A U) →
        Module.Finite (Polynomial R) (Module.AEval' X) := by
  obtain ⟨l, hl, K', hiso, hK'⟩ := h.exists_knot_image_platSet hp
  exact ⟨K', hiso, PlatModel.finite_aeval_meridian_twistWord hK' (by omega)⟩

end Canon.Link

end
