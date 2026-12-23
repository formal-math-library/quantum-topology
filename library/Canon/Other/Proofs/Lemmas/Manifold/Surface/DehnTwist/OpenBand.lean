import Canon.Other.Proofs.Lemmas.Manifold.OrientationAt
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DehnTwist.BandClass

/-!
# Twists along images of bands and with the sides exchanged

An injective map with bijective differentials carries bands to bands and the twists along them to
the twists along the images, and exchanging the sides of a band turns the twists backwards and
changes the sign of the band.

## Main results

* `Canon.IsAnnularBand.comp_of_injective`;
* `Canon.Band.comp_twist_of_injective`, `Canon.Band.twist_exchange_sides`;
* `Canon.IsAnnularBand.isOrientationPreserving_exchange_sides`.
-/

noncomputable section

open Set Function Module
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) N]
  {e : ℝ × ℝ → M}

/-- The image of a band under an injective map with bijective differentials is a band. -/
theorem IsAnnularBand.comp_of_injective (he : IsAnnularBand (𝓡 2) e) {φ : M → N}
    (hφ : ContMDiff (𝓡 2) (𝓡 2) ∞ φ) (hi : Injective φ)
    (hd : ∀ x, Bijective (mfderiv (𝓡 2) (𝓡 2) φ x)) : IsAnnularBand (𝓡 2) (φ ∘ e) where
  contMDiff := hφ.comp he.contMDiff
  periodic x s := congrArg φ (he.periodic x s)
  injective_mod p q h := he.injective_mod p q (hi h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q (hφ.mdifferentiableAt (by simp)) (he.contMDiff.mdifferentiableAt (by simp))]
    exact (hd _).comp (he.bijective_mfderiv q)

namespace Band

/-- An injective map carries the twist along a band to the twist along the image band. -/
theorem comp_twist_of_injective {φ : M → N} (hi : Injective φ) (he : IsAnnularBand (𝓡 2) e)
    (he' : IsAnnularBand (𝓡 2) (φ ∘ e)) (n : ℤ) (x : M) :
    φ (twist e n x) = twist (φ ∘ e) n (φ x) := by
  by_cases hx : x ∈ range e
  · obtain ⟨q, rfl⟩ := hx
    rw [twist_apply he, ← comp_apply (f := φ), ← comp_apply (f := φ) (x := q), twist_apply he']
  · rw [twist_of_notMem hx, twist_of_notMem]
    rintro ⟨q, hq⟩
    exact hx ⟨q, hi hq⟩

/-- The band with the sides exchanged is a band. -/
theorem isAnnularBand_exchange_sides (he : IsAnnularBand (𝓡 2) e) :
    IsAnnularBand (𝓡 2) fun q => e (q.1, -q.2) := by
  let r : (ℝ × ℝ) ≃L[ℝ] ℝ × ℝ :=
    (ContinuousLinearEquiv.refl ℝ ℝ).prodCongr (ContinuousLinearEquiv.neg ℝ)
  exact he.comp_planeMap (G := r) r.contDiff (fun q => by simp [r])
    r.injective fun q => by rw [r.fderiv]; exact r.bijective

/-- The twists along the band with the sides exchanged are the opposite ones. -/
theorem twist_exchange_sides (he : IsAnnularBand (𝓡 2) e) (n : ℤ) :
    twist (fun q => e (q.1, -q.2)) n = twist e (-n) := funext fun x => by
  have he' := isAnnularBand_exchange_sides he
  by_cases hx : x ∈ range e
  · obtain ⟨⟨x, s⟩, rfl⟩ := hx
    have h := twist_apply he' n (x, -s)
    simp only [neg_neg] at h
    rw [h, twist_apply he]
    simp only [shear, neg_neg, step_neg]
    rw [show x + (n : ℝ) * (1 - step s) = x + ((-n : ℤ) : ℝ) * step s + (n : ℤ) by
      push_cast; ring, he.apply_add_int]
  · rw [twist_of_notMem hx, twist_of_notMem]
    rintro ⟨q, hq⟩
    exact hx ⟨_, hq⟩

end Band

/-- The band with the sides exchanged has the other sign. -/
theorem IsAnnularBand.isOrientationPreserving_exchange_sides [IsManifold (𝓡 2) 1 M]
    {p : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ)))} {o : ManifoldOrientation (𝓡 2) M}
    (he : IsAnnularBand (𝓡 2) e)
    (hp : IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) (-o) e) :
    IsOrientationPreserving (ManifoldOrientation.ofVectorSpace p) o
      fun q => e (q.1, -q.2) := fun q => by
  have hd : HasFDerivAt (fun v : ℝ × ℝ => (v.1, -v.2))
      ((ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)) q :=
    hasFDerivAt_fst.prodMk hasFDerivAt_snd.neg
  refine PreservesOrientationAt.comp (g := e) (f := fun v : ℝ × ℝ => (v.1, -v.2))
    (o' := -ManifoldOrientation.ofVectorSpace p)
    (preservesOrientationAt_neg_left_iff.2 (hp _)) ?_
    (he.contMDiff.mdifferentiableAt (by simp)) hd.differentiableAt.mdifferentiableAt
  show PreservesOrientation (differential 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) _ q).toLinearMap p (-p)
  rw [differential, mfderiv_eq_fderiv, hd.fderiv]
  set L : ℝ × ℝ →L[ℝ] ℝ × ℝ :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).prod (-ContinuousLinearMap.snd ℝ ℝ ℝ)
  have hdet : LinearMap.det L.toLinearMap < 0 := by
    rw [det_of_apply_fst (a := 1) (by simp [L])]
    simp [L]
  refine (preservesOrientation_or_neg ((Module.End.isUnit_iff _).1
    ((LinearMap.isUnit_iff_isUnit_det _).2 hdet.ne.isUnit)) _ _).resolve_left fun h => ?_
  exact absurd ((preservesOrientation_self_iff_det_pos _ _).1 h) (not_lt.2 hdet.le)

end Canon

end
