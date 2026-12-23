import Canon.Models.NerveFiberSquare
import Canon.Models.NerveCofiberAb

noncomputable section

namespace NerveFiberAb

open CategoryTheory Limits SSet NervePushout NerveFiberLegs NerveCofiberAb

/-- The square `inl`, `ℤ → 0`, `snd`, `0 → ℤ` is a pullback square of `AbS`. -/
theorem isPullback_inlA : IsPullback inlA toZeroA sndA fromZeroA :=
  (IsPullback.inl_snd' biconeIsBilimit).map up

/-- The pullback cone of `AbS` over `snd : ℤ² → ℤ` and `0 → ℤ` with legs `inl` and `ℤ → 0`. -/
abbrev fiberCone : PullbackCone sndA fromZeroA := isPullback_inlA.cone

/-- The cone `fiberCone` is a limit. -/
def fiberConeIsLimit : IsLimit fiberCone := isPullback_inlA.isLimit

/-- The square of `fiberCone`, read in `nerve AbS`, is a pullback square. -/
theorem isPullbackSquare_fiberCone : IsPullbackSquare (pbτ₁ fiberCone) (pbτ₂ fiberCone) :=
  isPullbackSquare_nerve _ fiberConeIsLimit

/-- The projection `snd : ℤ² → ℤ` is not invertible in `AbS`: `inl ≫ snd = 0 ≫ snd`, while
`inl ≠ 0` (it sends `1` to `(1, 0)`). -/
theorem not_isIso_sndA : ¬ IsIso sndA := fun _ ↦ by
  have h : inlA ≫ sndA = up.map 0 ≫ sndA :=
    (up.map_comp _ _).symm.trans
      ((congrArg up.map (bicone.inl_snd.trans zero_comp.symm)).trans (up.map_comp _ _))
  have e := congrArg (fun k : Z1 ⟶ Z2 ↦ ((AsSmall.down.map k).hom (1 : ℤ)).1)
    ((cancel_mono sndA).1 h)
  exact one_ne_zero (α := ℤ) e

end NerveFiberAb
