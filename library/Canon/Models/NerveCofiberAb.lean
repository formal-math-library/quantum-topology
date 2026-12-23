import Canon.Models.NervePushout
import Mathlib.Algebra.Category.ModuleCat.Biproducts
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.BicartesianSq

noncomputable section

namespace NerveCofiberAb

open CategoryTheory Limits SSet NervePushout ZeroObject

/-- The equivalence `ModuleCat ℤ ⥤ AbS` onto the small model of abelian groups. -/
abbrev up : ModuleCat.{0} ℤ ⥤ AbS := (AsSmall.equiv : ModuleCat.{0} ℤ ≌ AbS).functor

/-- The group `ℤ` as an object of `AbS`. -/
abbrev Z1 : AbS := up.obj (ModuleCat.of ℤ ℤ)

/-- The group `ℤ²` as an object of `AbS`. -/
abbrev Z2 : AbS := up.obj (ModuleCat.of ℤ (ℤ × ℤ))

/-- The zero group as an object of `AbS`. -/
abbrev Z0 : AbS := up.obj 0

/-- The biproduct bicone `ℤ ⇄ ℤ² ⇄ ℤ` of `ModuleCat ℤ` (inclusions and projections). -/
def bicone : BinaryBicone (ModuleCat.of ℤ ℤ) (ModuleCat.of ℤ ℤ) where
  pt := ModuleCat.of ℤ (ℤ × ℤ)
  fst := ModuleCat.ofHom (LinearMap.fst ℤ ℤ ℤ)
  snd := ModuleCat.ofHom (LinearMap.snd ℤ ℤ ℤ)
  inl := ModuleCat.ofHom (LinearMap.inl ℤ ℤ ℤ)
  inr := ModuleCat.ofHom (LinearMap.inr ℤ ℤ ℤ)
  inl_fst := by ext; simp
  inl_snd := by ext; simp
  inr_fst := by ext; simp
  inr_snd := by ext; simp

/-- The bicone `ℤ ⇄ ℤ² ⇄ ℤ` is a biproduct: `inl ∘ fst + inr ∘ snd = id`. -/
def biconeIsBilimit : bicone.IsBilimit :=
  isBinaryBilimitOfTotal _ (by
    ext ⟨a, b⟩
    exact (show ((a, 0) + (0, b) : ℤ × ℤ) = (a, b) by simp))

/-- The inclusion `ℤ → ℤ²` of the first factor, in `AbS`. -/
abbrev inlA : Z1 ⟶ Z2 := up.map bicone.inl

/-- The projection `ℤ² → ℤ` onto the second factor, in `AbS`. -/
abbrev sndA : Z2 ⟶ Z1 := up.map bicone.snd

/-- The map `ℤ → 0`, in `AbS`. -/
abbrev toZeroA : Z1 ⟶ Z0 := up.map 0

/-- The map `0 → ℤ`, in `AbS`. -/
abbrev fromZeroA : Z0 ⟶ Z1 := up.map 0

/-- The square `inl`, `ℤ → 0`, `snd`, `0 → ℤ` is a pushout square of `AbS`. -/
theorem isPushout_inlA : IsPushout inlA toZeroA sndA fromZeroA :=
  (IsPushout.inl_snd' biconeIsBilimit).map up

/-- The pushout cocone of `AbS` with legs `snd : ℤ² → ℤ` and `0 → ℤ`. -/
abbrev cocone : PushoutCocone inlA toZeroA := isPushout_inlA.cocone

/-- The cocone `cocone` is a colimit. -/
def coconeIsColimit : IsColimit cocone := isPushout_inlA.isColimit

/-- The zero group is a zero object of `AbS`. -/
theorem isZero_Z0 : IsZero Z0 :=
  IsZero.of_full_of_faithful_of_isZero (AsSmall.equiv : ModuleCat.{0} ℤ ≌ AbS).inverse _
    (isZero_zero (ModuleCat.{0} ℤ))

/-- The group `ℤ` is not a zero object of `AbS`: its identity is not the map `0`. -/
theorem not_isZero_Z1 : ¬ IsZero Z1 := fun h ↦ by
  have e := congrArg (fun k : Z1 ⟶ Z1 ↦ (AsSmall.down.map k).hom (1 : ℤ))
    (h.eq_of_src (𝟙 Z1) (up.map 0))
  exact one_ne_zero (α := ℤ) e

/-- The inclusion `inl : ℤ → ℤ²` is not invertible in `AbS`: `inl ≫ snd = inl ≫ 0`, while
`snd ≠ 0` (it sends `(0, 1)` to `1`). -/
theorem not_isIso_inlA : ¬ IsIso inlA := fun _ ↦ by
  have h : inlA ≫ sndA = inlA ≫ up.map 0 :=
    (up.map_comp _ _).symm.trans
      ((congrArg up.map (bicone.inl_snd.trans comp_zero.symm)).trans (up.map_comp _ _))
  have e := congrArg (fun k : Z2 ⟶ Z1 ↦ (AsSmall.down.map k).hom (0, 1)) ((cancel_epi inlA).1 h)
  exact one_ne_zero (α := ℤ) e

/-- The vertex `0` of `nerve AbS` is a zero vertex. -/
theorem isZeroVertex_Z0 : IsZeroVertex (nerve AbS) (nerveEquiv.symm Z0) :=
  isZeroVertex_nerve _ (by rw [Equiv.apply_symm_apply]; exact isZero_Z0)

/-- The square of `cocone`, read in `nerve AbS`, is a pushout square. -/
theorem isPushoutSquare_cocone : IsPushoutSquare (sqτ₁ cocone) (sqτ₂ cocone) :=
  isPushoutSquare_nerve _ coconeIsColimit

end NerveCofiberAb
