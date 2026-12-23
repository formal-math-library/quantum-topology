import Canon.Other.Proofs.FiniteType.LMO.Omega
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedAugmentation
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.FramedInvariance
import Canon.Other.Proofs.Lemmas.FiniteType.Kontsevich.MorseRepresentative
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaRename
import Canon.Other.Proofs.Lemmas.FiniteType.LMO.IotaUnit
import Canon.Other.Proofs.Lemmas.Knot.FramedIsotopy
import Canon.Other.Proofs.Lemmas.Knot.FramingNumber
import Canon.Other.Proofs.Lemmas.Knot.LinkIsotopy
import Canon.Other.Proofs.Lemmas.Knot.Unknot.Framing

/-!
# The classes `[ι_n Ž(L)]` exist and are unique

Every framed link is isotopic to a Morse one, and isotopic Morse framed links have one modified
invariant up to the numbering of the components, which `ι_n` forgets. On an unknot with framing
number `f` the coefficients of order `n` add up to `(f / 2) ^ n / n!`, so for `f = ±1` the class
is a unit and `Ω_n` exists for every framed link.

## Main results

* `Canon.FiniteType.LMO.exists_isIotaValue`, `Canon.FiniteType.LMO.IsIotaValue.unique`.
* `Canon.FiniteType.LMO.exists_isOmega`: existence of `Ω_n`.
-/

noncomputable section

namespace Canon

open FiniteType Kontsevich

namespace SpatialFramedLink

/-- Every framed link is isotopic to a Morse framed link. -/
theorem exists_isIsotopic_isMorse (F : SpatialFramedLink) :
    ∃ G : SpatialFramedLink, G.IsIsotopic F ∧ G.toLink.IsMorse := by
  obtain ⟨L, hL, hM⟩ := F.toLink.exists_isIsotopic_isMorse
  obtain ⟨G, rfl, hG⟩ := F.exists_isIsotopic_toLink_eq hL
  exact ⟨G, hG.symm, hM⟩

end SpatialFramedLink

namespace FiniteType.LMO

variable {n : ℕ} {F F' : SpatialFramedLink} {w w' : TruncatedTrivalentAlgebra ℂ n}

/-- Every framed link has a class `[ι_n Ž]`. -/
theorem exists_isIotaValue (n : ℕ) (F : SpatialFramedLink) : ∃ w, IsIotaValue n F w := by
  obtain ⟨G, hG, hM⟩ := F.exists_isIsotopic_isMorse
  obtain ⟨J, hJ⟩ := G.exists_isModifiedKontsevichIntegral hM
  exact ⟨_, G, J, hG, hJ, rfl⟩

/-- Isotopic framed links have the same classes. -/
theorem IsIotaValue.of_isIsotopic (h : IsIotaValue n F w) (hF : F.IsIsotopic F') :
    IsIotaValue n F' w :=
  let ⟨G, J, hG, hJ, hw⟩ := h
  ⟨G, J, hG.trans hF, hJ, hw⟩

/-- A framed link has one class `[ι_n Ž]`. -/
theorem IsIotaValue.unique (h : IsIotaValue n F w) (h' : IsIotaValue n F w') : w = w' := by
  obtain ⟨G, J, hG, hJ, rfl⟩ := h
  obtain ⟨G', J', hG', hJ', rfl⟩ := h'
  have hM : G'.toLink.IsMorse := let ⟨_, _, _, ⟨_, _, _, hZ, _⟩, _⟩ := hJ'; hZ.1
  obtain ⟨e, rfl⟩ :=
    SpatialFramedLink.exists_equiv_modifiedKontsevichIntegral (hG.trans hG'.symm) hM hJ hJ'
  exact (iotaSeries_mapCircles e J).symm

/-- A value of a series on one circle, named by a variable, is a unit if the coefficients of
order `n` add up to an invertible number. -/
theorem isUnit_iotaSeries_of_eq_one {k : ℕ} (hk : k = 1)
    (J : ∀ d, FramedChordSpace ℂ (Skeleton.circles k) d)
    (hJ : IsUnit (FramedChordSpace.augmentation (J n))) : IsUnit (iotaSeries n J) := by
  subst hk
  exact isUnit_iotaSeries J hJ

/-- The class of a framed knot with non-zero framing number is a unit. -/
theorem IsIotaValue.isUnit (h : IsIotaValue n F w) (hk : F.numComponents = 1)
    (hf : ∀ i, F.framingNumber i ≠ 0) : IsUnit w := by
  obtain ⟨G, J, ⟨e, he⟩, hJ, rfl⟩ := h
  have hG : G.numComponents = 1 := (Fin.equiv_iff_eq.1 ⟨e⟩).trans hk
  refine isUnit_iotaSeries_of_eq_one hG J (isUnit_iff_ne_zero.2 ?_)
  rw [hJ.augmentation_eq hG ⟨0, by omega⟩]
  refine div_ne_zero (pow_ne_zero _ (div_ne_zero ?_ two_ne_zero))
    (Nat.cast_ne_zero.2 n.factorial_ne_zero)
  rw [← he.framingNumber_eq]
  exact Int.cast_ne_zero.2 (hf _)

/-- For every non-zero integer some unknot with that framing number has a class, and it is a
unit. -/
theorem exists_isUnknotValue_unit (n : ℕ) {f : ℤ} (hf : f ≠ 0) :
    ∃ a : (TruncatedTrivalentAlgebra ℂ n)ˣ, IsUnknotValue n f a := by
  obtain ⟨U, i, hU, hi⟩ := CircleFraming.exists_framingNumber_unlink_one f
  have hk : U.numComponents = 1 := congrArg Link.numComponents hU
  have hall : ∀ j, U.framingNumber j = f := fun j => by
    rw [show j = i from Fin.ext (by omega), hi]
  obtain ⟨w, hw⟩ := exists_isIotaValue n U
  obtain ⟨a, rfl⟩ := hw.isUnit hk fun j => by rw [hall]; exact hf
  exact ⟨a, U, hU ▸ Link.isIsotopicUnoriented_refl _, hall, hw⟩

/-- Every framed link has a value `Ω_n`. -/
theorem exists_isOmega (n : ℕ) (L : SpatialFramedLink) : ∃ x, IsOmega n L x := by
  obtain ⟨a, ha⟩ := exists_isUnknotValue_unit n one_ne_zero
  obtain ⟨b, hb⟩ := exists_isUnknotValue_unit n (f := -1) (by norm_num)
  obtain ⟨w, hw⟩ := exists_isIotaValue n L
  exact ⟨_, a, b, w, ha, hb, hw, rfl⟩

end FiniteType.LMO

end Canon
