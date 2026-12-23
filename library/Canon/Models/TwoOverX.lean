import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.Algebra.MonoidAlgebra.Basic

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TwoOverX

variable {L : Type} [AddCommGroup L] (c : L →+ ℤ)

/-- The Laurent polynomials with integer coefficients on `L`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
abbrev Lau (L : Type) [AddCommGroup L] := AddMonoidAlgebra ℤ L

/-- The Laurent polynomials with `2` inverted.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
abbrev Lau2 (L : Type) [AddCommGroup L] := Localization.Away (2 : Lau L)

/-- `2` as a unit of `ℤ[L][1/2]`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
def two : (Lau2 L)ˣ := (IsLocalization.Away.algebraMap_isUnit (S := Lau2 L) (2 : Lau L)).unit

/-- The characters `v ↦ X^v`, as units of `ℤ[L][1/2]`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
def chi : Multiplicative L →* (Lau2 L)ˣ :=
  (Units.map (algebraMap (Lau L) (Lau2 L)).toMonoidHom).comp
    (AddMonoidAlgebra.of ℤ L).toHomUnits

/-- `v ↦ 2^{c(v)} X^{-v}`, as units of `ℤ[L][1/2]`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
def thetaUnits : Multiplicative L →* (Lau2 L)ˣ :=
  (zpowersHom (Lau2 L)ˣ two).comp (AddMonoidHom.toMultiplicative c) * chi⁻¹

/-- The ring map `θ : ℤ[L] → ℤ[L][1/2]`, `X^v ↦ 2^{c(v)} X^{-v}`, defined by lifting the
corresponding map of `L` into the units of `ℤ[L][1/2]`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
def theta : Lau L →+* Lau2 L :=
  (AddMonoidAlgebra.lift ℤ (Lau2 L) L ((Units.coeHom (Lau2 L)).comp (thetaUnits c))).toRingHom

/-- The value of `θ` on a character.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
theorem theta_single (v : L) :
    theta c (AddMonoidAlgebra.single v 1) =
      ((two ^ c v : (Lau2 L)ˣ) : Lau2 L) * ((chi (Multiplicative.ofAdd v))⁻¹ : (Lau2 L)ˣ) := by
  simp [theta, thetaUnits, zpowersHom_apply]

/-- The value of `θ` on a character, as a unit.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
theorem theta_of (x : Multiplicative L) :
    theta c (AddMonoidAlgebra.of ℤ L x) = (thetaUnits c x : Lau2 L) := by
  simp [theta]

/-- `θ(2) = 2` is a unit of `ℤ[L][1/2]`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
theorem isUnit_theta_two : IsUnit (theta c 2) := by
  have h := IsLocalization.Away.algebraMap_isUnit (S := Lau2 L) (2 : Lau L)
  rw [map_ofNat] at h
  rwa [map_ofNat]

/-- `θ̃ : ℤ[L][1/2] → ℤ[L][1/2]`, the extension of `θ`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
def thetaExt : Lau2 L →+* Lau2 L :=
  IsLocalization.Away.lift (2 : Lau L) (isUnit_theta_two c)

/-- `θ̃` extends `θ`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
theorem thetaExt_algebraMap (a : Lau L) :
    thetaExt c (algebraMap (Lau L) (Lau2 L) a) = theta c a :=
  IsLocalization.Away.lift_eq _ _ a

/-- `θ̃` extends `θ`, as ring maps.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, (14), pdf p. 8.
-/
theorem thetaExt_comp_algebraMap :
    (thetaExt c).comp (algebraMap (Lau L) (Lau2 L)) = theta c :=
  IsLocalization.Away.lift_comp _ _

/-- `θ̃ ∘ θ` is the localization map: `X^v ↦ 2^{c v} X^{-v} ↦ 2^{c v} (2^{c v} X^{-v})⁻¹ = X^v`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8:
⸤involutive⸥.
-/
theorem thetaExt_comp_theta : (thetaExt c).comp (theta c) = algebraMap (Lau L) (Lau2 L) := by
  refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun x => ?_)
  have h2 : Units.map (thetaExt c).toMonoidHom two = two := Units.ext (by
    change thetaExt c (algebraMap (Lau L) (Lau2 L) 2) = algebraMap (Lau L) (Lau2 L) 2
    rw [thetaExt_algebraMap, map_ofNat, map_ofNat])
  have hc : Units.map (thetaExt c).toMonoidHom (chi x) = thetaUnits c x := Units.ext (by
    change thetaExt c (algebraMap (Lau L) (Lau2 L) (AddMonoidAlgebra.of ℤ L x)) = _
    rw [thetaExt_algebraMap, theta_of])
  have hu : thetaUnits c x = two ^ c (Multiplicative.toAdd x) * (chi x)⁻¹ := by
    simp [thetaUnits, zpowersHom_apply]
  have key : Units.map (thetaExt c).toMonoidHom (thetaUnits c x) = chi x := by
    rw [hu, map_mul, map_zpow, map_inv, h2, hc, hu, mul_inv_rev, inv_inv, mul_comm (chi x),
      ← mul_assoc, mul_inv_cancel, one_mul]
  change thetaExt c (theta c (AddMonoidAlgebra.of ℤ L x)) =
    algebraMap (Lau L) (Lau2 L) (AddMonoidAlgebra.of ℤ L x)
  rw [theta_of]
  exact congrArg Units.val key

/-- `θ̃` is an involution.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
theorem thetaExt_comp_thetaExt : (thetaExt c).comp (thetaExt c) = RingHom.id (Lau2 L) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (2 : Lau L))
  rw [RingHom.comp_assoc, thetaExt_comp_algebraMap, thetaExt_comp_theta, RingHom.id_comp]

/-- `θ̃` as a ring automorphism of `ℤ[L][1/2]`.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.2, pdf p. 8.
-/
def thetaEquiv : Lau2 L ≃+* Lau2 L :=
  RingEquiv.ofRingHom (thetaExt c) (thetaExt c) (thetaExt_comp_thetaExt c)
    (thetaExt_comp_thetaExt c)

/-- In rank one, ring maps out of `ℤ[L]` agreeing on `X^{b₀}` agree.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
theorem ringHom_ext_rankOne (b : Module.Basis (Fin 1) ℤ L) {K : Type} [CommRing K]
    (f g : AddMonoidAlgebra ℤ L →+* K)
    (h : f (AddMonoidAlgebra.single (b 0) 1) = g (AddMonoidAlgebra.single (b 0) 1)) :
    f = g := by
  have key : ∀ φ ψ : Multiplicative L →* Kˣ,
      φ (Multiplicative.ofAdd (b 0)) = ψ (Multiplicative.ofAdd (b 0)) → φ = ψ := by
    intro φ ψ hφψ
    refine MonoidHom.ext fun x => ?_
    have hv : Multiplicative.toAdd x = (b.repr (Multiplicative.toAdd x) 0) • b 0 := by
      conv_lhs => rw [← b.sum_repr (Multiplicative.toAdd x)]
      rw [Fin.sum_univ_one]
    rw [← ofAdd_toAdd x, hv, ofAdd_zsmul, map_zpow, map_zpow, hφψ]
  have hfg := key (((f : _ →* K).comp (AddMonoidAlgebra.of ℤ _)).toHomUnits)
    (((g : _ →* K).comp (AddMonoidAlgebra.of ℤ _)).toHomUnits)
    (Units.ext (by simpa [AddMonoidAlgebra.of_apply] using h))
  refine AddMonoidAlgebra.ringHom_ext' (RingHom.ext_int _ _) (MonoidHom.ext fun x => ?_)
  exact congrArg Units.val (DFunLike.congr_fun hfg x)

/-- `Spec θ : Spec ℤ[L][1/2] → Spec ℤ[L]` is an open immersion: `Spec θ̃` (an isomorphism)
followed by the open immersion of the localization.
See more: Fock, Goncharov, Cluster ensembles, quantization and the dilogarithm, §1.1, pdf p. 4.
-/
instance isOpenImmersion_theta : IsOpenImmersion (Spec.map (CommRingCat.ofHom (theta c))) := by
  have h : CommRingCat.ofHom (theta c) =
      CommRingCat.ofHom (algebraMap (Lau L) (Lau2 L)) ≫ CommRingCat.ofHom (thetaExt c) := by
    rw [← CommRingCat.ofHom_comp, thetaExt_comp_algebraMap]
  have : IsIso (CommRingCat.ofHom (thetaExt c)) :=
    (thetaEquiv c).toCommRingCatIso.isIso_hom
  rw [h, Spec.map_comp]
  infer_instance

end TwoOverX
