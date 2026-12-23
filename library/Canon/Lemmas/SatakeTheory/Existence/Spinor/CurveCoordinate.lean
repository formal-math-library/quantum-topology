import Canon.Lemmas.ClassicalLanglands.Connection.InvertibleTensor
import Canon.Lemmas.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.ClassicalLanglands.Picard.Autoduality.Descent
import Canon.SatakeTheory.CanonicalSquareRoot
import Mathlib.AlgebraicGeometry.Morphisms.Etale

/-!
# Coordinates on a curve

A coordinate on an affine open of a smooth curve is a function whose differential is a basis of the
differentials.  There is one near every point, it restricts to smaller affine opens, its
differential generates the canonical bundle, and derivations of the functions are determined by
their value at it.

## Main definitions

* `SatakeTheory.IsCoordinate`: coordinates.

## Main results

* `SatakeTheory.exists_isCoordinate`: existence.
* `SatakeTheory.IsCoordinate.isGenerator`: the differential generates the canonical bundle.
* `SatakeTheory.IsCoordinate.eq_zero`: derivations that kill a coordinate vanish.
* `SatakeTheory.IsCoordinate.smul_eq_smul`: relations in the canonical bundle hold for derivations.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry TopologicalSpace Opposite Module
open AlgebraicGeometry.Scheme.Modules ClassicalLanglands.CurveBridge

namespace SatakeTheory

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) {U W : X.Opens}

/-- A function on an open of a curve whose differential is a basis of the differentials. -/
def IsCoordinate (t : Γ(X, U)) : Prop :=
  letI := (constants f U).toAlgebra
  ∃ b : Basis (Fin 1) Γ(X, U) Ω[Γ(X, U)⁄k], b 0 = KaehlerDifferential.D k Γ(X, U) t

variable {f}

/-- A coordinate on an affine open is one on smaller ones. -/
theorem IsCoordinate.res {t : Γ(X, U)} (ht : IsCoordinate f t) (hU : IsAffineOpen U)
    (hW : IsAffineOpen W) (h : W ≤ U) : IsCoordinate f (X.presheaf.map (homOfLE h).op t) := by
  obtain ⟨b, hb⟩ := ht
  let _ := (constants f U).toAlgebra
  let _ := (constants f W).toAlgebra
  let _ := (X.presheaf.map (homOfLE h).op).hom.toAlgebra
  have : IsScalarTower k Γ(X, U) Γ(X, W) := .of_algebraMap_eq fun c => (map_constants f h c).symm
  have : Algebra.Etale Γ(X, U) Γ(X, W) := by
    have := HasRingHomProperty.appLE (P := @Etale) (𝟙 X) inferInstance ⟨U, hU⟩ ⟨W, hW⟩ h
    rwa [show (𝟙 X : X ⟶ X).appLE U W h = X.presheaf.map (homOfLE h).op from
      Category.id_comp _] at this
  refine ⟨(b.baseChange Γ(X, W)).map
    (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale k Γ(X, U) Γ(X, W)), ?_⟩
  rw [Basis.map_apply, Basis.baseChange_apply, hb, ← LinearEquiv.eq_symm_apply]
  exact (KaehlerDifferential.tensorKaehlerEquivOfFormallyEtale_symm_D_algebraMap k _ _ t).symm

variable (f) in
/-- Near every point there is a coordinate. -/
theorem exists_isCoordinate [SmoothOfRelativeDimension 1 f] (x : X) :
    ∃ (U : X.Opens) (_ : x ∈ U) (_ : IsAffineOpen U) (t : Γ(X, U)), IsCoordinate f t := by
  obtain ⟨U, hU, hx, hsm⟩ := exists_standardSmooth_chart f x
  let _ := (constants f U).toAlgebra
  have : Nonempty U := ⟨⟨x, hx⟩⟩
  obtain ⟨ι, σ, _, _, P, hP⟩ := hsm
  let _ := Fintype.ofFinite ((Set.range P.map)ᶜ : Set ι)
  have hc : Fintype.card ((Set.range P.map)ᶜ : Set ι) = 1 := by
    have h := P.rank_kaehlerDifferential
    rw [hP, rank_eq_card_basis P.basisKaehler] at h
    exact_mod_cast h
  obtain ⟨i, hi⟩ := Fintype.card_eq_one_iff.1 hc
  let _ : Unique ((Set.range P.map)ᶜ : Set ι) := ⟨⟨i⟩, hi⟩
  refine ⟨U, hx, hU, P.val i, P.basisKaehler.reindex (Equiv.ofUnique _ (Fin 1)), ?_⟩
  rw [Basis.reindex_apply, P.basisKaehler_apply]
  rfl

section Derivation

variable {M : Type v} [AddCommGroup M] [Module Γ(X, W) M] {d : Γ(X, W) →+ M}
  (hd : ∀ a b, d (a * b) = a • d b + b • d a) (hk : ∀ c, d (constants f W c) = 0)

include hd hk

/-- A derivation over the constants is a linear function of the differential. -/
theorem exists_linearMap_differential :
    letI := (constants f W).toAlgebra
    ∃ L : Ω[Γ(X, W)⁄k] →ₗ[Γ(X, W)] M, ∀ a, L (KaehlerDifferential.D k Γ(X, W) a) = d a := by
  let _ := (constants f W).toAlgebra
  let _ := Module.compHom M (constants f W)
  have : IsScalarTower k Γ(X, W) M := .of_algebraMap_smul fun _ _ => rfl
  have hs : ∀ (c : k) a, d (c • a) = c • d a := fun c a => by
    rw [Algebra.smul_def, hd, show d (algebraMap k Γ(X, W) c) = 0 from hk c, smul_zero, add_zero]
    rfl
  let d' : Derivation k Γ(X, W) M := .mk' { toFun := d, map_add' := map_add d, map_smul' := hs } hd
  exact ⟨d'.liftKaehlerDifferential, d'.liftKaehlerDifferential_comp_D⟩

/-- A derivation over the constants that kills a coordinate vanishes. -/
theorem IsCoordinate.eq_zero {t : Γ(X, W)} (ht : IsCoordinate f t) (h : d t = 0) (a : Γ(X, W)) :
    d a = 0 := by
  let _ := (constants f W).toAlgebra
  obtain ⟨b, hb⟩ := ht
  obtain ⟨L, hL⟩ := exists_linearMap_differential hd hk
  have hL0 : L = 0 := b.ext fun i => by
    rw [Subsingleton.elim i 0, hb, hL, h, LinearMap.zero_apply]
  rw [← hL, hL0, LinearMap.zero_apply]

end Derivation

variable [SmoothOfRelativeDimension 1 f]

/-- The differential of a coordinate generates the canonical bundle. -/
theorem IsCoordinate.isGenerator {t : Γ(X, U)} (ht : IsCoordinate f t) (hU : IsAffineOpen U) :
    IsGenerator (Scheme.canonicalBundle f) (Scheme.canonicalDifferential f U t) := by
  obtain ⟨b, hb⟩ := ht
  have h := isGenerator_iff_isFrame.2 (IsFrame.congr_unique (isFrame_toOmega f hU b))
  rw [hb] at h
  rwa [canonicalDifferential_eq]

/-- Relations between differentials of coordinates in the canonical bundle hold for derivations. -/
theorem IsCoordinate.smul_eq_smul {t t' : Γ(X, W)} (ht : IsCoordinate f t) (hW : IsAffineOpen W)
    {a a' : Γ(X, W)} (h : a • Scheme.canonicalDifferential f W t =
      a' • Scheme.canonicalDifferential f W t')
    {M : Type v} [AddCommGroup M] [Module Γ(X, W) M] {d : Γ(X, W) →+ M}
    (hd : ∀ a b, d (a * b) = a • d b + b • d a) (hk : ∀ c, d (constants f W c) = 0) :
    a • d t = a' • d t' := by
  let _ := (constants f W).toAlgebra
  obtain ⟨b, hb⟩ := id ht
  obtain ⟨L, hL⟩ := exists_linearMap_differential hd hk
  obtain ⟨c, hc⟩ : ∃ c : Γ(X, W),
      KaehlerDifferential.D k Γ(X, W) t' = c • KaehlerDifferential.D k Γ(X, W) t := ⟨b.repr _ 0, by
    rw [← hb]
    simpa using (b.sum_repr (KaehlerDifferential.D k Γ(X, W) t')).symm⟩
  have hω : Scheme.canonicalDifferential f W t' = c • Scheme.canonicalDifferential f W t := by
    rw [canonicalDifferential_eq, canonicalDifferential_eq]
    refine (congrArg (toOmega f) (show differential f t' = c • differential f t from hc)).trans ?_
    exact (congrArg ((omegaIso f).hom.app W) (((toSheafify (differentials f)).app
      (op W)).hom.map_smul c (differential f t))).trans (Hom.app_smul (omegaIso f).hom c _)
  have hac : a = a' * c := by
    refine (ht.isGenerator hW W le_rfl).1 ?_
    simp only [res_self]
    rw [h, hω, smul_smul]
  rw [← hL, ← hL, hc, L.map_smul, hac, smul_smul]

/-- The differential of a function commutes with restriction. -/
theorem res_canonicalDifferential (h : W ≤ U) (t : Γ(X, U)) :
    (Scheme.canonicalBundle f).res h (Scheme.canonicalDifferential f U t) =
      Scheme.canonicalDifferential f W (X.presheaf.map (homOfLE h).op t) := by
  rw [canonicalDifferential_eq, canonicalDifferential_eq, ← map_differential f h, toOmega_map]

end SatakeTheory
