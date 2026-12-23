import Canon.Lemmas.ClassicalLanglands.LocalFrame.PointCoordinates
import Canon.Lemmas.RingTheory.RegularLocal.Domain
import Canon.Lemmas.RingTheory.RegularLocal.Smooth
import Canon.Lemmas.SatakeTheory.Values.DomainAway
import Mathlib.RingTheory.RingHom.OpenImmersion

/-!
# Coordinates near a point of a smooth algebra

## Main result

* `SatakeTheory.exists_coordinateSystem_near`: a smooth algebra is a domain with coordinates near each
  rational point.
-/

noncomputable section

open DerivedGeometry

universe u

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- **A smooth algebra is a domain with coordinates near a point.** -/
theorem exists_coordinateSystem_near {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A]
    (z : A →ₐ[k] k) {t : A} (ht : z t ≠ 0) :
    ∃ (B : Type u) (_ : CommRing B) (_ : IsDomain B) (_ : Algebra k B) (m : ℕ)
      (c : CoordinateSystem k B (Fin m)) (f : A →ₐ[k] B) (z' : B →ₐ[k] k),
      Algebra.Smooth k B ∧ f.toRingHom.IsStandardOpenImmersion ∧ IsUnit (f t) ∧ z'.comp f = z ∧
        RingHom.ker z' = Ideal.span (Set.range c.coord) := by
  have loc {A : Type u} [CommRing A] [Algebra k A] {z : A →ₐ[k] k} {g : A} (hg : z g ≠ 0) :
      ∃ z' : Localization.Away g →ₐ[k] k, z'.comp (IsScalarTower.toAlgHom k A _) = z :=
    have hg : IsUnit (z g) := isUnit_iff_ne_zero.2 hg
    ⟨IsLocalization.Away.liftAlgHom g hg, AlgHom.ext (IsLocalization.Away.lift_eq g hg)⟩
  have hsm {A : Type u} [CommRing A] [Algebra k A] [Algebra.Smooth k A] (g : A) :
      Algebra.Smooth k (Localization.Away g) :=
    have : Algebra.Smooth A (Localization.Away g) := .of_isLocalization_Away g
    .comp k A _
  have hdom {A : Type u} [CommRing A] [IsDomain A] {z : A →+* k} {g : A} (hg : z g ≠ 0) :
      IsDomain (Localization.Away g) := IsLocalization.isDomain_localization
    (powers_le_nonZeroDivisors_of_noZeroDivisors fun h ↦ hg (by rw [h, map_zero]))
  have hp : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  have : IsNoetherianRing A := Algebra.FiniteType.isNoetherianRing k A
  have := Algebra.isRegularLocalRing_of_mem_smoothLocus k ⟨RingHom.ker z, hp⟩
    (Algebra.smoothLocus_eq_univ (R := k) (A := A) ▸ Set.mem_univ _)
  have := IsRegularLocalRing.isDomain (Localization.AtPrime (RingHom.ker z))
  obtain ⟨g, hg, _⟩ := exists_isDomain_away (RingHom.ker z)
  obtain ⟨z, rfl⟩ := loc (z := z) (g := g) hg
  have := hsm g
  have hp : (RingHom.ker z).IsPrime := RingHom.ker_isPrime z
  obtain ⟨f, hf, hcoord⟩ := exists_coordinateSystem_away (k := k) (RingHom.ker z)
  have := hsm f
  have := hdom (z := z.toRingHom) hf
  obtain ⟨z, rfl⟩ := loc (z := z) (g := f) hf
  obtain ⟨m, ⟨c⟩⟩ := hcoord (Localization.Away f)
  let c₂ := c.translate (z ∘ c.coord)
  have hc₂ (i) : z (c₂.coord i) = 0 :=
    (map_sub z _ _).trans (sub_eq_zero.2 (z.commutes _).symm)
  have : IsNoetherianRing (Localization.Away f) := Algebra.FiniteType.isNoetherianRing k _
  obtain ⟨g', hg', hgs⟩ := c₂.exists_mul_mem_span z hc₂
  let l := (IsScalarTower.toAlgHom k (Localization.Away g) (Localization.Away f)).comp
    (IsScalarTower.toAlgHom k A _)
  have ht₂ : z (g' * l t) ≠ 0 := by
    rw [map_mul, hg', one_mul]
    exact ht
  obtain ⟨z', hz'⟩ := loc ht₂
  refine ⟨Localization.Away (g' * l t), inferInstance, hdom (z := z.toRingHom) ht₂, inferInstance,
    m, c₂.localization (.powers (g' * l t)) _, (IsScalarTower.toAlgHom k _ _).comp l, z', hsm _,
    ?_, ?_, ?_, c₂.ker_eq_span_localization hc₂ (fun a ha ↦ ?_) (DFunLike.congr_fun hz')⟩
  · exact ((RingHom.IsStandardOpenImmersion.algebraMap g).comp (.algebraMap f)).comp
      (.algebraMap (g' * l t))
  · have hu := IsLocalization.Away.algebraMap_isUnit (S := Localization.Away (g' * l t)) (g' * l t)
    rw [map_mul] at hu
    exact isUnit_of_mul_isUnit_right hu
  · rw [← AlgHom.comp_assoc, hz']
    rfl
  · rw [mul_right_comm]
    exact Ideal.mul_mem_right _ _ (hgs a ha)

end SatakeTheory
