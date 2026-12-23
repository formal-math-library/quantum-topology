import Canon.Lemmas.ClassicalLanglands.Differential.ConstantMorphism
import Canon.Lemmas.LanglandsStatement.RankOne.AbelJacobiConnections.GenericPoint
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.CurveBridge.Omega
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.CriterionClass

/-!
# Invariant forms are detected on a generating curve

Let `f : X ⟶ J` be a morphism from a smooth projective curve to an integral commutative group
scheme over an algebraically closed field of characteristic zero such that every rational point is
a sum of `n` values of `f`. An invariant form which vanishes at the generic point of the curve
vanishes at every point of the curve, hence at the generic point of `X^n`, whose sum lies over the
generic point of `J`: it is zero.

## Main results

* `AlgebraicGeometry.cotangentPullback_eq_zero_of_generic`: vanishing at the generic point of the
  curve gives vanishing at all its points with values in fields.
* `AlgebraicGeometry.injective_cotangentPullback_curve`: pullback along a generating curve is
  injective.
-/

noncomputable section

open CategoryTheory Opposite MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct

universe u

namespace SatakeTheory.RankOne.AlgebraicGeometry

open _root_.AlgebraicGeometry
open _root_.AlgebraicGeometry.BeilinsonDrinfeld
  SatakeTheory.RankOne.AlgebraicGeometry.BeilinsonDrinfeld _root_.ClassicalLanglands
  SatakeTheory.RankOne.ClassicalLanglands

variable {k : Type u} [Field k] [CharZero k] {B₀ : Type u} [CommRing B₀] [Algebra k B₀]
  [Algebra B₀ k] [IsScalarTower k B₀ k] {n : ℕ} (b : Module.Basis (Fin n) k (k ⊗[B₀] Ω[B₀⁄k]))
  {J X : Over (Spec (CommRingCat.of k))} [GrpObj J]
  (j₀ : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B₀)) ⟶ J) [IsOpenImmersion j₀.left]
  (h₀ : chartPoint k B₀ j₀ = 1) (f : X ⟶ J) [IsSmoothProjectiveCurve X.hom]
  [AlgebraicGeometry.IsIntegral X.left] {L : Type u} [Field L] [Algebra k L]
  (gp : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k L)) ⟶ X)
  (hgp : ∀ p, gp.left p = genericPoint X.left)

include hgp in
/-- A covector whose form vanishes at the generic point of the curve vanishes at every point of
the curve with values in a field. -/
theorem cotangentPullback_eq_zero_of_generic {v : k ⊗[B₀] Ω[B₀⁄k]}
    (hv : cotangentPullback j₀ h₀ (gp ≫ f) v = 0) {L' : Type u} [Field L'] [Algebra k L']
    (z : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k L')) ⟶ X) :
    cotangentPullback j₀ h₀ (z ≫ f) v = 0 := by
  obtain ⟨W, hxW, hW, ⟨c⟩⟩ :=
    CurveBridge.exists_omegaChart X.hom (z.left (IsLocalRing.closedPoint L'))
  have : Nonempty W := ⟨⟨_, hxW⟩⟩
  obtain ⟨φ', hφ'⟩ := exists_affineChart_factor hW z fun p => by
    rw [show p = IsLocalRing.closedPoint L' from
      Subsingleton.elim (α := PrimeSpectrum L') _ _]
    exact hxW
  obtain ⟨φ, hφ⟩ := exists_affineChart_factor hW gp fun p => by
    rw [hgp p]
    exact (genericPoint_spec X.left).mem_open_set_iff W.2 |>.2 ⟨_, ⟨trivial, hxW⟩⟩
  have hinj := injective_of_affineChart hW φ fun p => by rw [hφ]; exact hgp p
  let := chartAlgebra X W
  let B := Γ(X.left, W)
  let j : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k B)) ⟶ X := affineChart hW
  have hj : cotangentPullback j₀ h₀ (j ≫ f) v = 0 := by
    let : Algebra B L := φ.hom.toRingHom.toAlgebra
    have : IsScalarTower k B L := IsScalarTower.of_algebraMap_eq' φ.hom.comp_algebraMap.symm
    have : Module.Free B Ω[B⁄k] := Module.Free.of_basis c
    refine AlgebraicGeometry.eq_zero_of_map_eq_zero k B L hinj ?_
    have h := cotangentPullback_comp j₀ h₀ (R' := L) (j ≫ f)
    rw [← Category.assoc, show specMap (IsScalarTower.toAlgHom k B L) ≫ j = gp from hφ] at h
    exact (LinearMap.congr_fun h v).symm.trans hv
  let : Algebra B L' := φ'.hom.toRingHom.toAlgebra
  have : IsScalarTower k B L' := IsScalarTower.of_algebraMap_eq' φ'.hom.comp_algebraMap.symm
  have h := cotangentPullback_comp j₀ h₀ (R' := L') (j ≫ f)
  rw [← Category.assoc, show specMap (IsScalarTower.toAlgHom k B L') ≫ j = z from hφ'] at h
  rw [h, LinearMap.comp_apply, hj, map_zero]

include b hgp in
/-- **Pullback of invariant forms along a generating curve is injective.** -/
theorem injective_cotangentPullback_curve [IsAlgClosed k] [IsCommMonObj J]
    [AlgebraicGeometry.IsIntegral J.left]
    [LocallyOfFiniteType J.hom] {m : ℕ}
    (hgen : ∀ a : 𝟙_ _ ⟶ J, ∃ y : Fin m → (𝟙_ _ ⟶ X), (List.ofFn fun i ↦ y i ≫ f).prod = a) :
    Function.Injective (cotangentPullback j₀ h₀ (gp ≫ f)) := by
  have : ConnectedSpace X.left := IsSmoothProjectiveCurve.connectedSpace X.hom
  let I : Type u := ULift (Fin m)
  have : AlgebraicGeometry.IsIntegral (power X I).left := isIntegral_power
  have hsurj := surjective_powerSum f hgen I (by simp [I])
  let P := power X I
  let K := P.left.functionField
  let : Algebra k K := (constantsToFunctionField P.hom).toAlgebra
  let π : (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ P :=
    Over.homMk (P.left.fromSpecStalk (genericPoint P.left))
      (fromSpecStalk_genericPoint_comp P.hom)
  have hπ : ∀ p, π.left p = genericPoint P.left := fun p => by
    rw [show p = IsLocalRing.closedPoint K from Subsingleton.elim (α := PrimeSpectrum K) _ _]
    exact Scheme.fromSpecStalk_closedPoint
  refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
  refine (injective_iff_map_eq_zero _).1
    (injective_cotangentPullback b j₀ h₀ (π ≫ powerSum f I) fun p => ?_) v ?_
  · rw [Over.comp_left, Scheme.Hom.comp_apply, hπ p]
    exact ((genericPoint_spec P.left).image (powerSum f I).left.continuous).eq (by
      rw [Set.image_univ, (Scheme.Hom.surjective (powerSum f I).left).range_eq, closure_univ]
      exact genericPoint_spec J.left)
  · let ev : (P ⟶ J) →* ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k K)) ⟶ J) :=
      { toFun := fun g ↦ π ≫ g
        map_one' := comp_one _
        map_mul' := comp_mul _ }
    rw [show π ≫ powerSum f I = ev (∏ i, coord (𝟙 (power X I)) i ≫ f) from rfl, map_prod,
      cotangentPullback_prod, LinearMap.sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    change cotangentPullback j₀ h₀ (π ≫ coord (𝟙 P) i ≫ f) v = 0
    rw [← Category.assoc]
    exact cotangentPullback_eq_zero_of_generic j₀ h₀ f gp hgp hv _

end SatakeTheory.RankOne.AlgebraicGeometry

end
