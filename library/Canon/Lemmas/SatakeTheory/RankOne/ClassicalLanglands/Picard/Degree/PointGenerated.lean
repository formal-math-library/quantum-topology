import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Autoduality.SumMapInput
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.Picard.Jacobian.Generation

/-!
# The classes of points generate the line bundles on a curve

A line bundle of degree `d` on a smooth projective curve over an algebraically closed field is a
product of the `d`-th power of the class of a point and of quotients of classes of points.  So a
character of the group of classes with one value `u` at all points has the value `u ^ d` at a
bundle of degree `d`.

## Main results

* `ClassicalLanglands.Picard.lineClassHom_eq_zpow`.
-/

universe u

open CategoryTheory AlgebraicGeometry SatakeTheory.RankOne.AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory
open SatakeTheory.RankOne.AlgebraicGeometry.Autoduality
open ClassicalLanglands.CurveBridge

noncomputable section

namespace SatakeTheory.RankOne.ClassicalLanglands.Picard

open SatakeTheory.RankOne _root_.ClassicalLanglands.Picard
open _root_.ClassicalLanglands.Picard.TwoChartCurve _root_.ClassicalLanglands.Picard.TwoChartCover

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- The class on the charts as a homomorphism on classes of line bundles on the curve. -/
theorem TwoChartCover.exists_injective_bundleClassHom (C : TwoChartCover X.hom) :
    ∃ Φ : (X ⊗ specOver k k).left.LineClass →* C.toTwoChartCurve.BundleClass k,
      Function.Injective Φ ∧ ∀ L hL, Φ (Scheme.LineClass.mk L hL) = C.bundleClass ⟨L, hL⟩ := by
  refine ⟨{ toFun := Quotient.lift C.bundleClass fun L M h ↦ (C.bundleClass_eq_iff L M).2 h,
            map_one' := C.bundleClass_unit _,
            map_mul' := ?_ }, ?_, fun _ _ ↦ rfl⟩
  · rintro ⟨L⟩ ⟨M⟩
    exact C.bundleClass_tensorObj L M _
  · rintro ⟨L⟩ ⟨M⟩ h
    exact Quotient.sound ((C.bundleClass_eq_iff L M).1 h)

/-- **A character of the classes of line bundles with one value at all points is a power of the
degree**: if it sends the inverse of the ideal of every point to `u`, it sends a bundle of degree
`d` to `u ^ d`. -/
theorem lineClassHom_eq_zpow {G : Type*} [CommGroup G]
    (φ : (X ⊗ specOver k k).left.LineClass →* G) (g : G)
    (hφ : ∀ y : specOver k k ⟶ X, φ (graphIdealClass y)⁻¹ = g)
    {L : (X ⊗ specOver k k).left.Modules} (hL : L.IsInvertible) {d : ℤ}
    (hd : L.HasLineDegree (snd X (specOver k k)).left d) :
    φ (Scheme.LineClass.mk L hL) = g ^ d := by
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  obtain ⟨Φ, hΦ, hΦmk⟩ := C.exists_injective_bundleClassHom
  choose y hy using C.exists_rationalPoint_ofPoint_eq
  have hpt : ∀ p, Φ (graphIdealClass (y p))⁻¹ = BundleClass.ofPoint C.toTwoChartCurve p := by
    intro p
    obtain ⟨hI, e⟩ := C.exists_bundleClass_idealModule_rationalPoint (y p)
    rw [map_inv, show graphIdealClass (y p) = Scheme.LineClass.mk _ hI from rfl, hΦmk, e, inv_inv,
      hy]
  obtain ⟨g₀⟩ : Nonempty (C.toTwoChartCurve.A →ₐ[k] k) :=
    have := C.toTwoChartCurve.infinite_point
    inferInstance
  let p₀ : (C.toTwoChartCurve.A₁ →ₐ[k] k) ⊕ (C.toTwoChartCurve.A₀ →ₐ[k] k) :=
    Sum.inl (g₀.comp C.toTwoChartCurve.i₁)
  let o := BundleClass.ofPoint C.toTwoChartCurve p₀
  have ho : ∀ (a : C.toTwoChartCurve.BundleClass k) (n : ℤ),
      (a * o ^ n).euler = a.euler + n := fun a n => by
    induction n using Int.induction_on with
    | zero => simp
    | succ n ih => rw [zpow_add_one, ← mul_assoc, BundleClass.euler_mul_ofPoint, ih, add_assoc]
    | pred n ih =>
      have h := BundleClass.euler_mul_ofPoint (a * o ^ (-(n : ℤ) - 1)) p₀
      rw [mul_assoc, ← zpow_add_one, sub_add_cancel, ih] at h
      linarith
  have hdeg := (C.hasLineDegree_iff ⟨L, hL⟩ d).1 hd
  obtain ⟨l, -, hl⟩ := BundleClass.exists_eq_prod_ofPoint_div (C.bundleClass ⟨L, hL⟩ * o ^ (-d))
    (by rw [ho, hdeg]; ring) p₀
  have key : Scheme.LineClass.mk L hL = (graphIdealClass (y p₀))⁻¹ ^ d *
      (l.map fun p ↦ (graphIdealClass (y p))⁻¹ / (graphIdealClass (y p₀))⁻¹).prod := hΦ <| by
    rw [map_mul, map_zpow, map_list_prod, List.map_map, hΦmk, hpt]
    simp only [Function.comp_def, map_div, hpt]
    rw [← hl, mul_comm (C.bundleClass _), ← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero,
      one_mul]
  rw [key, map_mul, map_zpow, map_list_prod, List.map_map, hφ]
  simp only [Function.comp_def, map_div, hφ, div_self']
  simp

end SatakeTheory.RankOne.ClassicalLanglands.Picard

end
