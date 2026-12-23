import Canon.Lemmas.DerivedGeometry.Covectors.Vertical
import Canon.Lemmas.LanglandsSpectral.HK.SquareRootPush
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Pullback
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Presentation.RootExtension
import Canon.Lemmas.SatakeTheory.VacuumChart.BundleChart
import Canon.Lemmas.SatakeTheory.VacuumChart.LiftingSubmersive

/-!
# Vertical fields of charts of the gerbe of square roots

The gerbe of square roots of a line on the stack of bundles is étale over the stack, and bundles are
families of torsors on the two charts of a cover. So the charts of the gerbe are submersive
families, and the fields that extend to the family are vertical.

## Main results

* `SatakeTheory.CoarseFunctor.isSubmersive_of_squareRootGerbe`: charts are submersive families.
* `SatakeTheory.CoarseFunctor.ExtendChartLifts.isVertical`: fields that extend are vertical.
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory TrivSqZeroExt
open ClassicalLanglands ClassicalLanglands.BunG DerivedGeometry DerivedGeometry.ClassicalPrestack
open LanglandsSpectral LanglandsStatement SatakeTheory.CoarseFunctor.Presentation
open ClassicalLanglands.Picard (TwoChartCover)

namespace SatakeTheory.CoarseFunctor

section Prestack

variable {k : Type u} [CommRing k] {X : ClassicalPrestack k} {L : StackLine X}

/-- **Vertical derivations of points of the gerbe of square roots**: the two maps to a split
thickening of square zero lift to the gerbe. -/
theorem isVertical_squareRootGerbe (h2 : IsUnit (2 : k)) {P : SquareRootPoint L} {t : X.obj}
    {p : t ⟶ P.point} {a b : P.point ⟶ t} (ha : a ≫ p = 𝟙 _) (hb : b ≫ p = 𝟙 _)
    (hz : ∀ x y, (X.p.map p).hom x = 0 → (X.p.map p).hom y = 0 → x * y = 0)
    {E : X.p.obj t →ₗ[k] X.p.obj P.point} (hE : E ∈ tangentVectors (X.p.map p).hom)
    {D : X.p.obj P.point →ₗ[k] X.p.obj P.point} (hEa : ∀ r, E ((X.p.map a).hom r) = 0)
    (hEb : ∀ r, E ((X.p.map b).hom r) = D r) : IsVertical (X := squareRootGerbe L) (w := P) D := by
  have hσ (r) : (X.p.map p).hom ((X.p.map a).hom r) = r := by
    have := congrArg X.p.map ha
    rw [Functor.map_comp, CategoryTheory.Functor.map_id] at this
    exact AlgHom.congr_fun (congrArg CommAlgCat.Hom.hom this) r
  obtain ⟨N, hN, sq, hs, q, rfl⟩ := exists_root_of_thickening P p (fun r => ⟨_, hσ r⟩) hz
  obtain ⟨a, ⟨rfl, ha'⟩, -⟩ := existsUnique_root_lift h2 q (fun r => ⟨_, hσ r⟩) hz a (𝟙 P) ha
  obtain ⟨b, ⟨rfl, hb'⟩, -⟩ := existsUnique_root_lift h2 q (fun r => ⟨_, hσ r⟩) hz b (𝟙 P) hb
  exact ⟨_, a, b, q, E, hE, ha', hb', hEa, hEb⟩

end Prestack

variable {k H : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {L : StackLine (bunStack X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))}
  {y : (squareRootGerbe L).obj} (A : Restriction (H := H) C y.point)

/-- **Charts of the gerbe of square roots are submersive families.** -/
theorem isSubmersive_of_squareRootGerbe (hy : (squareRootGerbe L).HasInfinitesimalLifting y) :
    IsSubmersive A.family :=
  isSubmersive_of_hasInfinitesimalLifting fun t t₀ p hs hz f => by
    obtain ⟨b, B, rfl⟩ := Restriction.exists_obj_eq t
    obtain ⟨b₀, B₀, rfl⟩ := Restriction.exists_obj_eq t₀
    obtain ⟨p, rfl⟩ := (B.arrow_bijective B₀).surjective p
    obtain ⟨f, rfl⟩ := (A.arrow_bijective B₀).surjective f
    obtain ⟨M₀, hM₀, sq₀, hs₀, f, rfl⟩ := exists_squareRootPoint_push y f
    let y₀ : SquareRootPoint L := ⟨b₀, M₀, hM₀, sq₀, hs₀⟩
    obtain ⟨M, hM, sq, hs', p, rfl⟩ := exists_root_of_thickening y₀ p hs hz
    obtain ⟨g, rfl⟩ := hy p hs hz f
    exact ⟨A.arrow B g.point, (A.arrow_comp B B₀ _ _).symm⟩

/-- **Fields that extend to the family are vertical** on the gerbe of square roots. -/
theorem ExtendChartLifts.isVertical [CharZero k]
    {D : Derivation k ((squareRootGerbe L).p.obj y) ((squareRootGerbe L).p.obj y)}
    {e : Module.End k A.family.P} (h : ExtendChartLifts A.family D e e) :
    IsVertical (w := y) D := by
  obtain ⟨-, he, ⟨d₀, hd₀, h₀⟩, ⟨d₁, hd₁, h₁⟩⟩ := h
  let R := y.point.algebra
  let x : Atiyah A.family := ⟨D.toLinearMap, d₀, d₁, e, D.leibniz, hd₀, hd₁, he, h₀, h₁⟩
  obtain ⟨E, s, r, hrs⟩ := exists_dualFamily A.family
  obtain ⟨g, F, hF⟩ := x.exists_isExpansion s
  obtain ⟨τ, q₀, q₁, hτ⟩ := exists_isRealisation_torsor E
  let B : Restriction C (⟨.of k (TrivSqZeroExt R R), τ⟩ : BunPoint X _) := ⟨E, q₀, q₁, hτ⟩
  obtain ⟨p, hp⟩ := (B.arrow_bijective A).surjective ⟨CommAlgCat.ofHom (fstHom k R R), r⟩
  obtain ⟨a, ha⟩ := (A.arrow_bijective B).surjective ⟨CommAlgCat.ofHom (inlAlgHom k R R), s⟩
  obtain ⟨b, hb⟩ := (A.arrow_bijective B).surjective ⟨CommAlgCat.ofHom g, F⟩
  have hid : A.arrow A (𝟙 y.point) = 𝟙 A.obj := congrArg (ChartFamily.Map.mk _) A.hom_id
  have hap : a ≫ p = 𝟙 y.point := (A.arrow_bijective A).injective <| by
    rw [A.arrow_comp B A, ha, hp, hid]
    exact ChartFamily.hom_ext_of_agrees ⟨AlgHom.ext fun _ => rfl, congrArg (·.1) hrs,
      congrArg (·.2.1) hrs, congrArg (·.2.2) hrs⟩
  have hbp : b ≫ p = 𝟙 y.point := (A.arrow_bijective A).injective <| by
    rw [A.arrow_comp B A, hb, hp, hid]
    have h := hF.maps_comp hrs
    exact ChartFamily.hom_ext_of_agrees ⟨AlgHom.ext fun r =>
      (congrArg fst (hF.apply_eq r)).trans (add_zero _), congrArg (·.1) h, congrArg (·.2.1) h,
      congrArg (·.2.2) h⟩
  replace hp : (bunStack X _).p.map p = CommAlgCat.ofHom (fstHom k R R) := congrArg (·.base) hp
  replace ha : (bunStack X _).p.map a = CommAlgCat.ofHom (inlAlgHom k R R) := congrArg (·.base) ha
  replace hb : (bunStack X _).p.map b = CommAlgCat.ofHom g := congrArg (·.base) hb
  have hz (x y : TrivSqZeroExt R R) (hx : x.fst = 0) (hy : y.fst = 0) : x * y = 0 := by
    ext <;> simp [hx, hy]
  have hE (x y : TrivSqZeroExt R R) : (x * y).snd = x.fst * y.snd + y.fst * x.snd := by
    simp [mul_comm y.fst]
  refine isVertical_squareRootGerbe (isUnit_iff_ne_zero.2 two_ne_zero) hap hbp (hp ▸ hz)
    (E := (sndHom R R).restrictScalars k) ?_ ?_ ?_
  · rw [hp]
    exact hE
  · rw [ha]
    exact fun r => rfl
  · rw [hb]
    exact fun r => (congrArg snd (hF.apply_eq r)).trans (zero_add _)

end SatakeTheory.CoarseFunctor

end
